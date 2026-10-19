#!/usr/bin/env bash
set -euo pipefail

root_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
metatheory_dir="$root_dir/metatheory"
if [[ -n "${LAKE_BIN:-}" ]]; then
  lake_bin="$LAKE_BIN"
elif command -v lake >/dev/null 2>&1; then
  lake_bin="lake"
else
  lake_bin="${HOME}/.elan/bin/lake"
fi
if [[ ! -x "$lake_bin" ]] && ! command -v "$lake_bin" >/dev/null 2>&1; then
  printf '%s\n' 'Lake not found. Put lake on PATH or set LAKE_BIN.' >&2
  exit 127
fi
audit_log="$(mktemp)"
trap 'rm -f "$audit_log"' EXIT

cd "$metatheory_dir"
"$lake_bin" build
"$lake_bin" env lean AxiomAudit.lean >"$audit_log" 2>&1

if rg -n 'sorryAx' "$audit_log"; then
  printf '%s\n' 'Axiom audit contains sorryAx; refusing to report verified metatheory.' >&2
  exit 1
fi

python3 - "$root_dir" "$audit_log" <<'PY'
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
audit = Path(sys.argv[2]).read_text()
allowed = {"propext", "Quot.sound", "Classical.choice"}

def strip_lean_comments(source):
    output = []
    i = 0
    block_depth = 0
    while i < len(source):
        if block_depth:
            if source.startswith("/-", i):
                block_depth += 1
                i += 2
            elif source.startswith("-/", i):
                block_depth -= 1
                i += 2
            else:
                output.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            block_depth = 1
            output.extend("  ")
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                output.append(" ")
                i += 1
        else:
            output.append(source[i])
            i += 1
    return "".join(output)

# Reject explicitly declared axioms in the model, even if no current audited
# theorem happens to depend on one.
declarations = []
for path in sorted((root / "metatheory").rglob("*.lean")):
    source = strip_lean_comments(path.read_text())
    for line_no, line in enumerate(source.splitlines(), 1):
        if re.match(r"^\s*(?:(?:private|protected|unsafe|local)\s+)*\b(?:axiom|constant)\b", line):
            declarations.append(f"{path.relative_to(root)}:{line_no}: {line.strip()}")
if declarations:
    print("Project axiom/constant declarations are forbidden:", file=sys.stderr)
    print("\n".join(declarations), file=sys.stderr)
    sys.exit(1)

# Every theorem in the fuelled comparator model must have its dependency list
# printed by AxiomAudit. This prevents newly added soundness lemmas from
# compiling without entering the audited set.
defeq_source = strip_lean_comments(
    (root / "metatheory/MiniKernel/DefeqEvaluator.lean").read_text()
)
audited_defeq = set(
    re.findall(
        r"^\s*#print axioms MiniKernel\.PortCorrespondence\.([A-Za-z_][A-Za-z0-9_.]*)\s*$",
        (root / "metatheory/AxiomAudit.lean").read_text(),
        re.M,
    )
)
defeq_theorems = set(
    re.findall(r"^\s*theorem\s+([A-Za-z_][A-Za-z0-9_.]*)", defeq_source, re.M)
)
unaudited_defeq = defeq_theorems - audited_defeq
if unaudited_defeq:
    print(
        "Comparator theorems missing from AxiomAudit.lean: "
        + ", ".join(sorted(unaudited_defeq)),
        file=sys.stderr,
    )
    sys.exit(1)

# AxiomAudit prints dependencies for the named trusted results. Check the
# complete bracketed dependency list, including Lean output wrapped over lines.
dependencies = set()
for match in re.finditer(r"depends on axioms:\s*\[(.*?)\]", audit, re.S):
    dependencies.update(re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", match.group(1)))
unexpected = dependencies - allowed
if unexpected:
    print(
        "Axiom audit has nonstandard dependencies: " + ", ".join(sorted(unexpected)),
        file=sys.stderr,
    )
    sys.exit(1)
PY

python3 "$root_dir/scripts/check_metatheory_terms.py"
python3 "$root_dir/scripts/check_scope_binders.py"
python3 "$root_dir/scripts/check_lift_bounds.py"
python3 "$root_dir/scripts/check_environment_lookup.py"
python3 "$root_dir/scripts/check_inference_rule_coverage.py"
python3 "$root_dir/scripts/check_defeq_branch_soundness_coverage.py"
python3 "$root_dir/scripts/check_whnf_source.py"
python3 "$root_dir/scripts/check_logic_sugar.py"
python3 "$root_dir/scripts/check_induction_tactic.py"
git -C "$root_dir" diff --check

printf '%s\n' 'Metatheory verification passed (Lean build, axiom-hole scan, AST/binder parity, whitespace check).'
