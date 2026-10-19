#!/usr/bin/env python3
"""Guard the Lean comparator branch inventory against missing proof wrappers.

This is a source coverage guard, not a proof that the wrappers assemble into
one global evaluator soundness theorem.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
source = (ROOT / "metatheory/MiniKernel/DefeqEvaluator.lean").read_text()
audit = (ROOT / "metatheory/AxiomAudit.lean").read_text()
start = source.index("def rustDefeqFuel ")
end = source.index("termination_by fuel _ _", start)
evaluator = source[start:end]

# Each successful structural branch needs a result-agnostic theorem in the
# global fuel-induction interface. Repeated patterns (lam/pi and projections)
# intentionally list their distinct semantic constructors.
branches = {
    "succ versus compact numeral": ("| .succ predecessor, .natLit number =>", "rustDefeqFuel_succNatLitBranch_success_sound"),
    "compact numeral versus succ": ("| .natLit number, .succ predecessor =>", "rustDefeqFuel_natLitSuccBranch_success_sound"),
    "application": ("| .app f1 a1, .app f2 a2 =>", "rustDefeqFuel_applicationBranch_success_sound"),
    "lambda": ("| .lam _ domain1 body1, .lam _ domain2 body2", "rustDefeqFuel_lambdaBranch_success_sound"),
    "Pi": ("| .pi _ domain1 body1, .pi _ domain2 body2 =>", "rustDefeqFuel_piBranch_success_sound"),
    "successor": ("| .succ number1, .succ number2", "rustDefeqFuel_successorBranch_success_sound"),
    "first projection": ("| .fst number1, .fst number2", "rustDefeqFuel_fstBranch_success_sound"),
    "second projection": ("| .snd number1, .snd number2 =>", "rustDefeqFuel_sndBranch_success_sound"),
    "Sigma": ("| .sigma domain1 codomain1, .sigma domain2 codomain2 =>", "rustDefeqFuel_sigmaBranch_success_sound"),
    "NatRec": ("| .natRec m1 z1 s1 n1, .natRec m2 z2 s2 n2 =>", "rustDefeqFuel_natRecBranch_success_sound"),
    "identity type": ("| .eq a1 x1 y1, .eq a2 x2 y2 =>", "rustDefeqFuel_eqBranch_success_sound"),
    "reflexivity": ("| .refl a1 x1, .refl a2 x2 =>", "rustDefeqFuel_reflBranch_success_sound"),
    "EqRec": ("| .eqRec a1 l1 m1 h1 x1 e1, .eqRec a2 l2 m2 h2 x2 e2 =>", "rustDefeqFuel_eqRecBranch_success_sound"),
    "EmptyRec": ("| .emptyRec m1 h1, .emptyRec m2 h2 =>", "rustDefeqFuel_emptyRecBranch_success_sound"),
    "UnitRec": ("| .unitRec m1 h1 u1, .unitRec m2 h2 u2 =>", "rustDefeqFuel_unitRecBranch_success_sound"),
    "Sum": ("| .sum a1 b1, .sum a2 b2 =>", "rustDefeqFuel_sumBranch_success_sound"),
    "dependent pair": ("| .pair s1 a1 b1, .pair s2 a2 b2 =>", "rustDefeqFuel_pairBranch_success_sound"),
    "left injection": ("| .inl s1 a1, .inl s2 a2", "rustDefeqFuel_inlBranch_success_sound"),
    "right injection": ("| .inr s1 a1, .inr s2 a2 =>", "rustDefeqFuel_inrBranch_success_sound"),
    "SumRec": ("| .sumRec m1 l1 r1 s1, .sumRec m2 l2 r2 s2 =>", "rustDefeqFuel_sumRecBranch_success_sound"),
}

def has_theorem(name: str) -> bool:
    return re.search(rf"^theorem\s+{re.escape(name)}\b", source, re.M) is not None

def audited(name: str) -> bool:
    return re.search(rf"^#print axioms MiniKernel\.PortCorrespondence\.{re.escape(name)}\s*$", audit, re.M) is not None

errors = []
for label, (branch, theorem) in branches.items():
    if branch not in evaluator:
        errors.append(f"Lean evaluator branch pattern missing for {label}: {branch}")
    if not has_theorem(theorem):
        errors.append(f"result-agnostic soundness wrapper missing for {label}: {theorem}")
    if not audited(theorem):
        errors.append(f"soundness wrapper missing from AxiomAudit: {theorem}")
if errors:
    print("Lean definitional-comparison branch coverage failed:", file=sys.stderr)
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)

print(f"Comparator soundness inventory: {len(branches)} successful structural branches have audited result-agnostic wrappers.")
print("This is a source guard; the global positive-fuel soundness theorem remains a separate proof obligation.")
