#!/usr/bin/env python3
"""Guard the matched Rust/C# top-level Nat induction proof expansion."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
rust = (ROOT / "src/syntax.rs").read_text()
csharp = (ROOT / "csharp/Syntax.cs").read_text()
example = (ROOT / "examples/nat.mk").read_text()

errors = []

def require(label: str, source: str, *markers: str) -> None:
    missing = [marker for marker in markers if marker not in source]
    if missing:
        errors.append(f"{label} missing: " + ", ".join(repr(marker) for marker in missing))


require("Rust induction expansion", rust,
        "fn elab_induction_proof(", 'if head != "induction"',
        'h == "pi" || h == "Prop.Forall"', "Term::NatRec(", "Term::Bound(0)",
        "elab_induction_proof(body, expected_raw", "elab_induction_proof(term, ty")
require("C# induction expansion", csharp,
        "private static Term? ElabInductionProof(", 'Atom("induction")',
        '"pi" or "Prop.Forall"', "new Term.NatRec(", "new Term.Bound(0)",
        "ElabInductionProof(bodyRaw, tyRaw)", "ElabInductionProof(termRaw, tyRaw)")
require("Rust Nat cases expansion", rust,
        "fn elab_nat_cases_proof(", 'if head != "cases"', "shift(&motive, 0, 1)",
        "Box::new(Term::Bound(0))", "shift(&successor_case, 0, 2)?",
        "Box::new(Term::Bound(1))", "Term::NatRec(",
        "elab_nat_cases_proof(body, expected_raw", "elab_nat_cases_proof(term, ty")
require("C# Nat cases expansion", csharp,
        "private static Term? ElabNatCasesProof(", 'Atom("cases")',
        "Kernel.Shift(motive, 0, 1)", "new Term.Bound(0)",
        "Kernel.Shift(successorCase, 0, 2)", "new Term.Bound(1)",
        "new Term.NatRec(", "ElabNatCasesProof(bodyRaw, tyRaw)",
        "ElabNatCasesProof(termRaw, tyRaw)")
require("Rust rfl expansion", rust,
        "fn elab_rfl_proof(", 'name == "rfl"', 'head == "Eq"',
        "Term::Refl(", "elab_rfl_proof(body, expected_raw", "elab_rfl_proof(term, ty")
require("C# rfl expansion", csharp,
        "private static Term? ElabRflProof(", 'Atom("rfl")', 'Atom("Eq")',
        "new Term.Refl(", "ElabRflProof(bodyRaw, tyRaw)", "ElabRflProof(termRaw, tyRaw)")
require("Shared induction regression", example,
        "(induction", "(def addZeroLeft", "(succCong", "(app addZeroLeft 5)")
require("Shared cases regression", example,
        "(cases", "(Prop.Forall (n : Nat) (Eq Nat n n))")
require("Shared rfl regression", example, "(check rfl", "(Eq Nat (app (app add one) one) two)")
require("Exact Rust induction expansion regression", rust,
        "induction_proof_sugar_expands_to_natrec", "assert_eq!(actual, direct)")
require("Exact Rust cases expansion regression", rust,
        "cases_proof_sugar_expands_to_natrec", "assert_eq!(actual, elab_term(term, &mut Vec::new()).unwrap())")
require("Exact Rust rfl expansion regression", rust,
        "rfl_proof_sugar_uses_expected_equality", "assert_eq!(actual, elab_term(term, &mut Vec::new()).unwrap())")

if errors:
    print("Induction-sugar parity guard failed:", file=sys.stderr)
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)

print("Proof-sugar guard passed: Rust and C# expand rfl, Nat induction, and cases to checked core terms.")
print("This source guard and shared example are regression evidence, not a proof of arbitrary parser refinement.")
