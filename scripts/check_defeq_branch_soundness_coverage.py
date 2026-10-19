#!/usr/bin/env python3
"""Guard the Lean comparator branch inventory and global soundness theorem.

The source checks protect Rust/C#/Lean branch alignment. Lean compilation and
the axiom audit separately check the global scoped-soundness result.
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
rust_source = (ROOT / "src/kernel.rs").read_text()
rust_start = rust_source.index("pub fn defeq(")
rust_end = rust_source.index("/// Infer the universe level", rust_start)
rust_defeq = rust_source[rust_start:rust_end]
csharp_source = (ROOT / "csharp/Kernel.cs").read_text()
csharp_start = csharp_source.index("public static bool Defeq(")
csharp_defeq = csharp_source[csharp_start:]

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

# The same branch families must remain present in both executable ports.
port_patterns = {
    "succ versus compact numeral": ("(Term::Succ(x), Term::NatLit(k))", "wa is Term.Succ { Pred: var px } && wb is Term.NatLit"),
    "compact numeral versus succ": ("(Term::NatLit(k), Term::Succ(y))", "wa is Term.NatLit(var ky) && wb is Term.Succ"),
    "application": ("(Term::App(f1, a1), Term::App(f2, a2))", "wa is Term.App f1 && wb is Term.App f2"),
    "lambda": ("(Term::Lam(_, t1, b1), Term::Lam(_, t2, b2))", "wa is Term.Lam l1 && wb is Term.Lam l2"),
    "Pi": ("(Term::Pi(_, t1, b1), Term::Pi(_, t2, b2))", "wa is Term.Pi p1 && wb is Term.Pi p2"),
    "successor": ("(Term::Succ(x), Term::Succ(y))", "wa is Term.Succ u1 && wb is Term.Succ u2"),
    "first projection": ("(Term::Fst(x), Term::Fst(y))", "wa is Term.Fst f3 && wb is Term.Fst f4"),
    "second projection": ("(Term::Snd(x), Term::Snd(y))", "wa is Term.Snd g1 && wb is Term.Snd g2"),
    "Sigma": ("(Term::Sigma(a1, b1), Term::Sigma(a2, b2))", "wa is Term.Sigma s3 && wb is Term.Sigma s4"),
    "NatRec": ("(Term::NatRec(m1, z1, s1, n1), Term::NatRec(m2, z2, s2, n2))", "wa is Term.NatRec n1 && wb is Term.NatRec n2"),
    "identity type": ("(Term::Eq(a1, x1, y1), Term::Eq(a2, x2, y2))", "wa is Term.Eq e1 && wb is Term.Eq e2"),
    "reflexivity": ("(Term::Refl(a1, x1), Term::Refl(a2, x2))", "wa is Term.Refl r1 && wb is Term.Refl r2"),
    "EqRec": ("Term::EqRec(a1, l1, m1, h1, x1, e1)", "wa is Term.EqRec q1 && wb is Term.EqRec q2"),
    "EmptyRec": ("Term::EmptyRec(m1, h1)", "wa is Term.EmptyRec m1 && wb is Term.EmptyRec m2"),
    "UnitRec": ("(Term::UnitRec(m1, h1, u1), Term::UnitRec(m2, h2, u2))", "wa is Term.UnitRec u3 && wb is Term.UnitRec u4"),
    "Sum": ("(Term::Sum(a1, b1), Term::Sum(a2, b2))", "wa is Term.Sum t3 && wb is Term.Sum t4"),
    "dependent pair": ("(Term::Pair(s1, a1, b1), Term::Pair(s2, a2, b2))", "wa is Term.Pair p3 && wb is Term.Pair p4"),
    "left injection": ("Term::Inl(m1, h1)", "wa is Term.Inl i1 && wb is Term.Inl i2"),
    "right injection": ("Term::Inr(m1, h1)", "wa is Term.Inr j1 && wb is Term.Inr j2"),
    "SumRec": ("(Term::SumRec(m1, l1, r1, s1), Term::SumRec(m2, l2, r2, s2))", "wa is Term.SumRec v1 && wb is Term.SumRec v2"),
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
    wrapper_start = re.search(rf"^theorem\s+{re.escape(theorem)}\b", source, re.M)
    if wrapper_start:
        wrapper_end = source.find("(heval :", wrapper_start.end())
        hih_start = source.find("(hih :", wrapper_start.end(), wrapper_end)
        if hih_start < 0:
            errors.append(f"recursive soundness wrapper has no IH premise: {theorem}")
        else:
            ih_type = source[hih_start:wrapper_end]
            if "MiniKernel.DependentPi.Conv" not in ih_type:
                errors.append(f"recursive IH is not an unscoped Conv for {label}: {theorem}")
            if "ScopedConv" in ih_type:
                errors.append(f"recursive IH still requires scoped evidence for {label}: {theorem}")
    rust_pattern, csharp_pattern = port_patterns[label]
    if rust_pattern not in rust_defeq:
        errors.append(f"Rust Defeq branch pattern missing for {label}: {rust_pattern}")
    if csharp_pattern not in csharp_defeq:
        errors.append(f"C# Defeq branch pattern missing for {label}: {csharp_pattern}")
if errors:
    print("Lean definitional-comparison branch coverage failed:", file=sys.stderr)
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)

global_soundness = "rustDefeqFuel_scopedSound"
if not has_theorem(global_soundness):
    errors.append(f"global positive-fuel scoped-soundness theorem missing: {global_soundness}")
if not audited(global_soundness):
    errors.append(f"global comparator soundness theorem missing from AxiomAudit: {global_soundness}")
if errors:
    print("Lean definitional-comparison soundness audit failed:", file=sys.stderr)
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)

print(f"Comparator parity inventory: {len(branches)} successful branch families are present in Rust/C#/Lean, with audited Lean result-agnostic wrappers.")
print("This source guard does not prove cross-port equivalence; the Lean build and axiom audit check the global positive-fuel scoped-soundness theorem separately.")
