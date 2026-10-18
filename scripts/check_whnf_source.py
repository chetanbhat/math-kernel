#!/usr/bin/env python3
"""Check WHNF branch and recursive-position parity across the three ports.

This is a source consistency guard. It does not prove the implementations
execute correctly or establish fuel-sensitive evaluator simulation.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]


def braced_region(source: str, marker: str) -> str:
    start = source.find(marker)
    if start < 0:
        raise ValueError(f"missing declaration: {marker}")
    opening = source.find("{", start)
    if opening < 0:
        raise ValueError(f"missing body for declaration: {marker}")
    depth = 0
    for pos in range(opening, len(source)):
        if source[pos] == "{":
            depth += 1
        elif source[pos] == "}":
            depth -= 1
            if depth == 0:
                return source[opening + 1 : pos]
    raise ValueError(f"unterminated body for declaration: {marker}")


rust_src = (ROOT / "src/kernel.rs").read_text()
csharp_src = (ROOT / "csharp/Kernel.cs").read_text()
lean_src = (ROOT / "metatheory/MiniKernel/PortCorrespondence.lean").read_text()
lean_evaluator = (ROOT / "metatheory/MiniKernel/WhnfEvaluator.lean").read_text()
rust_tests = (ROOT / "src/kernel_tests.rs").read_text()
csharp_tests = (ROOT / "csharp/SelfTest.cs").read_text()

try:
    rust = braced_region(rust_src, "pub fn whnf(")
    csharp = braced_region(csharp_src, "public static Term Whnf(")
    lean = lean_src.split("def rustRootContract :", 1)[1].split(
        "/-- The branch function implements", 1
    )[0]
except ValueError as exc:
    print(f"WHNF source guard: {exc}", file=sys.stderr)
    sys.exit(1)

checks = {
    "Rust": (rust, [
        "Term::App(f, a)", "Term::Const(n)", "Term::Bound(i)",
        "Term::Let(_, _, v, b)", "Term::NatRec(m, z, s, n)",
        "Term::EqRec(a, l, m, h, x, e)", "Term::Fst(p)", "Term::Snd(p)",
        "Term::SumRec(m, l, r, s)", "Term::UnitRec(m, h, u)",
        "Term::EmptyRec(m, h)", "whnf(env, ctx, &f, fuel)?",
        "whnf(env, ctx, &n, fuel)?", "whnf(env, ctx, &e, fuel)?",
        "whnf(env, ctx, &p, fuel)?", "whnf(env, ctx, &s, fuel)?",
        "whnf(env, ctx, &u, fuel)?", "whnf(env, ctx, &h, fuel)?",
        "subst_top(&a, &b)?", "subst_top(&v, &b)?", "i + 1",
        "Some(Decl::Def", "if k == 0", "k - 1", "*fuel -= 1",
    ]),
    "C#": (csharp, [
        "case Term.App(var f, var a)", "case Term.Const(var n)",
        "case Term.Bound(var i)", "case Term.Let(_, _, var v, var b)",
        "case Term.NatRec(var m, var z, var s, var n)",
        "case Term.EqRec(var a, var l, var m, var h, var x, var e)",
        "case Term.Fst(var p)", "case Term.Snd(var p)",
        "case Term.SumRec(var m, var l, var r, var s)",
        "case Term.UnitRec(var m, var h, var u)",
        "case Term.EmptyRec(var m, var h)",
        "Whnf(env, ctx, f, fuel)", "Whnf(env, ctx, n, fuel)",
        "Whnf(env, ctx, e, fuel)", "Whnf(env, ctx, p, fuel)",
        "Whnf(env, ctx, s, fuel)", "Whnf(env, ctx, u, fuel)",
        "Whnf(env, ctx, h, fuel)", "SubstTop(a, b)", "SubstTop(v, b)",
        "i + 1", "Decl.Def", "k == 0", "k - 1", "fuel.Use(\"reduction\")",
    ]),
    "Lean root model": (lean, [
        ".app (.lam", ".letE", ".eqRec", ".refl", ".fst (.pair",
        ".snd (.pair", ".sumRec", ".inl", ".inr", ".unitRec", ".star",
        ".natRec", ".zero", ".succ", ".natLit 0", ".natLit (number + 1)",
    ]),
    "Lean fuel evaluator": (lean_evaluator, [
        "def rustWhnfFuel", "| .app fn argument =>", "| .const name =>",
        "| .bound index =>", "| .letE _ _ value body =>",
        "| .natRec motive base step target =>",
        "| .eqRec type left motive proof value equation =>",
        "| .fst pair =>", "| .snd pair =>",
        "| .sumRec motive left right target =>",
        "| .unitRec motive proof target =>", "| .emptyRec motive proof =>",
        "rustWhnfFuel context environment functionResult.remaining.val",
        "let n := targetResult.remaining.val",
        "theorem rustWhnfFuel_value_sound",
        "theorem rustWhnfFuel_sound",
        "theorem rustWhnfFuel_erases_to_lean",
        "theorem rustWhnfFuel_beta_identity_three_steps",
        "theorem rustWhnfFuel_beta_identity_two_steps_exhausts",
        "theorem rustWhnfFuel_appLambdaBranch",
        "theorem rustWhnfFuel_appStuckBranch",
        "theorem rustWhnfFuel_definitionBranch",
        "theorem rustWhnfFuel_letBranch",
        "theorem rustWhnfFuel_contextValueBranch",
        "theorem rustWhnfFuel_emptyRecBranch",
        "theorem rustWhnfFuel_natRecZeroBranch",
        "theorem rustWhnfFuel_natRecNumeralZeroBranch",
        "theorem rustWhnfFuel_natRecSuccBranch",
        "theorem rustWhnfFuel_natRecNumeralSuccBranch",
        "theorem rustWhnfFuel_eqRecReflBranch",
        "theorem rustWhnfFuel_fstPairBranch",
        "theorem rustWhnfFuel_sndPairBranch",
        "theorem rustWhnfFuel_sumRecInlBranch",
        "theorem rustWhnfFuel_sumRecInrBranch",
        "theorem rustWhnfFuel_unitRecStarBranch",
        "theorem rustWhnfFuel_natRecStuckBranch",
        "theorem rustWhnfFuel_fstStuckBranch",
        "theorem rustWhnfFuel_sndStuckBranch",
        "theorem rustWhnfFuel_eqRecStuckBranch",
        "theorem rustWhnfFuel_sumRecStuckBranch",
        "theorem rustWhnfFuel_unitRecStuckBranch",
        "theorem rustWhnfFuel_constStuckBranch",
        "theorem rustWhnfFuel_boundStuckBranch",
        "theorem rustWhnfFuel_emptyRecStuckBranch",
        "termination_by fuel term => fuel",
    ]),
    "Rust regression test": (rust_tests, ["fn whnf_root_reduction_cases_match_the_model()",
                                            "let mut exact_fuel = 3", "let mut short_fuel = 2"]),
    "C# regression test": (csharp_tests, ['ExpectOk("whnf_root_reduction_cases_match_the_model"',
                                           "new Fuel(3)", "new Fuel(2)"]),
}

actions = {
    "Rust": (rust, [
        "cur = subst_top(&a, &b)?", "cur = value.clone()",
        "cur = lift(&v, i + 1)?", "cur = *z", "cur = *h", "cur = *a",
        "cur = *b", "cur = Term::App(l, a)", "cur = Term::App(r, b)",
        "cur = Term::App(\n                            Box::new(Term::App(s, p))",
        "let pred = Box::new(Term::NatLit(k - 1))",
        "cur = Term::App(l, a)", "return Ok(Term::EmptyRec(m, Box::new(hh)))",
    ]),
    "C#": (csharp, [
        "cur = SubstTop(a, b)", "cur = value", "cur = Shift(v, 0, i + 1)",
        "cur = z", "cur = h", "cur = a", "cur = b",
        "cur = new Term.App(l, a)", "cur = new Term.App(r, b)",
        "cur = new Term.App(new Term.App(s, p), rec)",
        "Term pred = new Term.NatLit(k - 1)",
        "return new Term.EmptyRec(m, hh)",
    ]),
}

missing = [f"{label}: {token}" for label, (body, tokens) in checks.items()
           for token in tokens if token not in body]
missing += [f"{label} branch action: {token}" for label, (body, tokens) in actions.items()
            for token in tokens if token not in body]
formal_context = [
    "def rustContextValueContract (context : RustRuntimeContext)",
    "| .bound index => liftedRuntimeValue context index",
    "theorem RustContextValueStep.iff_rustContextValueContract",
    "theorem erase_rustContextValueContract",
    "def rustRuntimeRootContract (context : RustRuntimeContext)",
    "theorem RustRuntimeRootStep.iff_rustRuntimeRootContract",
    "theorem RustRuntimeRootStep.deterministic",
    "theorem RustRuntimeRootStep.none_iff_noStep",
    "theorem erase_rustRuntimeRootContract",
    "theorem RustRuntimeWhnfMultiStep.contextValueBranch",
    "theorem RustRuntimeWhnfMultiStep.appLambdaBranch",
    "theorem RustRuntimeWhnfMultiStep.appStuckBranch",
    "theorem RustRuntimeWhnfMultiStep.natRecZeroBranch",
    "theorem RustRuntimeWhnfMultiStep.natRecSuccBranch",
    "theorem RustRuntimeWhnfMultiStep.natRecNumeralZeroBranch",
    "theorem RustRuntimeWhnfMultiStep.natRecNumeralSuccBranch",
    "theorem RustRuntimeWhnfMultiStep.letBranch",
    "theorem RustRuntimeWhnfMultiStep.definitionBranch",
    "theorem RustRuntimeWhnfMultiStep.eqRecReflBranch",
    "theorem RustRuntimeWhnfMultiStep.fstPairBranch",
    "theorem RustRuntimeWhnfMultiStep.sndPairBranch",
    "theorem RustRuntimeWhnfMultiStep.sumRecInlBranch",
    "theorem RustRuntimeWhnfMultiStep.sumRecInrBranch",
    "theorem RustRuntimeWhnfMultiStep.unitRecStarBranch",
    "theorem RustRuntimeWhnfMultiStep.emptyRecProofBranch",
    "theorem RustRuntimeWhnfMultiStep.endsAtStuckRoot",
    "theorem RustRuntimeWhnfMultiStep.natRecStuckBranch",
    "theorem RustRuntimeWhnfMultiStep.eqRecStuckBranch",
    "theorem RustRuntimeWhnfMultiStep.fstStuckBranch",
    "theorem RustRuntimeWhnfMultiStep.sndStuckBranch",
    "theorem RustRuntimeWhnfMultiStep.sumRecStuckBranch",
    "theorem RustRuntimeWhnfMultiStep.unitRecStuckBranch",
    "theorem RustRuntimeWhnfMultiStep.appStuckResult",
    "theorem RustRuntimeWhnfMultiStep.boundStuckBranch",
    "theorem RustRuntimeWhnfMultiStep.axiomStuckBranch",
    "theorem RustRuntimeWhnfMultiStep.emptyRecStuckBranch",
]
missing += [f"Lean local-value contract: {token}" for token in formal_context
            if token not in lean_src]
if missing:
    print("WHNF source guard failed; missing expected branch/operation markers:", file=sys.stderr)
    print("\n".join(missing), file=sys.stderr)
    sys.exit(1)

print("WHNF source guard passed (recursive contexts, root cases, and shared fuel markers present).")
print("This is a source guard, not an executable evaluator-simulation proof.")
