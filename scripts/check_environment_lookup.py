#!/usr/bin/env python3
"""Check declaration lookup/insertion shapes against the Lean environment model."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
rust = (ROOT / "src/kernel.rs").read_text()
csharp = (ROOT / "csharp/Kernel.cs").read_text()
rust_tests = (ROOT / "src/kernel_tests.rs").read_text()
csharp_tests = (ROOT / "csharp/SelfTest.cs").read_text()
lean = (ROOT / "metatheory/MiniKernel/PortCorrespondence.lean").read_text()
lean_sum = (ROOT / "metatheory/MiniKernel/Sum.lean").read_text()

rust_lookup = rust.split("pub fn lookup(&self, name: &str)", 1)[1].split("fn push(", 1)[0]
rust_push = rust.split("fn push(&mut self, name: String, decl: Decl)", 1)[1].split("pub fn push_axiom", 1)[0]
rust_whnf = rust.split("pub fn whnf(", 1)[1].split("pub fn defeq(", 1)[0]
cs_env = csharp.split("public sealed class Env", 1)[1].split("public sealed record CtxEntry", 1)[0]
cs_whnf = csharp.split("public static Term Whnf(", 1)[1].split("public static bool DefEq(", 1)[0]
lean_env = lean.split("inductive PortDeclaration", 1)[1].split("def mapVars", 1)[0]
rust_sort_of = rust.split("pub fn sort_of(", 1)[1].split("fn check_motive_pi(", 1)[0]
rust_check = rust.split("pub fn check(", 1)[1].split("fn check_known_type(", 1)[0]
rust_check_known = rust.split("fn check_known_type(", 1)[1].split("pub fn check_closed(", 1)[0]
rust_infer = rust.split("pub fn infer(", 1)[1].split("pub fn check(", 1)[0]
cs_sort_of = csharp_typer = (ROOT / "csharp/Typer.cs").read_text()
cs_sort_of = cs_sort_of.split("public static ulong SortOf(", 1)[1].split("private static void CheckMotivePi(", 1)[0]
cs_check = csharp_typer.split("public static void Check(", 1)[1].split("private static void CheckKnownType(", 1)[0]
cs_check_known = csharp_typer.split("private static void CheckKnownType(", 1)[1].split("public static void CheckClosed(", 1)[0]
cs_infer = csharp_typer.split("public static Term Infer(", 1)[1].split("private static Term InferPi(", 1)[0]

checks = {
    "Rust searches declarations newest-first": ".iter()\n            .rev()\n            .find(" in rust_lookup,
    "C# searches declarations newest-first": "for (int i = _decls.Count - 1; i >= 0; i--)" in cs_env,
    "Rust rejects duplicates before validation and append":
        rust_push.index("self.lookup(&name).is_some()") < rust_push.index("self.decls.push((name, decl))"),
    "C# rejects duplicates and appends only after validation":
        cs_env.index("Lookup(name) is not null") < cs_env.index("Typer.SortOf")
        < cs_env.index("_decls.Add((name, decl))"),
    "Rust validates each declaration form before mutating the environment":
        rust_push.index("sort_of(self, &Ctx::default(), ty, &mut fuel)?")
        < rust_push.index("self.decls.push((name, decl))")
        and rust_push.index("check(self, &Ctx::default(), value, ty, &mut fuel)?")
        < rust_push.index("self.decls.push((name, decl))"),
    "C# validates each declaration form before mutating the environment":
        cs_env.index("Typer.SortOf(this, Ctx.Empty, ty, fuel);")
        < cs_env.index("_decls.Add((name, decl))")
        and cs_env.index("Typer.Check(this, Ctx.Empty, value, ty, fuel);")
        < cs_env.index("_decls.Add((name, decl))"),
    "Rust and C# sort_of infer first and accept only a WHNF Sort":
        "infer(env, ctx, t, fuel)?" in rust_sort_of
        and "match whnf(env, ctx, &ty, fuel)?" in rust_sort_of
        and "Term::Sort(k) => Ok(k)" in rust_sort_of
        and "Infer(env, ctx, t, fuel)" in cs_sort_of
        and "Kernel.Whnf(env, ctx" in cs_sort_of
        and "ty is Term.Sort(var k)" in cs_sort_of,
    "Rust and C# public check validate the expected type before conversion":
        rust_check.index("sort_of(env, ctx, expected, fuel)?")
        < rust_check.index("check_known_type(env, ctx, t, expected, fuel)")
        and cs_check.index("SortOf(env, ctx, expected, fuel);")
        < cs_check.index("CheckKnownType(env, ctx, t, expected, fuel);"),
    "Rust and C# check_known_type infer and compare by definitional equality":
        "infer(env, ctx, t, fuel)?" in rust_check_known
        and "defeq(env, ctx, &got, expected, fuel)?" in rust_check_known
        and "Infer(env, ctx, t, fuel)" in cs_check_known
        and "Kernel.Defeq(env, ctx, got, expected, fuel)" in cs_check_known,
    "Rust and C# reject bound-variable lookup outside the supplied local context":
        "Term::Bound(i) => match ctx.bound_entry(*i)" in rust_infer
        and 'None => Err(format!("unbound variable ${i}"))' in rust_infer
        and "Term.Bound(var i) => ctx.BoundEntry(i)" in cs_infer
        and 'throw new KernelException($"unbound variable ${i}")' in cs_infer,
    "Both ports retain atomic-rejection regression coverage":
        "environment_rejects_invalid_declarations_atomically" in rust_tests
        and "environment_rejects_invalid_declarations_atomically" in csharp_tests,
    "Both ports reject local indices that would alias a global in the resolved context":
        "environment_rejects_local_indices_even_when_they_alias_globals" in rust_tests
        and "environment_rejects_local_indices_even_when_they_alias_globals" in csharp_tests,
    "Lean model folds in insertion order and erases declarations":
        "environment.foldl" in lean_env and "eraseDeclaration" in lean_env,
    "Lean global-name indexing agrees with declaration lookup and reversed typing-context positions":
        all(token in lean for token in (
            "def globalTypingContext", "def lookupIndexedDeclaration",
            "theorem lookupIndexedDeclaration_declaration",
            "theorem lookupIndexedDeclaration_home_type",
            "theorem lookupIndexedDeclaration_type",
            "theorem lookupType_append_shift",
            "theorem erased_resolved_global_constant_typing",
            "theorem lookupIndexedDeclaration_append_singleton",
            "theorem lookupIndexedDeclaration_append_fresh_shifts_old",
            "theorem lookupIndexedDeclaration_type_weakened_by_append",
            "MiniKernel.DependentPi.lookupType (globalTypingContext environment) index",
        )),
    "Indexed global definitions select the runtime value, delta-unfold, and preserve their lifted type":
        all(token in lean for token in (
            "def runtimeEnvironmentContext", "theorem erase_runtimeEnvironmentContext",
            "theorem definitionLookup_contextValueStep", "theorem indexedDefinition_deltaValue",
            "theorem RustRuntimeContextOK.globalDefinition_value_typed",
            "theorem certifiedAppendDefinition_value_typed",
            "theorem CertifiedGlobalEnvironment.indexedDefinition_hasRuntimeValue",
            "theorem CertifiedGlobalEnvironment.indexedDefinition_origin",
            "theorem CertifiedGlobalEnvironment.indexedDefinition_value_typed",
            "theorem CertifiedGlobalEnvironment.indexedDefinition_delta_preserves_type",
            "theorem SuccessfulValidationTrace.globalDefinition_delta_preserves_type",
            "lookupIndexedDeclaration_runtimeValue", "deltaValue environment name = some value",
        )),
    "Global names resolve to indexed variables under local binders, and validation certificates establish runtime context well-formedness":
        all(token in lean for token in (
            "def resolveGlobalNames", "index + depth", "depth + 1",
            "theorem resolveGlobalNames_lift",
            "theorem resolveGlobalNames_substAt_const",
            "theorem resolveGlobalNames_substAt",
            "theorem erase_resolved_substTop",
            "theorem erased_resolved_beta_application_preserves_typing",
            "theorem erased_resolved_let_result_typing",
            "inductive CertifiedGlobalEnvironment", "axiomValidated", "definitionValidated",
            "inductive SuccessfulDeclarationValidation",
            "inductive SuccessfulSortOf",
            "inductive SuccessfulCheck",
            "MiniKernel.Scoped 0 (erase term)",
            "MiniKernel.Scoped 0 (erase expected)",
            "theorem SuccessfulSortOf.rejects_open_bound",
            "theorem SuccessfulCheck.rejects_open_bound",
            "theorem SuccessfulSortOf.constant_is_declared",
            "theorem SuccessfulCheck.constant_is_declared",
            "theorem SuccessfulCheck.expected_constant_is_declared",
            "theorem SuccessfulSortOf.allNamesDeclared",
            "theorem SuccessfulCheck.term_allNamesDeclared",
            "theorem SuccessfulCheck.expected_allNamesDeclared",
            "theorem SuccessfulDeclarationValidation.allNamesDeclared",
            "def AllGlobalNamesDeclared",
            "constantFree_resolved_implies_all_names_declared",
            "theorem SuccessfulDeclarationValidation.source_closed",
            "theorem SuccessfulValidationTrace.allDeclarationsClosed",
            "inductive SuccessfulValidationTrace",
            "theorem SuccessfulValidationTrace.certifiedEnvironment",
            "theorem CertifiedGlobalEnvironment.names_nodup",
            "theorem lookupIndexedDeclaration_index_lt_environment_length",
            "theorem resolveGlobalNames_scoped",
            "theorem resolvedRuntimeContext_length",
            "theorem CertifiedGlobalEnvironment.typed_term_scoped",
            "theorem SuccessfulDeclarationValidation.resolved_terms_scoped",
            "theorem CertifiedGlobalEnvironment.runtimeContextOK",
            "theorem CertifiedGlobalEnvironment.indexedDeclaration_type_origin",
            "theorem CertifiedGlobalEnvironment.resolvedGlobalConstant_typing",
            "eraseRuntimeContextTypes (resolvedRuntimeContext environment)",
        )),
    "Lean typing rules exclude bare constants":
        "theorem HasTypeSum.no_const" in lean_sum
        and "HasTypeSum.no_const" in lean,
    "Core Nat, identity, and Sum rule bridges match the Lean typing judgment":
        all(token in lean for token in (
            "theorem erased_nat_type_rule", "theorem erased_nat_zero_rule",
            "theorem erased_nat_literal_rule", "theorem erased_nat_successor_rule",
            "theorem erased_natRec_rule", "theorem erased_identity_rule",
            "theorem erased_reflexivity_rule", "theorem erased_eqRec_rule",
            "theorem erased_sum_rule", "theorem erased_inl_rule", "theorem erased_inr_rule",
            "theorem erased_pair_rule", "theorem erased_fst_rule", "theorem erased_snd_rule",
            "theorem erased_empty_rule", "theorem erased_emptyRec_rule",
            "theorem erased_unit_rule", "theorem erased_star_rule",
            "theorem erased_unitRec_rule", "theorem erased_sumRec_rule",
            "theorem erased_sort_rule_sum", "theorem erased_variable_typing_sum",
            "theorem erased_pi_rule_sum", "theorem erased_lambda_rule_sum",
            "theorem erased_sigma_rule_sum", "theorem erased_application_rule_sum",
        )),
    "Lean model specifies fresh append and duplicate rejection":
        "lookupDeclaration_append_singleton" in lean
        and "insertDeclaration_fresh_succeeds" in lean
        and "insertDeclaration_duplicate_rejected" in lean,
    "Lean commit model proves success, validation failure atomicity, and duplicate rejection":
        all(token in lean for token in (
            "def insertValidatedDeclaration", "insertValidatedDeclaration_succeeds",
            "insertValidatedDeclaration_invalid_is_atomic",
            "insertValidatedDeclaration_duplicate_rejected",
        )),
    "Rust WHNF unfolds definitions and leaves other constants stuck":
        "Some(Decl::Def { value, .. })" in rust_whnf
        and "_ => return Ok(Term::Const(n))" in rust_whnf,
    "C# WHNF unfolds definitions and returns other constants unchanged":
        "env.Lookup(n) is Decl.Def" in cs_whnf and "return cur;" in cs_whnf,
    "Lean delta lookup commutes with erasure and leaves axioms stuck":
        "theorem erase_deltaValue" in lean and "theorem deltaValue_axiom_stuck" in lean,
    "Rust WHNF beta and let branches use top substitution":
        "cur = subst_top(&a, &b)?" in rust_whnf
        and "Term::Let(_, _, v, b)" in rust_whnf,
    "C# WHNF beta and let branches use top substitution":
        "cur = SubstTop(a, b)" in cs_whnf and "case Term.Let" in cs_whnf,
    "Lean root-step model maps beta, let, and environment delta":
        "inductive RustRootStep" in lean and "HeadStep.beta" in lean
        and "HeadStep.letE" in lean and "theorem erase_envRootStep" in lean,
    "Rust WHNF includes modeled eliminator root contractions":
        all(token in rust_whnf for token in (
            "Term::NatRec(m, z, s, n)", "Term::EqRec(a, l, m, h, x, e)",
            "Term::Fst(p)", "Term::Snd(p)", "Term::SumRec(m, l, r, s)",
            "Term::UnitRec(m, h, u)",
        )),
    "C# WHNF includes modeled eliminator root contractions":
        all(token in cs_whnf for token in (
            "case Term.NatRec", "case Term.EqRec", "case Term.Fst",
            "case Term.Snd", "case Term.SumRec", "case Term.UnitRec",
        )),
    "Lean root-step erasure covers the matching eliminator rules":
        all(token in lean for token in (
            "HeadStep.eqRecRefl", "HeadStep.fstPair", "HeadStep.sndPair",
            "HeadStep.sumRecInl", "HeadStep.sumRecInr", "HeadStep.unitRecStar",
            "HeadStep.natRecZero", "HeadStep.natRecSucc",
            "HeadStep.natRecNumeralZero", "HeadStep.natRecNumeralSucc",
        )),
    "Lean root-step erasure composes over finite reduction sequences":
        "inductive RustEnvMultiStep" in lean and "theorem erase_envMultiStep" in lean
        and "DependentPi.MultiStep" in lean,
    "Rust WHNF recursively normalizes all modeled positions":
        all(token in rust_whnf for token in (
            "whnf(env, ctx, &f, fuel)?", "whnf(env, ctx, &n, fuel)?",
            "whnf(env, ctx, &e, fuel)?", "whnf(env, ctx, &p, fuel)?",
            "whnf(env, ctx, &s, fuel)?", "whnf(env, ctx, &u, fuel)?",
            "whnf(env, ctx, &h, fuel)?",
        )),
    "C# WHNF recursively normalizes all modeled positions":
        all(token in cs_whnf for token in (
            "Whnf(env, ctx, f, fuel)", "Whnf(env, ctx, n, fuel)",
            "Whnf(env, ctx, e, fuel)", "Whnf(env, ctx, p, fuel)",
            "Whnf(env, ctx, s, fuel)", "Whnf(env, ctx, u, fuel)",
            "Whnf(env, ctx, h, fuel)",
        )),
    "Rust application WHNF normalizes only the function, then beta-substitutes or returns the stuck app":
        "let fh = whnf(env, ctx, &f, fuel)?;" in rust_whnf
        and "Term::Lam(_, _, b)" in rust_whnf
        and "cur = subst_top(&a, &b)?;" in rust_whnf
        and "_ => return Ok(Term::App(Box::new(fh), a))" in rust_whnf,
    "C# application WHNF normalizes only the function, then beta-substitutes or returns the stuck app":
        "Term fh = Whnf(env, ctx, f, fuel);" in cs_whnf
        and "if (fh is Term.Lam" in cs_whnf
        and "cur = SubstTop(a, b);" in cs_whnf
        and "return new Term.App(fh, a);" in cs_whnf,
    "Lean application WHNF branches compose function-context and beta sequences":
        "theorem RustEnvWhnfMultiStep.appLambdaBranch" in lean
        and "theorem RustEnvWhnfMultiStep.appStuckBranch" in lean
        and "RustEnvWhnfMultiStep.appFunction (arg := arg) hfn" in lean
        and "RustEnvWhnfMultiStep.appFunction hfn" in lean,
    "Rust and C# let WHNF branches substitute the value before continuing":
        "Term::Let(_, _, v, b)" in rust_whnf
        and "cur = subst_top(&v, &b)?;" in rust_whnf
        and "case Term.Let(_, _, var v, var b):" in cs_whnf
        and "cur = SubstTop(v, b);" in cs_whnf,
    "Lean let branch composes zeta contraction with continuation sequence":
        "theorem RustEnvWhnfMultiStep.letBranch" in lean
        and "substTop value body) result" in lean
        and ".tail (.root (.core (.letE name ty value body))) hcontinue" in lean,
    "Rust and C# global definition WHNF branches unfold the validated stored value":
        "Some(Decl::Def { value, .. })" in rust_whnf
        and "cur = value.clone();" in rust_whnf
        and "env.Lookup(n) is Decl.Def" in cs_whnf
        and "cur = value;" in cs_whnf,
    "Lean definition branch composes environment delta with continuation and keeps axioms stuck":
        "theorem RustEnvWhnfMultiStep.definitionBranch" in lean
        and "theorem RustEnvWhnfMultiStep.axiomStuckBranch" in lean
        and "(.delta name value hdelta)" in lean
        and "deltaValue_axiom_stuck haxiom" in lean,
    "Rust and C# eliminator WHNF branches contract EqRec, projections, SumRec, and UnitRec results":
        all(token in rust_whnf for token in (
            "Term::Refl(_, _)", "Term::Pair(_, a, _)", "Term::Pair(_, _, b)",
            "Term::Inl(_, a)", "Term::Inr(_, b)", "Term::Star",
        ))
        and all(token in cs_whnf for token in (
            "eh is Term.Refl", "Term.Pair(_, var a, _)", "Term.Pair(_, _, var b)",
            "Term.Inl(_, var a)", "Term.Inr(_, var b)", "uh is Term.Star",
        )),
    "Lean sequence theorems compose the corresponding eliminator contractions and continuations":
        all(token in lean for token in (
            "theorem RustEnvWhnfMultiStep.eqRecReflBranch",
            "theorem RustEnvWhnfMultiStep.fstPairBranch",
            "theorem RustEnvWhnfMultiStep.sndPairBranch",
            "theorem RustEnvWhnfMultiStep.sumRecInlBranch",
            "theorem RustEnvWhnfMultiStep.sumRecInrBranch",
            "theorem RustEnvWhnfMultiStep.unitRecStarBranch",
            "(.eqRecRefl type left motive proof value reflType reflValue)",
            "(.fstPair sigmaTy first second)", "(.sndPair sigmaTy first second)",
            "(.sumRecInl motive left right sumTy value)",
            "(.sumRecInr motive left right sumTy value)",
            "(.unitRecStar motive proof)",
        )),
    "Rust and C# NatRec WHNF normalize the target before the zero contraction":
        "let nh = whnf(env, ctx, &n, fuel)?;" in rust_whnf
        and "Term::Zero =>" in rust_whnf
        and "cur = *z;" in rust_whnf
        and "Term nh = Whnf(env, ctx, n, fuel);" in cs_whnf
        and "if (nh is Term.Zero)" in cs_whnf
        and "cur = z;" in cs_whnf,
    "Lean NatRec zero branch composes target normalization, contraction, and base normalization":
        "theorem RustEnvWhnfMultiStep.natRecZeroBranch" in lean
        and "RustEnvWhnfMultiStep.natRecTarget" in lean
        and "(.natRecZero motive base step)" in lean,
    "Lean NatRec successor and compact-numeral branches compose target and continuation sequences":
        all(token in lean for token in (
            "theorem RustEnvWhnfMultiStep.natRecSuccBranch",
            "theorem RustEnvWhnfMultiStep.natRecNumeralZeroBranch",
            "theorem RustEnvWhnfMultiStep.natRecNumeralSuccBranch",
            "(.natRecSucc motive base step number)",
            "(.natRecNumeralZero motive base step)",
            "(.natRecNumeralSucc motive base step number)",
        )),
    "Rust and C# runtime-variable unfolding select the bound value and shift by index plus one":
        "ctx.bound_entry(i).and_then(|e| e.val.clone())" in rust_whnf
        and "cur = lift(&v, i + 1)?;" in rust_whnf
        and "ctx.BoundEntry(i)?.Val" in cs_whnf
        and "cur = Shift(v, 0, i + 1);" in cs_whnf,
    "Lean context-value unfolding erases to the same lifted variable replacement":
        "inductive RustContextValueStep" in lean
        and "inductive LeanContextValueStep" in lean
        and "theorem erase_contextValueStep" in lean
        and "MiniKernel.liftBy (index + 1) 0 stored" in lean
        and "simpa [erase_lift]" in lean,
    "Local-value and global WHNF steps share one recursive relation whose sequences erase":
        all(token in lean for token in (
            "inductive RustRuntimeWhnfStep", "inductive LeanRuntimeWhnfStep",
            "| contextValue", "theorem erase_runtimeWhnfStep",
            "inductive RustRuntimeWhnfMultiStep", "theorem erase_runtimeWhnfMultiStep",
            "LeanRuntimeWhnfStep (eraseEnvironment environment)",
        )),
    "Core WHNF sequences erase to Lean HeadStep closure and preserve the full typing judgment":
        all(token in lean for token in (
            "inductive RustCoreWhnfStep", "theorem erase_coreWhnfStep",
            "inductive RustCoreWhnfMultiStep", "theorem erase_coreWhnfMultiStep",
            "theorem RustCoreWhnfMultiStep.preserves_typing",
            "HasTypeSum.compatibleStep_preserves_typing", "(.head hstep)",
        )),
    "Runtime context typing certifies stored values in their home scope and proves local unfolding preservation":
        all(token in lean for token in (
            "inductive RustRuntimeContextOK", "HasTypeSum (eraseRuntimeContextTypes context)",
            "RustRuntimeContextOK.liftedValue_typed",
            "HasTypeSum.weaken_insert", "RustRuntimeContextOK.contextValue_preserves_typing",
            "(index + 1) 0 (erase value)",
        )),
    "Let-value unfolding in application function position preserves dependent result typing":
        "theorem RustRuntimeContextOK.appFunction_contextValue_preserves_typing" in lean
        and "HasTypeSum.app" in lean
        and "MiniKernel.substTop (erase arg) (erase codomain)" in lean,
    "Lean recursive-context simulation is closed under finite sequences":
        "inductive RustEnvWhnfMultiStep" in lean
        and "theorem erase_envWhnfStep" in lean
        and "theorem erase_envWhnfMultiStep" in lean,
}

failed = [name for name, ok in checks.items() if not ok]
if failed:
    print("Environment correspondence source checks failed:", file=sys.stderr)
    print("\n".join(f"- {name}" for name in failed), file=sys.stderr)
    raise SystemExit(1)

print(f"Environment lookup source checks passed ({len(checks)} Rust/C#/Lean conditions).")
