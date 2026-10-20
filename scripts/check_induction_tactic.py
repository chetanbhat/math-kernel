#!/usr/bin/env python3
"""Guard matched Rust/C# proof-sugar expansions."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
rust = (ROOT / "src/syntax.rs").read_text()
csharp = (ROOT / "csharp/Syntax.cs").read_text()
csharp_tests = (ROOT / "csharp/SelfTest.cs").read_text()
example = (ROOT / "examples/nat.mk").read_text()
logic_example = (ROOT / "examples/logic-sugar.mk").read_text()
lean = (ROOT / "metatheory/MiniKernel/SyntaxSugar.lean").read_text()
audit = (ROOT / "metatheory/AxiomAudit.lean").read_text()

errors = []

def require(label: str, source: str, *markers: str) -> None:
    missing = [marker for marker in markers if marker not in source]
    if missing:
        errors.append(f"{label} missing: " + ", ".join(repr(marker) for marker in missing))


require("Rust induction expansion", rust,
        "fn elab_induction_proof(", 'if head != "induction"',
        'h == "pi" || h == "Prop.Forall"', "Term::NatRec(", "Term::Bound(0)",
        "substitute_raw_name(&motive_raw, &name, &zero)",
        "elab_proof(&args[0], &base_goal, scope, facts)", "elab_proof(&args[1], &step_goal, scope, facts)")
require("C# induction expansion", csharp,
        "private static Term? ElabInductionProof(", 'Atom("induction")',
        '"pi" or "Prop.Forall"', "new Term.NatRec(", "new Term.Bound(0)",
        "SubstituteRawName(motiveRaw, name, zero)",
        "ElabProof(items[1], baseGoal, scope, facts)", "ElabProof(items[2], stepGoal, scope, facts)")
require("Lean Nat induction proof model", lean,
        "def proofNatInductionExpansion", "proofNatInductionExpansion_erases",
        "proofNatInductionExpansion_hasType")
require("Nat induction theorem audit", audit,
        "#print axioms MiniKernel.PortCorrespondence.proofNatInductionExpansion_erases",
        "#print axioms MiniKernel.PortCorrespondence.proofNatInductionExpansion_hasType")
require("Lean Nat cases proof model", lean,
        "def proofNatCasesStep", "def proofNatCasesExpansion",
        "proofNatCasesStep_erases", "proofNatCasesExpansion_erases",
        "proofNatCasesExpansion_hasType")
require("Nat cases theorem audit", audit,
        "#print axioms MiniKernel.PortCorrespondence.proofNatCasesStep_erases",
        "#print axioms MiniKernel.PortCorrespondence.proofNatCasesExpansion_erases",
        "#print axioms MiniKernel.PortCorrespondence.proofNatCasesExpansion_hasType")
require("Lean Nat induction proof model", lean,
        "def proofNatInductionExpansion", "proofNatInductionExpansion_erases",
        "proofNatInductionExpansion_hasType")
require("Nat induction theorem audit", audit,
        "#print axioms MiniKernel.PortCorrespondence.proofNatInductionExpansion_erases",
        "#print axioms MiniKernel.PortCorrespondence.proofNatInductionExpansion_hasType")
require("Lean Nat cases proof model", lean,
        "def proofNatCasesStep", "def proofNatCasesExpansion",
        "proofNatCasesStep_erases", "proofNatCasesExpansion_erases",
        "proofNatCasesExpansion_hasType")
require("Nat cases theorem audit", audit,
        "#print axioms MiniKernel.PortCorrespondence.proofNatCasesStep_erases",
        "#print axioms MiniKernel.PortCorrespondence.proofNatCasesExpansion_erases",
        "#print axioms MiniKernel.PortCorrespondence.proofNatCasesExpansion_hasType")
require("Rust Nat cases expansion", rust,
        "fn elab_nat_cases_proof(", 'if head != "cases"', "shift(&motive, 0, 1)?",
        "Box::new(Term::Bound(0))",
        "Box::new(Term::Bound(1))", "Term::NatRec(",
        "shift(&successor_case, 0, 3)?",
        "elab_proof(&args[0], &zero_goal, scope, facts)")
require("Rust Unit cases expansion", rust,
        "fn elab_unit_cases_proof(", 'head == "Unit"', "Term::UnitRec(")
require("C# Unit cases expansion", csharp,
        "ElabUnitCasesProof(", 'Atom("Unit")', "new Term.UnitRec(")
require("Rust local Unit cases expansion", rust,
        "fn elab_unit_fact_cases_proof(", "Term::UnitRec(", "let mut generalized_facts")
require("C# local Unit cases expansion", csharp,
        "ElabUnitFactCasesProof(", "new Term.UnitRec(", "var generalizedFacts")
require("Rust Empty cases expansion", rust,
        "fn elab_empty_cases_proof(", 'head == "Empty"', "Term::EmptyRec(")
require("C# Empty cases expansion", csharp,
        "ElabEmptyCasesProof(", 'Atom("Empty")', "new Term.EmptyRec(")
require("Rust equality cases expansion", rust,
        "fn elab_equality_cases_proof(", 'head == "casesEq"', "Term::EqRec(", "let mut generalized_facts")
require("C# equality cases expansion", csharp,
        "ElabEqualityCasesProof(", 'Atom("casesEq")', "new Term.EqRec(", "var generalizedFacts")
require("Rust local Sum cases expansion", rust,
        "fn elab_sum_fact_cases_proof(", "Term::SumRec(", "let mut generalized_facts")
require("C# local Sum cases expansion", csharp,
        "ElabSumFactCasesProof(", "new Term.SumRec(", "var generalizedFacts")
rust_local_sum = rust.split("fn elab_sum_fact_cases_proof(", 1)[1].split("\n/// Eliminate a local Nat fact", 1)[0]
csharp_local_sum = csharp.split("ElabSumFactCasesProof(RawTerm raw", 1)[1].split("\n    /// <summary>Eliminate a local Nat fact", 1)[0]
if "shift(" in rust_local_sum:
    errors.append("Rust local Sum case branches must remain in the current context")
if "Kernel.Shift(" in csharp_local_sum:
    errors.append("C# local Sum case branches must remain in the current context")
require("Rust local Nat cases expansion", rust,
        "fn elab_nat_fact_cases_proof(", "Term::NatRec(", "_ignored_ih", "let mut generalized_facts")
require("C# local Nat cases expansion", csharp,
        "ElabNatFactCasesProof(", "new Term.NatRec(", "_ignored_ih", "var generalizedFacts")
require("Rust local Nat induction expansion", rust,
        "fn elab_local_induction_proof(", "Term::NatRec(", "ih_goal")
require("C# local Nat induction expansion", csharp,
        "ElabLocalInductionProof(", "new Term.NatRec(", "ihGoal")
require("C# Nat cases expansion", csharp,
        "private static Term? ElabNatCasesProof(", 'Atom("cases")',
        "Kernel.Shift(motive, 0, 1)", "new Term.Bound(0)",
        "Kernel.Shift(successorCase, 0, 3)", "new Term.Bound(1)",
        "ElabProof(items[1], zeroGoal, scope, facts)",
        "new Term.NatRec(")
require("Rust Sum cases expansion", rust,
        "fn elab_sum_cases_proof(", 'head == "cases"', "Term::SumRec(",
        "substitute_raw_name(&motive_raw, &name, &left_injection)",
        "elab_proof(&args[0], &left_goal, scope, facts)", "elab_proof(&args[1], &right_goal, scope, facts)")
require("C# Sum cases expansion", csharp,
        "ElabSumCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("cases")', "new Term.SumRec(",
        "SubstituteRawName(motiveRaw, name, leftInjection)",
        "ElabProof(items[1], leftGoal, scope, facts)", "ElabProof(items[2], rightGoal, scope, facts)")
require("Rust rfl expansion", rust,
        "fn elab_rfl_proof(", 'name == "rfl"', 'head == "Eq"',
        "Term::Refl(", "fn elab_proof(", "elab_rfl_proof(raw, expected, scope, facts)")
require("C# rfl expansion", csharp,
        "private static Term? ElabRflProof(", 'Atom("rfl")', 'Atom("Eq")',
        "new Term.Refl(")
require("Rust recursive intro", rust,
        "fn elab_intro_proof(", 'head == "intro"', "elab_proof(body, body_type, scope, facts)",
        "fn elab_proof(", "elab_intro_proof(raw, expected, scope, facts)")
require("C# recursive intro", csharp,
        "ElabIntroProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("intro")', "ElabProof(items[1], expectedItems[2], scope, facts)",
        "ElabProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)")
require("Rust symmetry expansion", rust,
        "fn elab_symm_proof(", 'head == "symm"', "Term::EqRec(",
        "let proof = elab_proof(body, &proof_type, scope, facts)?")
require("C# symmetry expansion", csharp,
        "ElabSymmProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("symm")', "new Term.EqRec(", "Term proof = ElabProof(items[1], proofType, scope, facts);")
require("Rust transitivity expansion", rust,
        "fn elab_trans_proof(", 'head == "trans"', "Term::EqRec(",
        "_trans_right", "usage: (trans MIDPOINT LEFT_PROOF RIGHT_PROOF)")
require("C# transitivity expansion", csharp,
        "ElabTransProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("trans")', "new Term.EqRec(", "_trans_right",
        "usage: (trans MIDPOINT LEFT_PROOF RIGHT_PROOF)")
require("Rust calc chains", rust,
        "fn elab_calc_proof(", 'h == "calc"', 'Atom("trans".into())',
        "build_relation(steps, &done, &trans, &lhs, &rhs)?",
        'Atom("app".into())')
require("C# calc chains", csharp,
        "ElabCalcProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("calc")', 'new RawTerm.Atom("trans")',
        "BuildRelation(firstStep, lhs!)", "ElabProof(trans is null ? BuildEquality(firstStep)")
require("Rust bounded Nat arithmetic certificates", rust,
        "fn elab_norm_num_proof(", "const NORM_NUM_MAX: u64 = 10_000", "raw_nat_value(",
        '"leAddRight".into()', 'relation == "Divides"', '"mul".into()',
        '"sub" => Some(a.saturating_sub(b))',
        '"succInjective"', '"zeroNotSucc"', '"succNotZero"',
        '"norm_num disequality certificate exceeds 256 successor cancellations"',
        '"norm_num found the order goal false', '"Prop.And"', '"Prop.Or"', '"Prop.Imp"', '"Prop.Iff"', '"Prop.Exists"', '"norm_num found no Nat witness from 0 through 32"', 'candidates.push(body[3].clone())',
        '"split".into()', '"intro".into()', '"pair".into()')
require("Rust checked Nat omega composition", rust,
        "fn elab_omega_proof(", 'atom("leTrans")', 'atom("have")', 'atom("norm_num")', 'h == "Lt"', 'let mut edges', 'edges.len() >= 64', 'let mut queue',
        'omega could not compose a visible Nat order fact with a closed numeric gap')
require("C# checked Nat omega composition", csharp,
        "ElabOmegaProof(RawTerm raw", 'Atom("Lt")', 'Atom("leTrans")', 'Atom("have")', 'Atom("norm_num")', 'var edges', 'edges.Count >= 64', 'var queue',
        'omega could not compose a visible Nat order fact with a closed numeric gap')
require("C# bounded Nat arithmetic certificates", csharp,
        "ElabNormNumProof(RawTerm raw, RawTerm expected", "private const ulong NormNumMax = 10_000",
        "NatValue(", 'new RawTerm.Atom("leAddRight")', 'relation == "Divides"',
        'new RawTerm.Atom("mul")', 'case "sub": result = left.Value >= right.Value ? left.Value - right.Value : 0;',
        'Atom("succInjective")', 'Atom("zeroNotSucc")', 'Atom("succNotZero")',
        'norm_num disequality certificate exceeds 256 successor cancellations',
        "norm_num found the order goal false", 'Atom("Prop.Exists")', 'norm_num found no Nat witness from 0 through 32', 'candidates.Add(existsBody[3])', 'Atom("Prop.And")', 'Atom("Prop.Or")',
        'Atom("Prop.Imp")', 'Atom("Prop.Iff")', 'Atom("split")', 'Atom("intro")', 'Atom("pair")')
require("Rust checked Nat ring certificates", rust,
        "fn elab_ring_proof(", "fn ring_normalize(", 'kind == "pow" || kind == "Pow"',
        "*n <= 64", "ring certificate exceeds its normalization budget",
        "ring could not prove the polynomial identity", "ring_tactic_builds_kernel_checked_semiring_certificates",
        "ringTacticPower64", "Pow a 65")
require("C# checked Nat ring certificates", csharp,
        "ElabRingProof(", "RingNormalize(", 'powerName is "pow" or "Pow"',
        "exponent is <= 64", "ring certificate exceeds its normalization budget",
        "ring could not prove the polynomial identity")
require("C# ring tactic regressions", csharp_tests, "ring_builds_checked_semiring_certificates",
        "ring_rejects_false_polynomial_identity", "ring_keeps_large_powers_opaque",
        "ringTacticPower32", "ringTacticPower64", "Pow a 65")
require("Generated arithmetic examples use the paired ring tactic",
        (ROOT / "arithmetic/05-ring-checks.mk").read_text(), " ring)" , "ringExample0", "ringExample1", "ringExample2")
require("Generated arithmetic powers exercise polynomial normalization",
        (ROOT / "examples/prime-factorization.mk").read_text(),
        "ringPowerBinomialCube", "ringPowerProductCube")
prime_factorization = (ROOT / "examples/prime-factorization.mk").read_text()
divides_difference = prime_factorization.split("(def dividesDifference", 1)[1].split("(def positiveNeZero", 1)[0]
require("Divisibility cancellation proof composes ring with checked quotient steps",
        divides_difference, "(have", "ring", "apply addCancelLeft")
lt_to_le = prime_factorization.split("(def ltToLe", 1)[1].split("(def ltSuccSelf", 1)[0]
require("Arithmetic theorem composes ring with its witness proof", lt_to_le,
        "(trans (add (succ a) (fst h)) ring (snd h))")
le_mul_positive = prime_factorization.split("(def leMulPositive", 1)[1].split("(def mulLtMono", 1)[0]
require("Arithmetic order proof composes ring with congruence", le_mul_positive,
        "(mul a (fst positive))", "ring", "mulCongRight")
mul_lt_mono = prime_factorization.split("(def mulLtMono", 1)[1].split("(def mulLeCancel", 1)[0]
require("Strict multiplication proof composes two ring certificates", mul_lt_mono,
        "(add (fst positive) (mul c (fst ab)))", "congr", "ring", "mulCongRight")
if mul_lt_mono.count("ring") < 2:
    errors.append("Strict multiplication theorem needs two ring subproofs")
lt_add_positive = prime_factorization.split("(def ltAddPositive", 1)[1].split("(def mulLeMono", 1)[0]
require("Strict additive theorem constructs its witness with ring", lt_add_positive,
        "exists", "fst positive", "ring", "addCongRight")
require("Rust strong-induction application sugar", rust,
        "fn elab_strong_induction_proof(", 'h == "strong_induction"',
        'let strong_name = if is_prop', '"strongInductionProp"', '"strongInduction"',
        "smaller_goal = substitute_raw_name")
require("C# strong-induction application sugar", csharp,
        "ElabStrongInductionProof(RawTerm raw", 'Atom("strong_induction")',
        'string theorem = isProp', '"strongInductionProp"', '"strongInduction"',
        "smallerMotive = SubstituteRawName")
require("Strong-induction branch rejection regressions", rust,
        "strong_induction_step_is_checked_at_all_smaller_numbers_type",
        'error.contains("type mismatch")')
require("C# strong-induction branch rejection regressions", csharp_tests,
        "strong_induction_rejects_ill_typed_step")
require("Rust constructive decision cases", rust,
        "fn elab_by_cases_proof(", 'h == "by_cases"',
        "Term::SumRec(Box::new(motive)", "usage: (by_cases PROPOSITION DECIDER TRUE_BRANCH FALSE_BRANCH)")
require("C# constructive decision cases", csharp,
        "ElabByCasesProof(RawTerm raw", 'Atom("by_cases")',
        "return new Term.SumRec(motive, left, right, decider)")
require("Rust constructive contradiction sugar", rust,
        "fn elab_by_contra_proof(", 'h == "by_contra"', 'Atom("absurd".into())',
        '"usage: (by_contra NEGATION_NAME DECIDER CONTRADICTION_PROOF)"')
require("C# constructive contradiction sugar", csharp,
        "ElabByContraProof(RawTerm raw", 'Atom("by_contra")',
        'new RawTerm.Atom("absurd")', "return new Term.SumRec(motive, left, right, decider)")
require("Constructive decision-case rejection regressions", rust,
        "by_cases_checks_the_decider_and_both_branches")
require("Constructive contradiction rejection regressions", rust,
        "by_contra_requires_a_decision_and_a_checked_refutation")
require("C# constructive decision-case rejection regressions", csharp_tests,
        "by_cases_rejects_invalid_decider", "by_cases_rejects_ill_typed_branch")
require("C# constructive contradiction rejection regressions", csharp_tests,
        "by_contra_rejects_invalid_decider", "by_contra_rejects_ill_typed_refutation")
require("Rust local proof facts", rust,
        "fn elab_have_proof(", 'h == "have"', "Term::Let(",
        "have binder may not shadow an existing name", "proof_search_context(scope, facts)",
        "infer(&env, &ctx, &proof, &mut fuel)", "scope.push(name.clone())")
require("Rust checked specialize sugar", rust, "fn elab_specialize_proof(",
        'h == "specialize"', "substitute_raw_name(items.last().unwrap()", "elab_have_proof(&expanded")
require("C# local proof facts", csharp,
        "ElabHaveProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("have")', "new Term.Let(",
        "have binder may not shadow an existing name",
        "Typer.Infer(env, ProofSearchContext(scope, facts), proof, Fuel.Fresh())",
        "RawTerm bodyRaw", "finally { facts.RemoveRange")
require("C# checked specialize sugar", csharp, "ElabSpecializeProof(",
        'Atom("specialize")', "SubstituteRawName(items[^1], name", "ElabHaveProof(new RawTerm.Seq")
require("Rust dependent-pair elimination", rust,
        "fn elab_obtain_proof(", 'h == "obtain"', "Term::Fst(", "Term::Snd(",
        "obtain binders must be distinct", "if args.len() > 4", "internal nested obtain expansion error")
require("C# dependent-pair elimination", csharp,
        "ElabObtainProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("obtain")', "new Term.Fst(", "new Term.Snd(",
        "obtain binders must be distinct", "if (items.Length > 5)", "internal nested obtain expansion error")
require("Rust obtain bindings retain source types", rust,
        "raw_ty: Some(sigma_raw.clone())", "raw_ty: Some(witness_ty_raw.clone())")
require("C# obtain bindings retain source types", csharp,
        "scope.Count - 2, sigmaRaw", "scope.Count - 1, witnessTyRaw")
require("Rust convertible goal change", rust,
        "fn elab_change_proof(", 'h == "change"', '"_change_goal"',
        "Box::new(Term::Bound(0))")
require("C# convertible goal change", csharp,
        "ElabChangeProof(RawTerm raw, RawTerm _expected, List<string> scope, List<LocalFact> facts)",
        'Atom("change")', '"_change_goal"', "new Term.Bound(0)")
require("Rust explicit theorem application", rust,
        "fn elab_apply_proof(", 'h == "apply"', '"app".into()',
        'usage: (apply FUNCTION [ARGUMENT...])', 'fn auto_apply_from(',
        'automatic apply could not match all premises and the goal',
        'let mut global_facts = Vec::new()')
require("Rust goal-directed Nat induction branches", rust,
        "fn substitute_raw_name(", 'substitute_raw_name(&motive_raw, &name, &zero)',
        "elab_proof(&args[0], &base_goal, scope, facts)",
        "elab_proof(&args[1], &step_goal, scope, facts)")
require("C# goal-directed Nat induction branches", csharp,
        "SubstituteRawName(RawTerm raw, string name, RawTerm replacement)",
        'SubstituteRawName(motiveRaw, name, zero)',
        "ElabProof(items[1], baseGoal, scope, facts)", "ElabProof(items[2], stepGoal, scope, facts)")
require("Rust goal-directed Nat case branches", rust,
        "fn elab_nat_cases_proof(",
        "elab_proof(&args[0], &zero_goal, scope, facts)",
        "elab_proof(&args[1], &successor_goal, scope, facts)")
require("Rust goal-directed Sum case branches", rust,
        "fn elab_sum_cases_proof(", "substitute_raw_name(&motive_raw, &name, &left_injection)",
        "raw_contains_free_atom(domain_raw, target_name)",
        "elab_proof(&args[0], &left_goal, scope, facts)", "elab_proof(&args[1], &right_goal, scope, facts)")
require("C# goal-directed Nat case branches", csharp,
        "ElabNatCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        "ElabProof(items[1], zeroGoal, scope, facts)", "ElabProof(items[2], successorGoal, scope, facts)")
require("C# goal-directed Sum case branches", csharp,
        "SubstituteRawName(motiveRaw, name, leftInjection)",
        "RawContainsFreeAtom(binderItems[2], targetName)",
        "ElabProof(items[1], leftGoal, scope, facts)", "ElabProof(items[2], rightGoal, scope, facts)")
require("C# explicit theorem application", csharp,
        "ElabApplyProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)", 'Atom("apply")',
        'new RawTerm.Atom("app")', 'usage: (apply FUNCTION [ARGUMENT...])',
        'AutoApplyFrom(', 'automatic apply could not match all premises and the goal',
        'var globalFacts = new List<LocalFact>()')
require("Rust bounded automatic theorem search", rust,
        "fn elab_auto_proof(", 'name == "auto"', 'Atom("apply".into())',
        'h == "Prop.Forall"', '"left", "right"', 'h == "Prop.And"',
        'name == "Unit"', 'Atom("star".into())',
        "exact_count >= 4096", "tried >= 64", "try_candidate(&candidate",
        'check(&env, &ctx, &proof, &target', '"auto could not find a proof within its bounded search"')
require("C# bounded automatic theorem search", csharp,
        "ElabAutoProof(RawTerm raw", 'Atom("auto")', 'Atom("apply")',
        'Atom("pi" or "Prop.Forall")', 'new[] { "left", "right" }', '"Prop.And"',
        'Atom("Unit")', 'Atom("star")',
        "exactCount++ >= 4096", "tried >= 64", "TryCandidate(candidate)",
        "Typer.Check(env, context, proof, target", '"auto could not find a proof within its bounded search"')
require("Rust equality rewriting", rust,
        "fn elab_rewrite_proof(", 'h == "rewrite-rhs"', "replace_rewrite_raw(",
        "fresh_anonymous_name(&seed, scope)", "elab_term(&motive_raw, scope)",
        "let motive_type =", "equality_goal.then_some",
        "Term::EqRec(", "if raw == from_raw")
require("C# equality rewriting", csharp,
        "ElabRewriteProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        '"rewrite" or "rewrite-rhs"', "ReplaceRewriteRaw(", "FreshAnonymousName(seed, scope)",
        "ElabTerm(motiveGoal, scope)", "int? selected = equalityGoal", "new Term.EqRec(", "RawTermsEqual(raw, fromRaw)")
require("C# rewrite syntax comparison is structural", csharp,
        "private static bool RawTermsEqual(", "a.Zip(b).All(pair => RawTermsEqual(pair.First, pair.Second))")
require("Rust nested rewrite match and miss regressions", rust,
        "fn rewrite_matches_nested_terms_and_rejects_absent_nested_terms", "rewrite FROM does not occur")
require("C# nested rewrite miss regression", csharp_tests,
        "rewrite_rejects_absent_nested_subterm")
require("Rust rewrite chains", rust,
        "fn elab_rw_chain_proof(", 'h == "rw" || h == "rw-rhs"', '"rewrite-rhs" } else { "rewrite"',
        "elab_proof(&expanded, expected, scope, facts)")
require("C# rewrite chains", csharp,
        "ElabRwChainProof(", '"rw" or "rw-rhs"', 'rightSide ? "rewrite-rhs" : "rewrite"',
        "ElabProof(expanded, expected, scope, facts)")
require("Rust local-fact rewrite shorthand", rust,
        "raw_ty: Option<RawTerm>", "fn elab_rw_in_proof(", "fn elab_simp_in_proof(", "neither equality endpoint occurs in the local fact type",
        "rw equality `{name}` is not a local fact", "rw equality `{name}` is shadowed",
        "raw_contains_free_atom(ty, name)")
require("C# local-fact rewrite shorthand", csharp,
        "RawTerm? RawType", "ElabRwInProof(", "ElabSimpInProof(", "neither equality endpoint occurs in the local fact type",
        "rw equality `{name}` is not a local fact", "rw equality `{name}` is shadowed",
        "RawContainsFreeAtom(fact.RawType, newName)")
require("Rust simp-all expansion", rust, "fn elab_simp_all_proof(", '"simp-in".into()',
        "count >= 128", 'raw_contains_free_atom(expected, &fact.name)', 'h == "Eq"')
require("C# simp-all expansion", csharp, "ElabSimpAllProof(", 'Atom("simp-in")',
        "count >= 128", "RawContainsFreeAtom(expected, fact.Name)", 'Atom("Eq")')
require("Rust checked simp sugar", rust, "fn elab_simp_proof(", 'expand("assumption")',
        'expand("rfl")', 'RawTerm::Atom("rw".into())', 'fact.raw_ty')
require("C# checked simp sugar", csharp, "ElabSimpProof(", 'Expand("assumption")',
        'Expand("rfl")', 'new RawTerm.Atom("rw")', 'fact.RawType')
require("Shared simp accepts an explicit checked global rewrite proof", example,
        "addCommTransportBySimp", "(app (app addComm a) b)")
require("Lean equality symmetry expansion model", lean,
        "def proofSymmMotive", "def proofSymmExpansion",
        "proofSymmExpansion_erases", "proofSymmExpansion_hasType")
require("Equality symmetry expansion audit", audit,
        "#print axioms MiniKernel.PortCorrespondence.proofSymmExpansion_erases",
        "#print axioms MiniKernel.PortCorrespondence.proofSymmExpansion_hasType")
require("Lean equality transitivity expansion model", lean,
        "def proofTransMotive", "def proofTransExpansion",
        "proofTransExpansion_erases", "proofTransMotive_application_conv",
        "proofTransEqRec_hasType", "proofTransExpansion_hasType")
require("Equality transitivity expansion audit", audit,
        "#print axioms MiniKernel.PortCorrespondence.proofTransExpansion_erases",
        "#print axioms MiniKernel.PortCorrespondence.proofTransMotive_application_conv",
        "#print axioms MiniKernel.PortCorrespondence.proofTransEqRec_hasType",
        "#print axioms MiniKernel.PortCorrespondence.proofTransExpansion_hasType")
require("Rust conjunction split expansion", rust,
        "fn elab_split_proof(", 'head == "split"', "Term::Pair(",
        'head == "Prop.And"', "usage: (split LEFT_PROOF RIGHT_PROOF)")
require("C# conjunction split expansion", csharp,
        "ElabSplitProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("split")', "new Term.Pair(", 'Atom("Prop.And")',
        "usage: (split LEFT_PROOF RIGHT_PROOF)")
require("Rust disjunction introductions", rust,
        "fn elab_or_intro_proof(", 'head == "left"', 'head == "right"',
        "Term::Inl(", "Term::Inr(")
require("C# disjunction introductions", csharp,
        "ElabOrIntroProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        '"left" or "right"', "new Term.Inl(", "new Term.Inr(")
require("Rust empty elimination", rust,
        "fn elab_absurd_proof(", 'head == "absurd"', "Term::EmptyRec(")
require("C# empty elimination", csharp,
        "ElabAbsurdProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("absurd")', "new Term.EmptyRec(")
require("Shared induction regression", example,
        "(induction", "(def addZeroLeft", "(def addSuccLeft", "(def addComm",
        "(def addAssoc", "(def mul", "(def mulZeroLeft", "(def mulOneLeft",
        "(def mulSuccRight", "(app (app mulSuccRight 2) 3)",
        "(def mulOneRight", "(app mulOneRight 6)",
        "(def addExchange", "(def mulDistribRight",
        "(app (app (app mulDistribRight 2) 3) 4)",
        "(def mulDistribLeft", "(app (app (app mulDistribLeft 2) 3) 4)",
        "(def mulAssoc", "(app (app (app mulAssoc 2) 3) 4)",
        "(def pow", "(def powAdd", "(app (app (app powAdd 2) 3) 4)",
        "(def powMul", "(app (app (app powMul 2) 3) 4)",
        "(def powOne", "(app powOne 8)",
        "(def powZeroSucc", "(app powZeroSucc 8)",
        "(def Le", "(def leRefl", "(def leAddRight", "(def leAddComm", "(def leTrans",
        "(def leAddLeftMono", "(def leMulRightMono", "(def leMulLeftMono",
        "(app leAddLeftMono 2)", "(app leMulRightMono 2)", "(app leMulLeftMono 2)",
        "(def Lt", "(def ltSucc", "(def lePredLeft", "(def leSucc",
        "(check (norm_num) (Eq Nat (app (app add 23) 19) 42))",
        "(check (norm_num) (Eq Nat (app (app mul 6) 7) 42))",
        "(check (norm_num) (Eq Nat (app (app pow 2) 5) 32))",
        "(check (norm_num) (Eq Nat (app (app sub 11) 4) 7))",
        "(check (norm_num) (Eq Nat (app (app sub 4) 9) 0))",
        "(check (norm_num) (Prop.Not (Eq Nat 2 5)))",
        "(check (norm_num) (app (app Le 23) 42))",
        "(check (intro (intro omega))",
        "(check (norm_num) (app (app Le (app (app sub 4) 9)) 0))",
        "(def Divides", "(check (norm_num) (app (app Divides 3) 12))",
        "(check (norm_num) (app (app Divides 7) (app (app mul 3) 7)))",
        "(app (app Le (app (app add 2) 3)) (app (app mul 4) 2)",
        "(check (norm_num) (app (app Lt 23) 42))",
        "(app (app Lt (app (app mul 2) 3)) (app (app pow 2) 4)",
        "(def strongInduction", "(def strongInductionProp",
        "(strong_induction (intro (intro (apply leRefl n))))",
        "(strong_induction (intro (intro rfl)))",
        "(by_cases (Eq Nat 2 3) (app (app eqDec 2) 3)",
        "(def ltTrans", "(def leLtTrans", "(def ltLeTrans", "(def ltAddRightMono",
        "(obtain (x : Nat)", "(calc", "(app (app (app (app (app leTrans 2) 3) 5)",
        "(def mulSuccLeft", "(def mulComm", "(app (app mulComm 2) 3)",
        "(def mulExchange", "(def powProduct",
        "(app (app (app powProduct 2) 3) 4)",
        "(apply succCong", "(apply addSuccLeft n m)",
        "(app addZeroLeft 5)", "(app (app addComm 2) 3)",
        "(app (app (app addAssoc 1) 2) 3)", "(app (app mul 2) 3) 6")
require("Shared goal-directed Nat cases regression", example,
        "(cases", "(intro rfl)", "(app (app diagonalByCases 3) 2)")
require("Shared cases regression", example,
        "(cases", "(Prop.Forall (n : Nat) (Eq Nat n n))")
require("Shared Unit and Empty cases regressions", logic_example,
        "(cases (refl Unit star))", "unitFactCases", "(cases u rfl)",
        "(check (cases) (pi (e : Empty) Nat))")
require("Shared dependent-pair fact elimination regression", logic_example,
        "sigmaFactEvidence", "(obtain (x : Nat) (h : (Eq Nat x x)) p h)")
require("Shared local Nat cases regression", logic_example,
        "natFactCases", "(cases n rfl (intro rfl))")
require("Shared local Nat induction regression", logic_example,
        "natFactInduction", "(induction n rfl (intro (intro (apply succCong n n ih))))",
        "succCong")
require("Shared bounded auto regression", logic_example,
        "(check (auto) Nat)", "(def trueEvidence Prop.True", "(check (auto) Prop.True)",
        "(check (auto) (Prop.Or Prop.True Prop.False))",
        "(check (auto) (Prop.And Prop.True Prop.True))",
        "(check (auto) (pi (h : Prop.True) Prop.True))",
        "(check (auto) Unit)",
        "(def autoUsesLocalFact", "(intro (intro (auto)))")
require("Arithmetic proof uses local Nat induction", example,
        "(def addZeroLeft", "(intro", "(induction n",
        "(apply succCong (app (app add zero) n) n ih)")
require("Nested-binder arithmetic proof uses local induction", example,
        "(def addAssoc", "(intro", "(intro", "(intro", "(induction c",
        "(app (app add a) (app (app add b) c))", "ih")
require("Shared equality cases regressions", logic_example,
        "equalityCasesProofDependent", "equalityCasesIntoNat", "equalityCasesPi",
        "(cases h zero)", "(cases h rfl)", "(casesEq h (intro zero))")
require("Shared local Sum cases regression", logic_example,
        "sumFactCases", "sumFactCasesDependent", "(cases s (intro zero) (intro zero))",
        "(cases s (intro rfl) (intro rfl))")
require("Shared rfl regression", example, "(check rfl", "(Eq Nat (app (app add one) one) two)")
require("Shared symmetry regression", example, "(symm h)", "symmetricByIntro")
require("Shared transitivity regression", example,
        "(trans y xy yz)", "transSurface", "(refl Nat 4)")
require("Shared calc regression", example,
        "(calc (step 4 rfl) (done rfl))", "(step 4 rfl) (step 4 rfl)")
require("Shared local-fact regression", example,
        "(have (h : (Eq Nat 4 4)) rfl h)")
require("Rust checked assumption shorthand", rust,
        'struct LocalFact', 'fn elab_assumption_proof(', 'fn proof_search_context(',
        'defeq(&env, &ctx, &candidate_ty, &expected_ty',
        'Term::Bound(shift_by)', 'facts.push(LocalFact')
require("C# checked assumption shorthand", csharp,
        'record LocalFact', 'RawTerm.Atom("assumption")', 'ProofSearchContext(scope, facts)',
        'Kernel.Defeq(env, context, candidateType, expectedType',
        'new Term.Bound(shift)', 'facts.Add(new LocalFact')
require("Rust contradiction shorthand", rust,
        "fn elab_contradiction_proof(", 'name == "contradiction"', "auto_apply_from(",
        "Term::EmptyRec(", 'no local contradiction proves Empty',
        "contradiction_sugar_uses_checked_emptyrec_and_refutation_lemmas")
require("C# contradiction shorthand", csharp,
        "ElabContradictionProof(", 'RawTerm.Atom("contradiction")', "AutoApplyFrom(",
        "new Term.EmptyRec(", 'no local contradiction proves Empty')
require("Rust local-let conversion regression", rust,
        "fn proof_search_conversion_reduces_local_have_values(", "fn proof_search_context(", "fact.value.clone()")
require("C# local-let conversion regression", csharp,
        'Env? Environment = null, Term? Value = null', 'Value: proof', 'context.Extended(')
require("Rust dependent Sigma constructor", rust,
        "fn elab_sigma_constructor_proof(", 'head == "constructor"',
        "substitute_raw_name(&items[2], name, &args[0])?", "Term::Pair(")
require("C# dependent Sigma constructor", csharp,
        "ElabSigmaConstructorProof(", 'Atom("constructor")',
        "SubstituteRawName(sigma[2], name, items[1])", "new Term.Pair(sigmaTy, witness, proof)")
require("Rust generalized local induction expansion", rust,
        "let mut generalized_facts", '"generalize"', "for gfact in generalized_facts {")
require("C# generalized local induction expansion", csharp,
        "var generalizedFacts", 'Atom("generalize")', "foreach (LocalFact generalizedFact in generalizedFacts)")
require("Shared checked assumption regressions", (ROOT / "examples/logic-sugar.mk").read_text(),
        "(intro assumption)", "(pi (n : NatAlias) Nat)", "(intro contradiction)", "(pi (impossible : EmptyAlias) Nat)", "(pi (P : Prop) (pi (hp : P) (pi (n : Nat) P)))",
        "andLeftByObtain", "(exists w assumption)")
require("Shared kernel-inferred have regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "haveWithInferredType", "(have (h := (refl Nat n)) assumption)")
require("Shared specialize regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "specializeLocalFunction", "specializeDependentFunction", "(specialize h hp hq h)",
        "(specialize h hp h)")
require("Shared checked no-confusion contradiction regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "natNoZeroSucc", "natNoSuccZero", "(check (intro (intro contradiction))")
require("Shared local apply regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "(apply h)", "(pi (hp : P) (pi (hq : Q) R))", "(apply f)",
        "(pi (h : (Eq Nat x x)) (Eq Nat x x))", "andLeftByAutoApply",
        "(apply andLeftByObtain)")
require("Shared generalized local Nat induction regression", logic_example,
        "natInductionGeneralizesDependentFact", "natInductionGeneralizesDependentFactChain", "(generalize h)", "(generalize h k)")
require("Shared Sigma constructor regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "(check (constructor 2 rfl)", "(Sigma (n : Nat) (Eq Nat n n))",
        "(constructor (lam (e : Empty) e) (lam (e : Empty) e))",
        "(Prop.And Prop.True Prop.True)")
require("Shared dependent-pair regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "andLeftByObtain", "existsRepackByObtain", "(obtain (hp : p) (hq : q)",
        "(obtain (w : Nat)", "nestedSigmaObtain", "tripleNestedSigmaObtain",
        "(obtain (x : Nat) (y : Nat) (h : (Eq Nat x y)) p h)",
        "(obtain (x : Nat) (y : Nat) (z : Nat)",
        "inductionGeneralizesObtainedSigmaFacts", "(generalize p m h)")
require("Shared explicit-application regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "andLeftByExplicitApply", "(apply andLeftByObtain p q h)")
require("Shared convertible-goal regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "(change (Sigma (ignored : Prop.True) Prop.True)", "(Prop.And Prop.True Prop.True)")
require("Shared equality-rewrite regressions", example,
        "rewriteLeft", "rewriteRight", "rewriteUnderLambda",
        "(rewrite (Eq Nat x y) h rfl)", "(rewrite-rhs (Eq Nat x y) h rfl)")
require("Shared arbitrary-goal rewrite regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "rewritePredicate", "(rewrite (Eq Nat x y) h hy)")
require("Shared multi-step rewrite regression", logic_example,
        "rewriteChain", "rewriteChainRight",
        "(rw ((Eq Nat x y) hxy) ((Eq Nat y z) hyz) rfl)",
        "(rw-rhs ((Eq Nat x y) hxy) ((Eq Nat y z) hyz) rfl)",
        "rewriteByLocalName", "rewriteRhsByLocalName", "(rw h rfl)", "(rw-rhs h h)")
require("Shared rewrite-in-hypothesis regression", logic_example,
        "rwInHypothesis", "rwInHypothesisReverse", "(rw-in hy hxy assumption)", "(rw-in hx hxy assumption)")
require("Shared simplify-in-hypothesis regression", logic_example,
        "simpInHypothesis", "simpInHypothesisReverse", "(simp-in hx assumption)")
require("Shared simp-all regression", logic_example,
        "simpAllRewritesLocalHypotheses", "simpAllUsesUpdatedHypothesis", "(simp_all)")
require("Shared checked simp regressions", logic_example,
        "simpRewriteChain", "simpRewriteByAssumption", "simpByAssumption",
        "simpUsesLocalRewrite", "simpRepeatsContextPasses", "simpReversesEqualityWhenNeeded",
        "simpCombinesExplicitAndLocalRewrites",
        "simpByContradiction", "simpClosesByAuto",
        "(simp hxy hyz)", "(simp h)",
        "(check (simp) (Eq Nat")
require("Shared conjunction regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "(split hp hp)", "andSplit", "Prop.And")
require("Shared disjunction regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "(left hp)", "(right hq)", "orLeft", "orRight")
require("Shared Sum-cases regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "(cases leftCase rightCase)", "orElimSurface", "orElimByCases",
        "(apply leftCase h)", "(cases (intro rfl) (intro rfl))", "Prop.Or")
require("Shared empty-elimination regression", (ROOT / "examples/logic-sugar.mk").read_text(),
        "(absurd e)", "falseElim", "emptyElimData")
require("Nested binder regressions", example,
        "(intro", "diagonalByInduction", "diagonalByCases", "(Eq Nat n n)")
require("Witness-defined Nat order totality regression", example,
        "(def leTotal", "(app ih b)", "(cases h", "(app leTotal 2) 5", "(app leTotal 5) 2")
require("Shared generalized local Nat cases regression", logic_example,
        "casesGeneralizesObtainedSigmaFacts", "(cases n (generalize p m h)")
require("Shared generalized local Sum cases regression", logic_example,
        "sumCasesGeneralizesDependentFact", "(cases s (generalize h)")
require("Shared generalized local equality cases regression", logic_example,
        "equalityCasesGeneralizesDependentFact", "equalityCasesGeneralizesProofDependentFact",
        "(casesEq h (generalize k)")
require("Shared generalized local Unit cases regression", logic_example,
        "unitCasesGeneralizesDependentFact", "(cases u (generalize h)")
require("Exact Rust induction expansion regression", rust,
        "induction_proof_sugar_expands_to_natrec", "assert_eq!(actual, direct)")
require("Exact Rust cases expansion regression", rust,
        "cases_proof_sugar_expands_to_natrec", "assert_eq!(actual, elab_term(term, &mut Vec::new()).unwrap())")
require("Exact Rust rfl expansion regression", rust,
        "rfl_proof_sugar_uses_expected_equality", "assert_eq!(actual, elab_term(term, &mut Vec::new()).unwrap())")
require("Exact Rust intro regression", rust,
        "intro_proof_sugar_expands_against_pi_goal", "elab_proof(term, ty, &mut Vec::new(), &mut Vec::new())")

if errors:
    print("Induction-sugar parity guard failed:", file=sys.stderr)
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)

print("Proof-sugar guard passed: Rust/C# goal-directed and local Nat induction including strong induction, constructive by-cases and by-contradiction over explicit decisions, context-aware assumption/contradiction/apply/auto search, goal and hypothesis simp/rewrite, bounded dependent apply search, Nat/Sum/Unit/equality elimination, equality and relational calc, bounded closed-Nat norm_num and omega certificates, constructive connective certificates, Nat polynomial ring certificates, have, specialize, obtain, change, Sigma construction, and capture-aware rewriting are covered by regressions.")
print("This source guard and shared examples are regression evidence, not a proof of arbitrary parser refinement.")
