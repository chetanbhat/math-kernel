#!/usr/bin/env python3
"""Guard inference-rule coverage across Rust, C#, and the Lean bridge.

This checks constructor coverage and named rule bridges only. It is not a
proof that the executable branches satisfy those bridges.
"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
rust = (ROOT / "src/kernel.rs").read_text()
rust_tests = (ROOT / "src/kernel_tests.rs").read_text()
csharp = (ROOT / "csharp/Typer.cs").read_text()
lean = (ROOT / "metatheory/MiniKernel/PortCorrespondence.lean").read_text()
audit = (ROOT / "metatheory/AxiomAudit.lean").read_text()
whnf_lean = (ROOT / "metatheory/MiniKernel/WhnfEvaluator.lean").read_text()
defeq_lean = (ROOT / "metatheory/MiniKernel/DefeqEvaluator.lean").read_text()
rust_infer = rust.split("pub fn infer(", 1)[1].split("pub fn check(", 1)[0]
rust_terms = rust.split("pub enum Term {", 1)[1].split("\n}", 1)[0]
rust_variants = set(re.findall(r"^\s{4}([A-Z][A-Za-z0-9]*)\s*(?:\(|,)", rust_terms, re.M))


def without_comments(source):
    source = re.sub(r"/\*.*?\*/", "", source, flags=re.S)
    return re.sub(r"//[^\n]*", "", source)


rust_infer = without_comments(rust_infer)
csharp = without_comments(csharp)


def rust_arm_body(header):
    """Return one braced Rust match arm, ignoring braces inside strings."""
    start = rust_infer.find(header)
    if start < 0:
        return None
    arrow = rust_infer.find("=>", start + len(header))
    opening = rust_infer.find("{", arrow + 2)
    if arrow < 0 or opening < 0 or rust_infer[arrow + 2:opening].strip():
        return None
    depth = 0
    in_string = False
    escaped = False
    for index in range(opening, len(rust_infer)):
        char = rust_infer[index]
        if in_string:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
            continue
        if char == '"':
            in_string = True
        elif char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
            if depth == 0:
                return rust_infer[opening + 1:index]
    return None


def csharp_method_body(header):
    """Return a C# method body, ignoring braces inside quoted strings."""
    start = csharp.find(header)
    if start < 0:
        return None
    opening = csharp.find("{", start + len(header))
    if opening < 0:
        return None
    depth = 0
    in_string = False
    escaped = False
    for index in range(opening, len(csharp)):
        char = csharp[index]
        if in_string:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                in_string = False
            continue
        if char == '"':
            in_string = True
        elif char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
            if depth == 0:
                return csharp[opening + 1:index]
    return None

rules = {
    "Sort": "erased_sort_rule_sum",
    "Bound": "erased_variable_typing_sum",
    "Const": "CertifiedGlobalEnvironment.resolvedGlobalConstant_typing",
    "App": "erased_application_rule_sum",
    "Lam": "erased_lambda_rule_sum",
    "Pi": "erased_pi_rule_sum",
    "Let": "erased_resolved_let_result_typing",
    "NatTy": "erased_nat_type_rule",
    "Zero": "erased_nat_zero_rule",
    "Succ": "erased_nat_successor_rule",
    "NatLit": "erased_nat_literal_rule",
    "NatRec": "erased_natRec_rule",
    "Eq": "erased_identity_rule",
    "Refl": "erased_reflexivity_rule",
    "EqRec": "erased_eqRec_rule",
    "Empty": "erased_empty_rule",
    "EmptyRec": "erased_emptyRec_rule",
    "Unit": "erased_unit_rule",
    "Star": "erased_star_rule",
    "UnitRec": "erased_unitRec_rule",
    "Sigma": "erased_sigma_rule_sum",
    "Pair": "erased_pair_rule",
    "Fst": "erased_fst_rule",
    "Snd": "erased_snd_rule",
    "Sum": "erased_sum_rule",
    "Inl": "erased_inl_rule",
    "Inr": "erased_inr_rule",
    "SumRec": "erased_sumRec_rule",
}

errors = []
application_conversion_fixture = "application_accepts_convertible_domain_and_result_types"
if application_conversion_fixture not in rust_tests:
    errors.append("Rust lacks the conversion-driven application regression")
if application_conversion_fixture not in (ROOT / "csharp/SelfTest.cs").read_text():
    errors.append("C# lacks the matching conversion-driven application regression")
global_definition_application = "global_definitions_unfold_during_application_checking"
if global_definition_application not in rust_tests:
    errors.append("Rust lacks the global-definition application regression")
if global_definition_application not in (ROOT / "csharp/SelfTest.cs").read_text():
    errors.append("C# lacks the matching global-definition application regression")
accept_fixture = (ROOT / "tests/soundness/accept.mk").read_text()
if "def NatAlias: Type(0) = Nat;" not in accept_fixture or "check(idNatAlias(zero)): NatAlias;" not in accept_fixture:
    errors.append("Shared fixtures lack the global-definition application regression")
if rust_variants != set(rules):
    errors.append(
        "rule map does not exactly cover the Rust AST: "
        f"unmapped={sorted(rust_variants - set(rules))}, "
        f"stale={sorted(set(rules) - rust_variants)}"
    )
for variant, theorem in rules.items():
    if f"Term::{variant}" not in rust_infer:
        errors.append(f"Rust infer has no {variant} branch")
    if f"Term.{variant}" not in csharp:
        errors.append(f"C# Typer has no {variant} branch")
    if f"theorem {theorem}" not in lean:
        errors.append(f"Lean bridge theorem missing for {variant}: {theorem}")
# The algorithm-shaped fragment has its own soundness proof. Guard the
# dependent Sigma cases specifically so theorem coverage cannot be inferred
# from unrelated constructor bridges elsewhere in the file.
fragment = lean.split("inductive RustInferFragment", 1)[1].split(
    "/-- Every inference-fragment result", 1
)[0]
sound = lean.split("theorem RustInferFragment.sound ", 1)[1].split(
    "/-- The current inference fragment", 1
)[0]
sound_conv = lean.split("theorem RustInferFragment.soundConv ", 1)[1].split(
    "/-- The unary natural recursor rule", 1
)[0]
sum_fragment = lean.split("inductive RustSumInferFragment", 1)[1].split(
    "theorem RustSumInferFragment.sound", 1
)[0]
for constructor, region_name, region in (
    ("sigma", "RustInferFragment", fragment),
    ("pair", "RustInferFragment", fragment),
    ("fst", "RustInferFragment", fragment),
    ("snd", "RustInferFragment", fragment),
    ("sigma", "sound", sound),
    ("pair", "sound", sound),
    ("fst", "sound", sound),
    ("snd", "sound", sound),
    ("sigma", "soundConv", sound_conv),
    ("pair", "soundConv", sound_conv),
    ("fst", "soundConv", sound_conv),
    ("snd", "soundConv", sound_conv),
):
    if f"| {constructor} " not in region:
        errors.append(
            f"Lean {region_name} has no explicit {constructor} branch"
        )
# Sigma projection branches model inferred type shape through scoped conversion,
# then preserve the dependent second projection type through substitution.
for marker in (
    "ScopedConv context.length (erase pairType)",
    "HasTypeSum.fst hpairType",
    "HasTypeSum.snd hpairType",
    "HasTypeConv.fst hpairType",
    "HasTypeConv.snd hpairType",
    "erase_substTop",
):
    if marker not in lean:
        errors.append(f"Lean Sigma projection correspondence missing: {marker}")
for constructor in ("core", "sum", "inl", "inr", "sumRec"):
    if f"| {constructor} " not in sum_fragment:
        errors.append(f"Lean RustSumInferFragment has no {constructor} branch")
if "theorem RustSumInferFragment.sound" not in lean:
    errors.append("Lean Sum-extended inference soundness theorem is missing")
if "theorem RustSumAppInfer.sound" not in lean:
    errors.append("Lean Sum-extended application soundness theorem is missing")
# A bounded executable reference model now covers the primitive Rust infer
# branches. Guard the modeled cases and corresponding source operations, while
# keeping this check explicitly weaker than a Rust implementation proof.
primitive_model = lean.split("def rustInferPrimitive", 1)[1].split(
    "/-- Every successful result of the primitive executable reference model", 1
)[0]
for marker in (
    "| .sort level => (checkedUniverseSucc maxLevel level).map RustTerm.sort",
    "| .bound index => lookupType context index",
    "| .app fn arg =>",
    "if rustInferPrimitive maxLevel context arg == some domain then",
    "| .natTy => some (.sort 1)",
    "| .zero => some .natTy",
    "| .natLit _ => some .natTy",
    "if rustInferPrimitive maxLevel context number == some .natTy then",
    "| .pi name domain codomain =>",
    "| .lam name domain body =>",
    "| .sigma domain codomain =>",
    "| .pair (.sigma domain codomain) first second =>",
    "| .natRec motive base step target =>",
    "| .empty => some (.sort 0)",
    "| .emptyRec motive proof =>",
    "| .unit => some (.sort 1)",
    "| .star => some .unit",
    "| .unitRec motive base target =>",
    "| .eq type left right =>",
    "| .refl type value =>",
    "| .eqRec type left motive base value equation =>",
    "if proofDomain == .eq (lift type 0 1) (lift left 0 1) (.bound 0) then",
    "if rustInferPrimitive maxLevel context base ==",
    "some (.pi _ .natTy (.sort level)) =>",
    "| .fst pair =>",
    "| .snd pair =>",
    "| some (.sigma domain codomain) => some (substTop (.fst pair) codomain)",
    "MiniKernel.DependentPi.piLevel domainLevel codomainLevel",
    "MiniKernel.DependentPi.sigmaLevel domainLevel codomainLevel",
):
    if marker not in primitive_model:
        errors.append(f"Lean primitive inference model is missing branch: {marker}")
if "theorem rustInferPrimitive_sound" not in lean:
    errors.append("Lean primitive inference model lacks its fragment soundness proof")
if "theorem rustInferPrimitive_typed" not in lean:
    errors.append("Lean primitive inference model lacks its typing corollary")
if "theorem rustInferPrimitive_typed_afterGlobalInstantiation" not in lean:
    errors.append("Lean primitive inference lacks certified-global instantiation preservation")
for theorem in (
    "rustInferPrimitive_successfulSortOf_resolvedContext",
    "rustInferPrimitive_successfulCheck_resolvedContext",
):
    if f"theorem {theorem}" not in lean:
        errors.append(f"Lean primitive inference model lacks its resolved-global contract: {theorem}")
for theorem in (
    "rustInferPrimitiveSumTree_successfulSortOf_resolvedContext",
    "rustInferPrimitiveSumTree_successfulCheck_exact_resolvedContext",
):
    if f"theorem {theorem}" not in lean:
        errors.append(f"Recursive Sum inference lacks its end-to-end contract: {theorem}")
    if f"#print axioms MiniKernel.PortCorrespondence.{theorem}" not in audit:
        errors.append(f"Recursive Sum inference contract is missing from the axiom audit: {theorem}")
if "theorem RustFragmentValidationTrace.certifiedEnvironment" not in lean:
    errors.append("Lean inference fragments do not compose into a certified global environment")
if "theorem RustInferFragment.application_ofScopedConversions" not in lean:
    errors.append("Lean application bridge lacks conversion-aware inference premises")
if "theorem RustAppInfer.successfulCheck_empty" not in lean:
    errors.append("Lean application bridge lacks its successful-check contract")
if "theorem RustSumAppInfer.successfulCheck_empty" not in lean:
    errors.append("Lean Sum application bridge lacks its successful-check contract")
if "theorem RustRuntimeWhnfMultiStep.empty_instantiated_scopedConv" not in lean:
    errors.append("Lean runtime WHNF bridge lacks scoped conversion after local instantiation")
if "theorem RustRuntimeWhnfMultiStep.application_preserves_typing_afterInstantiation" not in whnf_lean:
    errors.append("Lean runtime application bridge lacks let-context typing preservation")
if "theorem rustWhnfFuel_application_preserves_typing_afterInstantiation" not in whnf_lean:
    errors.append("Lean fuelled application bridge lacks let-context typing preservation")
if "theorem rustWhnfFuel_application_ofCommonCheckWhnf" not in whnf_lean:
    errors.append("Lean application bridge lacks common-normal-form argument checking")
if "theorem rustWhnfFuel_commonTarget_instantiated_scopedConv" not in whnf_lean:
    errors.append("Lean evaluator bridge lacks common-target conversion after instantiation")
if "theorem rustDefeq_application_afterFuelledWhnf" not in whnf_lean:
    errors.append("Lean definitional-comparison model lacks compositional application conversion")
if "theorem rustDefeq_successor_afterFuelledWhnf" not in whnf_lean:
    errors.append("Lean definitional-comparison model lacks compositional successor conversion")
for binder in ("lambda", "pi"):
    if f"theorem rustDefeq_{binder}_afterFuelledWhnf" not in whnf_lean:
        errors.append(f"Lean definitional-comparison model lacks binder-aware {binder} conversion")
if "theorem rustDefeq_lambda_fields_afterFuelledWhnf" not in whnf_lean:
    errors.append("Lean lambda comparison lacks recursive fuelled field composition")
if "theorem rustDefeq_pi_fields_afterFuelledWhnf" not in whnf_lean:
    errors.append("Lean Pi comparison lacks recursive fuelled field composition")
if "theorem rustDefeq_sigma_fields_afterFuelledWhnf" not in whnf_lean:
    errors.append("Lean Sigma comparison lacks recursive fuelled field composition")
if "theorem rustDefeq_sum_afterFuelledWhnf" not in whnf_lean:
    errors.append("Lean Sum comparison lacks recursive fuelled field composition")
if "theorem rustDefeq_numerals_byValue" not in whnf_lean:
    errors.append("Lean definitional-comparison model lacks value-based numeral conversion")
for projection in ("fst", "snd"):
    if f"theorem rustDefeq_{projection}_afterFuelledWhnf" not in whnf_lean:
        errors.append(f"Lean definitional-comparison model lacks recursive {projection} conversion")
if "theorem rustDefeq_eq_afterFuelledWhnf" not in whnf_lean:
    errors.append("Lean definitional-comparison model lacks equality constructor congruence")
if "theorem rustDefeq_refl_afterFuelledWhnf" not in whnf_lean:
    errors.append("Lean definitional-comparison model lacks reflexivity constructor congruence")
if "theorem rustDefeq_pair_afterFuelledWhnf" not in whnf_lean:
    errors.append("Lean definitional-comparison model lacks pair constructor congruence")
for marker in (
    "def rustDefeqFuel",
    "def rustDefeqFields",
    "rustWhnfFuel context environment",
    "rustNatValueU64 leftResult.term",
    "remaining : Fin (fuel + 1)",
    "#guard (rustDefeqFuel [] [] 5",
    "#guard (rustDefeqFuel [] [] 4",
):
    if marker not in defeq_lean:
        errors.append(f"Lean executable defeq model is missing marker: {marker}")
for theorem in (
    "theorem rustNatValueU64_toConv",
    "theorem instantiateRuntimeTerm_erase_of_rustNatValueU64",
    "theorem rustNatValueU64_sameValue_scopedConv",
    "theorem rustDefeqFuel_numericFastPath",
    "theorem rustDefeqFuel_numericFastPath_sound",
    "theorem rustDefeqFuel_numericFastPath_normalized_sound",
    "theorem rustDefeqFuel_commonWhnfTarget",
    "theorem rustDefeqFuel_commonWhnfTarget_sound",
    "theorem rustDefeqFuel_applicationBranch",
    "theorem rustDefeqFuel_applicationBranch_sound",
    "theorem rustDefeqFields_true_cons_decompose",
    "theorem rustDefeqFields_true_scopedConv",
    "theorem rustDefeqFields_true_scopedConv_of_boundedIH",
    "inductive RustDefeqFieldConvs",
    "theorem rustDefeqFields_true_conv_of_boundedIH",
    "theorem rustDefeqFieldConversions_three",
    "theorem rustDefeqFuel_applicationBranch_inductionStep",
    "theorem rustDefeqFuel_successorBranch_control",
    "theorem rustDefeqFuel_successorBranch_inductionStep",
    "theorem rustDefeqFuel_pairBranch_control",
    "theorem rustDefeqFuel_pairBranch_inductionStep",
    "theorem rustDefeqFieldConversions_two",
    "theorem rustDefeqFuel_sumBranch_control",
    "theorem rustDefeqFuel_sumBranch_inductionStep",
    "theorem rustDefeqFuel_inlBranch_control",
    "theorem rustDefeqFuel_inlBranch_inductionStep",
    "theorem rustDefeqFuel_inrBranch_control",
    "theorem rustDefeqFuel_inrBranch_inductionStep",
    "theorem rustDefeqFuel_lambdaBranch_inductionStep_conv",
    "theorem rustDefeqFuel_piBranch_inductionStep_conv",
    "theorem rustDefeqFuel_sigmaBranch_inductionStep_conv",
    "theorem rustDefeqFuel_lambdaBranch_control",
    "theorem rustDefeqFuel_piBranch_control",
    "theorem rustDefeqFuel_sigmaBranch_control",
    "theorem rustDefeqFuel_eqBranch_control",
    "theorem rustDefeqFuel_eqBranch_inductionStep",
    "theorem rustDefeqFuel_reflBranch_control",
    "theorem rustDefeqFuel_reflBranch_inductionStep",
    "theorem rustDefeqFieldConversions_four",
    "theorem rustDefeqFieldConversions_six",
    "theorem rustDefeqFuel_eqRecBranch_control",
    "theorem rustDefeqFuel_eqRecBranch_inductionStep",
    "theorem rustDefeqFuel_natRecBranch_control",
    "theorem rustDefeqFuel_natRecBranch_inductionStep",
    "theorem rustDefeqFuel_sumRecBranch_control",
    "theorem rustDefeqFuel_sumRecBranch_inductionStep",
    "theorem rustDefeqFuel_unitRecBranch_control",
    "theorem rustDefeqFuel_unitRecBranch_inductionStep",
    "theorem rustDefeqFuel_emptyRecBranch_control",
    "theorem rustDefeqFuel_emptyRecBranch_inductionStep",
    "theorem rustDefeqFuel_syntax_fastPath",
    "theorem rustDefeqFuel_syntax_fastPath_sound",
    "theorem rustDefeqFuel_commonWhnfTarget_conv",
    "theorem rustDefeqFuel_numericFastPath_conv",
):
    if theorem not in defeq_lean:
        errors.append(f"Lean executable defeq model lacks proof for fast path: {theorem}")
if "fn defeq_shared_fuel_model_fixtures" not in rust_tests:
    errors.append("Rust executable lacks shared-fuel fixtures paired with the Lean defeq model")
for constructor in (
    ".app f1 a1, .app f2 a2",
    ".lam _ domain1 body1, .lam _ domain2 body2",
    ".pi _ domain1 body1, .pi _ domain2 body2",
    ".sigma domain1 codomain1, .sigma domain2 codomain2",
    ".sum a1 b1, .sum a2 b2",
    ".pair s1 a1 b1, .pair s2 a2 b2",
    ".eqRec a1 l1 m1 h1 x1 e1, .eqRec a2 l2 m2 h2 x2 e2",
    ".sumRec m1 l1 r1 s1, .sumRec m2 l2 r2 s2",
):
    if constructor not in defeq_lean:
        errors.append(f"Lean executable defeq model lacks constructor case: {constructor}")
if "def rustInferPrimitiveSum" not in lean or "theorem rustInferPrimitiveSum_sound" not in lean:
    errors.append("Lean exact Sum formation reference lacks its soundness proof")
for injection in ("Inl", "Inr"):
    if (f"def rustInferPrimitive{injection}" not in lean
            or f"theorem rustInferPrimitive{injection}_sound" not in lean):
        errors.append(f"Lean exact {injection} reference lacks its soundness proof")
if ("def rustInferPrimitiveSumRec" not in lean
        or "theorem rustInferPrimitiveSumRec_sound" not in lean):
    errors.append("Lean exact SumRec reference lacks its soundness proof")
for marker in (
    "theorem rustWhnfFuel_toScopedConversion_sum",
    "hshapeTrace.empty_scopedConv",
    "theorem RustSumInferFragment.sumRec_ofFuelledMotive",
    "theorem RustInferFragment.application_ofFuelledFunctionType",
    "theorem RustInferFragment.application_fuelled_successfulCheck_empty",
    "theorem RustSumInferFragment.application_fuelled_successfulCheck_empty",
    "rustWhnfFuel_sound runtimeContext [] fuel sourceType heval",
    "htrace.noValues_toEnv hvalues",
    "rustWhnfFuel_toScopedConversion_sum runtimeContext hvalues",
):
    if marker not in whnf_lean:
        errors.append(f"Lean fuelled SumRec correspondence is missing: {marker}")
if "theorem RustSumInferFragment.application_fuelled_defeq_successfulCheck_empty" not in defeq_lean:
    errors.append("Lean application check contract does not consume fuelled comparison results")
if "#print axioms MiniKernel.PortCorrespondence.RustSumInferFragment.application_fuelled_defeq_successfulCheck_empty" not in audit:
    errors.append("Fuelled application check contract is missing from the axiom audit")
if "theorem rustInferPrimitiveSumTree_application_fuelled_successfulCheck_empty" not in defeq_lean:
    errors.append("Recursive inference does not compose to the fuelled application check contract")
if "#print axioms MiniKernel.PortCorrespondence.rustInferPrimitiveSumTree_application_fuelled_successfulCheck_empty" not in audit:
    errors.append("Recursive fuelled application check contract is missing from the axiom audit")
if "theorem rustInferPrimitiveSumTree_successfulCheck_fuelled_empty" not in defeq_lean:
    errors.append("Recursive inference lacks a general fuelled check contract")
if "#print axioms MiniKernel.PortCorrespondence.rustInferPrimitiveSumTree_successfulCheck_fuelled_empty" not in audit:
    errors.append("General fuelled check contract is missing from the axiom audit")
if "theorem rustInferPrimitiveSumTree_successfulCheck_fuelled_resolvedAxioms" not in defeq_lean:
    errors.append("Fuelled check contract does not cover certified assumption globals")
if "#print axioms MiniKernel.PortCorrespondence.rustInferPrimitiveSumTree_successfulCheck_fuelled_resolvedAxioms" not in audit:
    errors.append("Certified-global fuelled check contract is missing from the axiom audit")
if "theorem rustInferPrimitiveSumTree_successfulCheck_fuelled_resolvedInstantiated" not in defeq_lean:
    errors.append("Fuelled check contract does not cover instantiated certified definitions")
if "#print axioms MiniKernel.PortCorrespondence.rustInferPrimitiveSumTree_successfulCheck_fuelled_resolvedInstantiated" not in audit:
    errors.append("Instantiated-definition fuelled check contract is missing from the axiom audit")
for marker in (
    "def rustInferPrimitiveSumTreeApplicationFuelled",
    "def rustInferPrimitiveSumTreeApplicationRuntimeFuelled",
    "theorem rustInferPrimitiveSumTreeApplicationFuelled_sound",
    "theorem rustInferPrimitiveSumTreeApplicationRuntimeFuelled_sound_instantiated",
    "theorem rustInferPrimitiveSumTreeApplicationRuntimeFuelled_sound_noValues",
    "theorem globalDefinitionApplicationContext_natAlias_defeq",
    "theorem globalDefinitionApplicationRuntime_sound",
    "#guard rustInferPrimitiveSumTreeApplicationFuelled 8 100",
    "#guard rustInferPrimitiveSumTreeApplicationRuntimeFuelled 8 100",
    "globalDefinitionApplicationContext (.bound 0) .zero = some (.bound 1)",
    "[.natTy] rustApplicationConvertibleNatFunction (.bound 0)",
):
    if marker not in defeq_lean:
        errors.append(f"Conversion-aware root application model is missing: {marker}")
if "#print axioms MiniKernel.PortCorrespondence.rustInferPrimitiveSumTreeApplicationFuelled_sound" not in audit:
    errors.append("Conversion-aware root application soundness is missing from the axiom audit")
if "#print axioms MiniKernel.PortCorrespondence.rustInferPrimitiveSumTreeApplicationRuntimeFuelled_sound_instantiated" not in audit:
    errors.append("Runtime-context application soundness is missing from the axiom audit")
if "#print axioms MiniKernel.PortCorrespondence.rustInferPrimitiveSumTreeApplicationRuntimeFuelled_sound_noValues" not in audit:
    errors.append("Assumption-only runtime application soundness is missing from the axiom audit")
if "#print axioms MiniKernel.PortCorrespondence.globalDefinitionApplicationContext_natAlias_defeq" not in audit:
    errors.append("Runtime alias conversion success is missing from the axiom audit")
if "#print axioms MiniKernel.PortCorrespondence.globalDefinitionApplicationRuntime_sound" not in audit:
    errors.append("Definition-valued runtime application soundness is missing from the axiom audit")
if "#print axioms MiniKernel.PortCorrespondence.globalDefinitionApplicationContext_natAlias_defeq" not in audit:
    errors.append("Runtime alias conversion success is missing from the axiom audit")
if "#print axioms MiniKernel.PortCorrespondence.globalDefinitionApplicationRuntime_sound" not in audit:
    errors.append("Definition-valued runtime application soundness is missing from the axiom audit")
if "#print axioms MiniKernel.PortCorrespondence.assumptionRuntimeContext_lookupRuntimeValue_none" not in audit:
    errors.append("Assumption-context lookup lemma is missing from the axiom audit")
for marker in (
    "theorem rustWhnfFuel_resolvedGlobals_preserves_typing_sum",
    "hvalidated.certifiedEnvironment.resolvedContext_trace_preserves_typing",
    "rustWhnfFuel_sound (resolvedRuntimeContext environment) [] fuel",
):
    if marker not in whnf_lean:
        errors.append(f"Lean certified-global evaluator preservation is missing: {marker}")
for marker in (
    "some (.sort (max leftLevel rightLevel))",
    "RustSumInferFragment maxLevel context (.sum left right)",
):
    if marker not in lean:
        errors.append(f"Lean Sum inference fragment is missing max-universe model: {marker}")
if "| fstExact hpair =>" not in lean or "| sndExact hpair =>" not in lean:
    errors.append("Lean exact-shape Sigma projection fragment constructors are missing")
if "def rustInferPrimitiveApplication" not in lean:
    errors.append("Lean primitive application reference function is missing")
if "theorem rustInferPrimitiveApplication_typed" not in lean:
    errors.append("Lean primitive application reference lacks its typing proof")
for marker in (
    "match rustInferPrimitive maxLevel context fn with",
    "| some (.pi _ domain codomain) =>",
    "if argType == domain then some (substTop arg codomain) else none",
):
    if marker not in lean:
        errors.append(f"Lean primitive application model is missing operation: {marker}")
if "def rustInferPrimitiveLet" not in lean:
    errors.append("Lean exact let reference function is missing")
if "theorem rustInferPrimitiveLet_contract_typed" not in lean:
    errors.append("Lean exact let reference lacks its contraction typing proof")
for marker in (
    "if rustInferPrimitive maxLevel context value == some type then",
    "some (substTop value bodyType)",
):
    if marker not in lean:
        errors.append(f"Lean exact let model is missing operation: {marker}")
for marker in (
    "Term::Sort(l) => Ok(Term::Sort(level_successor(*l)?))",
    "Term::Bound(i) => match ctx.bound_entry(*i)",
    "Term::NatTy => Ok(Term::Sort(1))",
    "Term::Zero => Ok(Term::NatTy)",
    "Term::NatLit(_) => Ok(Term::NatTy)",
    "check_known_type(env, ctx, n, &Term::NatTy, fuel)?",
    "Term::Pi(_, a, b) => {",
    "Term::Lam(x, d, b) => {",
    "Term::Sigma(a, b) => {",
    "let fty = whnf(env, ctx, &infer(env, ctx, f, fuel)?, fuel)?;",
    "check_known_type(env, ctx, a, &dom, fuel)?;",
    "Term::NatRec(m, z, s, n) => {",
    "check_known_type(env, ctx, z, &mz, fuel)?;",
    "Term::Eq(a, x, y) => {",
    "Term::Refl(a, x) => {",
    "Term::EqRec(a, lhs, m, h, x, e) => {",
    "Term::Let(_, ty, v, b) => {",
    "let bty = infer(env, &ctx1, b, fuel)?;",
):
    if marker not in rust_infer:
        errors.append(f"Rust primitive inference source branch changed: {marker}")

# Check important operation sequences in the branch that owns them. Earlier
# global substring checks could pass if the right marker moved to a different
# rule while this branch silently changed.
rust_arm_contracts = {
    "Term::App(f, a)": (
        "let fty = whnf(env, ctx, &infer(env, ctx, f, fuel)?, fuel)?;",
        "Term::Pi(_, dom, cod) => {",
        "check_known_type(env, ctx, a, &dom, fuel)?;",
        "subst_top(a, &cod)",
    ),
    "Term::Let(_, ty, v, b)": (
        "sort_of(env, ctx, ty, fuel)?;",
        "check_known_type(env, ctx, v, ty, fuel)?;",
        "let ctx1 = ctx.extended((**ty).clone(), Some((**v).clone()));",
        "let bty = infer(env, &ctx1, b, fuel)?;",
        "subst_top(v, &bty)",
    ),
    "Term::NatRec(m, z, s, n)": (
        "check_known_type(env, ctx, n, &Term::NatTy, fuel)?;",
        'check_motive_pi(env, ctx, m, &Term::NatTy, "natRec", fuel)?;',
        "check_known_type(env, ctx, z, &mz, fuel)?;",
        "check_known_type(env, ctx, s, &s_ty, fuel)?;",
    ),
    "Term::EqRec(a, lhs, m, h, x, e)": (
        "sort_of(env, ctx, a, fuel)?;",
        "check_known_type(env, ctx, lhs, a, fuel)?;",
        "check_known_type(env, ctx, h, &h_ty, fuel)?;",
        "check_known_type(env, ctx, x, a, fuel)?;",
        "check_known_type(env, ctx, e, &e_ty, fuel)?;",
    ),
    "Term::Pair(s, a, b)": (
        "sort_of(env, ctx, s, fuel)?;",
        "let sw = whnf(env, ctx, s, fuel)?;",
        "Term::Sigma(dom, cod) => {",
        "check_known_type(env, ctx, a, &dom, fuel)?;",
        "let bty = subst_top(a, &cod)?;",
        "check_known_type(env, ctx, b, &bty, fuel)?;",
    ),
    "Term::Fst(p)": (
        "let pty = whnf(env, ctx, &infer(env, ctx, p, fuel)?, fuel)?;",
        "Term::Sigma(dom, _) => Ok((*dom).clone()),",
    ),
    "Term::Snd(p)": (
        "let pty = whnf(env, ctx, &infer(env, ctx, p, fuel)?, fuel)?;",
        "Term::Sigma(_, cod) => subst_top(&Term::Fst(p.clone()), &cod),",
    ),
    "Term::Sum(a, b)": (
        "let i = sort_of(env, ctx, a, fuel)?;",
        "let j = sort_of(env, ctx, b, fuel)?;",
        "Ok(Term::Sort(i.max(j)))",
    ),
    "Term::Inl(s, a)": (
        "sort_of(env, ctx, s, fuel)?;",
        "let sw = whnf(env, ctx, s, fuel)?;",
        "Term::Sum(dom, _) => {",
        "check_known_type(env, ctx, a, &dom, fuel)?;",
        "Ok((**s).clone())",
    ),
    "Term::Inr(s, b)": (
        "sort_of(env, ctx, s, fuel)?;",
        "let sw = whnf(env, ctx, s, fuel)?;",
        "Term::Sum(_, cod) => {",
        "check_known_type(env, ctx, b, &cod, fuel)?;",
        "Ok((**s).clone())",
    ),
    "Term::SumRec(m, l, r, s)": (
        "let mty = whnf(env, ctx, &infer(env, ctx, m, fuel)?, fuel)?;",
        "Term::Pi(_, d, c) => {",
        'Term::Sort(_) => *d,',
        'Term::Sum(a, b) => ((*a).clone(), (*b).clone()),',
        "check_known_type(env, ctx, l, &l_ty, fuel)?;",
        "check_known_type(env, ctx, r, &r_ty, fuel)?;",
        "check_known_type(env, ctx, s, &dom, fuel)?;",
        "Ok(Term::App(m.clone(), s.clone()))",
    ),
}
for header, markers in rust_arm_contracts.items():
    arm = rust_arm_body(header)
    if arm is None:
        errors.append(f"Rust inference branch is not a braced arm: {header}")
        continue
    for marker in markers:
        if marker not in arm:
            errors.append(f"Rust inference {header} arm is missing: {marker}")

# The C# implementation has separate methods for these Sum rules. Check the
# operations in each owning method so other branches cannot satisfy the guard.
csharp_sum_contracts = {
    "private static Term InferSum(": (
        "SortOf(env, ctx, a, fuel)",
        "SortOf(env, ctx, b, fuel)",
        "new Term.Sort(Math.Max(i, j))",
    ),
    "private static Term InferInl(": (
        "SortOf(env, ctx, s, fuel)",
        "Kernel.Whnf(env, ctx, s, fuel)",
        "Term.Sum(var dom, _)",
        "CheckKnownType(env, ctx, a, dom, fuel)",
        "return s;",
    ),
    "private static Term InferInr(": (
        "SortOf(env, ctx, s, fuel)",
        "Kernel.Whnf(env, ctx, s, fuel)",
        "Term.Sum(_, var cod)",
        "CheckKnownType(env, ctx, b, cod, fuel)",
        "return s;",
    ),
    "private static Term InferSumRec(": (
        "Kernel.Whnf(env, ctx, Infer(env, ctx, m, fuel), fuel)",
        "Kernel.Whnf(env, ctx1, c, fuel) is Term.Sort",
        "Term.Sum(var la, var rb)",
        "CheckKnownType(env, ctx, l, leftTy, fuel)",
        "CheckKnownType(env, ctx, r, rightTy, fuel)",
        "CheckKnownType(env, ctx, s, dom, fuel)",
        "return new Term.App(m, s);",
    ),
}
for header, markers in csharp_sum_contracts.items():
    method = csharp_method_body(header)
    if method is None:
        errors.append(f"C# Sum method body is missing: {header}")
        continue
    for marker in markers:
        if marker not in method:
            errors.append(f"C# {header} is missing operation: {marker}")

# The Sigma rules have an important semantic distinction from Pi and a
# dependent substitution obligation in the pair branch. Guard both executable
# ports' actual formulas and tests, in addition to Lean's soundness cases.
rust_sigma = rust_infer.split("Term::Sigma(", 1)[1].split("Term::Pair(", 1)[0]
rust_pair = rust_infer.split("Term::Pair(", 1)[1].split("Term::Fst(", 1)[0]
csharp_sigma = csharp.split("private static Term InferSigma(", 1)[1].split(
    "private static Term InferPair(", 1
)[0]
csharp_pair = csharp.split("private static Term InferPair(", 1)[1].split(
    "private static Term InferFst(", 1
)[0]
for port, region, marker in (
    ("Rust Sigma", rust_sigma, "Term::Sort(i.max(j))"),
    ("Rust pair", rust_pair, "subst_top(a, &cod)"),
    ("Rust pair", rust_pair, "check_known_type(env, ctx, b, &bty, fuel)"),
    ("C# Sigma", csharp_sigma, "new Term.Sort(Math.Max(i, j))"),
    ("C# pair", csharp_pair, "Kernel.SubstTop(a, cod)"),
    ("C# pair", csharp_pair, "CheckKnownType(env, ctx, b, Kernel.SubstTop(a, cod), fuel)"),
):
    if marker not in region:
        errors.append(f"{port} rule is missing required semantic operation: {marker}")
for path in (ROOT / "src/kernel_tests.rs", ROOT / "csharp/SelfTest.cs"):
    if "sigma_universe_and_dependent_pair_rules" not in path.read_text():
        errors.append(f"Sigma universe/dependent-pair regression missing from {path.relative_to(ROOT)}")

if errors:
    print("Inference rule coverage check failed:", file=sys.stderr)
    print("\n".join(f"- {error}" for error in errors), file=sys.stderr)
    sys.exit(1)

print(f"Inference rule coverage present for {len(rules)} Rust/C#/Lean constructors.")
print("Coverage is a source guard, not an executable soundness proof.")
