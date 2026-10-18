#!/usr/bin/env python3
"""Guard the Rust/C# positive-lift arithmetic against the Lean model."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
rust = (ROOT / "src/kernel.rs").read_text()
csharp = (ROOT / "csharp/Kernel.cs").read_text()
lean = (ROOT / "metatheory/MiniKernel/PortCorrespondence.lean").read_text()
rust_tests = (ROOT / "src/kernel_tests.rs").read_text()
csharp_tests = (ROOT / "csharp/SelfTest.cs").read_text()


def block(source: str, start: str, end: str) -> str:
    try:
        return source.split(start, 1)[1].split(end, 1)[0]
    except IndexError:
        return ""


rust_shift = block(rust, "pub fn shift(", "/// Lift an argument")
rust_lift = block(rust, "fn lift(", "/// Iterative value")
cs_shift = block(csharp, "public static Term Shift(", "/// Remove a binder")
cs_add = block(csharp, "private static int AddIndex(", "/// Shift free indices")
rust_map = block(rust, "fn map_vars(", "/// Shift free indices")
cs_map = block(csharp, "private static Term MapVars(", "private static int AddIndex")
rust_subst = block(rust, "pub fn subst_top(", "/// Weak head normal form")
cs_subst = block(csharp, "public static Term SubstTop(", "/// Iterative value")
lean_checked = block(lean, "def checkedLift (", "/-- The checked-lift specification")
lean_signed = block(lean, "def checkedShiftIndex (", "/-- Fixed-width universe successor")
lean_checked_traversal = block(lean, "def checkedShiftMapVars ", "/-- Whole-term checked lifting")
lean_subst_lifts = block(lean, "def substLiftDepths ", "def substLiftChecks")
lean_subst_at = block(lean, "def substAt ", "def substTop")
lean_checked_subst = block(lean, "def checkedSubstTopMapVars ", "theorem checkedSubstTopMapVars_sound")
lean_binder_depth = block(lean, "def maxBinderDepth :", "/-- Greatest bound-variable index")
rust_level = block(rust, "pub fn level_successor(", "/// The term language")
cs_level = block(csharp, "public static ulong LevelSuccessor(", "// Scope rules")
lean_level = block(lean, "def checkedUniverseSucc (", "theorem checkedUniverseSucc_spec")

requirements = {
    "Rust shift preserves locals": "if i < depth { return Ok(Term::Bound(i)); }" in rust_shift,
    "Rust shift uses checked signed addition and capture guard":
        "i.checked_add_signed(n).filter(|j| *j >= depth)" in rust_shift,
    "Rust lift checks usize-to-isize conversion":
        "isize::try_from(depth).map_err" in rust_lift and "shift(t, 0, n)" in rust_lift,
    "Rust recursive traversal checks binder-depth increments":
        "depth.checked_add(1).ok_or(\"variable index overflow\")?" in rust_map,
    "C# shift rejects negative cutoff and preserves locals":
        "if (cutoff < 0)" in cs_shift and "if (i < depth)" in cs_shift,
    "C# shift applies bounded addition and capture guard":
        "int shifted = AddIndex(i, delta)" in cs_shift and "shifted >= depth" in cs_shift,
    "C# addition enforces int range":
        "result >= 0 && result <= int.MaxValue" in cs_add,
    "Rust signed shifts check machine overflow before the capture bound":
        "i.checked_add_signed(n).filter(|j| *j >= depth)" in rust_shift,
    "C# signed shifts widen addition and check both machine and capture bounds":
        "long result = (long)i + delta" in cs_add
        and "result >= 0 && result <= int.MaxValue" in cs_add
        and "shifted >= depth" in cs_shift,
    "Lean signed-shift model preserves locals and bounds free results":
        all(token in lean_signed for token in (
            "if index < cutoff then some index",
            "(index : Int) + delta",
            "(cutoff : Int) ≤ shifted",
            "shifted ≤ (maxIndex : Int)",
            "theorem checkedShiftIndex_spec",
            "theorem checkedShiftIndex_success_value",
            "theorem checkedShiftIndex_positive_eq_checkedLiftIndex",
        )),
    "Lean recursively validates signed-shift callbacks and preserves traversal output":
        all(token in lean for token in (
            "def mapVarsSignedIndexSafe",
            "def signedShiftIndicesCheck",
            "theorem signedShiftIndicesCheck_iff_indexSafe",
            "def checkedSignedShiftMapVars",
            "theorem checkedSignedShiftMapVars_sound",
            "theorem checkedSignedShiftMapVars_isSome_iff",
            "theorem checkedSignedShiftMapVars_positive_lift",
            "theorem checkedSignedShiftMapVars_nested_decrement",
            "theorem checkedSignedShiftMapVars_rejects_capture",
        )),
    "Rust exercises signed decrement and capture under a nested binder":
        "shift(&nested_outer, 0, -1)" in rust_tests
        and "shift(&capture, 0, -1).unwrap_err()" in rust_tests,
    "C# exercises signed decrement and capture under a nested binder":
        "Kernel.Shift(nestedOuter, 0, -1)" in csharp_tests
        and "new Term.Bound(1)), 0, -1)" in csharp_tests,
    "Lean proves bounded substitution succeeds after binder lifting and rejects lift overflow":
        all(token in lean for token in (
            "def substLiftDepths",
            "def mapVarsBoundCallbacks",
            "theorem substLiftDepths_eq_callbackLiftDepths",
            "theorem mapVarsBoundCallbacks_indices",
            "theorem boundIndices_mapVars",
            "theorem maxBoundIndex_mapVars_of_callbackBounds",
            "theorem mapVarsIndexSafe_of_positive_signed",
            "theorem substLiftChecks_bounds_each_lift",
            "theorem substTop_bound_of_checks",
            "theorem checkedSubstTopMapVars_output_bound",
            "theorem checkedSubstTopMapVars_success_has_bounded_output",
            "def substLiftChecks",
            "def checkedSubstTopMapVars",
            "theorem checkedSubstTopMapVars_sound",
            "theorem checkedSubstTopMapVars_isSome_iff",
            "theorem checkedSubstTopMapVars_erases",
            "theorem checkedSubstTopMapVars_preserves_typing",
            "theorem checkedSubstTopMapVars_nested_beta",
            "theorem checkedSubstTopMapVars_rejects_lift_overflow",
        )),
    "Lean substitution lift-depth collector covers every recursive constructor and binder field":
        all(token in lean_subst_lifts for token in (
            "| .bound index => if index = depth then [depth] else []",
            "| .app fn arg =>", "| .lam _ domain body | .pi _ domain body | .sigma domain body =>",
            "| .letE _ ty value body =>", "| .succ number | .fst number | .snd number =>",
            "| .natRec motive base step target =>", "| .eq ty left right =>",
            "| .refl ty value =>", "| .eqRec ty left motive base target proof =>",
            "| .emptyRec motive proof =>", "| .unitRec motive base target =>",
            "| .pair sigmaTy first second =>", "| .sum left right | .inl left right | .inr left right =>",
            "| .sumRec motive leftCase rightCase target =>",
            "substLiftDepths body (depth + 1)",
        )),
    "Rust exercises nested substitution and replacement-lift overflow":
        "subst_top(&Term::Zero, &capture).unwrap()" in rust_tests
        and "subst_top(&Term::Bound(usize::MAX), &body).is_err()" in rust_tests,
    "C# exercises nested substitution and replacement-lift overflow":
        "Kernel.SubstTop(new Term.Zero(), new Term.Lam(" in csharp_tests
        and "Kernel.SubstTop(new Term.Bound(int.MaxValue), body)" in csharp_tests,
    "C# recursive traversal checks binder-depth increments":
        "MapVars(b, AddIndex(depth, 1), var)" in cs_map,
    "Rust substitution callback matches the three de Bruijn cases":
        all(token in rust_subst for token in (
            "map_vars(t, 0, &|i, depth| match i.cmp(&depth)",
            "std::cmp::Ordering::Less => Ok(Term::Bound(i))",
            "std::cmp::Ordering::Equal => lift(s, depth)",
            "std::cmp::Ordering::Greater => Ok(Term::Bound(i - 1))",
        )),
    "C# substitution callback matches the three de Bruijn cases":
        all(token in cs_subst for token in (
            "MapVars(t, 0, (i, depth) =>",
            "i < depth ? new Term.Bound(i)",
            "i == depth ? Shift(s, 0, depth)",
            "new Term.Bound(i - 1)",
        )),
    "Lean substitution specification and bounded callback match the three cases":
        all(token in lean_subst_at for token in (
            "if index < localDepth then .bound index",
            "else if index = localDepth then lift replacement 0 localDepth",
            "else .bound (index - 1)",
        ))
        and all(token in lean_checked_subst for token in (
            "if index < depth then .bound index",
            "else if index = depth then lift replacement 0 depth",
            "else .bound (index - 1)",
            "depthCheckedMapVars maxDepth 0",
        )),
    "Rust and C# exercise the shared all-constructor substitution corpus":
        "include_str!(\"../tests/substitution.txt\")" in rust_tests
        and 'File.ReadLines(Path.Combine(examples, "..", "tests", "substitution.txt"))' in csharp_tests,
    "Lean binder-depth summary increments exactly the binding fields":
        all(token in lean_binder_depth for token in (
            "| .lam _ domain body => maxList [maxBinderDepth domain, maxBinderDepth body + 1]",
            "| .pi _ domain body => maxList [maxBinderDepth domain, maxBinderDepth body + 1]",
            "maxBinderDepth body + 1]", "maxBinderDepth codomain + 1",
        )),
    "Lean proves each recursive binder visit stays within the summary bound":
        all(token in lean for token in (
            "theorem maxBinderDepth_lam_body_fits",
            "theorem maxBinderDepth_pi_body_fits",
            "theorem maxBinderDepth_let_body_fits",
            "theorem maxBinderDepth_sigma_codomain_fits",
        )),
    "Lean recursive visit predicate characterizes the complete depth guard":
        all(token in lean for token in (
            "def mapVarsDepthSafe (remaining : Nat)",
            "remaining > 0",
            "mapVarsDepthSafe (remaining - 1) body",
            "theorem mapVarsDepthSafe_iff_maxBinderDepth",
            "theorem mapVarsDepthSafe_iff_absolute_bound",
            "theorem checkedLift_success_recursive_iff",
            "def mapVarsIndexSafe (maxIndex amount depth : Nat)",
            "theorem mapVarsIndexSafe_iff_outputBounds",
            "theorem mapVarsIndexSafe_iff_maxBoundIndex",
            "theorem checkedLift_success_callbackSafety_iff",
            "def checkedShiftMapVars ",
            "theorem checkedShiftMapVars_sound",
            "theorem checkedShiftMapVars_lift",
            "theorem checkedShiftMapVars_lift_of_callbackSafety",
            "theorem checkedLift_success_runs_checkedShiftMapVars",
            "def depthCheckedMapVars (remaining depth : Nat)",
            "theorem depthCheckedMapVars_sound",
            "theorem depthCheckedMapVars_isSome_iff",
            "theorem depthCheckedMapVars_lift",
            "theorem checkedLift_success_runs_depthCheckedMapVars",
        )),
    "Lean recursively checks each variable occurrence with the scalar bounded shift rule":
        all(token in lean for token in (
            "def shiftIndicesCheck ",
            "(checkedLiftIndex maxIndex index depth amount).isSome",
            "theorem shiftIndicesCheck_iff_indexSafe",
        ))
        and "if shiftIndicesCheck maxIndex amount depth term then" in lean_checked_traversal,
    "Lean whole-term model checks index, depth, and signed amount bounds":
        all(token in lean_checked for token in (
            "amount ≤ maxShift", "cutoff + maxBinderDepth term ≤ maxDepth",
            "maxBoundIndex (lift term cutoff amount) ≤ maxIndex",
        )),
    "Rust universe successor is checked":
        "level.checked_add(1).ok_or_else" in rust_level,
    "C# universe successor rejects ulong maximum":
        "level == ulong.MaxValue" in cs_level and "level + 1" in cs_level,
    "Lean universe-successor model uses the same upper-bound condition":
        "if level < maxLevel then some (level + 1) else none" in lean_level,
}

failed = [label for label, passed in requirements.items() if not passed]
if failed:
    print("Lift-bound correspondence source checks failed:", file=sys.stderr)
    print("\n".join(f"- {label}" for label in failed), file=sys.stderr)
    raise SystemExit(1)

print(f"Lift-bound source checks passed ({len(requirements)} Rust/C#/Lean conditions).")
