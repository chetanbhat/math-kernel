#!/usr/bin/env python3
"""Structural guard for the Rust/C# proposition-sugar elaboration paths.

The Lean expansion equations are the formal core encoding. This source guard
checks that both handwritten surface elaborators retain the corresponding
branches and binder-handling calls; it is not a proof of source-code
refinement.
"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
rust = (ROOT / "src/syntax.rs").read_text()
csharp = (ROOT / "csharp/Syntax.cs").read_text()
rust_tests = (ROOT / "src/syntax.rs").read_text()
csharp_tests = (ROOT / "csharp/SelfTest.cs").read_text()
lean = (ROOT / "metatheory/MiniKernel/SyntaxSugar.lean").read_text()
audit = (ROOT / "metatheory/AxiomAudit.lean").read_text()

errors = []

def require(label, source, *fragments):
    missing = [fragment for fragment in fragments if fragment not in source]
    if missing:
        errors.append(f"{label} missing: " + ", ".join(repr(x) for x in missing))


rust_aliases = rust.split("fn elab_prop_alias(", 1)[1].split("fn elab_list(", 1)[0]
require("Rust proposition aliases", rust_aliases,
        '"Prop.Forall" | "Prop.Exists"', '"Prop.And"', '"Prop.Imp"',
        '"Prop.Iff"', '"Prop.Or"', '"Prop.Not"',
        'Term::Pi(name, Box::new(a), Box::new(b))',
        'Term::Sigma(Box::new(a), Box::new(b))',
        'elab_under_anonymous_binder(&args[1], scope)',
        'elab_nondependent_implication(&args[0], &args[1], scope)',
        'Term::Sum(Box::new(a), Box::new(b))')
require("Rust proposition atoms", rust,
        '"Prop.True" => Ok(Term::Pi(', '"Prop.False" => Ok(Term::Empty)')
require("Rust existential introduction", rust,
        "fn elab_exists_proof(", 'head == "exists"', 'head == "Prop.Exists"',
        "Term::Pair(", "substitute_raw_name(&items[2], name, &args[0])?",
        "elab_proof(&args[1], &body_raw, scope, facts)")

csharp_aliases = csharp.split('case "Prop.Forall" or "Prop.Exists"', 1)[1].split('case "Sigma" when', 1)[0]
require("C# proposition aliases", csharp_aliases,
        'new Term.Pi(name, a, b)', 'new Term.Sigma(a, b)',
        'ElabUnderAnonymousBinder(args[1], scope)',
        'ElabNondependentImplication(args[0], args[1], scope)',
        'new Term.Sum(Elab(0), Elab(1))', 'new Term.Pi("_not", Elab(0), new Term.Empty())')
require("C# proposition atoms", csharp,
        '"Prop.True" => new Term.Pi("_true", new Term.Empty(), new Term.Empty())',
        '"Prop.False" => new Term.Empty()')
require("C# existential introduction", csharp,
        "ElabExistsProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)",
        'Atom("exists")', 'Atom("Prop.Exists")', "new Term.Pair(sigmaTy, witness, proof)",
        "SubstituteRawName(expectedItems[2], binderName, items[1])",
        "ElabProof(items[2], proofGoal, scope, facts)")

require("Lean expansion model", lean,
        "def propTrueExpansion", "def propFalseExpansion", "def propAndExpansion",
        "def propImpExpansion", "def propIffExpansion", "def propOrExpansion",
        "def propNotExpansion", "def propForallExpansion", "def propExistsExpansion",
        "propAnd_outerBound_shift", "propIff_two_outerBounds_shift",
        "propTrueExpansion_isProp", "propFalseExpansion_isProp",
        "propAndExpansion_isProp", "propImpExpansion_isProp",
        "propIffExpansion_isProp", "propOrExpansion_isProp",
        "propNotExpansion_isProp", "propForallExpansion_isProp",
        "propExistsExpansion_isProp")
require("Lean proof macro model", lean,
        "def proofAndSplitExpansion", "def proofOrLeftExpansion",
        "def proofOrRightExpansion", "def proofAbsurdExpansion",
        "def proofExistsExpansion", "proofExistsExpansion_erases",
        "proofExistsExpansion_hasType", "def proofSumCasesExpansion",
        "proofSumCasesExpansion_erases",
        "proofAndSplitExpansion_erases", "proofAbsurdExpansion_erases",
        "proofAndSplitExpansion_hasType", "proofOrLeftExpansion_hasType",
        "proofOrRightExpansion_hasType", "proofAbsurdExpansion_hasType",
        "proofSumCasesExpansion_hasType")
for theorem in re.findall(r"^theorem\s+(\w+)", lean, re.M):
    require("AxiomAudit", audit, f"#print axioms MiniKernel.PortCorrespondence.{theorem}")

require("Rust binder-shift regression", rust_tests,
        "proposition_sugar_elaborates_to_core_with_correct_binder_shifts",
        'Term::Bound(2)', 'Term::Bound(3)', 'Prop.True', 'Prop.False',
        'Prop.And', 'Prop.Imp', 'Prop.Iff', 'Prop.Or', 'Prop.Not',
        'Prop.Forall', 'Prop.Exists')
require("C# binder-shift regression", csharp_tests,
        'ExpectOk("logic_sugar_binder_shifts"', 'new Term.Bound(2)', 'new Term.Bound(3)',
        'Prop.True', 'Prop.False', 'Prop.And', 'Prop.Imp', 'Prop.Iff',
        'Prop.Or', 'Prop.Not', 'Prop.Forall', 'Prop.Exists')

if errors:
    print("Proposition-sugar parity guard failed:", file=sys.stderr)
    print("\n".join(errors), file=sys.stderr)
    sys.exit(1)

print("Proposition-sugar source guard passed: Rust/C# alias branches, Lean expansions, audited shift theorems, and binder regressions are present.")
print("This source guard does not prove parser/elaborator refinement.")
