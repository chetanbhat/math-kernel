# Kernel audit — 2026-10-13

The review covered Rust and C# environment insertion, local contexts,
substitution, weak-head reduction, conversion, universe rules, every builtin's
typing premises, and surface elaboration. The pre-review workspace is preserved
in commit `29f218c`.

## Findings and fixes

| Finding | Reproduction or consequence | Correction |
| --- | --- | --- |
| Unsound impredicative strong pairs | `(check (Sigma (A : (Type 7)) (Eq Nat zero zero)) Prop)` passed, although `fst` could expose the higher-universe witness. | `Sigma` now uses `max(domain_level, codomain_level)`. `Pi` retains its impredicative rule. |
| Unchecked environment API | `PushDef("bad", Empty, zero)` installed an invalid definition; looking up `bad` then inferred `Empty`. The CLI's checks did not protect other callers. | Both environments validate closed declarations against the existing environment before mutation. Failed insertions leave no declaration behind. Raw context extension is private/internal. |
| Unvalidated claimed types | `(check zero (let (x : Nat := star) Nat))` passed because conversion erased the bad value. Beta reduction and projections could hide similar errors. | Public checking establishes that the claim is a type before comparing it with the inferred type. An internal helper handles expected types already justified by typing premises. |
| Discarded unary arguments | Rust accepted `(check (succ zero nonexistent) Nat)` and analogous `fst`/`snd` terms, silently dropping the extra argument. | Both frontends enforce exact unary arity, including explicit C# rejection for malformed `succ`. |
| Invalid variable indices could throw or overflow | Rust's `usize::MAX` overflowed `i + 1`; C# negative indices could index beyond the context list. | Checked Rust offset arithmetic and explicit C# lower/upper bounds report unbound-variable errors. |

Smaller frontend inconsistencies were also corrected: a semicolon now
starts a comment immediately after an atom, and C# unsigned numeric parsing
matches Rust instead of treating `-0` as zero. C# now also reports the reduced
type in a non-type-annotation error, matching Rust when an alias is involved.

The strong-pair change follows the distinction between impredicative
quantification and predicative strong sums discussed in
[Luo's *An Extended Calculus of Constructions*](https://publish.lfcs.inf.ed.ac.uk/reports/90/ECS-LFCS-90-118/).
The environment and claim checks enforce the well-formedness premises also
made explicit in [Rocq's typing rules](https://docs.rocq-prover.org/master/refman/language/cic.html).
These references explain the design constraints; they are not a formal proof
of this implementation.

## Compatibility and trust boundary

`Sigma (n : Nat). P n` now lives in `Type 0` when `P n : Prop`.
Pairs of proofs of two propositions still live in `Prop`. The arithmetic
generator and its checked output were updated: witnesses for order,
divisibility, primality, and factorization have explicit data universe
annotations. Separate transport handles data-valued families, and connective
macros emit ordinary core terms without adding any trusted inference rules.
The complete factorization example contains 163 checked declarations and no
axioms.

The public checking boundary now also rejects a claim whose own universe
successor overflows, even if the subject's inferred type can be represented.
Low-level inference still returns the largest representable sort when its
predecessor is supplied. There is no universe cumulativity.

Explicit `axiom` declarations remain trusted assumptions. Reduction and
conversion are not independent proof-verification APIs: their inputs and
contexts must already satisfy the typing premises. `Prop` is proof-relevant;
the kernel does not identify arbitrary proofs of a proposition, and permits
case analysis of propositional sums into data. Adding proof irrelevance would
require revisiting those elimination rules.

## Verification

Completed: 23 Rust tests in both debug and release, 56 C# self-tests, and
163 differential CLI cases all passed. Clippy passed with warnings denied,
the generated proof files matched their generator, and the Typst book built.

```sh
cargo test
cargo test --release
cargo clippy --all-targets -- -D warnings
~/.dotnet/dotnet run --project csharp -- selftest
~/.dotnet/dotnet build csharp -c Release
cargo build --release
python3 scripts/generate_arithmetic.py --check
python3 scripts/check_ports.py
```

The shared corpus includes positive universe/substitution/elimination checks
and individually rejected malformed claims and recursor premises. Direct API
tests cover invalid environment insertion, atomic failure, extreme indices,
and exhausted conversion fuel. The differential script compares exit codes,
stdout, and stderr for all examples and fixtures, plus deterministic generated
computations and deliberately false equalities checked against independently
computed integer results.

Passing these checks gives regression evidence, not a proof of soundness or
complete input coverage. This remains a recursive, allocation-based kernel:
reduction fuel is not a bound on parsing depth, unary numeral expansion,
substitution size, native stack use, or memory. Resource isolation and a
mechanized metatheory remain separate work from this logic audit.
