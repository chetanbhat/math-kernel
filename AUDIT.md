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

## Verification of the first pass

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

## Follow-up review: concurrency, index arithmetic, and a smaller core

The follow-up rechecked every typing premise and reduction/conversion case in
both ports. It reproduced two additional implementation defects:

| Finding | Reproduction and scope | Correction |
| --- | --- | --- |
| Concurrent C# insertion bypassed unique names | Eight threads sharing one `Env` all accepted a definition named `P` in each of three runs. A slow validation lets another declaration pass the duplicate check before insertion; subsequent lookups can change the meaning of already checked constants. This affects concurrent API callers; the CLI is sequential. | One reentrant lock covers the duplicate check, validation, and insertion. Lookups use the same lock. The reproduction now accepts exactly one definition. Rust already requires an exclusive mutable environment borrow for insertion. |
| Variable arithmetic could wrap or capture | Rust `shift(Bound(usize::MAX), 0, 1)` returned `Bound(0)` even in debug; C# `Shift(Bound(int.MaxValue), 0, 1)` returned a negative index. Other boundary inputs could panic or silently shift a free reference into a local binder. These were low-level helper defects; no accepted ill-typed CLI proof was found from them. | Checked arithmetic rejects overflow, underflow, negative C# indices, and capture. Rust errors propagate as `Result`; C# reports `KernelException`. |

Shifting and substitution now share one exhaustive variable traversal per port.
Only `Lam`, `Pi`, `Let` bodies and `Sigma` codomains increase depth. Binder
removal has three cases: preserve indices below depth, replace the index equal
to depth with the lifted argument, and decrement indices above depth. This
removes the general `subst`/`Subst` helper and its duplicate constructor walk,
as well as the old temporary lift and final downshift. Rust's `shift` and
`subst_top` signatures now return `Result<Term, String>`.

Conversion no longer contains an unreachable structural `Let` case or atomic
cases already covered by structural equality. `Sum` formation uses `max(i,j)`
directly; its special case for two zero levels was redundant. These changes
remove 196 nonblank, non-comment implementation lines (Rust 899 → 741; C#
`Kernel.cs` 412 → 374). Moving tests into `src/kernel_tests.rs` and
`csharp/SelfTest.cs` is excluded from that reduction.

The scope oracle in `tests/substitution.txt` covers all term constructors at
multiple binder depths. In each port, 174 substitution comparisons and 58
shift comparisons use independently resolved named syntax as the expected
result, including open replacements and references beyond the removed binder.
The arithmetic differential generator now includes references to surrounding
lambda/let variables and equality transport, with integer evaluation as its
independent oracle. Every generated true equality is paired with a false one.

Verification completed: **25 Rust tests in debug and release, 59 C# self-tests,
and 547 differential CLI cases passed**. Clippy with warnings denied and the C#
release build passed; generated arithmetic sources are current; the updated
Typst book compiles. The full factorization proof still checks in both ports.
The extended differential run was `python3 scripts/check_ports.py --cases 256`.

Passing these checks gives regression evidence, not a proof of soundness or
complete input coverage. This remains a recursive, allocation-based kernel:
reduction fuel is not a bound on parsing depth, unary numeral expansion,
substitution size, native stack use, or memory. Resource isolation and a
mechanized metatheory remain separate work from this logic audit.
