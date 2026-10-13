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

## Follow-up: resource-exhaustion hardening (2026-10-13)

Reproduced first, in the debug CLI on the default 8 MiB stack: `(check 2000
Nat)` aborted with SIGABRT (exit 134, outside the documented 0/1/2 contract;
`RUST_BACKTRACE` prints no frames for stack overflow, so the sites were pinned
by depth correlation plus reading — per-`Succ` recursion in `infer`'s `Succ`
arm, `map_vars`, derived `Clone`/`PartialEq`/`Drop` over the `Box` spine, and
`pp_rec`; 5000 nested `lam`s aborted the same way via `parse_term` /
`elab_term` / `infer` / `pp_rec` recursion). Depth-correlated, not flaky: Nat
2000/5000/10000 all aborted; 100 lams failed cleanly (exit 1) while 5000
aborted. The release CLI's `(check 100000 Nat)` abort from the task report is
the same per-`Succ` recursion with smaller release frames.

### Limits and constants

| Limit | Constant (both ports) | Effect |
| --- | --- | --- |
| `Nat`-literal magnitude | `MAX_NAT_LITERAL = 10_000_000` (`Syntax.MaxNatLiteral`) | Larger magnitudes fail with `nat literal too large` |
| Binder nesting (`lam`/`pi`/`let`/`Sigma`) | `MAX_BINDER_DEPTH = 10_000` (`Syntax.MaxBinderDepth`) | Deeper nesting fails with `maximum nesting depth exceeded` |
| Raw parenthesization depth | `MAX_SYNTAX_DEPTH = 100_000` (`Syntax.MaxSyntaxDepth`) | Same clean error; must exceed the binder cap severalfold since one surface binder nests ≥ 2 lists |
| Error-message width | `PP_LIMIT = 2000` chars + `...` (`Typer.PpLimit`) | `type mismatch`, `expected a type`, and non-`Pi` head errors truncate per side at a Unicode scalar boundary, byte-identically |
| Checker stack | 256 MiB thread in both CLIs | Front-end only; deep-but-legal inputs check there instead of aborting |

The Nat cap holds 5× margin over the demonstrated 2M literal; the binder cap
was validated at cap − 1 (9999 nested `lam`s check in both ports). Capping
only turns acceptance into clean rejection: every cap site returns `Err` /
throws, and conversion/inference semantics are unchanged apart from the
numeral fast paths below, which return the same verdicts iteratively.

### What changed

Front ends (`src/syntax.rs`, `csharp/Syntax.cs`, both `Program`/`main` CLIs):
literals elaborate to a compact constant instead of a `Succ` spine, the three
caps above are enforced during parsing/elaboration, and each CLI runs
`elaborate_source` on a 256 MiB thread. CLI log lines and exit codes are
unchanged.

Trusted core (representation + fast paths only, no rule changes):

- New `Term::NatLit(u64)` / `Term.NatLit(ulong)` meaning `k` successors of
  `zero` with no heap spine. `infer` types it `Nat`; `whnf` reduces
  `natRec` over it by iota (`0` → base, `k+1` → step applied to `NatLit(k)`
  and the recursion); shifting/substitution treat it as atomic; it prints as
  decimal digits.
- `nat_value` / `NatValue`: iterative closed-numeral value over
  `Zero`/`Succ`/`NatLit` (overflow → `None`, falls back to the old path).
  `infer`'s `Succ` arm accepts a closed numeral iteratively; `defeq` compares
  two closed numerals by value (so false claims over million-scale numerals
  report `type mismatch`, not fuel exhaustion) and peels mixed
  `Succ`-vs-`NatLit` layers one fuel-burning step at a time (a stuck `Succ`
  against zero is unequal — the `nat.mk` `1 + 1 = 2` computation exercises
  exactly this path).
- `Ctx` is now a persistent innermost-first stack (Rust `Rc`-linked,
  C# parent-linked) with identical lookup order: extending is O(1) instead of
  re-cloning the whole prefix. Measured cause: 9000 nested binders peaked at
  6.7 GiB RSS (Rust, release) before this change and 44 MiB after; without it
  a 10k binder cap would be irresponsible on ordinary machines.
- Mismatch/type/head errors print through `pp_short` / `PpShort` (limit 2000
  chars + `...`, scalar-boundary truncation on both sides).

### Measured headroom (release, `/usr/bin/time -v` per process)

| Case | Rust | C# |
| --- | --- | --- |
| `(check 1000000 Nat)` | 0.00 s, 2.0 MB | 0.06 s, 30 MB |
| `(check 2000000 Nat)` | 0.00 s, 2.0 MB | 0.06 s, 30 MB |
| 9000 nested `lam`s (well-typed) | 0.06 s, 44 MB | 0.22 s, 64 MB |
| 9999 nested `lam`s (cap − 1) | 0.06 s, 49 MB | 0.27 s, 70 MB |
| over-cap literal / nesting | exit 1, instant | exit 1, instant |

(C# wall time is dominated by `dotnet` host startup; debug builds also pass:
2M literal instantly, 9999 nesting cleanly.) The millions script is committed
as `scripts/stress_limits.py` and is deliberately not in the default gates.
Two tiny reject fixtures pin the differential behavior byte-for-byte:
`tests/soundness/reject/nat-literal-too-large.mk` and
`tests/soundness/reject/huge-false-claim.mk`. Programmatic regression tests
live in `src/kernel_tests.rs` and `csharp/SelfTest.cs`; every deep-term test
runs on its own 256 MiB thread because the default test-thread stack is
2 MiB.

Verification completed: **32 Rust tests in debug and release, 69 C# self-tests
in debug and release, and 174 differential CLI cases (`check_ports.py --cases
64`) all passed**; `cargo clippy --all-targets -- -D warnings` clean;
`generate_arithmetic.py --check` current. `scripts/stress_limits.py` passes in
both ports.

Residuals: direct kernel-API callers can still build over-cap-depth terms
(surface caps cover only elaborated input) — deep-term API tests use
big-stack threads. Fuel exhaustion still reports as such for genuinely
expensive non-numeral conversion; only numeral false-claims were regraded to
`type mismatch`. Raw-syntax depth errors carry no `declaration N:` tag
(pre-existing file-level behavior, identical in both ports). `natRec` over a
huge `NatLit` target burns its fuel and rejects rather than hanging.
