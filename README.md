# mini-kernel

A clean-room minimal dependent-type kernel in the spirit of Lean's trusted
core, written from scratch in Rust (plus a matching C# port in
[`csharp`](csharp)). No Lean source was copied or referenced.

## The idea in one paragraph

Most mathematics can be represented in a tiny core: dependent function
types, one impredicative universe of propositions (`Prop`), a predicative
hierarchy of data universes (`Type 0, Type 1, ...`), and a handful of
datatypes with dependent eliminators (`Nat`, `Eq`, `Empty`, `Unit`,
`Sigma`, `Sum`). Everything a full proof assistant does — tactics,
typeclasses, notation, Mathlib — elaborates down to terms in that core,
and a small *trusted kernel* checks them. This repository is that kernel,
plus the thinnest possible surface syntax to write terms in, plus proofs
that it works. Proving a proposition means writing a term whose type is
that proposition; checking a proof means type-checking the term.

## Build and run

```sh
cargo build
./target/debug/mini-kernel examples/logic.mk
./target/debug/mini-kernel examples/nat.mk
./target/debug/mini-kernel examples/prime-factorization.mk
cargo test
```

The CLI prints one `ok` line per declaration and exits non-zero on the
first failure, with the error on stderr. Exit 0 = checked, 1 = proof
failure, 2 = usage/IO error.

A C# port lives in [`csharp`](csharp) (`net8.0`, no external packages)
and checks the same `examples/*.mk` files with byte-identical output;
see [`csharp/README.md`](csharp/README.md).

[The Mini-Kernel Book (PDF)](book/mini-kernel.pdf) derives every rule
step by step in prose, Rust, and C#. To rebuild the book from its
[Typst source](book/book.typ), run `typst compile book/book.typ book/mini-kernel.pdf`.

The book starts with ordinary functions and builds up to proofs, with
worked computation traces, answered checkpoints, and guided exercises.
Its preface gives a first-reading route through the examples and a second
route through the implementation details.

The chapter on prime factorization develops the **fundamental theorem of
arithmetic**: every natural greater than one has a prime factorization,
and every other prime factorization has the same multiplicities. The
complete proof is checked by this kernel in
[`examples/prime-factorization.mk`](examples/prime-factorization.mk), with
no axiom declarations or Lean/Mathlib dependency. Its
[arithmetic library](arithmetic/README.md) builds strong induction,
division, Bézout certificates, Euclid's lemma, and both halves of the
theorem. Concrete certificates cover primes 2, 3 and 5, factorizations
of 12 and 60, and reordered factors.

The next theorem targets and their prerequisites are tracked in
[`THEOREM_ROADMAP.md`](THEOREM_ROADMAP.md). The first shared foundation is
finite indices: `Fin n` is represented by a natural number and proof that it
is below `n`, checked in both kernels in
[`examples/finite-indices.mk`](examples/finite-indices.mk).

## Architecture: three judgments

```
.mk file ──▶ Syntax.elaborate_source ──▶ Env ──▶ Typer.Check ──▶ ok / error
   names         names → de Bruijn        globals    infer + defeq
```

The code implements three classic type-theory judgments:

- `infer(env, ctx, t)` — *synthesis*: compute the type of `t`.
- `check(env, ctx, t, expected)` — *checking*: synthesize and compare up
  to definitional equality. Every declaration body ends here.
- `defeq(env, ctx, a, b)` — *conversion*: normalize both sides with
  `whnf` (beta/delta/zeta/iota), then compare structurally under binders.

`Env` is the global environment (axioms + defs, append-only, unique names,
no forward references). Reusing a global name is rejected so earlier
proofs keep the meaning they had when checked. Environment insertion itself
validates each declaration, and public checking validates the claimed type
before conversion. `Ctx` is the local context
(types, plus values for `let`).
Bound variables are nameless de Bruijn indices (`Bound(0)` = innermost
binder); the names in the source are resolved to indices once, at
elaboration, and the kernel never sees them again.

## File tour

- [`src/kernel.rs`](src/kernel.rs) — the trusted core. Start with its
  module docs (theory, judgments, de Bruijn tutorial, fuel), then
  `map_vars`/`subst_top`, `whnf` (rule table), `defeq`, and `infer` arm by arm.
- [`src/syntax.rs`](src/syntax.rs) — name-to-index elaborator. Its module
  docs explain why some terms need type annotations (`pair` needs its
  `Sigma`, `inl` its `Sum`).
- [`src/ts_syntax.rs`](src/ts_syntax.rs) — the source frontend: lexer,
  parser, and canonical renderer. It desugars to the `RawTerm` AST the
  elaborator consumes; the grammar lives in
  [`TYPESCRIPT_SYNTAX.md`](TYPESCRIPT_SYNTAX.md).
  `mini-kernel --to-ts <file.mk>` prints the canonical rendering.
- [`src/main.rs`](src/main.rs) — CLI front end and exit codes.
- [`examples/logic.mk`](examples/logic.mk) — connectives from scratch,
  equality symmetry via path induction (in the TypeScript syntax).
- [`examples/logic-sugar.mk`](examples/logic-sugar.mk) — `Prop.*` proposition
  notation elaborated to existing core types (`Pi`, `Sigma`, `Sum`, `Empty`).
- [`examples/nat.mk`](examples/nat.mk) — addition by recursion, with
  `1 + 1 = 2` proved by computation (`rfl` after reduction), plus checked
  `intro`, Nat induction and cases, reflexivity, equality symmetry, and
  transitivity and equality `calc` chains, relational `calc` chains using an
  explicit transitivity theorem, bounded `(omega)` composition of Nat order
  facts, closed numeric gaps, reflexivity, zero/additive lower bounds,
  successor monotonicity, and
  common-addend cancellation, componentwise addition and multiplication with
  closed numeric component gaps, and
  addition/multiplication monotonicity (including
  equality from two order bounds),
  and bounded `(norm_num)` certificates for
  closed Nat equality, order, and quotient-based divisibility goals over
  addition, multiplication, exponentiation, and truncated subtraction. These tactics construct ordinary proof
  terms that the kernel checks. The checked `strongInduction` theorems cover
  proposition and `Type 0` motives; `(strong_induction STEP)` selects by the
  motive's sort and checks the all-smaller-numbers premise. It also covers
  local proof facts with `have`, constructive
  `(by_cases P DECIDER LEFT RIGHT)` over explicit `Sum P (P -> Empty)` decisions,
  and `(by_contra NAME DECIDER PROOF)` with a checked refutation. Bounded
  `(auto)` introduces Pi goals, tries Sum/Or branches, And/Sigma components,
  and Unit; it searches local facts and earlier theorems, with every
  candidate. The proof language also supports left- and right-side
  equality rewriting inside application and lambda
  endpoints, multi-step `rw` and `rw-rhs` chains by explicit typed steps or
  local equality names, a local-equality `simp` chain that closes through
  checked reflexivity, contradiction, or bounded `auto` search, conjunction split, disjunction introduction, Sum,
  bounded `(ring)` certificates for Nat polynomial identities, Unit, Empty,
  local equality cases, dependent elimination of local Nat, Unit,
  and Sum facts, and dependent induction on a local Nat with its IH. Local
  equality cases lower to `EqRec`; use `casesEq` when the goal overlaps a
  datatype case form. These lower to the corresponding checked recursors. It also proves the general
  successor-addition lemma,
  commutativity, and associativity of addition by induction, theorem
  application, congruence, and equality transitivity. It defines multiplication
  by recursion and checks its left and right one identities plus its successor
  equation by definitional equality. It also proves multiplication commutative
  and both distributive laws by induction and checked theorem composition,
  using addition associativity, commutativity, and congruence. It proves
  multiplication associativity from the induction hypothesis and
  distributivity. It defines exponentiation recursively and proves the
  exponent addition law by induction using multiplication associativity and
  commutativity. It also proves the power of a power law using multiplication's
  successor equation and the exponent addition law, with the zero and one
  power identities checked by induction and theorem application. It proves
  the power of a product law by rearranging factors with checked associativity
  and commutativity. It encodes natural `<=` as a witness-carrying Sigma
  relation and proves reflexivity, additive introduction, transitivity,
  addition monotonicity, and multiplication monotonicity in both arguments
  using `obtain`, `have`, and `calc`. It also defines strict order from the
  witness relation and checks successor strictness plus the mixed and strict
  transitivity laws, and proves that adding a common right summand preserves
  strict order.
  It proves `0 + n = n` and exercises nested binder lifting in induction and
  cases expansions.
- [`arithmetic/README.md`](arithmetic/README.md) — the proof map and
  regeneration instructions for the complete prime-factorization example.
- [`scripts/generate_arithmetic.py`](scripts/generate_arithmetic.py) — an
  untrusted helper that constructs explicit proof terms; both kernels
  check its generated output. Run with `--check` to detect stale files.

## Worked trace: how `1 + 1 = 2` checks

The claim is `(refl Nat (app (app add one) one)) : Eq Nat (app (app add
one) one) two`. The checker synthesizes the proof's type, `Eq Nat X X`
with `X = app (app add one) one`, and must show it definitionally equal
to `Eq Nat X two` — i.e. show `X ≡ two`:

1. `add` is a `def`, so delta unfolds it to its `lam`-body.
2. Two beta steps substitute `one` for `m` and `n`, leaving
   `natRec (lam (_ : Nat) Nat) one step one`.
3. Iota fires twice: `natRec` on `succ p` becomes `step p (rec p)`,
   and `step` beta-reduces to `succ (rec p)`; on `zero` it is the base.
   Result: `succ (succ zero)` — that is `two`.
4. Both sides now read `Eq Nat two two`: structurally equal, `refl`
   is accepted.

Every other proof in `examples/` is the same loop — synthesize, reduce,
compare — with different redexes.

## Deliberate omissions

Universe polymorphism, general (user-declared) inductives, quotient types,
proof irrelevance, eta conversion, coercions, general unification, implicits, nested
tactic blocks, and induction over datatypes beyond `Nat`. Builtins are fully
applied; there is no partial application of recursors. The top-level Nat
induction form and local Nat induction both lower to `natRec`, which the kernel
checks. Dependent `cases` on local Nat, Unit, Sum, and equality facts likewise
use existing checked recursors. Each omission is fenced in code comments where it would otherwise be
a silent hole — notably the missing eta in `defeq`.

## Bugs this project has already caught

Documented in place so they stay caught: context entries were once
indexed from the front (wrong variable past one binder;
`nested_binder_lookup`), and substitution once applied a spurious extra
shift at the replacement site (invisible at depth 0, corrupts open terms
under binders; `eqSymm`). If you touch `shift`, `subst_top`, or contexts,
run `cargo test` — those tests exist for exactly that moment. The larger
arithmetic proof also caught sum conversion introducing a nonexistent
binder, which could confuse local aliases; `sum_conversion_preserves_local_scope`
now checks both acceptance and rejection in that situation.

An adversarial audit caught global redefinitions changing earlier proof
types, and universe successors overflowing the machine integer range.
Both implementations now reject duplicate names at environment insertion
and return an error when universe arithmetic would overflow. Regressions
cover mixed axiom/definition collisions, preservation of the original
declaration, valid local shadowing, and universe boundaries in both the
kernel and the surface syntax.

A subsequent review corrected `Sigma`'s universe rule: pairs use the maximum
component level, since `fst` can expose the witness. Witness-bearing arithmetic
certificates now live in `Type 0`; the full theorem still checks in both ports.
It also closed unchecked declaration insertion and malformed claimed types,
rejected discarded unary arguments, and hardened variable-index bounds.
See [the audit notes](AUDIT.md) for reproductions, scope, and verification.

The latest pass made C# declaration insertion atomic across threads and
replaced both kernels' duplicate variable traversals with one scope-aware walk.
Substitution now removes its binder directly, with checked index arithmetic;
dead conversion cases and a redundant universe branch are gone. Tests live in
[`src/kernel_tests.rs`](src/kernel_tests.rs) and
[`csharp/SelfTest.cs`](csharp/SelfTest.cs), including shared constructor-wide
scope checks against independently resolved names.

The shared adversarial corpus and generated computation checks can be compared
across both CLIs with:

```sh
cargo build --release
~/.dotnet/dotnet build csharp -c Release
python3 scripts/check_ports.py
```

The implementation rules and current trust boundary are recorded in
[`KERNEL_SPEC.md`](KERNEL_SPEC.md). An independent Lean 4 metatheory project
starts in [`metatheory`](metatheory/README.md), with the remaining formal
obligations called out explicitly.


Independent Lean metatheory: [`metatheory/README.md`](metatheory/README.md) and [`KERNEL_SPEC.md`](KERNEL_SPEC.md) describe the current trust boundary and roadmap.
