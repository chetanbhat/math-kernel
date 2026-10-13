#import "reading.typ": checkpoint, intuition, recap

= Verification, omissions, exercises

#intuition[
Try the habit this chapter teaches, right now, on one pair. Good
version: `(check (refl Nat zero) (Eq Nat zero zero))` — predict
"accepted," because both sides are literally the same. Now change
one digit: `(check (refl Nat zero) (Eq Nat zero 1))` — predict
"rejected," because `zero` and `1` have different shapes and no
computation turns one into the other. Run both and see. That
predict-then-run loop, applied to one small change at a time, is how
every test in this chapter was found, and it is the fastest way to
learn where each rule's edge is. The exercises below ask you to do
exactly this, with the answers hidden until you have predicted.
]

A useful way to learn a checker is to predict both an accepted input
and a nearby rejected one. Acceptance tells you which rule applies;
rejection helps reveal the rule's boundary. This chapter gives you a
small routine for exploring without losing track of the claim.

== What the repository checks

The Rust unit tests cover identity typing, beta conversion, ill-typed
application, rejection of an unbound variable, reflexivity acceptance
and rejection, and the `nested_binder_lookup` regression. Syntax tests
cover rejected checks, unknown constants, and natural-number literals.
The `examples_pass` test checks all three maintained example files,
including the complete prime-factorization theorem and its supporting
library. Additional tests reject the composite-prime certificate for
four and the wrong product thirteen for the factors of twelve.

Run them from the repository root:

```sh
cargo test
```

The C\# selftest mirrors these cases. Comparing the two CLIs on shared
inputs adds a check that the translation preserves observable behavior.
These are concrete tests of implementations, not a mathematical proof
that every possible input is handled correctly.

Two historical errors are particularly instructive. Looking up context
entries from the front confused the first variable with the innermost
one. Shifting a substitution replacement twice corrupted references in
open terms under binders. Both can be invisible in very small closed
examples; deeper, dependent examples made them visible.

The prime-factorization library exposed a third error: Rust conversion
treated `Sum` like a dependent `Sigma` and introduced a binder when
comparing its right component. A sum has no binder, so this changed
the meaning of local references. The regression checks that local
aliases unfold in the correct scope and that distinct summands remain
distinct. The C\# implementation already compared sums in their original
scope; both implementations now run this regression.

An adversarial audit found two further gaps. Reusing a global name could
change the type of an earlier proof: a proposition with reflexivity
evidence could be redefined as `Empty`, and the old evidence would then
appear to prove `Empty`. Both environments now reject duplicate names
before insertion, including collisions between axioms and definitions.
The original declaration remains intact after a rejected insertion.

Universe levels also needed checked arithmetic. The successor of the
largest machine level previously panicked in Rust's debug build and
wrapped to `Prop` in C\#. Both implementations now report universe
overflow as an error, including when expanding surface `Type` notation.
Boundary regressions check that representable successors still work.

The next audit corrected the universe rule for `Sigma`. Giving a pair
the impredicative rule for functions allowed a higher-universe witness
to be packed into `Prop` and then recovered by `fst`. Pairs now take the
maximum component level. The arithmetic certificates were updated to
place computational witnesses in `Type 0`, and the full theorem still checks.

The public checker also validates the claimed type before conversion.
Otherwise, `(check zero (let (x : Nat := star) Nat))` would pass because
reduction erased the invalid let value. Environment insertion now performs
its own validation, and malformed unary syntax cannot discard arguments.
The shared fixtures in `tests/soundness` challenge these boundaries and
the premises of each eliminator. `scripts/check_ports.py` compares both
CLIs on those fixtures and on generated true and false computation claims.

These examples distinguish a growing test suite from a proof of the
checker's soundness. Valid proofs exercise many paths; deliberately
invalid inputs are needed to challenge the rejection paths too.

#recap[
When a check fails, write three short lines before touching the
proof: (1) claimed type, (2) type the term actually made, (3) "should
computation bridge them — yes or no, and by which rule?" Most
failures are visible in line 3 alone.
]

== A repeatable debugging routine

When a check fails, first write down the claimed type in words. Then
ask what type the term should infer. Use the error's inferred and
expected types to locate the difference. Finally ask whether that
difference should disappear by computation.

For example, `(refl Nat zero)` infers `Eq Nat zero zero`. Against
`Eq Nat zero 1`, the disagreement is in the second endpoint. Zero and
one have different constructor heads, so no permitted reduction repairs
it. Against `Eq Nat zero (idNat zero)`, delta and beta *do* repair it.

If the term uses a recursor, identify its target. A variable target
can block computation, even when every component is well typed. If the
error mentions a motive, check its binder domains and requested base
case before looking at the step's implementation.

Make experiments in `book-scratch.mk`, keeping the maintained examples
as a reference. A failed experiment is useful when you predicted which
rule would refuse it.

== Guided exercises

1. *Binding, without arithmetic.* Write a two-input function on `Nat`
   returning the second input. Predict the body index and its type.

   *Hint:* the second input is the nearest binder.

   *Answer:* `(lam (x : Nat) (lam (y : Nat) y))` has type
   `(pi (x : Nat) (pi (y : Nat) Nat))`; its body is `Bound(0)`.

2. *Evidence versus proposition.* Check both `Eq Nat zero zero`
   and `(refl Nat zero)` against their correct types.

   *Answer:* `(check (Eq Nat zero zero) Prop)` and
   `(check (refl Nat zero) (Eq Nat zero zero))`. Checking the proof
   itself against `Prop` fails: its type is the particular equality.

3. *Choose a sum branch.* Change `inr` to `inl` in the `sumRec`
   example from the pair-and-sum chapter. Predict the result before
   running it. Then use `refl` to check the predicted value.

   *Hint:* the left branch returns its input; the right branch applies
   `succ`. For input two, the results are two and three respectively.

4. *Right identity by computation.* After the `add` definition, prove
   `(pi (n : Nat) (Eq Nat (add n zero) n))`.

   *Answer:* use `(lam (n : Nat) (refl Nat n))`. The recursion target
   is zero, so the inferred and expected types agree by computation.

5. *Left identity by induction.* Prove
   `(pi (n : Nat) (Eq Nat (add zero n) n))`. A concrete numeral is
   easy; the exercise is to prove it uniformly for a variable.

   *First step:* use motive
   `(lam (n : Nat) (Eq Nat (add zero n) n))` and base
   `(refl Nat zero)`.

   *Step goal:* from `ih : Eq Nat (add zero p) p`, produce
   `Eq Nat (succ (add zero p)) (succ p)`. You need to turn equality
   evidence into equality after applying `succ`.

   *Hint:* derive successor congruence with `eqRec`. For fixed `a`,
   use motive `m b e = Eq Nat (succ a) (succ b)` and reflexive case
   `refl Nat (succ a)`. Apply that function to `ih` in the induction
   step. Computation then aligns the goal with the definition of `add`.

The last exercise combines three already familiar pieces: a motive,
a base case, and equality elimination in the step. Return to the
symmetry proof to see how to assemble the `eqRec` arguments.

== What this kernel leaves out

The implementation fixes its universe levels and its menu of datatypes.
It does not support universe polymorphism, user-declared inductives,
quotient types, eta conversion, coercions, or elaboration with unification
and implicit arguments. Built-in recursors are fully applied.

These omissions explain why examples spell out annotations and motives
that a larger proof assistant might infer. You can study a complete
checking path here without also studying all of those convenience and
extension mechanisms.

After the guided exercises, useful implementation projects are adding
eta conversion with suitable tests, or translating one rule to a third
language and comparing accepted and rejected inputs. Keep a small
example that exposes each new rule rather than relying solely on a
large end-to-end proof.

== A short glossary to come back to

#table(
  columns: (auto, 1fr),
  [*Word*], [*Meaning in this book*],
  [Term], [An expression representing a value, type, or proof.],
  [Binder], [A form that introduces a local variable for its body.],
  [Context], [The local variables currently in scope, with types and optional values.],
  [Environment], [Global declarations checked or assumed earlier.],
  [Dependent type], [A type that can mention a term, such as `Eq Nat n n`.],
  [Universe], [A type classifying types: `Prop`, `Type 0`, and higher levels.],
  [Synthesis], [Computing a term's type; `infer`.],
  [Conversion], [Comparing terms up to the supported computations; `defeq`.],
  [Motive], [The requested result type as a function of an eliminator's target.],
  [Constructor], [A way to build a value or evidence, such as `succ` or `refl`.],
  [Eliminator], [A rule for using such values or evidence by their cases.],
  [Neutral term], [A computation blocked on an unknown variable or opaque constant.],
  [Open term], [A term referring to variables supplied by an outside context.],
)

#checkpoint[
Does a fuel-exhaustion error mean a proposition is false?

*Answer:* no. It means checking did not finish within its work budget.
No proof has been accepted by that failed check.
]

Build this book from the repository root with:

```sh
typst compile book/book.typ book/mini-kernel.pdf
```

Sources: `src/kernel_tests.rs` and the test module in `src/syntax.rs`;
`SelfTest` in `csharp/SelfTest.cs`; `examples/logic.mk` and
`examples/nat.mk`.
