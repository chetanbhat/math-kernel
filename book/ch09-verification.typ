#import "reading.typ": checkpoint, intuition, recap

= Verification, Omissions, and Exercises

#intuition[
Consider the distinction between these two expressions:

```lisp
(check (refl Nat zero) (Eq Nat zero zero))
```

Both endpoints are `zero`, so the checker accepts the proof.

Now consider:

```lisp
(check (refl Nat zero) (Eq Nat zero 1))
```

The checker rejects this term: the left endpoint is `zero`, but the right endpoint
is `1`. Because `zero` and `succ zero` are distinct constructors with no conversion
rule between them, `refl` cannot bridge them.

Testing boundary cases—predicting whether a term will be accepted or rejected before
running the checker—is an effective way to solidify an accurate mental model of the
typing and conversion rules.
]

#recap[
When a proof check fails:
1. Clarify the expected type or theorem.
2. Inspect the type synthesized by the term.
3. Determine whether definitional equality should equate the two types, and identify the governing reduction rule.
Most proof failures stem from a stuck recursor or an unexpanded definition.
]

Throughout this book, we constructed a minimal proof checker from the ground up:
we defined syntax trees, implemented nameless de Bruijn indexing and capture-avoiding
substitution, built a weak head normal form reduction engine, and verified
theorems ranging from propositional logic to Euclid's Fundamental Theorem of
Arithmetic.

A central question remains: *how do we verify the verifier itself?*

In conventional software, a bug may cause visual glitches or transient crashes. In
a proof checker, however, an unsoundness bug is catastrophic to the tool's core premise:
it can permit deriving a contradiction (such as certifying a proof of $0 = 1$ or `Empty`),
thereby rendering any theorem certified by the engine suspect.

This chapter covers:
1. Test architecture and negative testing.
2. Six concrete bugs discovered and eliminated during development.
3. A systematic proof debugging methodology.
4. Guided exercises for hands-on verification.
5. Deliberate omissions from the trusted kernel.
6. A reference glossary of core concepts.

== What the Repository Checks

The test suite in our repository does not just check that correct proofs pass;
it also verifies that *invalid claims are rejected*.

You can run the full suite from your repository root:

```sh
cargo test
```

The test runner exercises:
- *Unit tests:* Identity typing, beta reduction, unbound variable rejection,
  and ill-typed application checks.
- *Negative tests:* Deliberately invalid certificates—such as attempting to claim
  that 4 is prime (`tests/fixtures/prime-four.mk`), or claiming that the factors
  of 12 multiply to 13.
- *Full theorem runs:* Verifying `examples/logic.mk`, `examples/nat.mk`, and the
  163-step `examples/prime-factorization.mk`.

The C\# twin runs the identical selftest suite via `dotnet run --project csharp -- selftest`.
Running both implementations against the same suite of valid theorems and invalid
counterexamples ensures that no translation discrepancy exists between the two engines.

=== Six Bugs Caught During Kernel Development

Building a trusted kernel requires careful attention to edge cases.
Here are six bugs that were discovered and resolved during the development
and auditing of this codebase:

1. *Reversed Context Lookup:*
   An early version of context lookup searched entries from the outermost binder
   inward rather than from the innermost outward. In expressions with a single
   binder, the distinction was invisible. With multiple nested binders, the
   indices resolved to the wrong variables.
2. *Double-Shift Substitution:*
   As discussed in Chapter 3, substitution must lift an inserted argument by the
   current binding depth. An early draft incorrectly added an extra offset.
   Closed terms without free variables were unaffected, masking the bug until open
   terms were substituted under binders in `examples/logic.mk`.
3. *Phantom Binder in Sum Types:*
   When checking definitional equality between sum types (`Sum A B`), the conversion
   check mistakenly treated `Sum` like a dependent `Sigma` and introduced a binder
   when inspecting $B$. Because sums are not dependent, this extraneous binder shifted
   all subsequent variable indices by 1, corrupting lookups within sum branches.
4. *Global Name Collision:*
   In early prototypes, adding a definition to the global environment did not reject
   pre-existing names. A user could prove an innocuous theorem with `refl` and then
   redefine that name with type `Empty`. Both implementations now enforce strict
   uniqueness when declaring axioms and definitions.
5. *Universe Level Overflow:*
   What happens if a user writes `Type 18446744073709551615`?
   Incrementing the maximum 64-bit integer caused a debug panic in Rust and wrapped
   to `0` (`Prop`) in unchecked C\# arithmetic. Wrapping to `Prop` would improperly
   classify a large type universe as a proposition. Both engines now explicitly check
   for arithmetic overflow on universe levels.
6. *Sigma Universe Level Inconsistency:*
   If a dependent pair `Sigma (x : A) B` were typed at `Prop` when $A$ lived in a
   higher universe, data from $A$ could be packed into a proposition and extracted via
   `fst`, violating proof irrelevance. The kernel ensures that pair types reside at
   the maximum level of their components (`max(i, j)`).

These examples highlight an essential principle of formal systems: a collection of
passing proofs establishes expressiveness, but only rigorous negative testing confirms
soundness.

== A Systematic Debugging Routine

When developing a proof in `.mk` syntax and the checker reports an error, follow
this three-step diagnostic routine:

1. *State the Goal:* Write down the expected theorem in precise terms.
   For example: "I need to prove that `add zero n` equals `n`."
2. *Inspect the Inferred Type:* Examine the diagnostic.
   What type did the term actually synthesize?
   Did it produce `Eq Nat zero zero` or `Nat`?
3. *Check the Computational Bridge:*
   Determine whether the two sides should be definitionally equal:
   - If one side contains a function call on closed values (e.g. `add 2 3`), does the
     definition compute to the expected value?
   - If an expression contains an unresolved variable (e.g. `add zero n`), is the
     recursor stuck waiting on that variable? If so, definitional equality will not
     bridge the gap; an inductive proof via `natRec` is required.

When debugging unfamiliar expressions, construct a minimal reproduction in
`book-scratch.mk` to isolate the failing subexpression.

== Five Guided Exercises

Here are five exercises to test your understanding, progressing from simple variable
bindings to full inductive proofs:

=== Exercise 1: Variables Without Arithmetic
Write a function that accepts two natural numbers and returns the second argument.
Predict its type and the de Bruijn index of the returned variable.

*Answer:*
```lisp
(check (lam (x : Nat) (lam (y : Nat) y))
       (pi (x : Nat) (pi (y : Nat) Nat)))
```
From the innermost scope, `y` is the nearest binder (index 0).
The body elaborates to `Bound(0)`.

=== Exercise 2: Evidence vs Proposition
Check both `Eq Nat zero zero` and `(refl Nat zero)` against their respective types.

*Answer:*
```lisp
(check (Eq Nat zero zero) Prop)
(check (refl Nat zero) (Eq Nat zero zero))
```
`Eq Nat zero zero` is a *proposition*, classified by `Prop`.
`(refl Nat zero)` is *evidence*, typed by the equality proposition itself.
Checking `(refl Nat zero)` against `Prop` fails with a type mismatch.

=== Exercise 3: Case Analysis on a Sum
In Chapter 6, we introduced `sumRec`. Consider applying `sumRec` to `(inl (Sum Nat Nat) 2)`.
Predict the result of evaluation before running the kernel.

*Answer:*
Given the left branch `(lam (a : Nat) a)`, because the input is `inl 2`, `sumRec` selects
the left branch, evaluates the application, and yields `2`.

=== Exercise 4: Right Identity by Computation
After defining `add`, prove that for all $n$, $n + 0 = n$.

*Answer:*
```lisp
(check (lam (n : Nat) (refl Nat n))
       (pi (n : Nat) (Eq Nat (add n zero) n)))
```
Because addition is defined by recursion on its second argument, `add n zero` reduces
definitionally to `n`. `refl` discharges the proof immediately.

=== Exercise 5: Left Identity by Induction
Prove that for all $n$, $0 + n = n$.
As discussed in Chapters 8 and 9, `refl` alone cannot prove this because `add zero n`
is stuck on the variable $n$. The proof requires `natRec`.

*Outline:*
1. The motive is `(lam (n : Nat) (Eq Nat (add zero n) n))`.
2. The base case proves `0 + 0 = 0` using `(refl Nat zero)`.
3. The inductive step receives predecessor $p$ and induction hypothesis
   `ih : Eq Nat (add zero p) p`. It must produce `Eq Nat (succ (add zero p)) (succ p)`.
4. Use `eqRec` to substitute equals for equals along `ih`, applying `succ` to both sides.

Combining these components yields a complete, machine-checked proof of left identity.

== Deliberate Omissions

Our mini-kernel was designed around a central guideline:
*Keep every rule sufficiently concise that a single reader can audit the entire system.*

To meet that goal, several features common in larger proof assistants (such as Lean 4
or Coq) were intentionally omitted:
- *No user-defined inductive types:* The kernel provides primitive types (`Nat`, `Eq`,
  `Sigma`, `Sum`, `Unit`, `Empty`) rather than a general inductive family schema.
- *No implicit argument synthesis:* All parameters must be provided explicitly.
- *No tactic engine:* Proofs are written as explicit proof terms rather than synthesized
  by interactive tactics.
- *No universe polymorphism:* Universe levels are explicit numerical constants (`Sort(0)`,
  `Sort(1)`).
- *No eta conversion:* `f` and `lam x. f x` are not definitionally equal.

These omissions keep the implementation straightforward: there are no complex heuristics,
unification algorithms, or metaprogramming layers, allowing the core rules in
`src/kernel.rs` to remain compact and auditable.

== The Mini-Kernel Glossary

#table(
  columns: (auto, 1fr),
  [*Term*], [*Meaning in this system*],
  [Term], [An expression representing a value, a type, or a proof.],
  [Binder], [A syntactic construct (`lam`, `pi`, `let`) that introduces a local variable.],
  [Context ($Gamma$)], [The stack of local variables currently in scope with their types.],
  [Environment ($Delta$)], [The table of global definitions and axioms checked earlier.],
  [Dependent Type], [A type that can mention a runtime term (such as `Eq Nat n n`).],
  [Universe (`Sort`)], [A type that classifies types (`Prop = Sort 0`, `Type 0 = Sort 1`).],
  [Synthesis (`infer`)], [Computing the type that an expression naturally produces.],
  [Conversion (`defeq`)], [Checking whether two expressions compute to the same value.],
  [Motive], [A function describing what return type an eliminator produces for each case.],
  [Constructor], [A primitive that builds data or evidence (`succ`, `refl`, `pair`, `inl`).],
  [Eliminator], [A primitive that consumes data or evidence by case analysis (`natRec`, `eqRec`).],
  [Neutral Term], [An expression whose computation is stuck waiting for an unknown variable.],
  [Closed Term], [An expression that contains no free variables.],
)

#checkpoint[
If the type checker runs out of fuel while checking a theorem, does that mean
the theorem is false?

*Answer:* No. Running out of fuel means the checker exceeded its allocated
reduction budget before reaching normal form. The theorem is neither proved nor
disproved; the check was simply aborted.
]

Build this book at any time with:

```sh
typst compile book/book.typ book/mini-kernel.pdf
```

Sources: See `src/kernel_tests.rs`, `tests/soundness/`, `csharp/SelfTest.cs`,
and `examples/prime-factorization.mk`.
