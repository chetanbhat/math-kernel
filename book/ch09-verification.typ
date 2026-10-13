#import "reading.typ": checkpoint, intuition, recap

= Verification, Omissions, and Exercises

#intuition[
Try this mental habit right now with a pair of expressions.

First, look at the valid check:

```lisp
(check (refl Nat zero) (Eq Nat zero zero))
```

Predict what the kernel will do before you run it: "Accepted! Both endpoints
are `zero`."

Now change a single character:

```lisp
(check (refl Nat zero) (Eq Nat zero 1))
```

Predict again: "Rejected! The left endpoint is `zero`, but the right endpoint
is `1`. They have different constructors, and no permitted computation turns
zero into one."

That predict-then-run habit—testing the razor-thin boundary between what passes
and what fails—is how every single test in this chapter was discovered.
It is the fastest, most reliable way to build a flawless mental model of the
kernel.
]

#recap[
When a proof check fails, don't panic and start randomly editing parentheses.
Write down three simple lines:
1. What was the claimed theorem?
2. What type did my proof actually synthesize?
3. Should computation bridge the difference—yes or no, and by which rule?
Nine times out of ten, the entire bug reveals itself in line 3.
]

We have reached the summit of our journey.

Over the course of this book, we set out to build a program that can verify
mathematical truth. We parsed its language, untangled variable scoping, built
a reduction engine, and watched our kernel verify Euclid's Fundamental Theorem
of Arithmetic from first principles.

Now we must confront the most sobering question in computer science:

*How do we know we can actually trust the machine?*

If you write a compiler for a game engine and it has a bug, a pixel might flicker
or a character might clip through a wall. Annoying, but harmless.
If a proof kernel has a bug, however, the very foundations of truth collapse!
A buggy kernel could accept a flawed argument as valid, certifying that
$0 = 1$ and concluding that every mathematical falsehood is a proven fact.

In this final chapter, we will explore how we verify the verifier:
1. The test suite and the adversarial audit that hardened the code.
2. War stories: six subtle bugs that were caught and fixed.
3. A repeatable debugging routine for your own proofs.
4. Five guided exercises to test your newfound powers.
5. A comprehensive glossary of terms.

== What the Repository Checks

The test suite in our repository does not just check that correct proofs pass.
Much more importantly, it checks that *bogus proofs are aggressively rejected*!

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
Running both CLIs against the same suite of true and false theorems ensures that
no translation bug slipped into the port.

=== War Stories: Six Bugs Caught in the Wild

Building a trusted kernel is an exercise in extreme humility.
Here are six real bugs that were discovered and eliminated during the development
and auditing of this codebase:

1. *The Reversed Stack Bug:*
   An early version of context lookup searched `entries` from the front instead
   of from the back. For expressions with only one variable, it worked fine.
   The moment two nested binders appeared, it confused the outermost variable
   with the innermost one!
2. *The Double-Shift Substitution Bug:*
   In Chapter 3, we saw that substitution must lift an argument by the traversal
   depth. An earlier version shifted it a second time by an offset $j$.
   In simple closed examples like `add 1 1`, there were no free variables to shift,
   so the test suite passed with flying colors! It was only when open terms were
   passed under binders in `examples/logic.mk` that the bug finally exploded.
3. *The Phantom Binder in Sums:*
   When checking equality between sum types (`Sum A B`), the conversion check
   accidentally treated `Sum` like a dependent `Sigma` and introduced a binder
   when inspecting $B$. But sums are not dependent—they have no binder!
   This phantom binder shifted all local variables by 1, corrupting variable
   lookups inside sum branches.
4. *Global Name Poisoning:*
   In early prototypes, defining a global name did not check if the name already
   existed. An adversary could prove a theorem with `refl`, and then redefine
   the theorem's name as `Empty`. The old evidence would then appear to be a proof
   of `Empty` (a contradiction)! Both implementations now strictly reject
   duplicate names before insertion.
5. *Universe Arithmetic Overflow:*
   What happens if a user writes `Type 18446744073709551615`?
   Taking the successor of the maximum 64-bit integer caused a debug panic in Rust
   and silently wrapped around to `0` (`Prop`) in C\#! Wrapping to `Prop` would
   classify a huge data universe as a proposition. Both implementations now
   explicitly check for integer overflow and report a clean error.
6. *The Sigma Universe Leak:*
   If a dependent pair `Sigma (x : A) B` was allowed to live in `Prop` even when
   $A$ was a large data type, an adversary could pack an arbitrary value into
   a proposition and use `fst` to pull it back out! That violates proof irrelevance.
   The audit corrected the rule: pairs take the maximum universe level of their
   components (`i.max(j)`).

These war stories demonstrate a vital lesson: a growing suite of passing theorems
proves that your system is expressive; only a merciless suite of *failing*
counterexamples proves that your system is sound.

== A Repeatable Debugging Routine

When you write a proof in our `.mk` syntax and the checker reports an error,
don't start blindly changing parentheses!
Follow this battle-tested, three-step routine:

1. *Read the Claim:* State the expected theorem in plain English.
   For example: "I am trying to prove that `add zero n` equals `n`."
2. *Inspect the Inferred Type:* Look at the diagnostic.
   What type did your term *actually* synthesize?
   Did it synthesize `Eq Nat zero zero`? Or `Nat`?
3. *Check the Computational Bridge:*
   Ask yourself: *Should these two types be definitionally equal?*
   - If one side contains a function call on concrete numbers (like `add 2 3`),
     does the definition compute?
   - If one side contains an unknown variable (like `add zero n`), is the recursor
     stuck on that variable?
     If it is stuck, automatic reduction *cannot* save you! You need to write an
     inductive proof using `natRec`.

Whenever you are unsure, make a tiny experiment in `book-scratch.mk`.
Predict what rule should fire, run the file, and see if the compiler agrees.

== Five Guided Exercises

Here are five challenges to test your understanding, arranged from gentle warm-ups
to genuine proofs.
Try to solve each one in `book-scratch.mk` before peeking at the answer!

=== Exercise 1: Variables Without Arithmetic
Write a function that takes two natural numbers and returns the second one.
Predict its type and the de Bruijn index of its body.

*Answer:*
```lisp
(check (lam (x : Nat) (lam (y : Nat) y))
       (pi (x : Nat) (pi (y : Nat) Nat)))
```
Standing in the innermost body, `y` is the nearest binder (distance 0).
So the body is simply `Bound(0)`.

=== Exercise 2: Evidence vs Proposition
Check both `Eq Nat zero zero` and `(refl Nat zero)` against their respective types.

*Answer:*
```lisp
(check (Eq Nat zero zero) Prop)
(check (refl Nat zero) (Eq Nat zero zero))
```
`Eq Nat zero zero` is a *claim*, so its type is `Prop`.
`(refl Nat zero)` is *evidence*, so its type is that specific claim!
Checking `(refl Nat zero)` directly against `Prop` fails immediately.

=== Exercise 3: Case Analysis on a Sum
In Chapter 5b, we used `sumRec` on an `inr` value.
Change the input to `(inl (Sum Nat Nat) 2)`. Predict the output before running it!

*Answer:*
The left branch returns its argument unchanged: `(lam (a : Nat) a)`.
Because the input is `inl 2`, `sumRec` selects the left branch and evaluates
directly to `2`!

=== Exercise 4: Right Identity by Computation
After defining `add`, prove that for all $n$, $n + 0 = n$.

*Answer:*
```lisp
(check (lam (n : Nat) (refl Nat n))
       (pi (n : Nat) (Eq Nat (add n zero) n)))
```
Because addition recurses on its second argument, `add n zero` evaluates directly
to `n` by computation. `refl` handles the entire proof!

=== Exercise 5: Left Identity by Induction
Prove that for all $n$, $0 + n = n$.
As we learned in Chapter 7, `refl` alone cannot prove this because `add zero n`
gets stuck on the variable $n$. You must use `natRec`!

*Step-by-step recipe:*
1. The motive is `(lam (n : Nat) (Eq Nat (add zero n) n))`.
2. The base case proves `0 + 0 = 0`: use `(refl Nat zero)`.
3. The step receives predecessor $p$ and induction hypothesis `ih : Eq Nat (add zero p) p`.
   You need to produce `Eq Nat (succ (add zero p)) (succ p)`.
4. Use `eqRec` to transport equality along `ih`, applying `succ` to both sides!

Combining these pieces yields a complete, certified proof of left identity
for all natural numbers.

== What This Kernel Leaves Out (And Why That's Good!)

Our mini-kernel was designed with a single, overriding philosophy:
*Make every rule small enough that a single human being can understand the whole system.*

To keep that promise, we deliberately omitted many features that full-blown
systems like Lean 4 or Coq include:
- *No user-defined inductive types:* We have built-in `Nat`, `Eq`, `Sigma`, `Sum`,
  `Unit`, and `Empty`. We don't have a general schema for arbitrary recursive datatypes.
- *No implicit argument synthesis:* You must write every argument explicitly.
- *No tactic engine:* There is no `simp`, `ring`, or `omega`.
- *No universe polymorphism:* Universe levels are concrete integers (`Sort(0)`,
  `Sort(1)`).
- *No eta conversion:* `f` and `lam x. f x` are not definitionally equal.

These omissions are not shortcomings; they are virtues!
Because there are no complex heuristics or hidden unification algorithms, you
can trace every single decision made by the type checker straight down to a
dozens-of-lines function in `src/kernel.rs`.

== The Mini-Kernel Glossary

Keep this glossary handy whenever you need a quick refresher:

#table(
  columns: (auto, 1fr),
  [*Term*], [*What it means in this book*],
  [Term], [An expression representing a value, a type, or a proof.],
  [Binder], [A syntactic construct (`lam`, `pi`, `let`) that introduces a local variable.],
  [Context ($Gamma$)], [The stack of local variables currently in scope with their types.],
  [Environment ($Delta$)], [The table of global definitions and axioms checked earlier.],
  [Dependent Type], [A type that can mention a runtime term (such as `Eq Nat n n`).],
  [Universe (`Sort`)], [A type that classifies types (`Prop = Sort 0`, `Type 0 = Sort 1`).],
  [Synthesis (`infer`)], [Computing what type an expression naturally produces.],
  [Conversion (`defeq`)], [Checking whether two expressions compute to the same value.],
  [Motive], [A function describing what return type an eliminator should produce for each case.],
  [Constructor], [A primitive that builds data or evidence (`succ`, `refl`, `pair`, `inl`).],
  [Eliminator], [A primitive that consumes data or evidence by case analysis (`natRec`, `eqRec`).],
  [Neutral Term], [An expression whose computation is stuck waiting for an unknown variable.],
  [Closed Term], [An expression that contains no references to missing outside variables.],
)

#checkpoint[
If the type checker runs out of fuel while checking a theorem, does that mean
your theorem has been disproved?

*Answer:* Absolutely not! Running out of fuel simply means the checker exceeded
its allocated computational budget before finishing. The theorem is neither
accepted nor rejected as false; the check simply timed out.
]

Build this complete book at any time with:

```sh
typst compile book/book.typ book/mini-kernel.pdf
```

Sources: Check out `src/kernel_tests.rs`, `tests/soundness/`, `csharp/SelfTest.cs`,
and `examples/prime-factorization.mk`.
