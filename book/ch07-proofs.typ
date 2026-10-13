#import "reading.typ": checkpoint, intuition, recap

= Proofs, Traced

#intuition[
Keep these two simple questions in your pocket for every single proof in this
chapter:

1. *Question 1:* What type does the evidence term actually produce?
   For example, `(refl Nat (add 1 1))` always produces an equality where both
   endpoints are identical: `Eq Nat (add 1 1) (add 1 1)`.
2. *Question 2:* Does that type compute to the theorem we claimed?
   Our claimed theorem was `Eq Nat (add 1 1) 2`.
   The left sides already match (`add 1 1`).
   Does the right side `add 1 1` compute to `2`?
   Yes! Delta unfolds `add`, beta plugs in the arguments, and iota steps the
   recursor. They compute to the same number.

Two questions, and the proof is accepted!
Whenever a long proof in this chapter starts to feel overwhelming, take a breath,
point at the term in front of you, and ask those two questions out loud.
]

Now the fun really begins.

Over the last few chapters, we have carefully machined all the gears of our engine:
we parsed syntax, tamed variable scoping with de Bruijn indices, implemented
computation with weak head normal form, and wired up the typing rules.

Now it is time to put real mathematics through the machine and watch the kernel
verify proofs!

If you have ever looked at raw proof terms in a theorem prover, your first reaction
might have been a sharp gasp. Long chains of nested constructors can look like
impenetrable walls of parentheses.

Don't let them fool you! A proof term is just a program, and verifying it is just
running that program through the type checker. In this chapter, we will walk
through four classic proofs—from basic logical implication all the way to inductive
arithmetic and the symmetry of equality.

== Warm-Up: A Proof that Returns Its Assumption

Let's begin with our old friend `idProp` from `examples/logic.mk`:

```lisp
(def idProp (pi (p : Prop) (pi (h : p) p))
  (lam (p : Prop) (lam (h : p) h)))
```

Let's trace what the type checker does when this definition lands on its desk:

1. The outer lambda introduces a proposition `p : Prop`. The checker pushes `p`
   onto the context stack.
2. The inner lambda introduces a hypothesis `h : p`. The checker pushes `h` onto
   the context stack.
3. The body is simply `h`. The checker looks up `h` in the context stack. It finds
   `h`, checks its shifted type, and synthesizes `p`!
4. The checker wraps `p` in the two surrounding binders, producing:
   `(pi (p : Prop) (pi (h : p) p))`.

That synthesized type matches the claimed type byte for byte!

Notice what just happened: we proved that *any* proposition implies itself,
without knowing what $p$ is! We didn't inspect $p$, we didn't check whether $p$
was true or false, and we didn't search for a proof. We simply wrote a function
that passes evidence through unchanged.

== Defining Addition: Read the Code Before the Proof

Before we can prove that $1 + 1 = 2$, we have to teach our kernel what addition
actually means!

In `examples/nat.mk`, addition is defined by recursion on its *second* argument:

```lisp
(def add (pi (m : Nat) (pi (n : Nat) Nat))
  (lam (m : Nat)
    (lam (n : Nat)
      (natRec (lam (_ : Nat) Nat)
              m
              (lam (p : Nat) (lam (r : Nat) (succ r)))
              n))))
```

Let's look at the four parts of that `natRec` call:
- *Target:* `n` (the second argument). We are recursing on `n`.
- *Motive:* `(lam (_ : Nat) Nat)`. The result is always a `Nat`.
- *Base Case:* `m`. When `n` is `zero`, the answer is simply `m`!
- *Step:* When `n` is `(succ p)`, take the recursive result `r` and return `(succ r)`.

In plain mathematical notation, this definition gives us two fundamental equations:

```text
add m zero     computes directly to m
add m (succ p) computes directly to succ (add m p)
```

Take a close look at those two equations! Notice how the second argument controls
everything. That asymmetry is about to cause a wonderful puzzle in just a few
pages!

#recap[
`refl` alone proves a goal whenever both sides compute to the exact same term.
`add 1 1` and `2` do. But `add zero n` (for an unknown variable $n$) and $n$ do not!
That is why some theorems are proved by simple computation, while others require
genuine induction.
]

== Proving 1 + 1 = 2 by Pure Computation

Now let's check that one plus one really equals two:

```lisp
(check (refl Nat (add 1 1)) (Eq Nat (add 1 1) 2))
```

Let's watch the kernel check this line, step by step:

1. *Infer the evidence type:*
   The term is `(refl Nat (add 1 1))`.
   By the rule for `refl`, it synthesizes:
   `Eq Nat (add 1 1) (add 1 1)`.
2. *Compare with the claimed type:*
   The claimed type is:
   `Eq Nat (add 1 1) 2`.
   The left endpoints already match (`add 1 1`).
   So the only question left for `defeq` is:
   *Does `add 1 1` evaluate to `2`?*

Now watch the reduction engine fire its gears:

```text
add 1 1
  --> [delta]   unfold the definition of add
  --> [2 betas] plug in m = 1 and n = 1
                = natRec motive 1 step (succ zero)
  --> [iota]    target is (succ zero), so fire the step rule!
                = step zero (natRec motive 1 step zero)
  --> [beta]    step body adds a successor to the recursive call:
                = succ (natRec motive 1 step zero)
  --> [iota]    target is now zero, so fire the base case!
                = succ 1
  --> [expand]  succ (succ zero)
  =   2
```

Both sides compute to `2`! `defeq` returns `true`, and the kernel prints a
satisfying `ok`.

Notice what we *didn't* have to do: we didn't write an inductive proof, we didn't
cite Peano axioms, and we didn't ask an external solver.
The proof was simply `refl`—a rubber stamp saying: "These two things evaluate
to the same number!"

== The Tale of Two Zeros: Why n + 0 is Trivial but 0 + n is Hard!

Here is one of the most delightful "aha!" moments in all of computer-assisted
mathematics.

Suppose you want to prove that adding zero leaves a number unchanged.
There are two ways to state this:
- *Right identity:* For all $n$, $n + 0 = n$.
- *Left identity:* For all $n$, $0 + n = n$.

In grade school, you learned that addition is commutative, so these two statements
feel completely identical.
In our proof assistant, one of them is completely trivial, and the other requires
a full mathematical proof!

Let's see why:

=== Proving Right Identity: Just Refl!

Look at what happens when you compute `add n zero` for an unknown variable `n`:

```text
add n zero
```

The second argument is literally `zero`!
Looking back at our definition of `add`, what happens when the second argument
is `zero`?
The base case fires immediately! `add m zero` evaluates directly to `m`.
So `add n zero` computes directly to `n`!

Because the computation finishes even when $n$ is an unknown variable, we can
prove right identity for *all* numbers with a simple lambda and `refl`:

```lisp
(check
  (lam (n : Nat) (refl Nat n))
  (pi (n : Nat) (Eq Nat (add n zero) n)))
```

The kernel checks it in a millisecond. No induction required!

=== The Dilemma of Left Identity: Stuck on a Variable!

Now look at what happens when you try to compute `add zero n`:

```text
add zero n
```

The first argument is `zero`, but the *second* argument is `n`—an unknown variable!
Can `natRec` fire its base case? No, because $n$ might not be zero.
Can it fire its step case? No, because $n$ might be zero!

The computation is completely stuck! `add zero n` is a *neutral term*.
It cannot compute to `n` because the machine has no idea what shape $n$ has.

Therefore, you *cannot* prove `0 + n = n` with `refl`!
If you try writing `(lam (n : Nat) (refl Nat n))`, the type checker will reject
it immediately, complaining that `add zero n` does not equal `n`.

To prove left identity for all $n$, you cannot rely on automatic computation.
You must write a genuine proof by *mathematical induction* using `natRec`!
You must show that it holds when $n = 0$, and show that if it holds for $p$,
it also holds for $p + 1$.

*(Exercise 5 in Chapter 9 walks you through writing that exact inductive proof!)*

== The Anatomy of Symmetry: Constructing eqSymm

Now let's examine one of the most famous proofs in type theory: *symmetry of
equality*.
If we know that $x = y$, how do we prove that $y = x$?

Recall `eqRec` from Chapter 5b:

```text
eqRec A a m h x e
```

Here is the complete, runnable definition of symmetry from `examples/logic.mk`:

```lisp
(def eqSymm
  (pi (A : (Type 0))
    (pi (x : A) (pi (y : A)
      (pi (e : (Eq A x y)) (Eq A y x)))))
  (lam (A : (Type 0))
    (lam (x : A) (lam (y : A)
      (lam (e : (Eq A x y))
        (eqRec A x
          (lam (z : A)
            (lam (q : (Eq A x z)) (Eq A z x)))
          (refl A x)
          y e))))))
```

Look at how beautifully structured that `eqRec` call is! Let's read its six
arguments like a checklist:

#table(
  columns: (auto, 1fr, 1fr),
  [*Position*], [*Argument passed*], [*What question it answers*],
  [1], [`A`], [What type do the endpoints belong to?],
  [2], [`x`], [What is the fixed starting point?],
  [3], [The motive: `lam z. lam q. (Eq A z x)`], [What theorem do we want at endpoint `z`? (Reversed equality!)],
  [4], [`refl A x`], [What is the proof for the easy case where `z` is `x`? (`Eq A x x`)],
  [5], [`y`], [What is the actual destination endpoint?],
  [6], [`e`], [What is the actual evidence that connects `x` to `y`?],
)

When the kernel checks this `eqRec` call, it evaluates the motive at destination
`y` and evidence `e`:

```text
(lam (z : A) (lam (q : ...) (Eq A z x))) y e
  --> beta reduces to: Eq A y x!
```

The resulting type matches our requested theorem `Eq A y x` perfectly!

If someone ever calls `eqSymm` on a concrete equality that evaluates to `refl`,
`eqRec` evaluates immediately to argument 4 (`refl A x`), yielding an instant,
concrete proof.

== The Rest of the Logical Universe

In `examples/logic.mk`, you will find proofs of all the standard laws of
constructive logic, all built from these exact same primitives:

- *Implication ($P -> Q$):* A lambda function that transforms evidence for $P$
  into evidence for $Q$.
- *Conjunction ($P and Q$):* A `Sigma` pair containing evidence for both.
- *Disjunction ($P or Q$):* A `Sum` type: `inl` for left evidence, `inr` for
  right evidence, and `sumRec` to do case analysis.
- *Principle of Explosion:* If you have evidence of `Empty`, `emptyRec` turns
  it into a proof of anything you want.

There are no separate logic rules or ad-hoc axioms in the kernel.
Every single logical truth is simply an ordinary typed program running on our
tiny, trusted machine!

#checkpoint[
Why does `refl` successfully prove `add n zero = n` for an arbitrary variable $n$,
but fail to prove `add zero n = n`?

*Answer:* Addition was defined by recursion on its second argument.
When the second argument is `zero`, the recursor's base case triggers immediately,
even if the first argument is an unknown variable.
When the second argument is an unknown variable $n$, the recursor gets stuck
waiting for $n$ to be evaluated.
]

Sources: Check out `examples/logic.mk` and `examples/nat.mk`;
and the `NatRec` and `EqRec` arms of `infer` and `whnf` in `src/kernel.rs`.
