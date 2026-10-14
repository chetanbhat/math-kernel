#import "reading.typ": checkpoint, intuition, recap

= Proofs, Traced

#intuition[
Two central questions determine proof verification:

1. *What type does the evidence synthesize?*
   For example, `(refl Nat (add 1 1))` synthesizes:
   `Eq Nat (add 1 1) (add 1 1)`.
2. *Does that synthesized type convert to the claimed theorem?*
   For the claim `Eq Nat (add 1 1) 2`, the left sides match identically (`add 1 1`),
   and `add 1 1` evaluates to `2` through delta, beta, and iota reduction.
   Conversion succeeds, and the proof is accepted.
]

Having implemented syntax, substitution, reduction, and typing, we can now
trace how the kernel verifies mathematical proofs.

A proof term is simply a program whose type corresponds to the theorem being
proved. In this chapter, we trace four fundamental proofs: basic logical
implication, concrete arithmetic computation, the difference between definitional
and inductive equality, and the symmetry of equality.

== Logical Implication: Passing Assumptions

Consider `idProp` from `examples/logic.mk`:

```lisp
(def idProp (pi (p : Prop) (pi (h : p) p))
  (lam (p : Prop) (lam (h : p) h)))
```

Let's trace how the kernel verifies this definition:

1. The outer lambda introduces `p : Prop`, pushed onto the context stack.
2. The inner lambda introduces hypothesis `h : p`, pushed onto the context stack.
3. The body is `h`. Looking up `h` in the context synthesizes type `p`.
4. Wrapping `p` in the enclosing binders yields:
   `(pi (p : Prop) (pi (h : p) p))`.

The synthesized type matches the claimed type exactly.

Under the Curry-Howard correspondence, proving that any proposition implies
itself requires no search or axioms: it is simply the identity function on
evidence.

== Defining Addition: Recursive Equations

Before proving $1 + 1 = 2$, we define addition. In `examples/nat.mk`, addition
is defined by recursion on its *second* argument:

```lisp
(def add (pi (m : Nat) (pi (n : Nat) Nat))
  (lam (m : Nat)
    (lam (n : Nat)
      (natRec (lam (_ : Nat) Nat)
              m
              (lam (p : Nat) (lam (r : Nat) (succ r)))
              n))))
```

Examining the `natRec` arguments:
- *Target:* `n` (the recursive argument).
- *Motive:* `(lam (_ : Nat) Nat)` (always produces a `Nat`).
- *Base Case:* `m`. When `n` is `zero`, the result is `m`.
- *Step:* When `n` is `(succ p)`, apply `succ` to the recursive result `r`.

This definition induces two definitional reduction behaviors:

```text
add m zero     computes directly to m
add m (succ p) computes directly to succ (add m p)
```

Because recursion targets the second argument, the computational behavior of
`add` is asymmetric: `add m zero` reduces immediately, but `add zero n` remains
stuck when $n$ is an unknown variable.

#recap[
`refl` alone verifies a goal whenever both endpoints compute to identical terms.
`add 1 1` and `2` do. When an expression gets stuck on an unknown variable,
definitional equality cannot bridge the gap; an inductive proof is required.
]

== Proving 1 + 1 = 2 by Computation

Now consider verifying that $1 + 1 = 2$:

```lisp
(check (refl Nat (add 1 1)) (Eq Nat (add 1 1) 2))
```

Tracing the check step by step:

1. *Infer evidence type:*
   The term is `(refl Nat (add 1 1))`.
   By the typing rule for `refl`, it synthesizes:
   `Eq Nat (add 1 1) (add 1 1)`.
2. *Compare with claimed type:*
   The expected type is `Eq Nat (add 1 1) 2`.
   The left endpoints are identical (`add 1 1`).
   The checker asks `defeq`: does `add 1 1` evaluate to `2`?

Evaluating `add 1 1`:

```text
add 1 1
  --> [delta]   unfold add
  --> [2 betas] bind m = 1, n = 1
                = natRec motive 1 step (succ zero)
  --> [iota]    target is (succ zero); fire step rule
                = step zero (natRec motive 1 step zero)
  --> [beta]    apply step function
                = succ (natRec motive 1 step zero)
  --> [iota]    target is zero; fire base rule
                = succ 1
  --> [expand]  succ (succ zero)
  =   2
```

Both endpoints reduce to `2`. `defeq` returns `true`, and the check succeeds.
No axioms or inductive lemmas were needed: reflexivity suffices because the
endpoints are definitionally equal.

== Definitional vs Inductive Equality: Right vs Left Identity

Here is a key distinction between definitional and propositional equality:

Suppose we wish to prove that adding zero leaves a number unchanged:
- *Right identity:* For all $n$, $n + 0 = n$.
- *Left identity:* For all $n$, $0 + n = n$.

In informal arithmetic, both statements appear identical. In our kernel, one
holds by computation alone, while the other requires an inductive proof.

=== Right Identity: Definitional Computation

Consider evaluating `add n zero` for an unknown variable `n`:

```text
add n zero
```

The second argument is `zero`. By the definition of `add`, the recursor's base
case fires immediately: `add m zero` reduces to `m`.
Therefore, `add n zero` evaluates directly to `n`.

Because the computation completes even when $n$ is an unknown variable, right
identity holds for all natural numbers by reflexivity:

```lisp
(check
  (lam (n : Nat) (refl Nat n))
  (pi (n : Nat) (Eq Nat (add n zero) n)))
```

The kernel verifies this in a single conversion check without induction.

=== Left Identity: Neutral Terms and Induction

Now consider evaluating `add zero n`:

```text
add zero n
```

The second argument is `n`—an unknown variable.
The recursor cannot take a base step (since $n$ may not be zero) nor a step step
(since $n$ may not be a successor).
Computation is blocked: `add zero n` is a *neutral term*.

Consequently, `0 + n = n` cannot be verified by `refl`. Writing
`(lam (n : Nat) (refl Nat n))` is rejected by the checker because `add zero n`
does not convert to `n`.

To prove left identity for all $n$, we must write an explicit proof by
*mathematical induction* using `natRec`: establishing the base case for $0$,
and showing that if it holds for $p$, it holds for $p + 1$.
(Exercise 5 in Chapter 11 walks through the construction of this proof.)

== Symmetry of Equality: `eqSymm`

Now consider proving the symmetry of equality: given $x = y$, prove $y = x$.

Recall `eqRec` from Chapter 6:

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

We can analyze each of the six arguments passed to `eqRec`:

#table(
  columns: (auto, 1fr, 1fr),
  [*Position*], [*Argument passed*], [*What question it answers*],
  [1], [`A`], [What type do the endpoints belong to?],
  [2], [`x`], [What is the fixed starting point?],
  [3], [The motive: `lam z. lam q. (Eq A z x)`], [What theorem do we want at endpoint `z`? (Reversed equality)],
  [4], [`refl A x`], [What is the proof for the base case where `z` is `x`? (`Eq A x x`)],
  [5], [`y`], [What is the actual destination endpoint?],
  [6], [`e`], [What is the actual evidence that connects `x` to `y`?],
)

When the kernel checks this `eqRec` call, it evaluates the motive at destination
`y` and evidence `e`:

```text
(lam (z : A) (lam (q : ...) (Eq A z x))) y e
  --> beta reduces to: Eq A y x
```

The synthesized type matches our requested theorem `Eq A y x`.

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
