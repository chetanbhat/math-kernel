#import "reading.typ": checkpoint, intuition, recap

= Proofs, traced

#intuition[
Use the same two questions on every proof in this chapter, starting
with the smallest one. Proof: `(refl Nat (add 1 1))`. Claimed type:
`Eq Nat (add 1 1) 2`. Question 1: what type does the evidence
actually make? `refl` always makes "X equals X", so here it makes
`Eq Nat (add 1 1) (add 1 1)`. Question 2: does that compute to the
claim? Only the last part differs, `add 1 1` versus `2`, and
`add 1 1` computes to `2`, so yes. Two questions, proof accepted.
Every longer proof below is those two questions asked about a bigger
term; when you feel lost, stop and ask them out loud about the line
in front of you.
]

We now follow complete proofs through the checker. Keep two questions
separate as you read: what type does the evidence synthesize, and why
does that type agree with the claimed proposition?

== Warm-up: a proof that returns its assumption

Recall `idProp` from `examples/logic.mk`:

```lisp
(def idProp (pi (p : Prop) (pi (h : p) p))
  (lam (p : Prop) (lam (h : p) h)))
```

The outer lambda introduces a proposition `p`. The inner lambda
introduces evidence `h : p`. Looking up the body `h` gives type `p`,
with its index shifted to account for the inner binder. Wrapping the
inferred body type in the two `Pi` binders produces the declared type.

We have proved a general implication without inspecting `p`. The
body only needs to preserve the evidence it receives. This is a useful
first proof because every step is ordinary function typing.

== Addition: read the definition before the proof

`examples/nat.mk` defines addition by recursing on the *second*
argument. Here it is using compact application syntax elsewhere in
this chapter:

```lisp
(def add (pi (m : Nat) (pi (n : Nat) Nat))
  (lam (m : Nat)
    (lam (n : Nat)
      (natRec (lam (_ : Nat) Nat)
              m
              (lam (p : Nat) (lam (r : Nat) (succ r)))
              n))))
```

The motive always returns `Nat`. The base is `m`. The step receives
predecessor `p` and recursive result `r`, and returns `succ r`.
The target being inspected is `n`. In ordinary equations:

```text
add m zero     computes to m
add m (succ p) computes to succ (add m p)
```

These equations follow from the zero and successor rules of `natRec`.
They also tell us which expressions will get stuck on a variable.

#recap[
`refl` alone proves a goal exactly when both sides compute to the
same term. `add 1 1` and `2` do; `add zero n` (with unknown `n`) and
`n` do not, so that goal will need induction instead.
]

== `1 + 1 = 2`, by computation

Read the trace one arrow at a time. After each arrow, ask "which
rule just fired — unfold a definition (delta), call a function
(beta), or pick a recursor case (iota)?" Naming the rule out loud is
the whole skill this section is teaching.

The runnable claim can be written:

```lisp
(check (refl Nat (add 1 1)) (Eq Nat (add 1 1) 2))
```

Put this after the definition of `add` to run it. Reflexivity synthesizes
`Eq Nat X X`, where `X = add 1 1`. The expected type is `Eq Nat X 2`.
The first endpoints already agree. The remaining question is whether
`X` agrees with two by computation.

First delta unfolds `add`. Then two beta steps supply its arguments,
leaving the recursor with base one and target one. Abbreviate that
recursor as `rec` and its step as `step`:

```text
add 1 1
  -> natRec motive 1 step (succ zero)
  -> step zero (natRec motive 1 step zero)
  -> succ (natRec motive 1 step zero)
  -> succ 1
  =  succ (succ zero)
  =  2
```

The arrows describe permitted reductions; the last equal signs expand
the numeral shorthand. There is one successor case and one zero case,
because the recursor's target is *one*. The first input one is its base
value, not another recursive target.

The two types agree, so the checker accepts the evidence. We did not
ask `refl` to perform addition or to search for a theorem. Conversion
inside `check` establishes that the inferred type matches the claim.

Change the expected endpoint from two to three and conversion fails.
The diagnostic prints the inferred and expected types, which may still
contain `add`. It does not print a complete reduction trace; the trace
above is our explanation of the computation that comparison uses.

== Which zero identity is immediate?

Because addition recurses on its second argument, `add n zero`
computes to `n` even when `n` is a variable. We can prove right identity
uniformly with reflexivity:

```lisp
(check
  (lam (n : Nat) (refl Nat n))
  (pi (n : Nat) (Eq Nat (add n zero) n)))
```

By contrast, `add zero n` is stuck when `n` is a variable. Its target
is unknown, so the recursor cannot choose its zero or successor case.
The general *left* identity theorem needs induction with this definition.
For a concrete input such as `add zero 2`, computation still finishes:

```text
add zero 2
  -> succ (add zero 1)
  -> succ (succ (add zero zero))
  -> succ (succ zero)
```

This is why the concrete left-identity check in `examples/nat.mk`
can use `refl`, even though the theorem for arbitrary `n` calls for
more evidence. Always inspect the recursive argument before deciding
that a general equality should compute.

== Equality symmetry: choose the requested result

Suppose the context supplies:

```text
A : Type 0
x : A
y : A
e : Eq A x y
```

Our goal is `Eq A y x`. Computation cannot simply turn the unknown
`e` into `refl`. We use the equality eliminator with `x` fixed as its
left endpoint.

The motive describes what result we want for a *varying* right
endpoint `z` and evidence `q : Eq A x z`:

```lisp
(lam (z : A) (lam (q : (Eq A x z)) (Eq A z x)))
```

It returns the reversed equation and ignores the proof argument `q`
in its body. Its type still accepts both endpoint and evidence, as
required by J. Naming these local binders `z` and `q` avoids confusing
them with the actual endpoint `y` and actual evidence `e`.

Specialize the motive to the reflexive case: `z = x` and
`q = refl A x`. The requested result becomes `Eq A x x`, so
`(refl A x)` is the required base evidence.

== Equality symmetry: assemble the six arguments

Here is the full definition, equivalent to the version in
`examples/logic.mk`:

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

Read the `eqRec` call as six answers to six questions:

#table(
  columns: (auto, 1fr, 1fr),
  [*Position*], [*Argument*], [*Purpose*],
  [1], [`A`], [The type of the endpoints.],
  [2], [`x`], [The fixed left endpoint.],
  [3], [The two-argument motive.], [The requested result at each endpoint and proof.],
  [4], [`refl A x`], [Evidence for the reflexive case of that motive.],
  [5], [`y`], [The actual right endpoint.],
  [6], [`e`], [The actual evidence that x equals y.],
)

The kernel checks the motive's binder domains, the reflexive case,
and the actual endpoint and evidence. The result type is the motive
applied to `y` and `e`, which beta-reduces to `Eq A y x`. Wrapping
that result in the four outer function binders matches the declared
type of `eqSymm`.

If the actual evidence is reflexivity, `eqRec` computes to its base
proof. If it is an ordinary variable, the eliminator can remain stuck
while still having the required type. A proof need not fully evaluate
to be valid.

== Logic built from the same pieces

`examples/logic.mk` also includes implication, explosion, projections,
sum case analysis, and unit elimination. Read each as an instance of
a rule we already have:

- Implication introduces a function from evidence to evidence.
- Explosion consumes an assumed `Empty` proof with `emptyRec`.
- A pair stores two components; projections recover them.
- A sum selects a branch; `sumRec` follows its tag.
- `Unit` has one constructor; `unitRec` follows its only case.

The universe checks in that file concern *types of types*. In
`Sigma (a : Prop). a`, the first component is a proposition itself,
so the pair lives in `Type 0`, even though its second component is
evidence for that proposition. In `Sum Prop Prop`, the payload itself
is also a proposition, so the sum lives in `Type 0`. Writing `Prop` as a component is not
the same as writing a particular proposition of type `Prop`.

#checkpoint[
Why does `refl` prove `add n zero = n` for arbitrary n, but fail as a
uniform proof of `add zero n = n`?

*Answer:* the second argument drives recursion. Zero selects the base
case immediately; an ordinary variable cannot select a case.
]

Sources: `examples/logic.mk`, `examples/nat.mk`; the `NatRec` and
`EqRec` arms of `infer` and `whnf` in `src/kernel.rs`.
