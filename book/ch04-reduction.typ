#import "reading.typ": checkpoint, intuition, recap

= Reduction and equality

#intuition[
Try the arithmetic version first: `(2 + 3) * 4`. If someone asks
"is the outside a multiplication?", you answer yes immediately,
without computing `2 + 3`. If they ask "does it equal 20?", now you
must compute inside: `5 * 4`, then `20`. The kernel does the same
two-step dance. `whnf` is the first move: simplify only the outside
until the shape shows (`*`, `succ`, `lam`, ...), and stop. `defeq`
is the second move: if both outsides match, step inside and compare
the pieces, simplifying further only where the comparison needs it.
So `succ ((lam x. x) zero)` is already "a `succ`..." for `whnf`,
and only `defeq` bothers to reduce the inner call to `zero`.
]

#recap[
`whnf` = simplify the outside until you can see the shape, then stop.
`defeq` = do that on both sides, then compare piece by piece.
]

Type checking needs to recognize when differently written types mean
the same thing by computation. If a claimed equality mentions `add 1 1`
and the proof mentions `2`, textual comparison is too strict. This
chapter explains the computation that bridges the two spellings.

== Four names for familiar computations

A *reduction* replaces an expression with the next expression it
computes to. A reducible expression is sometimes called a *redex*.
The Greek rule names are labels for operations you already know:

#table(
  columns: (auto, 1fr, 1fr),
  [*Rule*], [*Operation*], [*Example*],
  [beta], [Call a function.], [`(lam x. x) zero` becomes `zero`.],
  [delta], [Look up a definition's body.], [`one` becomes `succ zero`.],
  [zeta], [Use a local let-value.], [`let x := zero; x` becomes `zero`.],
  [iota], [Select a constructor's case.], [`fst (pair S a b)` becomes `a`.],
)

Beta uses `subst_top` from the previous chapter. Delta consults the
global environment. Zeta substitutes a let-value or unfolds a local
context entry with a value. Iota is the computation rule for each
datatype's eliminator, such as a recursor or projection.

An axiom has a type but no body, so delta cannot unfold it. A definition
has both a checked type and a body, so it can compute when needed.

== Weak-head normalization: uncover the outside

The kernel's `whnf` function means *weak-head normalization*. Its job
is to expose the outer shape of a term. It computes at the head until
that shape stops changing, without fully evaluating every subterm.

Compare these two expressions:

```text
(lam x. x) zero          whnf returns zero
lam x. ((lam y. y) x)    whnf returns the lambda as written
```

The first has a function call at its head, so beta fires. The second
already has a lambda at its head. `whnf` does not go into the body to
simplify its internal call.

Likewise, `succ ((lam x. x) zero)` already exposes `succ`. Its argument
remains unevaluated in weak-head form. The point is to reveal enough
structure for the next decision. To check an application, we need to
know whether the function's *type* exposes a `Pi`; we do not yet need
to normalize everything inside that type.

Sometimes exposing a head demands another computation. For
`fst p`, we must expose `p` to see whether it is a pair. For
`natRec m z s n`, we must expose `n` to see whether it is zero or a
successor. Those demanded terms are normalized recursively.

#intuition[
Compare two nearly identical terms. `add zero 2` finishes: the
recursor sees `2 = succ 1`, steps once, sees `1`, steps again, sees
`zero`, stops. `add zero n`, with `n` an unknown variable, cannot
take even the first step, because nobody knows whether `n` is `zero`
or `succ` something. Nothing is wrong; the computation is simply
waiting for `n` to be supplied. The book calls such waiting terms
neutral. Remember: waiting is not an error, and a function whose body
is waiting can still be perfectly well typed.
]

== When computation gets stuck

Suppose `n : Nat` is an ordinary variable. We know its type, but not
whether its value is zero or a successor. `natRec m z s n` cannot
choose a case yet. It remains a *neutral* term: a computation waiting
for information.

That is a valid result, not a type error. A function can contain this
stuck recursion; after we apply it to a concrete number, substitution
may make the recursion compute. Definitions of arithmetic routinely
work this way.

The main iota rules are worth reading as small case analyses:

#table(
  columns: (1fr, 1fr),
  [*Term*], [*Next expression*],
  [`natRec m z s zero`], [`z`],
  [`natRec m z s (succ p)`], [`s p (natRec m z s p)`],
  [`eqRec A a m h a (refl A a)`], [`h`],
  [`fst (pair S a b)` / `snd (pair S a b)`], [`a` / `b`],
  [`sumRec m l r (inl S a)`], [`l a`],
  [`sumRec m l r (inr S b)`], [`r b`],
  [`unitRec m h star`], [`h`],
)

We will explain what the arguments mean in the typing chapters. For
now, notice the common structure: inspect a constructor, then choose
its corresponding case.

== Definitional equality: compare as far as needed

`defeq(a, b)` answers whether two terms agree by the computations this
kernel supports. It follows a simple pattern:

1. If the two syntax trees are already equal, succeed.
2. Otherwise expose both heads with `whnf`.
3. If the heads differ, fail. If they match, recursively compare their
   relevant parts, extending the context when entering binders.

This recursion explains why weak-head normalization is sufficient.
For `succ ((lam x. x) zero)` and `succ zero`, both heads are `succ`.
Comparison then descends to the arguments, where the function call
reduces to zero. `whnf` alone had left that argument untouched;
`defeq` reaches it because the comparison needs it.

Binder hints are ignored during comparison. `lam x. x` and `lam y. y`
have the same indexed bodies, so they agree. Constants with no
unfoldable body compare by name.

There is no eta rule here. If `f` is an axiom of function type,
`f` and `lam x. f x` are not definitionally equal in this kernel.
The supported conversion rules are an explicit implementation choice.

== Equality by computation and equality with evidence

There are two different ideas called equality:

#table(
  columns: (1fr, 1fr),
  [*Definitional equality*], [*Propositional equality*],
  [The checker establishes that two terms agree by computation.],
  [`Eq A x y` is a type requesting evidence that x equals y.],
  [Invoked internally by `defeq`.],
  [Evidence is a term, such as `refl` or an `eqRec` expression.],
)

When `x` and `y` agree by computation, reflexivity can supply evidence
for `Eq A x y`. But an assumption `e : Eq A x y` does not instruct
`defeq` to replace every `x` with `y`. We use the equality eliminator
to construct evidence that depends on that assumption.

This distinction will explain why a concrete addition equality can
use `refl`, while a theorem about a variable may need induction.

#intuition[
Fuel is just a countdown you set before checking starts, say 10,000.
Every beta, delta, zeta, or iota step spends 1. If the countdown hits
zero mid-check, the kernel stops and reports "out of fuel." Read that
as "I ran out of time," never as "this is false" — the check simply
did not finish. One shared countdown covers nested calls, so a helper
cannot quietly restart the clock for itself.
]

== Fuel: a limit on the checker's work

Reduction and comparison share a mutable work counter called *fuel*.
Their computational steps consume it; running out produces an error.
Nested calls share the counter, so they cannot each start an unlimited
new budget.

Fuel exhaustion means the checker did not finish within its budget.
It does not mean it disproved the proposition, and it never counts as
successful evidence. The surface language checks definitions before
adding them and has no direct recursive definitions; recursion is
supplied by built-in recursors. Fuel still bounds expensive reduction
and guards lower-level calls on problematic terms or environments.

#checkpoint[
Does `whnf` fully simplify the body of `lam x. ((lam y. y) x)`?

*Answer:* no. It has already exposed a lambda. A later comparison of
lambda bodies can descend into the body and perform that beta step.
]

Sources: `whnf` and `defeq` in `src/kernel.rs`;
`Kernel.Whnf`, `Kernel.Defeq`, and `Kernel.DefeqBinder` in
`csharp/Kernel.cs`.
