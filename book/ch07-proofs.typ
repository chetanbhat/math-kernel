= Proofs, traced

== `1 + 1 = 2`, by computation

`examples/nat.mk` defines addition recursing on the second argument —
motive "always `Nat`", base `m`, step "successor of the recursive
result" — then claims `(refl Nat (app (app add one) one))` at type
`Eq Nat (app (app add one) one) two`. The checker synthesizes
`Eq Nat X X` for `X = app (app add one) one` and must show `X equiv
two`:

1. delta unfolds `add` to its `lam`-body;
2. two beta steps substitute `one` for `m` and `n`;
3. iota fires twice: `natRec` on `succ p` becomes
   `step p (rec p)`, on `zero` the base — yielding `succ (succ zero)`;
4. both sides read `Eq Nat two two`: structurally equal, accepted.

Change `two` to three and the error prints the computed normal form —
the standard debugging loop for proofs by computation.

== Equality symmetry, by path induction

`examples/logic.mk` proves `eqSymm`: from `e : Eq A x y`, produce
`Eq A y x`. The `eqRec` call reads argument by argument: `A`, the fixed
left endpoint `x`, a motive saying "for any right endpoint `y` and proof
`e`, I return `y = x`", the reflexive case `(refl A x)`, then the actual
`y` and `e`. The kernel verifies the J shape — `Pi` over the endpoint,
`Pi` over the proof, into a `Sort` — and iota would fire had `e` been
`refl`. This proof substitutes an open motive under two binders, which
is exactly what exposed the substitution bug of Chapter 3.

== Logic without connectives

The same file builds implication as `Pi`, negation as `Pi` into
`Empty`, conjunction as `Sigma`, disjunction as `Sum` — and shows the
levels honestly: `Sigma` over `Prop` stays in `Prop` (impredicative),
`Sum` of `Prop`s rises to `Type 0`. Each claim invites its own
falsification: alter a level and watch the checker refuse.

Sources: `examples/logic.mk`, `examples/nat.mk` — read them with their
comments, which narrate every step.
