= Typing, part II: equality, pairs, sums

== Path induction

`EqRec` is the J rule: from `h : motive lhs refl`, conclude
`motive x e` for any endpoint `x` and proof `e : Eq A lhs x`. The motive
must therefore abstract over *both* — `Pi (x : A)` then
`Pi (e : Eq A lhs x)` — before returning a `Sort`. The kernel enforces
exactly that shape, comparing the motive's proof-domain against `Eq` up
to `defeq` rather than syntactically, so motives through definitions are
accepted. `Refl(A, x)` carries `A` explicitly because the equation's
type is otherwise ambiguous, and `(Eq A x y)` itself always lives in
`Prop`: equality of two terms is one proposition.

== Pairs, sums, units, explosion

`Sigma(A, B)` formation mirrors `Pi` (impredicative when `B` lands in
`Prop`). `Pair(S, a, b)` carries its `Sigma` type `S`: the checker
verifies `S`, checks `a` against its domain and `b` against `B[a/x]` —
reconstructing a dependent `B` from components alone is impossible in
general, so synthesis refuses to guess. `Fst(p)` projects the domain;
`Snd(p)` substitutes `Fst(p)` into the codomain, a second use of
`subst_top` in result types.

`Sum(A, B)` needs both levels (a pair of types cannot squeeze into
`Prop`), and `Inl`/`Inr` carry the sum type because one side is missing
from the value. `sumRec`'s motive is `Pi` over the sum into a `Sort`,
with left/right cases checked against the motive applied to each
injection. `Empty` lives in `Prop` with `emptyRec` into any motive —
explosion. `Unit`/`star`/`unitRec` close the menu.

== Checking

```rust
let got = infer(env, ctx, t, fuel)?;
if defeq(env, ctx, &got, expected, fuel)? { Ok(()) }
else { Err(format!("type mismatch: inferred {} but expected {}",
                   pp(&got), pp(expected))) }
```

Both sides print pretty in the error, so a failed proof shows exactly
what the checker computed versus what was claimed. Every `def` body and
every `check` declaration ends here.

Sources: `infer` (Eq/EqRec/Sigma/Pair/Sum/Inl/Inr/SumRec/Empty/Unit
arms), `check` in `src/kernel.rs`; `Typer.InferRest`, `Typer.Check` in
`csharp/Typer.cs`.
