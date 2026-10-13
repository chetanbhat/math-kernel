= Typing, part I: functions and numbers

`infer` synthesizes a term's type; `check` synthesizes and compares up to
`defeq`. `sort_of` infers a term's level — every type annotation and
declaration type passes through it, so non-types are rejected at the door.
`check` is where proofs meet propositions: `refl` proves `1 + 1 = 2`
because `defeq` computes the claim's left side down to its right side.

== Functions

Pi formation checks the domain in the current context and the codomain
under one more binder, then places the result: `Prop` if the codomain
lands there (impredicativity), otherwise the maximum of the two levels
(predicativity — no type contains itself):

```rust
let i = sort_of(env, ctx, a, fuel)?;
let ctx1 = ctx.extended((**a).clone(), None);
let j = sort_of(env, &ctx1, b, fuel)?;
Ok(Term::Sort(if j == PROP { PROP } else { i.max(j) }))
```

Application first reduces the head's type to weak-head form — a head
that is only *definitionally* a `Pi` (through a projection or an
unfolded definition) applies just as well — then checks the argument
and substitutes it into the codomain. That substitution is what makes
dependent functions compute in their types.

`let x : T := v; b` checks `T`, checks `v` against it, elaborates `b`
with `x` bound to the value (so later uses unfold by zeta), and returns
`b`'s type with `v` substituted in.

== Numbers

`NatRec(m, z, s, n)`: the motive `m : Nat → Sort _` states what is
proved at each number; `z : m zero` is the base; the step takes `n` and
the hypothesis `m n` to `m (succ n)`; the result is `m n`. One
eliminator serves induction (motive into `Prop`) and recursion (into
`Type`). The expected step type is built by hand, and its indices are
the most error-prone lines in the kernel:

```rust
// `(n : Nat) -> motive n -> motive (succ n)`; inside the inner Pi,
// Bound(0) is `ih` and Bound(1) is `n`.
let s_ty = Term::Pi("n", Box::new(Term::NatTy), Box::new(Term::Pi("ih",
  Box::new(Term::App(Box::new(shift(m, 0, 1)), Box::new(Term::Bound(0)))),
  Box::new(Term::App(Box::new(shift(m, 0, 2)),
    Box::new(Term::Succ(Box::new(Term::Bound(1)))))))));
```

Audit it: one binder deep, `m` is lifted once; two deep, twice. Miscount
and the types silently name the wrong variables.

Sources: `infer` (Pi/Lam/App/Let/NatRec arms), `sort_of`,
`check_motive_pi` in `src/kernel.rs`; `Typer.Infer*` in
`csharp/Typer.cs`.
