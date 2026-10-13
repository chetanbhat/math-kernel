= Contexts and substitution

== The context

The context $Gamma$ is a stack of the variables currently in scope, each
with its type and, for `let`-variables, its value. It is stored
outermost-first: `entries[0]` is the first variable pushed. Since
`Bound(0)` means the *innermost* binder, lookup indexes from the back —
`Bound(i)` in a context of length `n` is `entries[n-1-i]`:

```rust
fn bound_entry(&self, i: usize) -> Option<&CtxEntry> {
    self.entries.len().checked_sub(i + 1).and_then(|j| self.entries.get(j))
}
```

Worked example: in context `[p : Prop, h : p]`, `Bound(0)` is `h`
(`entries[2-1-0]`) and `Bound(1)` is `p`. Indexing from the front instead
returns the wrong variable as soon as two binders are in scope — the
first real bug this project caught, pinned by `nested_binder_lookup`.

A stored type was elaborated under a shorter prefix, so on lookup it is
shifted up by `i + 1`: those are exactly the binders between its home
prefix and the current end.

== Shifting

Moving a term under more binders (or deleting one) must renumber its
free variables. `shift(t, cutoff, n)` adds `n` to every index at or above
`cutoff`; each crossed binder raises the cutoff, protecting the indices
it binds. Domains shift at the current cutoff, bodies one higher:

```rust
Term::Lam(x, d, b) => Term::Lam(x,
    Box::new(shift(d, cutoff, n)),
    Box::new(shift(b, cutoff + 1, n))),
```

== Substitution

`subst(t, j, s)` replaces index `j` in `t` with `s`, capture-avoiding:
each crossed binder increments `j` and weakens `s` via
`shift(s, 0, 1)`. At the replacement site `s` is used *unchanged* — the
weakening along the path already scoped it. The critical subtlety: an
extra `shift(s, 0, j)` at the site is the identity at depth 0, so every
top-level test passes with it, yet it corrupts open terms substituted
under binders. The `eqSymm` proof (Chapter 7) substitutes an open motive
under two binders and caught exactly this; both ports carry the comment
and the regression test.

`subst_top(s, t)` drives one beta step: lift `s`, replace index 0,
shift everything down as the spent binder disappears. It also builds
dependent result types, e.g. `Snd(p) : B[Fst(p)/x]`.

Sources: `shift`, `subst`, `subst_top`, `Ctx::bound_entry` in
`src/kernel.rs`; `Kernel.Shift/Subst/SubstTop`, `Ctx.BoundEntry` in
`csharp/Kernel.cs`.
