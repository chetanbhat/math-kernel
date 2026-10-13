= Reduction and equality

== Weak-head normalization

`whnf` reduces only the outermost redex, repeatedly. It never looks under
binders and never reduces an argument the head does not demand — that
restraint is what "weak head" means, and it is enough, because conversion
only ever needs to expose the head constructor.

#table(
  columns: (auto, auto, auto),
  [*Head*], [*Rule*], [*Example*],
  [`App(f, a)`, `f → Lam`], [beta], [`(lam x. x) zero → zero`],
  [`Const` of a `def`], [delta], [unfold the definition],
  [`Bound(i)` with value], [zeta], [let-variable lookup],
  [`Let(_, _, v, b)`], [zeta], [`b[v/x]`],
  [`NatRec(…, zero / succ p)`], [iota], [recursion computes],
  [`EqRec(…, refl)`], [iota], [transport along `refl` vanishes],
  [`Fst/Snd(pair …)`], [iota], [projections compute],
  [`SumRec(…, inl/inr …)`], [iota], [case analysis computes],
  [`UnitRec(…, star)`], [iota], [unit elimination computes],
)

A term that stops with a variable, axiom, or stuck eliminator at its head
— `natRec m z s n` for neutral `n`, say — is *neutral*: nothing more can
be computed until its free variables are instantiated.

== Definitional equality

`defeq(a, b)`: succeed fast if the terms are already syntactically equal
(this makes every `refl` cheap); otherwise reduce both sides with `whnf`
and compare head constructors, extending the context under binders.
Hints are ignored, so $alpha$-equivalent terms are equal; surviving
`Const`s are axioms and compare by name.

Two honest limitations. There is no eta: a bare `f` is not equal to
`lam x. f x` here, though Lean equates them. And `let`-bound context
variables unfold inside `whnf`, so the structural `Let` case only fires
for neutral lets. Both are fenced in comments at the implementation.

== Fuel

Every reduction and equality step decrements one shared counter;
exhaustion is an error, never silent success. This converts potential
non-termination — unfolding a recursive `def` forever — into a loud
failure instead of a hang, and it bounds the whole reduction tree with a
single budget.

Sources: `whnf`, `defeq` in `src/kernel.rs`;
`Kernel.Whnf`, `Kernel.Defeq`, `Kernel.DefeqBinder` in
`csharp/Kernel.cs`. (The C\# port dispatches on an `if`/`is` chain
because C\# forbids declared variables in `or`-patterns and will not
share bindings across stacked `case` labels.)
