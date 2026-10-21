# TypeScript-like surface syntax

This document defines the implemented source notation for the mini-kernel. It
is a frontend notation only: every form desugars to the `RawTerm`
(`Atom`/`List`) AST the elaborator consumes, and elaboration
after that point is shared. The kernel remains the authority on typing; no
form adds a typing rule.

This is the only source syntax: every `.mk` file is written in it. (An
earlier Lisp frontend produced the same raw tree; it was removed once the
whole corpus migrated. The elaborator still matches the desugared shapes,
and its `usage:` errors still name them.)

## Comments and declarations

`//` starts a line comment. `/* ... */` is a block comment (non-nesting).
Every declaration ends with `;`.

```ts
// line comment
axiom excludedMiddle: (p: Prop) => Prop.Or(p, Prop.Not(p));
theorem addZeroLeft: (n: Nat) => Eq(Nat, add(zero, n), n)
  = (n: Nat) => induction(n, {
      zero: refl(Nat, zero),
      succ: (k, ih) => succCong(add(zero, k), k, ih)
    });
def one: Nat = succ(zero);
check((n: Nat) => n): (n: Nat) => Nat;
```

- `axiom Name: Type;` is a trusted assumption (legacy `(axiom NAME TYPE)`).
- `theorem Name: Type = Body;` and `def Name: Type = Body;` are identical:
  both check `Body` against `Type` (legacy `(def NAME TYPE BODY)`).
- `check(Body): Type;` is an anonymous obligation (legacy `(check BODY TYPE)`).
- Declarations are sequential; only prior declarations are in scope.

## Terms

`func(a, b)` is application, left-nested: `f(a, b)` means `(f a b)`.
Parentheses also group: `(t)` is `t`. Items may be separated by whitespace,
commas, or both: `(add x y)` and `add(x, y)` are the same term.
Identifiers may contain letters, digits, `_`, `'`, `?`, `!`, `+`, `-`, `.`
(a leading character may not be a digit or `-`); `Prop.And` is one
identifier. Decimal literals are `Nat` literals (cap `MAX_NAT_LITERAL`;
a leading `+` is allowed, exactly like the legacy frontend).

Core forms keep their legacy names and arities (all are plain calls):

```ts
Type(0) Sort(2) succ(n) natRec(m, z, s, n)
Eq(A, x, y) refl(A, x) eqRec(A, x, motive, base, y, e)
emptyRec(m, h) unitRec(m, h, u)
Sigma((x: A) => B) pair(S, a, b) fst(p) snd(p)
Sum(A, B) inl(S, a) inr(S, b) sumRec(m, l, r, s)
```

`Prop` is the universe of propositions. Proposition aliases keep their
legacy `Prop.` member-call spelling (there must be no bare aliases: the
corpus defines its own `And`, `Or`, `Not`, and `True` constants, and binder
names like `left`/`right`/`split`/`cases` also occur, so bare words always
resolve as variables exactly like the legacy frontend):

```ts
Prop.And(p, q) Prop.Or(p, q) Prop.Imp(p, q) Prop.Iff(p, q) Prop.Not(p)
Prop.Forall((x: A) => p) Prop.Exists((x: A) => p)
Prop.True Prop.False
```

## Arrows: types versus functions

`(x: A) => e` is written the same way for function types and functions; the
parser resolves it by slot:

- In a *type slot* it is `pi`: the declaration type after `:`, any binder
  annotation after `:`, a `have` type, `obtain` witness/evidence types,
  and the `change` goal.
- In a *term slot* (everywhere else) with all binders annotated it is `lam`:
  `(x: A, y: B) => e` nests to `(lam (x : A) (lam (y : B) e))`.
- In a term slot with all binders bare it is an intro chain:
  `(x, y) => e` nests to `(intro x (intro y e))`, so names are bound from
  the expected `pi` goal. Mixed annotated/bare binders are rejected.
- Fusion: a single-binder arrow whose body is directly an induction over
  its own binder fuses into the universal form, so the flagship
  `(n: Nat) => induction(n, { zero: ..., succ: ... })` denotes the legacy
  universal `(induction BASE STEP)`, and likewise for `cases` and
  `strongInduction`. (A `lam` reading would leave `n` as a scope-only
  variable, but local induction needs an introduced fact — which is why
  the legacy corpus writes `(intro (induction n ...))`. To introduce
  first and eliminate second, write `intro(n, induction(n, ...))`
  explicitly.)
- Escape hatches: `pi((x: A) => B)` and `lam((x: A) => e)` force either
  reading in any slot (for example a `pi` passed as a call argument).

A proof body that uses any goal-directed tactic (`symm`, `trans`, `rfl`,
`induction`, `cases`, `rw`, `simp`, `obtain`, `have` with a local proof,
…) needs bare binders all the way out, because only `intro` chains carry
the expected type inward; a typed arrow is an opaque lambda exactly like
the legacy `(lam …)`, under which only explicit proofs (applications,
`refl` with arguments, `refl`-checked computation) elaborate. Typed step
binders such as `succ: (k: Nat, ih: …) => succCong(…, ih)` work when the
step body is explicit.

Multi-binder arrows nest; `(x: A) => (y: B) => e` is a two-binder function.
`let x: A = v; body` is term-position `let` (legacy `(let (x : A := v) b)`).

## Proof forms

Every proof form is a call with the legacy argument order. Nine legacy
heads contain `-` or `_` and are renamed (the mapping is exact):

| Legacy            | TypeScript      |
| ----------------- | --------------- |
| `strong_induction`| `strongInduction` |
| `by_cases`        | `byCases`       |
| `by_contra`       | `byContra`      |
| `rewrite-rhs`     | `rewriteRhs`    |
| `rw-rhs`          | `rwRhs`         |
| `rw-in`           | `rwIn`          |
| `simp-in`         | `simpIn`        |
| `simp_all`        | `simpAll`       |
| `norm_num`        | `normNum`       |

All other heads are unchanged: `intro`, `induction`, `cases`, `casesEq`,
`generalize`, `symm`, `trans`, `calc`, `step`, `done`, `via`, `have`,
`obtain`, `specialize`, `change`, `apply`, `rewrite`, `rw`, `simp`,
`split`, `constructor`, `exists`, `left`, `right`, `absurd`, `exact`,
`auto`, `assumption`, `contradiction`, `omega`, `ring`, `rfl`.

Shapes (identical to the legacy shapes in `src/syntax.rs` module docs):

```ts
intro(body)                 intro(name, body)
induction(base, step)       // universal Nat goal, legacy (induction BASE STEP)
induction(n, base, step)    // local Nat fact, legacy (induction N BASE STEP)
induction(n, generalize(g, h), base, step)
induction(n, { zero: b, succ: (k, ih) => s })
induction(n, { zero: b, succ: (k, ih) => s }, generalize(g, h))
cases(l, r)                 // universal Sum/Or goal
cases(z, s)                 // universal Nat goal
cases(u)                    // universal Unit goal
cases()                     // universal Empty goal
cases(v, { inl: l, inr: r })
cases(n, { zero: z, succ: (k) => s })
cases(u, { star: b })
cases(h, base)              casesEq(h, base)   // equality fact (+ generalize)
strongInduction(step)       byCases(P, decider, t, f)
byContra(name, decider, contra)
symm(p)                     trans(mid, l, r)
calc(step(m1, p1), step(m2, p2), done(p3))
calc(via(trans), step(m, p), done(q))
have(x: T, proof, body)     have(x = v, body)
obtain(p, (w: W, e: E) => body)
change(goal, proof)         specialize(f, a, b, body)
apply(f, a, b)              apply(f)
rewrite(Eq(A, from, to), proof, body)
rewriteRhs(Eq(A, from, to), proof, body)
rw(h1, h2, body)            rw((Eq(A, f, t), proof), body)
rwRhs(h, body)              rwIn(target, eq, body)
simp(h1, h2)                simp()            simpIn(target, body)
simpAll()                   split(l, r)       constructor(w, e)
exists(w, p)                left(p)           right(p)
absurd(p)                   exact(t)
generalize(g, h)            // marker, only inside induction/cases
auto assumption contradiction omega ring normNum   // bare, or with ()
```

Notes:

- Object keys are `zero`/`succ`, `inl`/`inr`, `star`. In `induction`
  objects the `succ` arrow takes exactly two binders `(k, ih)`; in `cases`
  objects it takes exactly one `(k)`. Bare binders become `intro` chains
  (types come from the goal); fully annotated binders become `lam`s.
  The binder names rename the goal exactly like `intro`/`as` renaming.
- `obtain` arrows need fully annotated binders (the kernel cannot infer
  them); they desugar to the legacy `(obtain (w : W) (e : E) p body)`.
- `rw` steps are local equality names or `(Eqtype, proof)` pairs.
- The six goal-directed closers also accept an empty call: `auto()`.

## Limits

Numeric literals, binder nesting (`=>` arrows plus `let`), and raw nesting
depth enforce the same `MAX_NAT_LITERAL`, `MAX_BINDER_DEPTH`, and
`MAX_SYNTAX_DEPTH` caps with the same error strings as the legacy frontend.
