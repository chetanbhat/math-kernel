#import "reading.typ": checkpoint

= Contexts and substitution

We now need to keep a promise: when a term moves or a function is called,
each variable must still refer to the binder it originally meant.
Contexts tell us what is in scope. Shifting repairs distances when
scope changes. Substitution replaces a variable with a term.

== The context is a stack

Inside `lam (p : Prop). lam (h : p). h`, there are two local entries:

#table(
  columns: (auto, auto, auto),
  [*Storage position*], [*Entry*], [*Index from the body*],
  [`entries[0]`], [`p : Prop`], [`Bound(1)`],
  [`entries[1]`], [`h : p`], [`Bound(0)`],
)

Entries are stored in the order they were introduced, outermost first.
Indices count in the opposite direction, from the most recent binder.
So index `i` in a context of length `n` means storage position
`n - 1 - i`. Lookup also checks that the index is in range:

```rust
fn bound_entry(&self, i: usize) -> Option<&CtxEntry> {
    self.entries.len().checked_sub(i + 1).and_then(|j| self.entries.get(j))
}
```

If the context is empty, `Bound(0)` refers to nothing and is rejected.
A term with no references to variables outside itself is *closed*.
A term that uses variables from a surrounding context is *open*;
it can still be perfectly valid in that context.

== Why a stored type needs shifting

When `h : p` is added, its annotation `p` is read *before* `h` enters
scope. At that moment the context is just `[p]`, so the stored type is
`Bound(0)`. After adding `h`, the context is `[p, h]`. In this context
the same proposition `p` is `Bound(1)`.

```text
before pushing h:  [p]       p is Bound(0)
after pushing h:   [p, h]    p is Bound(1)
```

The stored annotation has not changed, but lookup must return a type
expressed in the *current* scope. It shifts the stored type by `i + 1`
when looking up `Bound(i)`. The extra one includes the entry's own
binder, which was absent when its annotation was read. Older entries
need additional shifts for every binder added since.

This is separate from picking the correct entry. Lookup first finds
`h`; shifting then makes the type of `h` refer to `p` correctly. The
`nested_binder_lookup` regression test guards the first part, and
dependent examples exercise the second.

== Shifting: preserve the destination

Suppose an open term refers to `a` as `Bound(0)` in context `[a]`.
Place that term under a new binder `b`. Its intended reference is
still `a`, now at `Bound(1)`. Adding one preserves the destination.

But consider the *whole* term `lam x. x`. Its body is `Bound(0)`, and
that zero is bound by the lambda inside the term. Moving the whole
lambda under another binder must leave its body alone.

`shift(t, cutoff, n)` distinguishes the two cases. It adds `n` to
indices at or above `cutoff`. Traversing a binder raises the cutoff
for its body, protecting the variables bound inside the term.

```text
shift(Bound(0), 0, 1)               = Bound(1)
shift(lam x. Bound(0), 0, 1)        = lam x. Bound(0)
shift(lam x. Bound(1), 0, 1)        = lam x. Bound(2)
```

In the last line, index one inside the lambda refers outside it.
That outside reference moves; the lambda's own variable does not.
"Free" here means free relative to the term being traversed, even if
an outer context supplies its binder.

The domain of a lambda is outside its new binder. Its body is inside.
That distinction accounts for the two different cutoffs in the code:

```rust
Term::Lam(x, d, b) => Term::Lam(
    x.clone(),
    Box::new(shift(d, cutoff, n)),
    Box::new(shift(b, cutoff + 1, n)),
),
```

`Pi`, `Sigma`, and `Let` have the same scope boundary. A let's value,
like its annotation, is read before its binder enters scope.

== Substitution: replace without capture

Calling `(lam x. x)` on `zero` should return `zero`. This is
substitution: replace uses of the lambda's variable with its argument.
The harder example is an open argument:

```text
outer context: [a]
call:          (lam x. lam y. x) a
correct result: lam y. a
```

Inside the resulting `lam y`, the use of `a` must be `Bound(1)`.
If we simply insert its old representation `Bound(0)`, we get
`lam y. y`. A new binder has *captured* the argument and changed the
program's meaning.

`subst(t, j, s)` replaces index `j` in term `t` with replacement `s`.
On entering a binder's body it increments `j`, because the target is
one binder farther away. It also shifts `s` up by one, so the
replacement's outside references survive the new binder. At the
replacement site it inserts the already-shifted `s` unchanged.

Substitution alone does not remove a binder. A function call also
needs to account for the lambda binder disappearing, which is why
the kernel has a separate helper.

== One beta step, including index cleanup

The helper `subst_top(s, t)` substitutes the argument `s` into a
lambda body `t` and removes the used binder:

```rust
pub fn subst_top(s: &Term, t: &Term) -> Term {
    shift(&subst(t, 0, &shift(s, 0, 1)), 0, -1)
}
```

Read this from the inside outward: temporarily lift the argument,
substitute for index zero, then shift down as the old binder is removed.
For our open example, `s = Bound(0)` and
`t = lam y. Bound(1)`. Here is every stage:

#table(
  columns: (1fr, 1fr),
  [*Stage*], [*Term or replacement*],
  [Lift the argument once.], [`s` becomes `Bound(1)`.],
  [Cross the `y` binder during substitution.], [Target becomes index 1; replacement becomes `Bound(2)`.],
  [Replace the body's index 1.], [`lam y. Bound(2)`],
  [Remove the old `x` binder.], [`lam y. Bound(1)`],
)

The final one still points to `a`. This example is easier to audit
than a large proof because we can say exactly which binder every
index is supposed to mean.

The same helper works in *types*. If a function returns `B(x)`,
applying it to `a` returns a term of type `B(a)`. Substitution is the
connection between dependent function calls and their result types.

== The bug that closed examples missed

An earlier implementation shifted the replacement again by `j` at
the replacement site. That looked harmless in tests with no crossed
binders: `j` was zero. It also left closed arguments such as `zero`
unchanged because there were no outside references to shift.

Open arguments under binders expose the error. The path through the
term has already shifted the replacement the required number of times;
another shift makes it point too far outward. The equality-symmetry
proof in `examples/logic.mk` exercises precisely this situation.
When reading `subst`, keep this invariant in mind: the replacement is
already expressed in the scope where it will be inserted.

#checkpoint[
Why does moving `lam x. x` under a new binder preserve its body's zero,
while moving an open `Bound(0)` changes it to one?

*Answer:* the lambda binds its own zero. The open term refers outside
itself, and its distance to that outside binder increases.
]

Sources: `shift`, `subst`, `subst_top`, and `Ctx::bound_entry` in
`src/kernel.rs`; `Kernel.Shift/Subst/SubstTop` and `Ctx.BoundEntry`
in `csharp/Kernel.cs`.
