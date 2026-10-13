#import "reading.typ": checkpoint, intuition, recap

= Contexts and substitution

#intuition[
Here is the only problem this chapter solves, shown once with real
terms. Suppose the outside world has a value `a`, and you call
`(lam x. lam y. x)` on `a`. You expect `lam y. a` back: the inner `y`
was just passing through, and `a` should still mean the outside `a`.
But inside `lam y. a`, that `a` is now one binder away, so it must be
written `Bound(1)`. If you pasted `a` in unchanged as `Bound(0)`,
you would get `lam y. y` — a different function that ignores the
outside world entirely. That silent flip from "outside `a`" to
"inner `y`" is called capture, and everything below exists to stop
it. Contexts record which binders surround a term, shifting renumbers
terms when binders are added, and substitution pastes an argument in
while renumbering it so capture cannot happen.
]

#recap[
One sentence: when a term moves under a new binder, add 1 to every
index that points outside, and leave indices bound inside untouched.
]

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
`n - 1 - i`.

Make it concrete. Introduce `p` first, then `h`, so storage is
`[p, h]`. Now stand in the body and look outward: `h` is nearest
(index 0), `p` is one step behind it (index 1). The list never
reorders; only "how far back from the end" changes. With length 2,
index `i` lives at position `2 - 1 - i`, which is the formula below.

Lookup also checks that the index is in range:

```rust
fn bound_entry(&self, i: usize) -> Option<&CtxEntry> {
    i.checked_add(1)
        .and_then(|offset| self.entries.len().checked_sub(offset))
        .and_then(|j| self.entries.get(j))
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
Both shifting and substitution use one traversal, `map_vars`, which
records this distinction once:

```rust
Term::Lam(x, d, b) => Term::Lam(x.clone(), child(d)?, body(b)?),
```

`child` keeps the current depth; `body` increases it by one. `Pi`,
`Sigma`, and `Let` have the same scope boundary. A let's value, like
its annotation, is read before its binder enters scope. `Sum` has
no binder at all. Index arithmetic is checked: overflow, underflow,
and shifting a free reference into a local binder are errors.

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

A function call both replaces a variable and removes its binder.
The kernel handles those operations together, so there is no separate
substitution function with another copy of every constructor's scope rules.

#intuition[
Work the opening example by hand, in three slow steps. Start: `s`
is the outside `a`, written `Bound(0)`, and the body is
`lam y. Bound(1)` (the `1` means "the outer `x`"). Step 1: cross into
`lam y`, so depth becomes 1. Step 2: the body index `1` equals the
depth, so this is exactly the variable being replaced; paste `s`
in, but first lift it by the depth: `lift(Bound(0), 1) = Bound(1)`.
Step 3: read the result: `lam y. Bound(1)` still points past `y` to
the outside `a`. If you had skipped the lift you would read
`lam y. Bound(0)`, which points at `y` — capture. Every
`lift(s, d)` below is Step 2 happening at depth `d`.
]

== One beta step, including index cleanup

In plain words: calling a function removes one binder and pastes the
argument in its place. Variables bound inside the body do not move.
Variables that pointed past the removed binder move one step closer
(`i` becomes `i - 1`). The pasted argument is lifted by how deeply
it lands, so its own outward pointers still reach the same binders.

The helper `subst_top(s, t)` substitutes argument `s` into lambda body
`t`. At traversal depth `d`, each variable has exactly one meaning:

#table(
  columns: (auto, 1fr, 1fr),
  [*Index*], [*Meaning*], [*Result*],
  [`i < d`], [Bound inside the traversed term.], [Keep `Bound(i)`.],
  [`i = d`], [The binder being removed.], [Insert `s` lifted by `d`.],
  [`i > d`], [A reference past the removed binder.], [Use `Bound(i - 1)`.],
)

```rust
pub fn subst_top(s: &Term, t: &Term) -> Result<Term, String> {
    map_vars(t, 0, &|i, depth| match i.cmp(&depth) {
        std::cmp::Ordering::Less => Ok(Term::Bound(i)),
        std::cmp::Ordering::Equal => lift(s, depth),
        std::cmp::Ordering::Greater => Ok(Term::Bound(i - 1)),
    })
}
```

`lift(s, d)` is a checked shift by `d` with cutoff zero. The argument
is lifted only where it is inserted. There is no temporary lift for
the disappearing binder and no final traversal to undo that lift.

For our open example, `s = Bound(0)` and `t = lam y. Bound(1)`.
Crossing `y` sets depth to one. The body's index equals that depth,
so we insert `lift(s, 1) = Bound(1)`. The result is `lam y. Bound(1)`,
which still refers to the outside `a`. A reference to `y` itself
would have index zero and remain untouched.

The same helper works in *types*. If a function returns `B(x)`,
applying it to `a` returns a term of type `B(a)`. Substitution is the
connection between dependent function calls and their result types.

== The bug that closed examples missed

An earlier implementation shifted the replacement again by `j` at
the replacement site. That looked harmless in tests with no crossed
binders: `j` was zero. It also left closed arguments such as `zero`
unchanged because there were no outside references to shift.

Open arguments under binders expose the error. The current algorithm
lifts the original replacement exactly once, by the insertion depth.
The equality-symmetry proof in `examples/logic.mk` exercises this
situation. The shared `tests/substitution.txt` templates also check
every constructor against independent name resolution: substitute in
the named syntax, resolve names, and compare with kernel substitution.

#checkpoint[
Why does moving `lam x. x` under a new binder preserve its body's zero,
while moving an open `Bound(0)` changes it to one?

*Answer:* the lambda binds its own zero. The open term refers outside
itself, and its distance to that outside binder increases.
]

Sources: `map_vars`, `shift`, `subst_top`, and `Ctx::bound_entry` in
`src/kernel.rs`; `Kernel.MapVars/Shift/SubstTop` and `Ctx.BoundEntry`
in `csharp/Kernel.cs`.
