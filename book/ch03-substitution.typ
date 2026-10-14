#import "reading.typ": checkpoint, intuition, recap

= Contexts and Substitution

#intuition[
Here is the core problem this chapter addresses, demonstrated with a small example:
Suppose you have a free variable `a` in an outer scope.
Now consider the function `(lam x. lam y. x)` applied to `a`.

What should the result be?
The outer lambda binds `x`, which is replaced by `a`. The inner lambda `lam y`
does not use its parameter, so the expected result is `lam y. a`.

Now observe what happens with de Bruijn indices if indices are not adjusted:
Inside `lam y`, the outer scope is now *one binder further away*.
To refer to the outer `a`, its index must increase to `Bound(1)`.
If you naively inserted `a` as `Bound(0)`, you would obtain `lam y. Bound(0)`—which
means `lam y. y`! The outer variable would be captured by the inner binder `y`.

This error is called *variable capture*, and avoiding it is the primary challenge
of substitution.
]

#recap[
When a term moves under a new binder, increment every index pointing to an
enclosing scope, and leave every index bound locally untouched.
]

Variable substitution appears simple at first glance: given a function call,
take the argument, find each occurrence of the parameter in the body, and replace
it.

In an implementation with bound variables, however, moving code across scope
boundaries requires precise bookkeeping to avoid *variable capture*. A variable
meant to refer to an outer definition must not accidentally bind to an inner
parameter.

In this chapter, we build the three components that make substitution sound:
1. *Contexts*, to track which variables are in scope and their types.
2. *Shifting*, to adjust indices whenever a term moves under or out of binders.
3. *Substitution*, to replace a parameter with an argument and adjust remaining
   indices in a single traversal.

== The Context as an Innermost-First Stack

When the kernel type-checks an expression inside a function, it maintains a
*context* ($Gamma$) recording all local variables currently in scope.

Our kernel implements the context as an immutable, persistent stack (`Ctx`):

```rust
struct CtxEntry {
    ty: Term,
    val: Option<Term>,
}

struct CtxNode {
    entry: CtxEntry,
    parent: Option<std::rc::Rc<CtxNode>>,
}

pub struct Ctx {
    head: Option<std::rc::Rc<CtxNode>>,
    len: usize,
}
```

The stack is organized innermost-first: `head` corresponds directly to `Bound(0)`
(the most recently introduced binder). Extending a context is an $O(1)$ operation:
it allocates a single `CtxNode` pointing to the previous `head`, sharing structure
with the parent scope.

Consider this nested abstraction:

```text
lam (p : Prop). lam (h : p). h
```

Inside the body `h`, two binders are in scope:

#table(
  columns: (auto, auto, auto),
  [*Stack position*], [*Context entry*], [*De Bruijn index from body*],
  [`head`], [`h : p`], [`Bound(0)`],
  [`head.parent`], [`p : Prop`], [`Bound(1)`],
)

Notice how the de Bruijn index corresponds directly to the number of `parent` links:
- `Bound(0)` is the immediate `head` entry (`h`).
- `Bound(1)` is one link outward (`p`).

Here is the context lookup implementation in `src/kernel.rs`:

```rust
fn bound_entry(&self, i: usize) -> Option<&CtxEntry> {
    if i >= self.len {
        return None;
    }
    let mut node = self.head.as_deref()?;
    for _ in 0..i {
        node = node.parent.as_deref()?;
    }
    Some(&node.entry)
}
```

If the requested index $i$ exceeds the context length `self.len`, `bound_entry`
returns `None`, indicating an unbound variable error. A term with no references
to missing variables is called *closed*; a term referencing variables from an
enclosing context is called *open*.

== Why Stored Types Require Shifting

Consider what happens when the second binder in our example is entered: `lam (h : p)`.
When the kernel checked the type annotation `p`, the variable `h` was not yet in
scope. In that single-element context `[p]`, `p` was at distance 0 (`Bound(0)`).

When `h` is pushed onto the stack, the context becomes `[p, h]`.
`h` now occupies index `0`. In this extended context, `p` is pushed back to index `1`:

```text
Before pushing h:  context is [p]       --> p is Bound(0)
After pushing h:   context is [p, h]    --> p is Bound(1)
```

The stored type annotation in the entry for `p` still contains `Bound(0)`.
Therefore, whenever the kernel retrieves an entry at index $i$, it must *shift*
the retrieved type by $i + 1$. The $+1$ accounts for the entry's own binder plus
all subsequent binders introduced on top of it.

== Shifting Free Variables

Shifting adjusts variable indices when an expression is moved across binder
boundaries.

Suppose an expression contains `Bound(0)` in context `[a]`, pointing to `a`.
If we move that expression inside an additional wrapper `lam b. (...)`, the index
must increase to `Bound(1)` to continue pointing to `a`, because `b` now intervenes.

However, if the expression being moved contains a *closed* lambda, such as
`lam x. Bound(0)`:
The `Bound(0)` inside points to its own parameter `x`. When moved under `lam b`,
its internal `Bound(0)` must remain unchanged, because `x` moved with it.

We distinguish these cases using a `cutoff` parameter: only indices greater than
or equal to the current binder depth are shifted:
we are moving."

That is what the `cutoff` parameter does in our `shift` function:

```text
shift(Bound(0), cutoff = 0, by = 1)          = Bound(1)
shift(lam x. Bound(0), cutoff = 0, by = 1)   = lam x. Bound(0)
shift(lam x. Bound(1), cutoff = 0, by = 1)   = lam x. Bound(2)
```

Look at that third line: inside the lambda, `Bound(1)` pointed to something
*outside* the lambda. So as we walked under the lambda's binder, the cutoff
increased to 1. The variable's index (1) was greater than or equal to the cutoff,
so it got shifted to 2! But a `Bound(0)` would be strictly less than the cutoff,
so it would stay safely untouched.

Both shifting and substitution share a single variable traversal function in
Rust called `map_vars`:

```rust
Term::Lam(x, d, b) => Term::Lam(x.clone(), child(d)?, body(b)?),
```

The parameter type `d` (the domain) is outside the new binder, so `child` visits
it at the current depth. The function body `b` is *inside* the new binder, so
`body` visits it with the depth incremented by 1.

== Substitution: Replacing Without Capture

Now consider function application: when `(lam x. x)` is applied to `zero`, the
call evaluates to `zero`.
In de Bruijn terms:
1. The parameter binder `lam x` is removed.
2. Every occurrence of `Bound(0)` referencing `x` is replaced with the argument
   `zero`.

When the argument being supplied is an *open* term referencing variables from an
outer scope:

```text
Outer context:  [a]
Function call:  (lam x. lam y. x) a
Goal:           lam y. a
```

Let's trace this step by step:

#intuition[
Tracing substitution for `(lam x. lam y. x) a`:
1. The argument is `s = a` (`Bound(0)` in the outer scope), and the body is
   `t = lam y. Bound(1)`.
2. Stepping under `lam y`, the traversal depth becomes `1`.
3. Encountering `Bound(1)`, the index matches the current depth (`1`), identifying
   the variable being replaced.
4. Because the target occurrence sits inside `lam y`, references in `s` to the
   outer scope must be lifted by the current depth (`1`). Computing
   `lift(s, depth = 1)` turns `Bound(0)` into `Bound(1)`.
5. The lifted term `Bound(1)` is inserted into the body.

The result is `lam y. Bound(1)`. Inside `lam y`, index 1 skips past `y` and points
directly to the outer `a`.
]

== Beta Reduction: Reindexing Across Eliminated Binders

In type theory, evaluating a function call is called a *$\beta$-reduction*
(beta reduction).

When a function call evaluates, three cases arise for variables within the body:

#table(
  columns: (auto, 1fr, 1fr),
  [*Variable index*], [*Scope*], [*Action taken*],
  [`i < depth`], [Bound locally inside this body.], [Keep `Bound(i)` unchanged.],
  [`i == depth`], [The parameter being substituted.], [Replace with argument `s`, lifted by `depth`.],
  [`i > depth`], [Enclosing variable beyond the function.], [Decrement to `Bound(i - 1)` (binder removed).],
)

Because the function's outer binder was consumed by the application, all outer
variables are now one step closer, so their indices decrease by 1.

Here is the substitution implementation from `src/kernel.rs`:

```rust
pub fn subst_top(s: &Term, t: &Term) -> Result<Term, String> {
    map_vars(t, 0, &|i, depth| match i.cmp(&depth) {
        std::cmp::Ordering::Less => Ok(Term::Bound(i)),
        std::cmp::Ordering::Equal => lift(s, depth),
        std::cmp::Ordering::Greater => Ok(Term::Bound(i - 1)),
    })
}
```

The logic covers every case:
- `i < depth`: internal variables remain intact.
- `i == depth`: replaced by the argument, lifted by `depth`.
- `i > depth`: external variables shift down by 1.

The same `subst_top` function handles dependent return types. In a dependent
function type `(x : A) -> B(x)`, calling the function on an argument `a` yields
a result of type `B(a)`. We substitute `a` into the return type `B` using the
exact same function.

== Testing Open Terms vs Closed Terms

An earlier version of this codebase contained a subtle substitution defect: at
the replacement site, it applied an extra shift by an offset $j$.

In simple closed test cases like `add 1 1`, there were no free variables to shift,
so the entire closed test suite passed without error. The discrepancy only
became apparent when open terms were passed under nested binders—specifically,
in the symmetry proof in `examples/logic.mk`.

To ensure substitution remains correct across all forms, `tests/substitution.txt`
contains extensive regression tests across every constructor, verifying de Bruijn
index operations against an independent name-based oracle.

#checkpoint[
Suppose we take the expression `lam x. x` and move it under a new outer binder
`lam y. (...)`. Why does the `Bound(0)` inside the inner lambda remain `0`,
while an open variable `Bound(0)` would change to `1`?

*Answer:* The expression `lam x. x` is a closed term. Its `Bound(0)` refers to
its own binder `x`, which moved along with it. An open `Bound(0)` points to the
enclosing scope, which is now one additional binder further away.
]

Sources: Check out `map_vars`, `shift`, `subst_top`, and `Ctx::bound_entry` in
`src/kernel.rs`; or their twins in `csharp/Kernel.cs`.
