#import "reading.typ": checkpoint, intuition, recap

= Contexts and Substitution

#intuition[
Here is the one problem this chapter solves, demonstrated with real code.
Suppose you are standing outside and have a value called `a`.
Now you call the function `(lam x. lam y. x)` with `a`.

What should you get back?
Common sense says: `lam y. a`. The inner `y` was just an unused parameter passing
through, and the `a` should still refer to your original outside value `a`.

Now watch what happens with de Bruijn indices if you are not careful!
Inside `lam y`, the outside world is now *one binder further away*.
To refer to outside `a`, it must now be written as `Bound(1)`.
If you naively pasted `a` in as `Bound(0)`, you would get `lam y. Bound(0)`—which
means `lam y. y`! Your outside value was silently swallowed and turned into the
inner parameter `y`.

That horrifying silent bug is called *variable capture*. Everything in this
chapter exists to stop it dead in its tracks.
]

#recap[
Here is the core rule in one sentence: when a term moves under a new binder,
add 1 to every index that points outside, and leave every index bound inside
untouched.
]

When you first hear about substitution, it sounds delightfully simple.
You have a function call: you take the argument, find every place the parameter
appears in the function body, and replace it. How hard can that be? It sounds
like running "Find and Replace" in a text editor.

And yet, variable substitution is notoriously where compiler writers lose their
hair.

In a naive implementation, moving code across scope boundaries creates a sneaky,
silent trap called *variable capture*. Suddenly, an outside variable gets captured
by an inside binder with the same name (or the same index), and your program's
meaning changes without warning.

In this chapter, we are going to build the engine that makes substitution
bulletproof:
1. *Contexts*, to track what variables exist in scope right now.
2. *Shifting*, to renumber indices whenever a term moves under new binders.
3. *Substitution*, to plug an argument into a body and clean up the indices in
   a single, elegant sweep.

== The Context is a Stack of Plates

When the kernel checks an expression inside a function, how does it know what
variables exist? It maintains a *context*—a list of all the variables currently
in scope.

Think of the context like a stack of plates on a cafeteria counter.
Every time you enter a new `lam` or `pi`, you push a new plate onto the top of
the stack with that variable's type. When you finish checking the body and leave
the function, you pop that plate off.

Now look at this nested function:

```text
lam (p : Prop). lam (h : p). h
```

Inside the innermost body `h`, there are two binders in scope:

#table(
  columns: (auto, auto, auto),
  [*Storage array index*], [*Context entry*], [*De Bruijn index from body*],
  [`entries[0]`], [`p : Prop`], [`Bound(1)`],
  [`entries[1]`], [`h : p`], [`Bound(0)`],
)

Notice how the numbering works!
The array `entries` stores variables in the order they were introduced: `p` came
first (at array index 0), and `h` came second (at array index 1).

But de Bruijn indices count from the *most recent binder outward*.
Standing in the innermost body, `h` is right next to you at distance 0 (`Bound(0)`).
To reach `p`, you have to look past `h`, which is distance 1 (`Bound(1)`).

So if your context has length $n$, de Bruijn index $i$ lives at storage position:

```text
storage_index = n - 1 - i
```

Here is the exact lookup method in our Rust kernel:

```rust
fn bound_entry(&self, i: usize) -> Option<&CtxEntry> {
    i.checked_add(1)
        .and_then(|offset| self.entries.len().checked_sub(offset))
        .and_then(|j| self.entries.get(j))
}
```

Notice the defensive arithmetic: if the index $i$ is too large (meaning someone
wrote `Bound(99)` when only two variables exist), `checked_sub` safely fails and
returns `None`. A term that contains no references to missing outside variables
is called *closed*. A term that references variables from a surrounding context
is called *open*.

== Why a Stored Type Needs Shifting

Here is a wonderful puzzle that trips up almost every first-time kernel author.

Look at the second binder in our example: `lam (h : p)`.
When the kernel checked the annotation `p`, the variable `h` did not exist yet!
At that moment, the context was just `[p]`. Inside that one-element context,
`p` was the nearest binder, so its index was `Bound(0)`.

Now push `h` onto the context stack: `[p, h]`.
Suddenly, `h` is the new baby in the family, taking over index `0`.
In this new context, `p` is pushed back to index `1`!

```text
Before pushing h:  context is [p]       --> p is Bound(0)
After pushing h:   context is [p, h]    --> p is Bound(1)
```

The stored type annotation sitting inside the context entry hasn't changed—it
still literally says `Bound(0)`. But if the kernel looked it up and returned
`Bound(0)` inside the new scope, it would accidentally say that `h` has type `h`!

To fix this, whenever the kernel looks up `Bound(i)` in the context, it must
*shift* the retrieved type by `i + 1`. The $+1$ accounts for the entry's own
binder, plus any binders that were pushed on top of it since.

== Shifting: Keeping Your Aim True

Let's make sure we understand *shifting* in all its glory.

Imagine you have a piece of code that refers to variable `Bound(0)` in context
`[a]`. That index points straight at `a`.
Now you pick up that piece of code and tuck it inside a new wrapper: `lam b. (...)`.
If you want that variable to still point at `a`, you must increase its index to
`Bound(1)`. Why? Because `b` is now in between! Adding 1 preserves where the
variable was pointing.

Now here is the catch. What if the code you are moving is a *closed* function,
like `lam x. Bound(0)`?
The `Bound(0)` inside that lambda points to its *own* parameter `x`!
When you move that entire lambda under `lam b`, its internal `Bound(0)` should
*not* change! It should still point to `x`, not `b`!

This means we need a way to say: "Only bump indices that point outside the term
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

Both shifting and substitution share a single, beautiful traversal function in
Rust called `map_vars`:

```rust
Term::Lam(x, d, b) => Term::Lam(x.clone(), child(d)?, body(b)?),
```

The parameter type `d` (the domain) is outside the new binder, so `child` visits
it at the current depth. The function body `b` is *inside* the new binder, so
`body` visits it with the depth incremented by 1.

== Substitution: Replacing Without Capture

Now we are ready for the main event: calling a function.

When you call `(lam x. x)` with `zero`, you want to get `zero` back.
In de Bruijn terms:
1. The parameter binder `lam x` disappears.
2. Every occurrence of `Bound(0)` that belonged to `x` gets replaced with the
   argument `zero`.

What if the argument being passed in is an *open* term that mentions variables
from an outer scope?

```text
Outer context:  [a]
Function call:  (lam x. lam y. x) a
Goal:           lam y. a
```

Let's trace this step by step:

#intuition[
Let's follow the substitution by hand:
1. We start with the argument `s = a` (which is `Bound(0)` in the outer scope)
   and the body `t = lam y. Bound(1)`.
2. We walk inside `lam y`. Because we stepped under a binder, our traversal
   depth is now `1`.
3. We see `Bound(1)`. The index matches our current depth (1)! That means this
   is the exact variable being substituted.
4. We want to insert `s`. But wait! Because we are now sitting inside `lam y`,
   any reference to the outside world needs to be lifted by our current depth (1).
   So we compute `lift(s, depth = 1)`, which turns `Bound(0)` into `Bound(1)`.
5. We insert `Bound(1)` into the body.

The final result is `lam y. Bound(1)`.
Standing inside `lam y`, index 1 hops over `y` and points straight at outside `a`!
Capture was completely avoided.
]

== One Beta Step: Cleaning Up Indices

In logician-speak, evaluating a function call is called a *$\beta$-reduction*
(beta reduction).

When a function call fires, three things happen simultaneously to the indices
inside the body:

#table(
  columns: (auto, 1fr, 1fr),
  [*Variable index*], [*What it refers to*], [*Action taken*],
  [`i < depth`], [Bound locally inside this body.], [Keep `Bound(i)` unchanged.],
  [`i == depth`], [The parameter being substituted.], [Replace with argument `s`, lifted by `depth`.],
  [`i > depth`], [An outer variable from beyond the function.], [Decrement to `Bound(i - 1)` (binder vanished!).],
)

Look at that third row! Because the function's outer binder was consumed by the
call, all outer variables are now one step closer. So their indices must decrease
by 1!

Here is the complete substitution implementation from `src/kernel.rs`:

```rust
pub fn subst_top(s: &Term, t: &Term) -> Result<Term, String> {
    map_vars(t, 0, &|i, depth| match i.cmp(&depth) {
        std::cmp::Ordering::Less => Ok(Term::Bound(i)),
        std::cmp::Ordering::Equal => lift(s, depth),
        std::cmp::Ordering::Greater => Ok(Term::Bound(i - 1)),
    })
}
```

Notice how compact that is! Just six lines of Rust. Every case is handled:
- If `i < depth`, it's an inner variable: leave it alone.
- If `i == depth`, it's our target: insert the argument, lifted by `depth`.
- If `i > depth`, it's an outer variable: slide it down by 1.

The exact same `subst_top` function is used for *types*. In a dependent function
type `(x : A) -> B(x)`, calling the function on an argument `a` produces a result
of type `B(a)`. We substitute `a` directly into the return type `B` using the
very same code!

== The Bug That Closed Tests Missed

Here is a cautionary tale from the development of this kernel that every compiler
hacker will appreciate.

An earlier version of this codebase had a bug: at the replacement site, it
performed an extra shift by an offset `j`. When testing simple closed programs
like `(add 1 1)`, everything worked flawlessly. Why? Because closed terms like
`1` have no outer variables to shift! The bug was completely invisible.

It was only when we started writing genuine mathematical proofs—specifically,
the symmetry of equality in `examples/logic.mk`, which passes open terms under
nested binders—that the bug suddenly blew up!

To make sure that never happens again, our test suite contains
`tests/substitution.txt`, which runs property tests across every single
constructor, comparing the de Bruijn index substitution against an independent
name-based resolver.

#checkpoint[
Suppose we take the expression `lam x. x` and move it under a new outer binder
`lam y. (...)`. Why does the `Bound(0)` inside the inner lambda remain `0`,
while an open variable `Bound(0)` would change to `1`?

*Answer:* The lambda `lam x. x` is a closed term. Its `Bound(0)` refers to its
own binder `x`, which moved along with it! An open `Bound(0)` points to the
outside world, and that outside world is now one extra binder further away.
]

Sources: Check out `map_vars`, `shift`, `subst_top`, and `Ctx::bound_entry` in
`src/kernel.rs`; or their twins in `csharp/Kernel.cs`.
