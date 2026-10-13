#import "reading.typ": checkpoint, intuition, recap

= Reduction and Equality

#intuition[
Think of an ordinary math expression: `(2 + 3) * 4`.
If someone asks you: "Is the outermost operation a multiplication?", you can
answer "Yes!" in a split second, without calculating `2 + 3` at all.

Now suppose they ask: "Does that expression equal 20?"
Now you *must* do the work: first you simplify the inside (`5 * 4`), and then you
multiply to get `20`.

Our kernel does the exact same two-step dance:
- `whnf` (weak head normal form) is the first move: it simplifies *only* the
  outermost layer until the shape of the term is revealed (`succ`, `lam`, `pair`, etc.),
  and then immediately stops.
- `defeq` (definitional equality) is the second move: it calls `whnf` on both
  sides to see if their outer shapes match. If they do, it steps inside and
  recursively compares the pieces.
]

#recap[
`whnf` means: simplify the outside just enough to see what constructor is in
charge, then stop.
`defeq` means: reveal the heads on both sides, check if they match, and recurse
on their subterms.
]

If you have programmed in Rust, C++, or Java, you are accustomed to a strict,
unforgiving iron curtain between *compile time* and *runtime*.

At compile time, the compiler parses your code, checks types, and rejects typos.
At runtime, the CPU takes over, evaluates expressions, and crunches numbers.
The compiler doesn't run your functions while checking them; it just verifies
their signatures.

In a dependent type theory, that curtain is torn right down.

Remember our theorem that one plus one equals two: `Eq Nat (add 1 1) 2`.
The type checker looks at the left endpoint (`add 1 1`) and the right endpoint
(`2`). If the checker only did dumb textual comparison, it would throw up its hands
and say, "Sorry, the string `'add 1 1'` does not match the string `'2'`!"

To be smart enough to know that `add 1 1` and `2` are really the same thing,
*the type checker must be an interpreter*. It must execute your code right
in the middle of type checking!

In this chapter, we will build the evaluation engine of our kernel:
1. The four kinds of reduction.
2. Weak head normal form (`whnf`), our lazy evaluator.
3. Definitional equality (`defeq`), which compares terms up to computation.
4. Fuel, the safety brake that prevents infinite loops from hanging the compiler.

== Four Greek Names for Familiar Operations

When a term computes one step forward, logicians say it undergoes a *reduction*.
The expression ready to be simplified is called a *redex* (short for reducible
expression).

Logicians love naming these steps after Greek letters. Don't let the ancient
alphabet intimidate you—these are operations you use every single day in your
code:

#table(
  columns: (auto, 1fr, 1fr),
  [*Rule*], [*Everyday programming concept*], [*Example*],
  [Beta ($beta$)], [Call a function with an argument.], [`(lam x. x) zero` becomes `zero`.],
  [Delta ($delta$)], [Look up and inline a global definition.], [`one` unfolds to `succ zero`.],
  [Zeta ($zeta$)], [Replace a local `let` variable with its value.], [`let x := zero; x` becomes `zero`.],
  [Iota ($iota$)], [Pattern match / select a constructor's case.], [`fst (pair S a b)` extracts `a`.],
)

Look at how cleanly our earlier pieces click into place:
- *Beta* is just calling `subst_top`, which we built in Chapter 3!
- *Delta* looks up a definition's body from the global environment. (If something
  is declared as an `axiom`, it has no body, so delta cannot unfold it.)
- *Zeta* looks up a local variable that was bound with a value in a `let`.
- *Iota* is the evaluation rule for each datatype's eliminator: unpacking a
  pair, following a branch in a sum, or stepping through natural number recursion.

== Peeling the Onion: Weak Head Normal Form (WHNF)

When an interpreter runs your code, it usually evaluates everything all the way
down to a final, concrete value.

Our kernel is much lazier, and for a very good reason! It uses a function called
`whnf`, which stands for *Weak Head Normal Form*.

The sole mission of `whnf` is to peel away the outside layers of an expression
just enough to expose its outermost constructor (its "head"). Once the outer
constructor is visible, `whnf` stops immediately! It does not bother evaluating
the arguments tucked away inside.

Look at these two examples:

```text
Expression 1:   (lam x. x) zero
whnf result:    zero

Expression 2:   lam x. ((lam y. y) x)
whnf result:    lam x. ((lam y. y) x)
```

In Expression 1, the outermost operation is a function call. It can take a beta
step, so `whnf` evaluates it, yielding `zero`.

In Expression 2, the outermost shape is *already a lambda*! Even though there is
a juicy function call sitting inside its body, `whnf` refuses to touch it.
Why? Because the head is already exposed!

The same thing happens with constructors:

```text
Expression:     succ ((lam x. x) zero)
whnf result:    succ ((lam x. x) zero)
```

The outer constructor is already `succ`. The inner function call remains
completely unevaluated.

Why is this laziness so brilliant?
Because in type checking, you often only need to know the *shape* of a type to
make your next decision. For instance, when checking a function call `f a`, the
checker only needs to know if the type of `f` is a `Pi`. It doesn't care what
complex math is happening inside the codomain yet! Peeling only the head saves
massive amounts of unnecessary computation.

== When Code Gets Stuck: Neutral Terms

What happens if you try to evaluate code that depends on an unknown variable?

Imagine you have a variable `n : Nat` representing some arbitrary number.
Now you run a computation on `n`:

```text
natRec motive base step n
```

Can the recursor take a step?
No! It has no idea whether `n` is `zero` or `succ of something`. It is completely
stuck!

In our kernel, that is not an error! A term that cannot reduce any further
because it is blocked by an unknown variable is called a *neutral term*.

It is simply waiting for someone to provide a concrete value for `n`. Once
somebody calls this function with `2`, substitution will replace `n` with
`(succ (succ zero))`, and the gears of computation will start turning again.

Here are the primary iota ($iota$) reduction rules in our kernel. Notice how
each one inspects a constructor and picks the corresponding result:

#table(
  columns: (1fr, 1fr),
  [*Term waiting to compute*], [*Result after iota reduction*],
  [`natRec m z s zero`], [`z`],
  [`natRec m z s (succ p)`], [`s p (natRec m z s p)`],
  [`eqRec A a m h a (refl A a)`], [`h`],
  [`fst (pair S a b)`], [`a`],
  [`snd (pair S a b)`], [`b`],
  [`sumRec m l r (inl S a)`], [`l a`],
  [`sumRec m l r (inr S b)`], [`r b`],
  [`unitRec m h star`], [`h`],
)

Every single one of these is just pattern matching! When the target constructor
becomes known, the eliminator unpacks the payload and continues.

== Definitional Equality: Comparing as Far as Needed

Now we can understand how the kernel decides if two expressions are equal.
The function is called `defeq(a, b)` (definitional equality).

It follows a tidy three-step recipe:

1. *The Fast Path:* Are the two syntax trees already byte-for-byte identical?
   If yes, return `true` immediately! No computation needed.
2. *Expose the Heads:* Call `whnf` on both sides to uncover their outermost
   constructors.
3. *Match and Recurse:* If the outermost constructors are different, the terms
   are not equal. If they match, recursively call `defeq` on their children!

Notice how beautifully `whnf` and `defeq` cooperate!
If we compare `succ ((lam x. x) zero)` against `succ zero`:
1. `whnf` on both sides leaves both heads as `succ`.
2. `defeq` sees that both heads are `succ`, so it steps inside and compares their
   arguments: `((lam x. x) zero)` versus `zero`.
3. Now `whnf` reduces `((lam x. x) zero)` to `zero`.
4. Both sides are `zero`—they match!

`whnf` only computed as deep as was strictly necessary to satisfy the comparison.

*(Design note: Some proof assistants include an "eta" rule, which says that
a function `f` is definitionally equal to `lam x. f x`. Our mini-kernel does not
include eta reduction. Keeping the conversion rules minimal makes our kernel
easier to audit and verify.)*

== Equality by Computation vs Equality with Evidence

In type theory, there are two completely different kinds of equality, and keeping
them straight is one of the hallmarks of a good type theorist:

#table(
  columns: (1fr, 1fr),
  [*Definitional equality*], [*Propositional equality*],
  [Established silently by the kernel running `defeq`.], [A mathematical proposition written `Eq A x y`.],
  [Requires zero proof; happens by automatic computation.], [Requires evidence, such as `refl` or an inductive proof.],
  [Example: `1 + 1` and `2` are definitionally equal.], [Example: `add zero n = n` for an unknown variable `n`.],
)

When two terms are definitionally equal, you can prove their equality using the
rubber stamp `refl` (reflexivity).

When two terms get stuck on an unknown variable—like `add zero n` and `n`—they
are *not* definitionally equal. The compiler's automatic evaluator cannot bridge
the gap. To establish that they are equal, you must write an inductive proof
using `natRec`!

== The Fuel Gauge: Putting a Brake on the Engine

There is one final, crucial engineering question.
What if someone writes a definition that loops forever? Or what if a term requires
ten trillion reduction steps to evaluate?

We don't want our type checker to freeze the user's computer or crash with a
stack overflow.

To protect against this, our kernel equips every computation with a *fuel gauge*:

#intuition[
Think of fuel as a pocketful of coins you hand the checker before it starts,
say 10,000 coins.
Every single time a beta, delta, zeta, or iota step fires, the engine spends
exactly one coin.
If the fuel gauge hits zero before checking finishes, the kernel immediately
halts and prints an error: `"out of fuel"`.

Crucially, running out of fuel does *not* mean your theorem is false!
It simply means: "I ran out of time before I could verify your claim."
]

Rust passes fuel as a shared mutable reference (`&mut u64`), and C\# passes a
shared mutable `Fuel` object. Because the counter is shared across all nested
calls, a sneaky subterm cannot secretly refresh its own budget.

#checkpoint[
Suppose we evaluate the expression `lam x. ((lam y. y) x)` with `whnf`.
Does it evaluate the inner function call?

*Answer:* No! The outermost shape of the expression is already a lambda (`Lam`).
Because its head constructor is already exposed, `whnf` stops immediately.
Only if a later comparison needs to inspect the body will the inner beta step
be evaluated.
]

Sources: Check out `whnf` and `defeq` in `src/kernel.rs`;
or `Kernel.Whnf` and `Kernel.Defeq` in `csharp/Kernel.cs`.
