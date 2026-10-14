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
`whnf` reduces an expression just enough to expose its outermost constructor.
`defeq` reduces the heads on both sides to weak head normal form, checks if
they match, and recursively compares their arguments.
]

In conventional programming languages like Rust, C++, or Java, there is a sharp
separation between compile time and runtime: the compiler checks types and syntax,
while execution occurs only after compilation succeeds.

In dependent type theory, this boundary dissolves. Because types can contain
arbitrary terms, determining whether two types are equivalent requires evaluating
expressions during type checking.

Consider the claim that one plus one equals two: `Eq Nat (add 1 1) 2`.
The left endpoint is `add 1 1` and the right endpoint is `2`. A purely syntactic
comparison would see two distinct expressions and fail. To determine that both
endpoints represent the same value, the type checker must evaluate `add 1 1`.

In this chapter, we build the evaluation engine of our kernel:
1. The four kinds of reduction.
2. Weak head normal form (`whnf`), our lazy evaluator.
3. Definitional equality (`defeq`), which compares terms up to computation.
4. Fuel, the safety bound that prevents non-terminating reduction from hanging the checker.

== Four Kinds of Reduction

When a term takes one step of computation, it undergoes a *reduction*.
The expression ready to be simplified is called a *redex* (reducible expression).

Our kernel implements four standard reduction rules:

#table(
  columns: (auto, 1fr, 1fr),
  [*Rule*], [*Concept*], [*Example*],
  [Beta ($beta$)], [Function application.], [`(lam x. x) zero` becomes `zero`.],
  [Delta ($delta$)], [Unfold a global definition.], [`one` unfolds to `succ zero`.],
  [Zeta ($zeta$)], [Substitute a local `let` binding.], [`let x := zero; x` becomes `zero`.],
  [Iota ($iota$)], [Case analysis / eliminator reduction.], [`fst (pair S a b)` extracts `a`.],
)

Notice how these rules connect to our earlier primitives:
- *Beta* calls `subst_top`, which we implemented in Chapter 3.
- *Delta* looks up a definition's body from the global environment. (Constants
  introduced by `axiom` have no body, so delta cannot unfold them.)
- *Zeta* looks up a local variable bound with a known value in a `let`.
- *Iota* evaluates datatype eliminators: projecting from a pair, selecting a
  branch in a sum, or stepping through natural number recursion.

== Weak Head Normal Form (WHNF)

Standard interpreters typically evaluate expressions down to fully reduced
values.

Our kernel uses a lazier strategy called *Weak Head Normal Form* (`whnf`).
The purpose of `whnf` is to peel away outermost operations just enough to expose
the outermost constructor (its head). Once the head constructor is visible,
`whnf` halts immediately, leaving nested subterms unevaluated.

Consider these two examples:

```text
Expression 1:   (lam x. x) zero
whnf result:    zero

Expression 2:   lam x. ((lam y. y) x)
whnf result:    lam x. ((lam y. y) x)
```

In Expression 1, the outermost operation is a function application. A beta step
fires, reducing the expression to `zero`.

In Expression 2, the outermost form is already an abstraction (`lam`). Even though
its body contains an unreduced application, `whnf` stops immediately because the
outermost constructor is already exposed.

The same applies to constructors:

```text
Expression:     succ ((lam x. x) zero)
whnf result:    succ ((lam x. x) zero)
```

The outer constructor is already `succ`, so the nested application remains
unevaluated.

Why is this lazy strategy effective?
In type checking, we usually only need to know the *shape* of a type to make the
next decision. For instance, when checking an application `f a`, the checker
only needs to confirm that the type of `f` reduces to a `Pi`. It does not need
to normalize the return type until arguments are applied.

== Neutral Terms

What happens if you try to evaluate code that depends on an unknown variable?

Imagine you have a variable `n : Nat` representing some arbitrary number.
Now you run a computation on `n`:

```text
natRec motive base step n
```

Can the recursor take a step?
No: because `n` is an uninstantiated variable, the kernel cannot determine whether
it will evaluate to `zero` or `succ`. The reduction is blocked.

In type theory, this is expected: an expression blocked on an unknown variable is
termed a *neutral term*.

It is simply waiting for a concrete argument to be supplied. When the enclosing
function is applied to a value such as `2`, substitution replaces `n` with
`(succ (succ zero))`, unblocking the recursor.

Here are the primary iota ($iota$) reduction rules in our kernel:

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

Each rule matches a concrete canonical constructor: once the target value is
known, the eliminator unpacks the payload and reduction proceeds.

== Definitional Equality: Comparing as Far as Needed

Now we can examine how the kernel determines whether two expressions are definitionally
equal (`defeq(a, b)`):

1. *Fast Path:* If the two syntax trees are structurally identical, return `true`
   immediately without evaluating reductions.
2. *Expose Heads:* Call `whnf` on both sides to uncover their outermost constructors.
3. *Match and Recurse:* If the outermost constructors differ, the terms are not
   definitionally equal. If they match, recursively compare their subterms under
   `defeq`.

This illustrates how `whnf` and `defeq` cooperate:
When comparing `succ ((lam x. x) zero)` against `succ zero`:
1. `whnf` on both sides leaves both heads as `succ`.
2. `defeq` observes that both heads are `succ`, and recursively compares their
   arguments: `((lam x. x) zero)` versus `zero`.
3. `whnf` reduces `((lam x. x) zero)` to `zero`.
4. Both sides are `zero`, completing the check.

`whnf` computes only as deeply as required to establish definitional equality.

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

== The Fuel Gauge: Bounding Evaluation

What happens if a user writes a non-terminating term or a computation requiring
millions of reduction steps?

To ensure termination and maintain responsiveness, the kernel equips every
computation with a *fuel* counter:

#intuition[
Fuel acts as an execution budget allocated to each check.
Every time a beta, delta, zeta, or iota reduction fires, the engine decrements
the fuel counter by one.
If the fuel counter reaches zero before checking completes, the kernel stops
and reports an `"out of fuel"` error.

Running out of fuel does not imply that a claim is false; it indicates that the
reduction budget was exhausted before the normal form could be reached.
]

Rust threads fuel as a mutable reference (`&mut u64`), while C\# threads a
shared mutable `Fuel` object. Because the counter is shared across all recursive
sub-calls, subterms cannot reset their own budget.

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
