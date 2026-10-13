#import "reading.typ": checkpoint, intuition, recap

= The language of proofs

#intuition[
Read `zero : Nat` as two separate facts stacked together. On the
left, `zero` is one actual number. On the right, `Nat` is the label
for all numbers. Now stack once more: `Nat : Type 0` says `Nat`
itself is one actual type, and `Type 0` is the label for all small
types. Proofs work the same way: `(refl Nat zero)` is one actual
piece of evidence, and `Eq Nat zero zero` is its label. This chapter
only teaches you to read those stacks. Try it now: in
`h : Eq Nat zero zero`, which side is the evidence and which is the
claim? (Answer: `h` is the evidence; the equality is the claim.)
]

The first useful distinction is between a *value*, a *type*, and a
*type of types*. Keep the little chain `zero : Nat : Type 0` in mind.
Zero is a value; `Nat` describes natural-number values; `Type 0`
classifies types such as `Nat`. This chapter extends ordinary type
checking until it can describe evidence for mathematical claims.

== Propositions as types, one function at a time

Imagine a proposition `p` and a piece of evidence `h` for it. We write
`h : p`. The proposition says what must be established; the term is
its evidence. We do not treat `p` as a Boolean that has already
evaluated to true or false.

To prove "if `p`, then `p`," accept evidence for `p` and return it.
Here is the entire proof, packaged to work for any proposition:

```lisp
(def idProp (pi (p : Prop) (pi (h : p) p))
  (lam (p : Prop) (lam (h : p) h)))
```

Read the claimed type outside in. First choose a proposition `p`.
Then supply evidence `h` of that proposition. The result must be
evidence for the same `p`. Read the body the same way: it accepts `p`,
accepts `h`, and returns `h`. There is nothing left to search for.

`pi` describes a function's type; `lam` constructs the function.
They answer two different questions, and mixing them up is the most
common beginner stumble, so let us separate them with one example.
`(pi (n : Nat) Nat)` only makes a promise: "give me a number, I give
you back a number." It computes nothing. `(lam (n : Nat) n)` keeps
that promise: "here is the function; it returns what you gave it."
Whenever you see `pi`, read "a function that..."; whenever you see
`lam`, read "here is a function that..."

#table(
  columns: (1fr, 1fr),
  [*Expression*], [*What it says*],
  [`(pi (n : Nat) Nat)`], [A function accepts a number and returns a number.],
  [`(lam (n : Nat) n)`], [Here is such a function: return the argument.],
)

An implication `p -> q` is a function type taking evidence for `p`
to evidence for `q`. A proof of an implication can be a function even
when we have no argument to call it with. Proving "if `p`, then `p`"
does not prove `p` outright.

== What makes a function dependent?

An ordinary function has a fixed result type, such as `Nat`. A
*dependent* function may have a result type that mentions its argument.
The following function takes a number `n` and returns evidence that
this very number equals itself:

```lisp
(check
  (lam (n : Nat) (refl Nat n))
  (pi (n : Nat) (Eq Nat n n)))
```

At input zero, the result type is `Eq Nat zero zero`. At input one,
it is `Eq Nat one one`. The number affects the type of the answer.
`refl` supplies reflexivity evidence; its rule comes in the equality
chapter.

This is how universal quantification enters the language. A proof of
"for every number `n`, `n = n`" is a function providing the required
evidence for whichever `n` we supply. `Pi` is the conventional name
for this dependent function type.

Pairs and tagged alternatives give us other logical shapes. Evidence
for a conjunction contains evidence for both sides. Evidence for a
disjunction selects a side and contains evidence for that side. `Empty`
has no constructor: an argument of type `Empty` would be evidence for
an impossible case. The exact pair and sum rules come later.

== Three questions the checker asks

Consider `(app (lam (n : Nat) n) zero)`. The kernel can answer three
related questions about it:

1. *Infer:* what type does the expression have? The function accepts
   `Nat`, the argument is a `Nat`, and the answer has type `Nat`.
2. *Check:* does it have the claimed type `Nat`? Infer the type and
   compare it with the claim.
3. *Compare:* does the expression compute to the same thing as `zero`?
   Yes: calling the identity function returns its argument.

Mathematical notation compresses these questions into *judgments*,
meaning claims the checker can establish:

#table(
  columns: (auto, auto, 1fr),
  [*Notation*], [*Code*], [*Read it aloud*],
  [$Gamma tack.r t : T$], [`infer`], [In the current scope, term t has type T.],
  [$Gamma tack.r t <= T$], [`check`], [Check t against the claimed type T.],
  [$Gamma tack.r a equiv b$], [`defeq`], [In the current scope, a and b agree by computation.],
)

$Gamma$ ("Gamma") records local variables in scope. The symbol
$tack.r$ separates those assumptions from the judgment being made.
Global names such as `add` live in another collection, the environment
$Delta$ ("Delta"). You can read the code without memorizing the Greek
letters: local context and global environment are the operational ideas.

#recap[
Just keep this chain: `zero : Nat : Type 0 : Type 1`. A value, then
its type, then the type of that type. Everything below is details
about keeping that chain from looping back on itself.
]

== Universes: the types of types

Here is the problem in one line. You write `(pi (A : ?) A)` and must
fill in `?` — what goes there if `A` is itself a type like `Nat`?
The answer is a universe: `A : Type 0`, so write
`(pi (A : (Type 0)) A)`. Then `Type 0` needs its own type, which is
`Type 1`, and so on. We keep stepping up one level instead of saying
"the type of all types is itself," which leads to contradictions.
That is the entire reason universes exist; the level numbers below
are just careful bookkeeping for "which step are we on?"

If `Nat` is a type, what type does `Nat` itself have? This kernel answers
`Type 0`. Then `Type 0` has type `Type 1`, and so on:

```text
zero    : Nat
Nat     : Type 0
Type 0  : Type 1
Type 1  : Type 2
```

We keep climbing rather than declaring one universe to be its own type.
The hierarchy is called *predicative*. Universe levels are part of
typing, so `Type 0` and `Type 1` are not interchangeable in this checker.

Propositions live in `Prop`. In particular, `Eq Nat zero zero : Prop`,
but the proof `(refl Nat zero)` has type `Eq Nat zero zero`. The proof
does not have type `Prop` directly. Likewise, `p : Prop` means "p is
a proposition," while `h : p` means "h proves p."

`Prop` itself has type `Type 0`. A function type whose result is a
proposition remains in `Prop` even when its argument is a type from a
higher universe. This rule is called *impredicativity*. It lets a
single proposition quantify over arbitrary types. It applies to the
whole function type; it does not say that all its inputs are proofs.

The implementation uses one numeric representation for all universes:

#table(
  columns: (1fr, 1fr),
  [*Surface notation*], [*Kernel representation*],
  [`Prop`], [`Sort(0)`],
  [`Type 0`], [`Sort(1)`],
  [`Type 1`], [`Sort(2)`],
  [`Type n`], [`Sort(n + 1)`],
)

```rust
pub type Level = u64;
pub const PROP: Level = 0;
```

The machine representation has a largest level. An operation requiring
a successor beyond it returns an error; it must never wrap around to
zero and accidentally classify a higher universe as `Prop`.

Do not confuse a natural-number term such as `zero` with a universe
level. Both involve numbers, but one is a value in the term language
and the other is bookkeeping about types.

#intuition[
Do this one with your finger. Take `lam x. lam y. x` and put your
finger on the last `x`. Step outward past one binder at a time and
count. First you pass `y`: count 0. Next you pass `x`: count 1. You
have found the binder that owns this `x`, at distance 1, so the
kernel writes `Bound(1)`. If the body had been `y`, you would stop at
the first binder and write `Bound(0)`. That is all a de Bruijn index
is: how many binders you step past to find the owner. No names are
stored, so renaming `x` to `a` changes nothing; the distance is still
1. Try `lam x. lam y. lam z. x` before reading on: you should get
`Bound(2)`.
]

== Variables as distances

Humans name variables; the kernel records how far away their binders
are. A *binder* introduces a local variable: the `x` in `lam x` is
one. Start at a variable use and walk out through binders. The nearest
one has index zero, the next has index one.

```text
named expression                body in the kernel
lam x. x                        Bound(0)
lam x. lam y. y                 Bound(0)
lam x. lam y. x                 Bound(1)
lam x. lam y. lam z. x          Bound(2)
```

These are *de Bruijn indices*. They make `lam x. x` and `lam y. y`
describe the same binding structure. Renaming a bound variable does not
change which variable the body uses. The strings on `Lam` and `Pi`
remain as printing hints; conversion ignores those hints.

Indices have a cost: moving a term into a different scope may change
the distances. The next chapter explains that bookkeeping with small
examples before showing the arithmetic.

#checkpoint[
In `lam x. lam y. x`, why is the last `x` index one?

*Answer:* `y` is the nearest binder and gets zero. The use of `x`
passes that binder to reach the next one, which gets one.
]

Sources: `Term`, `infer`, and `defeq` in `src/kernel.rs`;
`Term` in `csharp/Term.cs` and typing rules in `csharp/Typer.cs`.
