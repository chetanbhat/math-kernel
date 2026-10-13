#import "reading.typ": checkpoint, intuition, recap

= The Language of Proofs

#intuition[
Look at the expression `zero : Nat` as a simple label on a box. On the left,
`zero` is the actual value inside the box. On the right, `Nat` is the label
saying what kind of thing it is. Now take one step back: what labels `Nat`?
`Nat : Type 0`! Here `Nat` is the item, and `Type 0` is the label for all
ordinary data types.

Here is the grand secret of the whole book: proofs use the exact same boxes.
When you write `(refl Nat zero) : Eq Nat zero zero`, the term `(refl Nat zero)`
is an actual piece of evidence, and `Eq Nat zero zero` is the theorem it establishes.
Whenever you see `a : B`, just ask: "is `a` the evidence and `B` the claim?"
Yes, always.
]

In any programming language, the very first chapter of the manual teaches you
the vocabulary. In C or Java, you learn about `int`, `String`, classes, and
functions. In Python or JavaScript, you learn about numbers, dictionaries, and
closures.

Our language is astonishingly small—far smaller than Python or C. But it has a
superpower: the exact same building blocks that calculate numbers also express
mathematical theorems and construct flawless proofs.

To make that work without losing our minds, we will start with a gentle three-step
ladder:

1. A *value* is a piece of data, like `zero` or `(succ zero)`.
2. A *type* classifies a value, like `Nat`.
3. A *universe* classifies a type, like `Type 0`.

Keep that three-tier chain—`zero : Nat : Type 0`—tucked in your back pocket.
Whenever the theory starts to feel abstract, pull that chain out and anchor
yourself.

== Propositions as Types, One Function at a Time

Suppose someone hands you a proposition $P$. In high school geometry or formal
logic, you might think of $P$ as a Boolean statement that is either `true` or
`false`.

In our kernel, we take a completely different view: we treat $P$ as a *type*.
Evidence for $P$ is an expression $h$ whose type is $P$. We write:

```text
h : P
```

Think of $P$ as an unsolved quest or a specification, and think of $h$ as the
completed artifact that satisfies it. If you can actually build an $h$ of type
$P$, then congratulations—you have proved $P$! If the type $P$ is empty and has
no possible terms, then $P$ has no proof.

Now let's prove our very first theorem: "If $P$ is true, then $P$ is true."

In everyday programming, how do you turn an input into an output of the same
type? You write an identity function!

```lisp
(def idProp (pi (p : Prop) (pi (h : p) p))
  (lam (p : Prop) (lam (h : p) h)))
```

Let's read this together, slow and steady.

First, look at the type being claimed: `(pi (p : Prop) (pi (h : p) p))`.
It says: "First, give me any proposition `p`. Next, give me evidence `h` that
`p` holds. In return, I promise to give you back evidence that `p` holds."

Now look at the body that keeps that promise: `(lam (p : Prop) (lam (h : p) h))`.
It accepts the proposition `p`, accepts the evidence `h`, and immediately hands
`h` back to the caller!

There was no mysterious logical deduction, no divine inspiration, and no hand-waving.
Proving the implication was literally just writing the identity function.
An implication $P -> Q$ is nothing more and nothing less than a function that
transforms evidence for $P$ into evidence for $Q$.

== The Promise vs The Delivery: Pi vs Lam

Mixing up `pi` and `lam` is the single most common stumble for newcomers, so
let's clear it up right now with a crystal-clear distinction:

- `pi` is a *type*. It makes a promise about what a function takes and returns.
- `lam` is a *term*. It is the actual code that delivers on that promise.

#table(
  columns: (1fr, 1fr),
  [*Expression*], [*What it means*],
  [`(pi (n : Nat) Nat)`], [The type: "A function that takes a number and returns a number."],
  [`(lam (n : Nat) n)`], [The term: "Here is the code: return the argument `n`."],
)

Think of `pi` like an interface or a function signature in TypeScript:
`type IntToInt = (n: number) => number`. It doesn't run anything; it just
describes a shape. Think of `lam` like an arrow function: `(n) => n`. It is the
actual runtime code.

Whenever you see `pi`, read: *"the type of a function that..."*
Whenever you see `lam`, read: *"an actual function that..."*

== Functions with Superpowers: What Makes a Function "Dependent"?

In ordinary programming languages, functions have fixed return types.
A function might take an `int` and always return a `String`. No matter what
integer you pass in, the compiler knows the output type is `String`.

A *dependent function* has a superpower: its return type can actually inspect
and mention the specific value passed into it!

Consider this runnable example:

```lisp
(check
  (lam (n : Nat) (refl Nat n))
  (pi (n : Nat) (Eq Nat n n)))
```

Look at the return type: `(Eq Nat n n)`. Notice that `n` appears inside the return
type!
- If you call this function with `0`, it returns a proof of `Eq Nat 0 0`.
- If you call it with `1`, it returns a proof of `Eq Nat 1 1`.
- If you call it with `42`, it returns a proof of `Eq Nat 42 42`.

The argument you pass *changes the type of the result*. That is why it is called
a *dependent* function type.

And here is why that matters for mathematics: this is how we express
*"for all"* statements! In logic, when you say "for every number $n$, $n$ equals
itself", you are saying that there is a function which, for any $n$ you pick,
hands you back evidence that $n = n$. The capital Greek letter $Pi$ (written `pi`
in our syntax) is the standard name for this dependent function type.

What about other logical connectives?
- *And ($P and Q$):* A pair containing evidence for $P$ and evidence for $Q$
  (a dependent pair, or `Sigma` type).
- *Or ($P or Q$):* A tagged choice containing evidence for either the left
  or the right side (a `Sum` type).
- *Falsehood / Contradiction:* A type called `Empty` that has zero constructors.
  If someone ever hands you an argument of type `Empty`, they have accomplished the
  impossible, and you can prove anything from it!

== Three Questions the Checker Asks

When the kernel looks at an expression like `(app (lam (n : Nat) n) zero)`, it
doesn't just gaze at it blankly. It asks three very specific questions:

1. *Infer (Synthesis):* What type does this expression have? The function expects
   a `Nat` and returns a `Nat`. The argument is `zero`, which is a `Nat`.
   Therefore, the whole call produces a `Nat`.
2. *Check (Analysis):* Does this expression match a specific claimed type?
   If someone claims this expression has type `Nat`, we infer its type and see if
   they match.
3. *Compare (Definitional Equality):* Do two expressions compute to the exact
   same value? Calling `(lam (n : Nat) n)` on `zero` evaluates to `zero`.
   So the call and `zero` are definitionally equal!

In math papers, logicians use formal symbols called *judgments* for these three
questions:

#table(
  columns: (auto, auto, 1fr),
  [*Judgment*], [*Code function*], [*Plain English reading*],
  [$Gamma tack.r t : T$], [`infer`], [In context $Gamma$, term `t` synthesizes type `T`.],
  [$Gamma tack.r t <= T$], [`check`], [In context $Gamma$, check `t` against expected type `T`.],
  [$Gamma tack.r a equiv b$], [`defeq`], [In context $Gamma$, `a` and `b` evaluate to the same thing.],
)

The capital Greek letter $Gamma$ ("Gamma") is just our symbol for the *local
context*—the stack of local variables currently in scope. The turnstile symbol
$tack.r$ is just a divider separating our assumptions on the left from our
conclusion on the right.

Don't worry about memorizing the Greek symbols. In our code, they are just ordinary
methods: `infer`, `check`, and `defeq`.

#recap[
Keep the golden classification chain in mind: `zero : Nat : Type 0 : Type 1`.
Values have types, types live in universes, and universes live in higher
universes. Everything below is just careful bookkeeping to prevent that chain
from looping into a paradox.
]

== The Ladder of Universes: Avoiding Russell's Paradox

Here is a puzzle that stumped the greatest logicians of the early 20th century.

Suppose we say that every expression has a type. We know `zero : Nat`.
We know `Nat` is a type. So what is the type of `Nat`?
We can say `Nat : Type`.

That feels tidy. But now, what is the type of `Type`?
If you say `Type : Type`, disaster strikes!

In 1901, Bertrand Russell showed that if you allow a set to contain itself, you
can construct the famous paradox ("the set of all sets that do not contain
themselves"). In type theory, Jean-Yves Girard showed that if `Type : Type`, you
can write a program that loops infinitely and manufactures a proof of *any* false
claim—including `0 = 1`.

To keep our kernel sound, we use a *stratified hierarchy* of universes:

```text
zero    : Nat
Nat     : Type 0
Type 0  : Type 1
Type 1  : Type 2
...
```

Instead of allowing `Type` to classify itself, we take a step up an infinite ladder!
`Type 0` classifies ordinary data types like `Nat`. `Type 1` classifies types that
contain `Type 0`, and so on forever. Because you can never reach a universe that
contains itself, Russell's and Girard's paradoxes are neatly prevented.

Logicians call this hierarchy *predicative*—a universe at level $n$ can only talk
about types from levels below it.

=== The Special Case: Prop and Impredicativity

What about mathematical propositions, like `Eq Nat zero zero`?
They live in their own dedicated universe called `Prop`.

`Prop` has a special rule called *impredicativity*. Suppose you have a theorem
that talks about all possible types, like:
"For any type $A$, if you have an $x : A$, then $x = x$."

Even though the input $A$ can be chosen from any giant universe `Type 0`, `Type 1`,
etc., the resulting statement is still just a humble proposition! Its type
remains safely in `Prop`. This allows mathematicians to state sweeping, universal
claims without having the universe level blow up.

In our Rust implementation, we represent all these universes with a single,
clean integer:

#table(
  columns: (1fr, 1fr),
  [*Surface syntax*], [*Kernel representation*],
  [`Prop`], [`Sort(0)`],
  [`Type 0`], [`Sort(1)`],
  [`Type 1`], [`Sort(2)`],
  [`Type n`], [`Sort(n + 1)`],
)

```rust
pub type Level = u64;
pub const PROP: Level = 0;
```

Notice that `Prop` is just universe level `0`, and `Type n` is universe level
`n + 1`. The word `Sort` is the kernel's internal name for any universe.

== Variables as Distances: De Bruijn Indices

Now we arrive at one of the cleverest ideas in compiler engineering: how to
represent local variables.

When humans write code, we love giving variables names like `x`, `y`, and `total`.
But names are slippery! If I write `lam (x : Nat) x` and you write `lam (y : Nat) y`,
those two functions do the exact same thing. Yet a naive computer program might
think they are completely different because `'x' != 'y'`.

Even worse: what happens when variables shadow each other? What if an inner
function reuses the name `x` from an outer function? Keeping track of which `x`
is which is a notorious source of compiler bugs.

To eliminate this headache, the Dutch mathematician Nicolaas Govert de Bruijn
invented a brilliant scheme: *get rid of variable names entirely!*

Instead of a name, every variable is represented as a number: a *de Bruijn index*.
The index simply counts how many binders you have to hop over to reach the one
that introduced your variable.

#intuition[
Do this with your finger right now!
Take the expression `lam x. lam y. x`. Put your finger on the final `x`.
Now walk backwards, stepping out through the surrounding binders one by one:
1. You pass `lam y`: that is step 0.
2. You pass `lam x`: that is step 1.

You found the binder for `x` at distance 1! So in the kernel, that variable is
simply written `Bound(1)`.

If the body had been `y`, you would stop at the very first binder (`lam y`) and
write `Bound(0)`.

Try `lam x. lam y. lam z. x` in your head:
- Passing `z` is step 0.
- Passing `y` is step 1.
- Passing `x` is step 2.
So `x` becomes `Bound(2)`!
]

```text
Human named syntax              Kernel de Bruijn form
lam x. x                        Bound(0)
lam x. lam y. y                 Bound(0)
lam x. lam y. x                 Bound(1)
lam x. lam y. lam z. x          Bound(2)
```

Look at the beauty of this: `lam x. x` and `lam y. y` both turn into
`Lam(Bound(0))`. They are byte-for-byte identical! We never have to worry about
variable renaming again.

Of course, there is no free lunch in computer science. De Bruijn indices make
comparing variables trivial, but they make moving terms around—like when you plug
an argument into a function—require careful arithmetic.

That brings us to the topic of our very next chapter: *substitution*.

#checkpoint[
In the expression `lam a. lam b. lam c. b`, what is the de Bruijn index of `b`?

*Answer:* `Bound(1)`. Standing at `b`, the nearest binder is `lam c` (distance 0).
The next binder is `lam b` (distance 1), which is where `b` was born!
]

Sources: Check out `Term`, `infer`, and `defeq` in `src/kernel.rs`;
or `Term` in `csharp/Term.cs` and `Typer.cs`.
