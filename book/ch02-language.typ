#import "reading.typ": checkpoint, intuition, recap

= The Language of Proofs

#intuition[
Look at the expression `zero : Nat` as a classification. On the left,
`zero` is the term. On the right, `Nat` is the type classifying what kind of
value it is. Taking one step up: what classifies `Nat`?
`Nat : Type 0`. Here `Nat` is the type, and `Type 0` is the universe classifying
ordinary data types.

The central insight of type theory is that proofs use the exact same
classification: when you write `refl(Nat, zero) : Eq(Nat, zero, zero)`, the term
`refl(Nat, zero)` is an evidence term, and `Eq(Nat, zero, zero)` is the theorem it
establishes.
Whenever you see `a : B`, `a` is the evidence and `B` is the claim.
]

In any programming language, the introductory chapter presents the core
vocabulary. In C or Java, you work with primitives, classes, and methods.
In Python or JavaScript, you work with numbers, objects, and closures.

Our language is intentionally compact. Its expressive power comes from
uniformity: the exact same primitives that evaluate arithmetic also express
mathematical propositions and construct verified proofs.

We organize expressions into a three-level classification:

1. A *value* is a piece of data or evidence, such as `zero` or `(succ zero)`.
2. A *type* classifies values, such as `Nat`.
3. A *universe* classifies types, such as `Type 0`.

This three-tier chain—`zero : Nat : Type 0`—anchors the entire system.

== Propositions as Types, One Function at a Time

Suppose someone presents a proposition $P$. In classical logic or ordinary
programming, you might treat $P$ as a Boolean variable that evaluates to
`true` or `false`.

In our kernel, we take a different approach: we treat $P$ as a *type*.
Evidence for $P$ is an expression $h$ whose type is $P$:

```text
h : P
```

Think of $P$ as a specification, and think of $h$ as a term satisfying that
specification. If you can construct an $h$ of type $P$, then $P$ is proved.
If the type $P$ is uninhabited (has no valid terms), then $P$ has no proof.

Now consider proving our first theorem: "If $P$ is true, then $P$ is true."
In ordinary programming, a function that returns its argument unchanged is the
identity function:

```ts
def idProp: (p: Prop) => (h: p) => p
  = (p: Prop) => (h: p) => h;
```

Let's examine each component:

First, look at the type: `(p: Prop) => (h: p) => p`.
It states: "Given any proposition `p`, and given evidence `h` for `p`, return
evidence for `p`."

Next, look at the body: `(p: Prop) => (h: p) => h`.
It binds proposition `p`, binds evidence `h`, and returns `h` directly.

Proving the implication is simply implementing the identity function.
Under the Curry-Howard correspondence, an implication $P -> Q$ is a function
type that maps evidence for $P$ into evidence for $Q$.

== Function Types vs Function Bodies: Pi vs Lam

The distinction between `pi` and `lam` is fundamental:

- An arrow in a *type slot* is a `pi` type, specifying what argument a
  function expects and what type it returns.
- An arrow in a *term slot* is a `lam` term, specifying the actual function
  abstraction and body.

#table(
  columns: (1fr, 1fr),
  [*Expression*], [*What it means*],
  [`(n: Nat) => Nat`], [The type: "A function that takes a `Nat` and returns a `Nat`."],
  [`(n: Nat) => n`], [The term: "The function that returns its argument `n`."],
)

Think of an arrow in type position as a function signature or interface: it
describes a type. Think of an arrow in term position as the lambda expression
or function implementation: it contains the executable body.

Whenever you see `(x: A) => B` as a type, read: *"the type of a function that..."*
Whenever you see it as a term, read: *"a function that..."*

== Dependent Functions

In standard programming languages, functions have fixed return types: a function
from `int` to `String` always returns `String` regardless of which integer is
supplied.

In a *dependent function*, the return type can inspect and depend on the specific
value passed to it:

Consider this runnable example:

```ts
check((n: Nat) => refl(Nat, n)): (n: Nat) => Eq(Nat, n, n);
```

Look at the return type: `Eq(Nat, n, n)`. The parameter `n` appears directly
inside the return type:
- Called with `0`, it produces a proof of `Eq Nat 0 0`.
- Called with `1`, it produces a proof of `Eq Nat 1 1`.
- Called with `42`, it produces a proof of `Eq Nat 42 42`.

The argument supplied *determines the type of the result*. This is why it is
called a *dependent* function type.

This mechanism formalizes universal quantification ("for all" statements) in
mathematics. The claim "for every number $n$, $n$ equals itself" means there is
a dependent function that, given any $n$, produces evidence that $n = n$.
The product type $Pi$ (written `pi` in our syntax) represents this dependent
function type.

Other standard logical connectives follow similarly:
- *Conjunction ($P and Q$):* A dependent pair (`Sigma`) containing evidence for
  $P$ and evidence for $Q$.
- *Disjunction ($P or Q$):* A tagged union (`Sum`) containing evidence for either
  the left or the right side.
- *Falsehood / Contradiction:* The `Empty` type, which has zero constructors.
  From an assumption of type `Empty`, any proposition can be derived (*ex falso
  quodlibet*).

== Three Questions the Checker Asks

When the kernel looks at an expression like `((n: Nat) => n)(zero)`, it
doesn't just gaze at it blankly. It asks three very specific questions:

1. *Infer (Synthesis):* What type does this expression have? The function expects
   a `Nat` and returns a `Nat`. The argument is `zero`, which is a `Nat`.
   Therefore, the whole call produces a `Nat`.
2. *Check (Analysis):* Does this expression match a specific claimed type?
   If someone claims this expression has type `Nat`, we infer its type and see if
   they match.
3. *Compare (Definitional Equality):* Do two expressions compute to the exact
   same value? Calling `(n: Nat) => n` on `zero` evaluates to `zero`.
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
Allowing `Type : Type` introduces Girard's paradox, rendering the underlying logic
inconsistent.

In 1901, Bertrand Russell showed that allowing a set to contain itself leads to
contradiction ("the set of all sets that do not contain themselves"). In type theory,
Jean-Yves Girard proved that `Type : Type` allows constructing non-terminating terms
that inhabit any type, including `Empty` (and thus certifying false propositions like
$0 = 1$).

To preserve logical consistency, the kernel uses a *stratified hierarchy* of universes:

```text
zero    : Nat
Nat     : Type 0
Type 0  : Type 1
Type 1  : Type 2
...
```

Instead of allowing `Type` to classify itself, type theory introduces a stratified
ladder of universe levels: `Type 0` classifies ordinary data types like `Nat`.
`Type 1` classifies types that contain `Type 0`, and so on indefinitely. Because no
universe contains itself, Girard's paradox cannot be derived.

Logicians call this hierarchy *predicative*—a universe at level $n$ classifies only
types from levels below it.

=== The Special Case: Prop and Impredicativity

What about mathematical propositions, like `Eq Nat zero zero`?
They live in their own dedicated universe called `Prop`.

`Prop` obeys a special rule called *impredicativity*. Consider a universal proposition:
"For any type $A$, if you have an $x : A$, then $x = x$."

Even though the input $A$ can range over an arbitrary data universe (`Type 0`,
`Type 1`, etc.), the resulting statement remains a proposition classified by `Prop`.
This impredicative rule allows stating universally quantified claims without
escalating the universe level.

In our Rust implementation, we represent all these universes with a single
integer:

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

Notice that `Prop` is universe level `0`, and `Type n` is universe level `n + 1`.
The word `Sort` is the kernel's internal representation for all universe levels.

== Variables as Distances: De Bruijn Indices

In surface code, variables are named (`x`, `y`, `total`).
However, variable names introduce syntactic complexity: `lam (x : Nat) x` and
`lam (y : Nat) y` express the same function, yet a naive comparison sees distinct
identifiers. Variable shadowing across nested scopes also introduces frequent
compiler errors.

To eliminate alpha-renaming overhead and scope shadowing bugs, the Dutch mathematician
Nicolaas Govert de Bruijn introduced *de Bruijn indices*: representing variables as
nameless numerical distances.

Instead of a name, every bound variable is represented as an integer counting how
many binders separate the variable occurrence from the binder that introduced it.

#intuition[
Trace the expression `lam x. lam y. x` outward from the occurrence `x`:
1. Stepping past `lam y` is distance 0.
2. Stepping past `lam x` is distance 1.

Because `x` was introduced by the binder at distance 1, it is represented in the
kernel as `Bound(1)`.

If the body had been `y`, the variable would refer to the nearest enclosing binder
(`lam y`) at distance 0, represented as `Bound(0)`.

Similarly, in `lam x. lam y. lam z. x`:
- Stepping past `z` is distance 0.
- Stepping past `y` is distance 1.
- Stepping past `x` is distance 2.
So `x` becomes `Bound(2)`.
]

```text
Human named syntax              Kernel de Bruijn form
lam x. x                        Bound(0)
lam x. lam y. y                 Bound(0)
lam x. lam y. x                 Bound(1)
lam x. lam y. lam z. x          Bound(2)
```

Notice the key advantage: `lam (x : Nat) x` and `lam (y : Nat) y` both produce
bodies with `Bound(0)`. They are syntactically and structurally identical,
eliminating the need for alpha-renaming during equality checks.

However, de Bruijn representation introduces a trade-off: comparing variables
becomes trivial, but moving terms across binders—such as substituting an
argument into a function body—requires index adjustment.

That brings us to the next chapter: *substitution*.

#checkpoint[
In the expression `lam a. lam b. lam c. b`, what is the de Bruijn index of `b`?

*Answer:* `Bound(1)`. From `b`, the nearest binder is `lam c` (distance 0).
The next binder outward is `lam b` (distance 1), which is where `b` was bound.
]

Sources: Check out `Term`, `infer`, and `defeq` in `src/kernel.rs`;
or `Term` in `csharp/Term.cs` and `Typer.cs`.
