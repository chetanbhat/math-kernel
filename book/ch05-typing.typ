#import "reading.typ": checkpoint, intuition, recap

= Typing, Part I: Functions and Numbers

#intuition[
Watch the type inferencer do the simplest possible job in the universe:
Given `(succ zero)`, what type does it have?

The checker dances a three-beat waltz:
- *Beat 1 (Recognize the shape):* Look at the outside; it is `succ`. The rule for
  `succ` says its payload must be a `Nat`.
- *Beat 2 (Check the ingredients):* Inspect the payload inside; `zero` is indeed
  a `Nat`.
- *Beat 3 (Synthesize the verdict):* Announce the result: `Nat`!

Every single typing rule in this chapter—no matter how fancy or intimidating it
looks on paper—is that exact same three-beat waltz. Identify the shape, check
the ingredients, and hand back the resulting type.
]

#recap[
To type-check any expression: (1) identify its constructor, (2) verify the
pieces that constructor requires, and (3) assemble the result type. That is the
entire algorithm.
]

Up to this point, we have assembled a collection of sharp, capable tools:
we have terms to represent syntax, contexts to track scope, shifting to prevent
variable capture, and weak head reduction to evaluate expressions.

Yet right now, our system is like a sports car without a steering wheel.
You could write completely nonsensical code—like trying to call the number `42`
as if it were a function, or passing a proof of symmetry where an integer was
expected—and the evaluator wouldn't complain until things crashed.

This chapter is where we install the brain of the machine: the *type checker*.

Type checking is where all the separate gears of our kernel mesh together.
And the wonderful secret is that the type checker is not a mysterious black box.
It is an ordinary recursive function called `infer`. For each syntactic node,
`infer` validates the ingredients and constructs the resulting type.

== The Easiest Rules: Numbers, Variables, and Constants

Let's start our journey with the simplest expressions in the language.

First, the base values:
- `zero` immediately synthesizes `Nat`.
- For `(succ n)`, the checker first verifies that `n` has type `Nat`, and then
  returns `Nat`.
- For a local variable `Bound(i)`, the checker consults the context stack, looks
  up entry $i$, and shifts its stored type to fit the current scope.
- For a global identifier `Const(name)`, the checker looks up the name in the
  global environment and returns its declared type.

Notice what all four of these rules have in common: they *synthesize* a type
directly from the term. In compiler literature, this is called *type inference*.

What about our other function, `check(t, expected)`?
Checking is the polite twin of inference. When someone claims that an expression
`t` has type `expected`, `check` does two things:
1. It validates that `expected` is a legitimate, well-formed type.
2. It calls `infer(t)` to see what type `t` actually produces.
3. It calls `defeq` to verify that the inferred type and the expected type
   evaluate to the same thing!

Because `check` uses `defeq`, it happily accepts types that look different on
paper but compute to the same value—like `Nat` and a definition that unfolds to
`Nat`.

=== The Customs Inspector: `sort_of`

Before we let a user write a type annotation like `lam (x : A) ...`, we have to
ask a blunt question: is `A` actually *a type*?

Imagine what would happen if a user wrote:

```text
lam (x : zero) x
```

`zero` is an integer, not a type! If we let that slip past, our context stack
would be corrupted with bogus entries.

To prevent this, our kernel includes a helper function called `sort_of`.
`sort_of` infers the type of `A` and demands that its type reduces to a universe:
`Sort(k)`.
- If you pass `Nat`, its type is `Type 0` (`Sort(1)`). That is a universe, so
  `sort_of` smiles and returns level 1.
- If you pass `zero`, its type is `Nat`. `Nat` is not a universe, so `sort_of`
  stops the check and returns a clear error!

== Function Types: Validating Input and Output

Now let's examine dependent function types: `(pi (x : A) B)`.

To make sure a function type is well-formed, we have to check both sides:
1. The domain `A` (the argument type) must be a valid type in the current context.
2. We push `x : A` onto our context stack.
3. The codomain `B` (the return type) must be a valid type in that extended
   context!

Notice why step 2 is necessary: because this is a *dependent* function type,
the return type `B` is allowed to mention the parameter `x`!

Once both sides are validated, what universe level does the whole function type
live in?
Here is the exact code from `src/kernel.rs`:

```rust
let i = sort_of(env, ctx, a, fuel)?;
let ctx1 = ctx.extended((**a).clone(), None);
let j = sort_of(env, &ctx1, b, fuel)?;
Ok(Term::Sort(if j == PROP { PROP } else { i.max(j) }))
```

Look at that `if` expression at the end:
- If the return type lives in `Prop` (`j == PROP`), the whole function type
  stays in `Prop`! This is our trusty friend *impredicativity* in action: a theorem
  that quantifies over large types is still just a proposition.
- Otherwise, the universe level is the maximum of the domain and codomain:
  `i.max(j)`.

#table(
  columns: (1fr, auto, auto, auto),
  [*Function type*], [*Domain level (i)*], [*Codomain level (j)*], [*Result universe*],
  [`(pi (n : Nat) Nat)`], [1], [1], [`Type 0`],
  [`(pi (n : Nat) (Eq Nat n n))`], [1], [0], [`Prop`],
  [`(pi (A : (Type 0)) A)`], [2], [1], [`Type 1`],
)

Look at that third row: `(pi (A : (Type 0)) A)`.
The parameter `A` is annotated with `Type 0`. What is the type of `Type 0`?
`Type 1` (level 2)! So the domain level is 2, and the resulting function type
lives in `Type 1`.

== Lambdas: Checking Function Bodies

Now that we know how to check function types, checking a lambda is a breeze!

Suppose we have `(lam (n : Nat) n)`.
Here is the recipe:
1. Validate the parameter type `Nat` using `sort_of`.
2. Extend our context stack with `n : Nat`.
3. Infer the type of the body `n` in that extended context. The body is just
   a variable of type `Nat`.
4. Wrap the result in a `Pi` type: `(pi (n : Nat) Nat)`.

```text
term:           lam (n : Nat). n
body's type:    Nat  (inside context [n : Nat])
inferred type:  pi (n : Nat). Nat
```

What if the body's type depends on `n`?
Suppose we check `(lam (n : Nat) (refl Nat n))`.
The body infers `Eq Nat n n`. Wrapping that in a `Pi` produces:
`(pi (n : Nat) (Eq Nat n n))`.
The exact same recipe handles both ordinary functions and dependent functions
without breaking a sweat!

== Application: Calling a Function

When you call a function `f` with an argument `a` (`app f a`), three things must
happen:

1. Infer the type of `f` and expose its head with `whnf`. It must be a `Pi`
   type: `(x : A) -> B(x)`.
2. Check that the argument `a` actually matches the expected parameter type `A`.
3. Compute the return type! We take the codomain `B` and plug in the actual
   argument `a` using `subst_top(a, B)`.

Look at step 3! If the function is an ordinary function where `B` does not mention
`x`, substituting `a` changes nothing, and you get ordinary return types.
If the function is dependent—like our reflexivity function—substituting `zero`
turns `Eq Nat n n` into `Eq Nat zero zero`!

Notice also why we called `whnf` in step 1: if `f`'s type is a global definition
like `MyFunctionType`, `whnf` unrolls that definition until the underlying `Pi`
is exposed.

== Let: Local Variables with Values

An ordinary lambda introduces a variable whose value is unknown until someone
calls the function. A `let` expression introduces a local variable whose value
is known right now:

```lisp
(check
  (let (n : Nat := zero) (refl Nat n))
  (Eq Nat zero zero))
```

To type-check a `let`:
1. Validate the type annotation `Nat`.
2. Check the value `zero` against `Nat`.
3. Push `n : Nat := zero` onto the context stack with its known value.
4. Infer the body's type in that context.
5. Finally, substitute `zero` for `n` in the resulting type so the local
   variable cannot accidentally escape its scope!

Because the context knows that `n` equals `zero`, zeta reduction can unfold `n`
during conversion checks inside the body.

== Natural Numbers: The Recursion Engine (`natRec`)

Now let's examine how our kernel does computation and induction on numbers.

Natural numbers are built from two constructors: `zero` and `(succ p)`.
Every number is either zero or the successor of another number.
To write any calculation on numbers, you only have to answer two questions:
1. What is the answer when the number is `zero`?
2. If you know the answer for predecessor `p`, how do you compute the answer
   for `(succ p)`?

Our kernel packages this universal pattern into a built-in primitive called
`natRec`:

```text
natRec motive base step target
```

Let's break down those four arguments:
- *Target:* The number being inspected (e.g. `2`).
- *Motive (`m`):* A function that describes what type of answer we want for any
  given number.
- *Base (`z`):* The answer when the target is `zero`.
- *Step (`s`):* A function that takes predecessor `p` and the recursive result
  `r`, and computes the answer for `(succ p)`.

Let's watch `natRec` compute a simple identity on numbers:

```lisp
(check
  (natRec (lam (_ : Nat) Nat)
          zero
          (lam (p : Nat) (lam (r : Nat) (succ r)))
          2)
  Nat)
```

Look at the motive: `(lam (_ : Nat) Nat)`. It ignores the number and always
returns `Nat`.
Now watch the trace as the target `2` unrolls:

```text
rec 2 = step 1 (rec 1)
      = succ (rec 1)
      = succ (step 0 (rec 0))
      = succ (succ (rec 0))
      = succ (succ zero)
      = 2
```

The recursor steps down from 2 to 1, from 1 to 0, hits the base case `zero`,
and bubbles the successors back up!

== The Grand Epiphany: Induction is Just Recursion!

Now comes one of the most breathtaking moments in computer science.

In the example above, our motive returned a piece of *data* (`Nat`).
What happens if our motive returns a *mathematical proposition*?

Suppose our motive is:

```text
m = lam (n : Nat) (Eq Nat n n)
```

Now look at what `natRec` demands:
- *Base:* Evidence for `m zero` (a proof that `0 = 0`).
- *Step:* A function that, given predecessor `p` and an *induction hypothesis*
  `ih : m p`, produces evidence for `m (succ p)`!
- *Result:* Evidence for `m n`!

#table(
  columns: (auto, 1fr),
  [*Argument*], [*Required type*],
  [`m`], [`(n : Nat) -> Sort k` (the theorem statement for any number)],
  [`z`], [`m zero` (the base case proof)],
  [`s`], [`(p : Nat) -> (ih : m p) -> m (succ p)` (the inductive step)],
  [`n`], [`Nat` (the target number)],
  [Whole expression], [`m n` (the completed proof for `n`!)],
)

*Mathematical induction is literally just recursion!*
The "induction hypothesis" is not an assumption you pluck from thin air; it is
simply the recursive call's return value viewed as evidence!
The exact same machine code that calculates factorials and fibonacci numbers
also proves universal mathematical theorems!

== Under the Hood: Building the Inductive Step Type

How does the kernel enforce the type of the step function?
It constructs the expected type by hand:

```text
(p : Nat) -> (ih : m p) -> m (succ p)
```

Let's look at the de Bruijn index counts as we construct those two binders:
- When writing the type of `ih`, we have passed one binder (`p`). So `p` is at
  index 0, and the motive `m` (which came from outside) must be shifted by 1:
  `lift(m, 1)`.
- When writing the final return type `m (succ p)`, we have passed *two* binders
  (`p` and `ih`). So `ih` is index 0, `p` is index 1, and the motive `m` must
  be shifted by 2: `lift(m, 2)`!

#table(
  columns: (1fr, auto, auto),
  [*Subterm being constructed*], [*Index of predecessor p*], [*Shift applied to motive m*],
  [The type annotation of `ih`], [0], [1],
  [The final return type], [1], [2],
)

Here is the exact code in `src/kernel.rs`:

```rust
let s_ty = Term::Pi(
    "n".to_string(),
    Box::new(Term::NatTy),
    Box::new(Term::Pi(
        "ih".to_string(),
        Box::new(Term::App(
            Box::new(lift(m, 1)?),
            Box::new(Term::Bound(0)),
        )),
        Box::new(Term::App(
            Box::new(lift(m, 2)?),
            Box::new(Term::Succ(Box::new(Term::Bound(1)))),
        )),
    )),
);
```

Every `Box::new` is just a tree branch. Once you see the index table above,
this Rust snippet transforms from a scary nested constructor into an obvious,
line-by-line translation of the mathematical specification.

#checkpoint[
If a function has type `f : (n : Nat) -> Eq Nat n n`, what type does the
expression `(f 2)` synthesize?

*Answer:* `Eq Nat 2 2`. The application rule takes the codomain `Eq Nat n n`
and substitutes the argument `2` in place of the parameter `n`.
]

Sources: Check out `infer` (arms for Pi, Lam, App, Let, and NatRec), `sort_of`,
and `check_motive_pi` in `src/kernel.rs`; or `Typer.Infer*` in `csharp/Typer.cs`.
