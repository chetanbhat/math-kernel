#import "reading.typ": checkpoint, intuition, recap

= Typing I: Functions and Numbers

#intuition[
Consider how the type checker infers the type of `(succ zero)`:
1. *Inspect the constructor:* `succ` requires a `Nat` argument and produces a `Nat`.
2. *Check the argument:* `zero` has type `Nat`.
3. *Conclude the type:* Return `Nat`.

Every typing rule in the kernel follows this pattern: identify the constructor,
verify its subterm premises, and assemble the resulting type.
]

#recap[
To type-check an expression: (1) identify its constructor, (2) verify the premises
that constructor requires, and (3) assemble the result type.
]

Up to this point, we have built the syntax representation, variable shifting,
and evaluation engine. Without a type checker, however, ill-formed programs—such
as applying a numeral as a function—would go unchecked until evaluation fails.

This chapter introduces the type checker: a recursive function `infer` that
synthesizes types from expressions and ensures that terms adhere to the rules
of the calculus.

== Inference, Checking, and Constants

The kernel provides two complementary entry points for typing:
- `infer(t)` *synthesizes* a type from the structure of `t`.
- `check(t, expected)` *analyzes* `t` against an expected type, confirming that
  `expected` is a valid type and using `defeq` to verify that the inferred type
  and expected type are definitionally equal.

For atomic terms:
- `zero` immediately synthesizes `Nat`.
- For `(succ n)`, the checker verifies that `n` has type `Nat`, and returns `Nat`.
- For a local variable `Bound(i)`, the checker retrieves entry $i$ from the
  context stack and shifts its stored type to match the current scope.
- For a global constant `Const(name)`, the checker looks up the identifier in
  the global environment and returns its declared type.

Because `check` compares types using `defeq`, it accepts types that are
syntactically distinct but definitionally equal—such as an unfolded definition
and its value.

=== Type Well-Formedness: `sort_of`

Before accepting a type annotation in a binder (such as `lam (x : A) ...`), the
kernel must verify that `A` is indeed a type.

If a user wrote:

```text
lam (x : zero) x
```

`zero` is an integer term, not a type. Admitting it into the context would corrupt
variable classification.

To prevent this, the helper function `sort_of` infers the type of `A` and confirms
that it reduces to a universe (`Sort(k)`):
- For `Nat`, the type is `Type 0` (`Sort(1)`), so `sort_of` returns level 1.
- For `zero`, the type is `Nat`, which is not a universe; `sort_of` reports an error.

== Function Types: Validating Input and Output

Now consider dependent function types: `(pi (x : A) B)`.

Validating a function type requires three steps:
1. The domain `A` must be a valid type in the current context (`sort_of`).
2. We extend the context with `x : A`.
3. The codomain `B` must be a valid type in that extended context.

Step 2 is necessary because in a dependent function type, `B` may reference `x`.

The universe level of the resulting `Pi` type is computed as follows:

```rust
let i = sort_of(env, ctx, a, fuel)?;
let ctx1 = ctx.extended((**a).clone(), None);
let j = sort_of(env, &ctx1, b, fuel)?;
Ok(Term::Sort(if j == PROP { PROP } else { i.max(j) }))
```

Notice the impredicative rule:
- If the codomain is a proposition (`j == PROP`), the function type remains in
  `Prop`. This allows propositions to quantify over arbitrary types without
  escalating the universe level.
- Otherwise, the universe level is the maximum of the domain and codomain levels:
  `i.max(j)`.

#table(
  columns: (1fr, auto, auto, auto),
  [*Function type*], [*Domain level (i)*], [*Codomain level (j)*], [*Result universe*],
  [`(pi (n : Nat) Nat)`], [1], [1], [`Type 0`],
  [`(pi (n : Nat) (Eq Nat n n))`], [1], [0], [`Prop`],
  [`(pi (A : (Type 0)) A)`], [2], [1], [`Type 1`],
)

In the third row, `A` has type `Type 0`, which has type `Type 1` (level 2).
The domain level is 2, so the resulting function type lives in `Type 1`.

== Lambdas: Typing Function Abstractions
With the rules for function types in place, typing a lambda abstraction follows
directly.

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
The same typing rule handles both non-dependent and dependent functions
uniformly.

== Application: Calling a Function

When typing a function application `app f a`:

1. Infer the type of `f` and expose its head with `whnf`. It must be a `Pi`
   type: `(x : A) -> B(x)`.
2. Check that the argument `a` has type `A`.
3. Compute the result type by instantiating the codomain: evaluate `subst_top(a, B)`.

In step 3, if `B` contains no occurrences of `Bound(0)`, substituting `a` leaves
the type unchanged (yielding standard non-dependent typing). If the function is
dependent, substituting `zero` instantiates `Eq Nat n n` to `Eq Nat zero zero`.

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

== Induction as Dependent Recursion

In the example above, the motive computed a data value (`Nat`).
When the motive returns a *mathematical proposition*, recursion corresponds
directly to *mathematical induction*.

Suppose the motive is:

```text
m = lam (n : Nat) (Eq Nat n n)
```

Now consider what `natRec` requires:
- *Base:* Evidence for `m zero` (a proof of the base case, `0 = 0`).
- *Step:* A function that, given predecessor `p` and an induction hypothesis
  `ih : m p`, produces evidence for `m (succ p)`.
- *Result:* Evidence for `m n`.

#table(
  columns: (auto, 1fr),
  [*Argument*], [*Required type*],
  [`m`], [`(n : Nat) -> Sort k` (the theorem parameterized by $n$)],
  [`z`], [`m zero` (the base case evidence)],
  [`s`], [`(p : Nat) -> (ih : m p) -> m (succ p)` (the inductive step)],
  [`n`], [`Nat` (the target number)],
  [Result], [`m n` (the established theorem for $n$)],
)

Under the Curry-Howard correspondence, mathematical induction is dependent
recursion. The induction hypothesis is simply the recursive call's value viewed
as evidence, and the same reduction engine that computes arithmetic also evaluates
inductive proof terms.

== Constructing the Step Type Under Binders

To enforce the type of the step function, the kernel constructs its expected
type directly:

```text
(p : Nat) -> (ih : m p) -> m (succ p)
```

Notice the de Bruijn index counts as we construct those two binders:
- In the type of `ih`, one binder (`p`) intervenes. `p` is at index 0, and the
  motive `m` (from the outer scope) is shifted by 1: `lift(m, 1)`.
- In the return type `m (succ p)`, two binders (`p` and `ih`) intervene. `ih`
  is at index 0, `p` is at index 1, and `m` is shifted by 2: `lift(m, 2)`.

#table(
  columns: (1fr, auto, auto),
  [*Subterm being constructed*], [*Index of predecessor p*], [*Shift applied to motive m*],
  [The type annotation of `ih`], [0], [1],
  [The final return type], [1], [2],
)

Here is the implementation in `src/kernel.rs`:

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

The nested constructor directly translates the mathematical typing judgment
into syntax tree nodes.

#checkpoint[
If a function has type `f : (n : Nat) -> Eq Nat n n`, what type does the
expression `(f 2)` synthesize?

*Answer:* `Eq Nat 2 2`. The application rule takes the codomain `Eq Nat n n`
and substitutes the argument `2` in place of the parameter `n`.
]

Sources: Check out `infer` (arms for Pi, Lam, App, Let, and NatRec), `sort_of`,
and `check_motive_pi` in `src/kernel.rs`; or `Typer.Infer*` in `csharp/Typer.cs`.
