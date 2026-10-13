#import "reading.typ": checkpoint, intuition, recap

= Typing, part I: functions and numbers

#intuition[
Watch `infer` do the smallest possible job: given `(succ zero)`,
what is its type? Step 1: look at the outside; it is `succ`, which
needs a `Nat` inside. Step 2: check the inside; `zero` is a `Nat`.
Step 3: answer `Nat`. Every typing rule in this chapter is that same
three-beat pattern at larger size: name the outside shape, check each
piece it needs, then build the answer. `check` adds one beat at the
end: compare your answer with the claimed type using `defeq`, so
`Nat` and a definition that computes to `Nat` both pass. If a rule
below looks long, find its three beats first; the rest is detail
about one of the beats.
]

#recap[
To type anything: (1) say what shape it is, (2) check the pieces that
shape needs, (3) build the result type. That is every rule below.
]

We have terms, scopes, substitution, and computation. Typing combines
these pieces into a decision: is this expression well formed, and
what type does it have? Read each rule as a small recipe. The checker
validates the ingredients before producing the result type.

== Start with the easiest rules

`zero` has type `Nat`. For `(succ n)`, the checker first verifies
`n : Nat` and then returns `Nat`. For a local variable, it looks up
and shifts the stored type. For a global constant, it retrieves the
declared type from the environment.

These rules illustrate *synthesis*: infer the type from the term.
`check` first validates the claimed type, then asks whether the inferred
type agrees with it by `defeq`. Checking therefore accepts types that have
different spellings but compute to the same thing. Validating the claim
before reduction prevents an unused, ill-typed subterm from being erased
and escaping the checker.

There is also a question to ask of every annotation: is it actually
*a type*? `sort_of` infers the annotation's type and requires that it
reduce to a universe, `Sort(k)`. `Nat` passes because its type is
`Type 0`. `zero` fails because its type is `Nat`, which is not a
universe. So `(lam (x : zero) x)` is rejected before checking its body.

== Function types: validate the input and output

Take `(pi (n : Nat) (Eq Nat n n))`. Its domain `Nat` must be a type
in the current context. Its codomain `Eq Nat n n` must be a type in
an extended context where `n : Nat` is available. Only the codomain
may mention this newly introduced `n`.

The checker also computes the universe of the whole function type.
The implementation's rule is:

```rust
let i = sort_of(env, ctx, a, fuel)?;
let ctx1 = ctx.extended((**a).clone(), None);
let j = sort_of(env, &ctx1, b, fuel)?;
Ok(Term::Sort(if j == PROP { PROP } else { i.max(j) }))
```

Here `i` is the domain's universe level and `j` the codomain's. If the
codomain is a proposition (`j = 0`), the function type is a proposition
as well. Otherwise take the larger level.

#table(
  columns: (1fr, auto, auto, auto),
  [*Function type*], [*i*], [*j*], [*Result*],
  [`(pi (n : Nat) Nat)`], [1], [1], [`Type 0`],
  [`(pi (n : Nat) (Eq Nat n n))`], [1], [0], [`Prop`],
  [`(pi (A : (Type 0)) A)`], [2], [1], [`Type 1`],
)

The last row is a useful universe check. The annotation `Type 0`
itself has type `Type 1`, so the domain contributes level two in the
kernel's numbering. Choosing a type is a different operation from
choosing a value of one fixed type.

== Lambdas: infer the body under a new variable

For `(lam (n : Nat) n)`, validate `Nat`, extend the context by
`n : Nat`, and infer the body's type. The body is `n`, so it has type
`Nat`. Wrap that result in a `Pi`:

```text
term:           lam (n : Nat). n
body's type:    Nat, in context [n : Nat]
inferred type:  pi (n : Nat). Nat
```

For `(lam (n : Nat) (refl Nat n))`, the body has type `Eq Nat n n`.
Wrapping it produces `(pi (n : Nat) (Eq Nat n n))`. This is the same
recipe; the second result type happens to depend on the binder.

== Application: specialize the result type

If `f : (x : A) -> B(x)`, applying `f` to `a` has three obligations:

1. Infer the type of `f` and expose it with `whnf`. It must be a `Pi`.
2. Check that `a` has the domain type `A`.
3. Return `B(a)`, substituting `a` for the codomain's bound variable.

For an ordinary identity function on `Nat`, the result type is simply
`Nat`. For the reflexivity function above, applying it to `zero`
returns a term of type `Eq Nat zero zero`.

The checker normalizes the function's *type* before inspecting it.
A type stored as a global definition may unfold to a `Pi`, and that
works just as well as a visibly written `Pi`. This is one practical
reason that conversion is part of typing.

== Let: a variable with a known value

An ordinary binder gives the checker a type but no value. A `let`
gives it both:

```lisp
(check
  (let (n : Nat := zero) (refl Nat n))
  (Eq Nat zero zero))
```

Validate the annotation `Nat`, check the value `zero`, and extend the
context with `n : Nat := zero`. In that context the body has type
`Eq Nat n n`. Because the value is known, zeta reduction can unfold
`n` during comparison. The final inferred type also substitutes
`zero` for `n`, so the local variable cannot escape its scope.

The binder is non-recursive: its value is read before the new variable
is introduced.

== Natural numbers: two constructors, two cases

`Nat` has constructors `zero` and `succ`. A literal `2` is shorthand
for `(succ (succ zero))`. To define a computation on numbers, explain
what it does at zero and how it proceeds from a number to its successor.
The built-in `natRec` packages that pattern:

```text
natRec motive base step target
```

First use a motive that always returns `Nat`. The word *motive* means
"the type of the result for each possible target." Here the result
type does not vary, so the motive ignores its input:

```lisp
(check
  (natRec (lam (_ : Nat) Nat)
          zero
          (lam (p : Nat) (lam (r : Nat) (succ r)))
          2)
  Nat)
```

The base is zero. The step receives the predecessor `p` and the
recursive result `r`, then returns `succ r`. At target two, the trace
is:

```text
rec 2 = step 1 (rec 1)
      = succ (rec 1)
      = succ (step 0 (rec 0))
      = succ (succ (rec 0))
      = succ (succ zero)
```

Here `rec n` abbreviates the same `natRec` expression with target `n`.
The predecessor `p` and result `r` are distinct arguments; this step
ignores `p`, but another computation may use it.

== The same recursor can prove a theorem

Now let the motive be `m n = Eq Nat n n`. The result requested at
number `n` is evidence for that number's reflexive equality. The base
must prove `m zero`. The step must turn evidence of `m p` into evidence
of `m (succ p)`.

#table(
  columns: (auto, 1fr),
  [*Argument*], [*Required type*],
  [`m`], [`(n : Nat) -> Sort k`, for some universe k],
  [`z`], [`m zero`],
  [`s`], [`(p : Nat) -> (ih : m p) -> m (succ p)`],
  [`n`], [`Nat`],
  [Whole expression], [`m n`],
)

When the motive returns data types, this is recursion. When it returns
propositions, this is induction. The *induction hypothesis* `ih` is
just the recursive result viewed as evidence about the predecessor.
It is supplied by the recursor, not assumed for the successor.

For reflexivity, direct `refl` was already enough. That simple motive
helps us understand the shape before tackling a theorem that actually
needs its induction hypothesis.

#intuition[
Ignore the Rust syntax for a moment and read only this English
sentence, which is all the code below is writing down: "the step
takes a predecessor `p`, then takes a proof about `p`, then must
return a proof about `succ p`." The code writes that sentence with
numbers instead of names, because under two binders `p` is
`Bound(1)` and the proof is `Bound(0)`. The table under the code is
that one sentence split into rows. Read the table, nod, and you have
understood the code; the `Box::new` wrappers are just how Rust stores
a tree and carry no extra meaning.
]

== Implementation detail: count the step's binders

The checker constructs the required step type by hand. Before reading
the constructors, write the named type:

```text
(p : Nat) -> (ih : m p) -> m (succ p)
```

In the annotation of `ih`, only `p` has been added, so `p` is index
zero and the outside motive must be shifted once. In the final
codomain both `p` and `ih` have been added. Now `ih` is zero, `p` is
one, and the outside motive must be shifted twice.

#table(
  columns: (1fr, auto, auto),
  [*Place being constructed*], [*Index of p*], [*Lift of m*],
  [The type annotation of `ih`], [0], [1],
  [The final codomain], [1], [2],
)

Those counts explain the `lift(m, 1)` and `lift(m, 2)` calls
in the `NatRec` arm. Here is the actual construction; the source names
the predecessor `n` rather than `p`:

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

Each `Box::new` stores a subtree. The outer `Pi` binds the predecessor;
the inner `Pi` binds the induction hypothesis. If you can recover the
table above, you can audit this tree without memorizing it.

#checkpoint[
If `f : (n : Nat) -> Eq Nat n n`, what is the type of `(f 2)`?

*Answer:* `Eq Nat 2 2`. Application substitutes the actual argument
into the dependent codomain.
]

Sources: `infer` (Pi/Lam/App/Let/NatRec arms), `sort_of`, and
`check_motive_pi` in `src/kernel.rs`; `Typer.Infer*` in
`csharp/Typer.cs`.
