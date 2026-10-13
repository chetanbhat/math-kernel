#import "reading.typ": checkpoint, intuition, recap

= Typing, part II: equality, pairs, sums

#intuition[
One tiny pair makes the whole chapter's rhythm visible. Build:
`(pair Witness 2 (refl Nat 2))` puts a number and a proof about that
number into one box. Use: `fst` opens the box and hands back `2`;
`snd` hands back the proof, now known to be about `2`. Every section
below repeats "build, then use" for a different box: `refl` builds an
equality and `eqRec` uses it; `inl`/`inr` build a choice and `sumRec`
uses it by asking which choice was made. When a paragraph feels new,
ask one question first — "is this showing me how to build, or how to
use?" — and the paragraph usually falls into place.
]

#recap[
Build first, use second. `refl`/`pair`/`inl` build; `eqRec`/`fst`/
`snd`/`sumRec` use. Ask "build or use?" whenever you get lost.
]

The remaining types reuse the same pattern: specify what values or
proofs can be constructed, then specify how to use them. A constructor
builds evidence or data. An *eliminator* consumes it by following the
cases its constructors permit.

== Equality begins with reflexivity

`Eq A x y` is the proposition that `x` and `y`, both of type `A`, are
equal. The kernel checks `A` is a type and checks both endpoints against
it. The equality itself lives in `Prop`.

`(refl A x)` constructs evidence with inferred type `Eq A x x`:

```lisp
(check (refl Nat zero) (Eq Nat zero zero))
(check (refl Nat ((lam (n : Nat) n) zero))
       (Eq Nat zero zero))
```

The second succeeds because the application computes to zero. Reflexivity
always starts with matching endpoints; conversion lets its inferred type
agree with a claim written using computationally equal expressions.

For a variable equality `e : Eq A x y`, the checker usually cannot
compute `x` and `y` to identical expressions. Instead, `e` is evidence
we may use explicitly with `eqRec`.

#intuition[
Here is the whole idea with the symmetry goal filled in, so nothing
stays abstract. You have `e : Eq A x y` and you want `Eq A y x`.
Step 1: write down what you want at a *generic* endpoint `z` with
generic evidence `q : Eq A x z`. You want `Eq A z x`. That wish,
written as a function of `z` and `q`, is the motive:
`m z q = Eq A z x`. Step 2: check the wish at the easy endpoint,
where `z` is just `x` and `q` is `refl`. The wish becomes
`Eq A x x`, and `(refl A x)` proves it. Step 3: hand `m`, that easy
proof, and your real `y` and `e` to `eqRec`. It returns exactly
`m y e`, which computes to the `Eq A y x` you wanted. So `eqRec`
never asks you to handle the hard case directly; you only ever prove
the easy `refl` case, and you state the wish clearly. The formal
paragraphs below are Steps 1-3 with the blanks left blank.
]

== Path induction: describe the reflexive case

Keep a type `A` and a left endpoint `a` fixed. We want a result for any
right endpoint `x` and any equality evidence `e : Eq A a x`. To say
what result we want, give a motive `m x e`.

The equality eliminator asks us to provide that result in the reflexive
case, where `x` is `a` and `e` is `(refl A a)`. It then constructs a
result at the actual endpoint and evidence:

```text
eqRec A a m h x e

m : (x : A) -> (e : Eq A a x) -> Sort k
h : m a (refl A a)
e : Eq A a x
result : m x e
```

This rule is called *path induction* or *J*. It is a built-in rule for
using equality evidence, just as `natRec` is a rule for using numbers.
It does not enumerate equality proofs or assume the actual `e` is
syntactically reflexivity. When `e` does compute to `refl`, the
eliminator computes to its reflexive-case term `h`.

Why must the motive accept two arguments? The requested type can depend
on both the endpoint and the equality evidence. A motive may ignore
one, but the checker still requires the full two-binder shape. It
compares the second binder's domain with `Eq A a x` using `defeq`,
so a definition that unfolds to this type is accepted too.

For symmetry, choose `m x e = Eq A x a`. The reflexive case becomes
`Eq A a a`, which `(refl A a)` proves. At the actual endpoint `x`,
the result is `Eq A x a`: the reversed equality. The proof chapter
walks through the runnable term argument by argument.

== Dependent pairs: a value and something about it

An ordinary pair stores two values with independently known types.
A dependent pair lets the second component's type mention the first.
`Sigma` describes this shape:

```lisp
(def Witness (Type 0) (Sigma (n : Nat) (Eq Nat n n)))
(def witness Witness (pair Witness 2 (refl Nat 2)))
(check (fst witness) Nat)
(check (snd witness) (Eq Nat 2 2))
```

The first component is a number. The second is evidence about *that*
number. To check `(pair S a b)`, expose `S` as a `Sigma`, check `a`
against its domain, then substitute `a` into the second component's
type and check `b` against that specialized type.

Notice that `Witness` is declared in `Type 0`. A `Sigma` uses the maximum
of its two component universe levels. Its first projection exposes the
witness, so a data-bearing pair cannot be hidden in impredicative `Prop`.
Only pairs whose two components are propositions stay in `Prop`.
The impredicative rule for `Pi` does not apply to `Sigma`.

The pair carries its type `S` explicitly. Looking at `2` and its
reflexivity proof is not enough to recover the intended family of
second-component types in general. The kernel verifies the given
family instead of guessing one.

== Projections preserve dependency

`fst p` returns the first component and has the `Sigma` domain type.
`snd p` returns the second component, but its type must account for
which first component the pair contains:

```text
p : Sigma (x : A). B(x)
fst p : A
snd p : B(fst p)
```

If `p` is an ordinary variable, `fst p` may stay unevaluated. That is
still a valid expression to put in the second projection's type. If
`p` unfolds to our concrete witness pair, `fst p` computes to two and
that type agrees with `Eq Nat 2 2`.

For conjunction, take propositions `p` and `q` and use
`(Sigma (h : p) q)`. The second type ignores `h`, so this pair just
contains evidence for each proposition. For an existential shape, let
that second proposition depend on the witness, as above.

== Sums: choose one side and attach a tag

`Sum A B` means a value comes from `A` or from `B`. `inl` selects the
left side and `inr` the right. The tag matters even if both sides
happen to have the same type:

```lisp
(check (inl (Sum Nat Nat) 2) (Sum Nat Nat))
(check (inr (Sum Nat Nat) 2) (Sum Nat Nat))
```

The injections carry the full sum type because a left value says
nothing about the intended right type. `inl (Sum Nat Unit) 2` and
`inl (Sum Nat Nat) 2` are different choices of sum, despite carrying
the same number.

`sumRec` is case analysis. Its motive says what result type to use for
any tagged input; each branch must deliver that result for its own
injection. A constant motive gives familiar pattern matching:

```lisp
(check
  (sumRec (lam (_ : (Sum Nat Nat)) Nat)
          (lam (a : Nat) a)
          (lam (b : Nat) (succ b))
          (inr (Sum Nat Nat) 2))
  Nat)
```

This term computes to three: the tag selects the right branch, which
adds a successor. With `inl` it selects the left branch and returns two.

The universe of `Sum A B` is determined by the universes of `A` and
`B`. If both are propositions, the sum is a proposition. Otherwise
it takes the larger level. In particular, `(Sum Prop Prop)` lives
in `Type 0`, because its *components are the universe `Prop` itself*,
whose type is `Type 0`. It stores a chosen proposition, not evidence
for one of two fixed propositions. This distinction explains the
universe check in `examples/logic.mk`.

== Empty and Unit: zero cases and one case

`Empty : Prop` has no constructor. `emptyRec T h` accepts evidence
`h : Empty` and returns a term of any requested type `T`. It represents
reasoning from an impossible assumption. The rule does not create an
argument `h`; the surrounding context must supply it.

`Unit : Type 0` has one constructor, `star`. With only one case,
`unitRec m h star` computes to `h`, where `h : m star`. These two
extremes make the constructor/eliminator relationship visible: no cases
to supply for `Empty`, exactly one case to supply for `Unit`.

== All these rules meet at check

Every definition body and anonymous check eventually uses this code:

```rust
let got = infer(env, ctx, t, fuel)?;
if defeq(env, ctx, &got, expected, fuel)? {
    Ok(())
} else {
    Err(format!(
        "type mismatch: inferred {} but expected {}",
        pp(&got), pp(expected)
    ))
}
```

The error prints the inferred and expected types. Those types are
pretty-printed as stored; the message does not promise fully normalized
forms. Conversion may have computed during comparison without replacing
both original trees in the diagnostic.

#checkpoint[
If `p : Sigma (n : Nat). Eq Nat n n`, what type does `snd p` have
before any projection can compute?

*Answer:* `Eq Nat (fst p) (fst p)`. The first projection specializes
both occurrences of the dependent variable.
]

Sources: `infer` (Eq/EqRec/Sigma/Pair/Sum/Inl/Inr/SumRec/Empty/Unit
arms) and `check` in `src/kernel.rs`; `Typer.InferRest` and
`Typer.Check` in `csharp/Typer.cs`.
