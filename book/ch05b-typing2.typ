#import "reading.typ": checkpoint, intuition, recap

= Typing, Part II: Equality, Pairs, and Sums

#intuition[
Let's look at one tiny pair to make the rhythm of this entire chapter instantly
visible:

```lisp
(pair Witness 2 (refl Nat 2))
```

This tiny box packs two things together: a number (`2`), and a proof about that
number (`(refl Nat 2)`).
To *build* the box, you use `pair`.
To *use* the box, you have two keys: `fst` opens the box and hands back the number
`2`; `snd` hands back the proof, now known to be about `2`!

Every single section in this chapter repeats that exact same rhythm:
- `refl` builds an equality; `eqRec` uses it.
- `pair` builds a bundle; `fst` and `snd` use it.
- `inl` and `inr` build a choice; `sumRec` uses it.

Whenever a rule starts to look intimidating, just stop and ask:
"Am I *building* the box, or am I *using* it?"
That single question will keep you oriented every time.
]

#recap[
Build first, use second.
Constructors (`refl`, `pair`, `inl`, `inr`, `star`) build data and evidence.
Eliminators (`eqRec`, `fst`, `snd`, `sumRec`, `unitRec`, `emptyRec`) consume them.
]

In the previous chapter, we built the machinery for functions and natural numbers.
If this were an ordinary programming language, we might be tempted to stop here.
After all, we have variables, loops (via recursion), and arithmetic!

Yet a mathematical proof assistant needs to do much more than compute numbers.
It needs to state that two values are equal. It needs to bundle a witness together
with a certificate showing the witness satisfies a theorem. It needs to handle
"either/or" cases, and it needs to reason about impossible contradictions.

The wonderful news is that we don't need a dozen disparate concepts to pull this
off. Every single type in this chapter obeys one shared, rhythmic pattern:

1. A *constructor* tells you how to build values or evidence of that type.
2. An *eliminator* tells you how to consume or use that evidence.

Once you see this rhythm, all the intimidating names in type theory—Sigma types,
path induction, sum eliminators—dissolve into familiar programming patterns.

== Equality Begins with Reflexivity

Let's start with the crown jewel of mathematical logic: *equality*.

In our kernel, `Eq A x y` is the proposition that two values `x` and `y` (both
of type `A`) are equal. It lives squarely in the universe of propositions:
`Prop`.

How do you *build* evidence that two things are equal?
With the simplest constructor in the world: `refl` (reflexivity)!

```lisp
(check (refl Nat zero) (Eq Nat zero zero))
(check (refl Nat ((lam (n : Nat) n) zero))
       (Eq Nat zero zero))
```

Look at that second line. The expression `((lam (n : Nat) n) zero)` computes to
`zero`.
`refl` always synthesizes evidence that a term equals *itself*:
`Eq Nat x x`. But because the type checker uses `defeq`, it happily compares
`Eq Nat ((lam ...) zero) ((lam ...) zero)` with `Eq Nat zero zero` and says,
"Yep! They evaluate to the exact same endpoints. Proof accepted!"

That handles the easy case where two expressions compute to identical values.
But what happens when you have an assumed equality between variables, like
`e : Eq A x y`?
Because `x` and `y` are unknown variables, they cannot compute to each other.
How do you *use* `e` to prove something new?
You need an eliminator!

== Path Induction: The Swiss Army Knife of Equality

The equality eliminator is called `eqRec`, or as logicians affectionately call it,
the *$J$ rule* (or *path induction*):

```text
eqRec A a m h x e
```

If you look at the six arguments of `eqRec` in a textbook, your head might spin.
So let's walk through the intuition step by step:

#intuition[
Suppose you have an equality `e : Eq A x y`, and your goal is to prove symmetry:
`Eq A y x`.

How does `eqRec` solve this for you?
1. *State your wish (The Motive `m`):*
   Write down what theorem you want to establish for an arbitrary endpoint `z`
   and arbitrary evidence `q : Eq A x z`.
   Here, your wish is: `m z q = Eq A z x`.
2. *Prove the easy case (The Base Proof `h`):*
   `eqRec` says: "Don't worry about proving it for `y` yet. Just prove it for the
   trivial case where `z` is literally `x` and the proof is `refl`!"
   In that easy case, your wish becomes `Eq A x x`. And what proves that?
   `refl A x`! Done!
3. *Collect your reward:*
   You hand the wish `m`, the trivial proof `h`, and your real evidence `e` over
   to `eqRec`.
   `eqRec` magically transports your proof along the path `e`, handing you back
   exactly `m y e`—which evaluates to `Eq A y x`!
]

Look at the genius of this: `eqRec` never asks you to prove the hard theorem for
arbitrary `x` and `y`. It only asks you to prove it for the reflexive case where
the two endpoints are identical!

When the actual evidence `e` happens to compute to `refl`, `eqRec` reduces
immediately to your base proof `h`. That is the iota reduction for equality.

== Dependent Pairs: A Witness and Its Certificate

In ordinary programming, a pair `(x, y)` bundles two values together—say, an
integer and a boolean. The type is written `(int, bool)`. The type of `y` has
nothing to do with the value of `x`.

A *dependent pair* (written `Sigma`) is far more interesting:
*the type of the second element can depend on the actual value of the first element!*

```lisp
(def Witness (Type 0) (Sigma (n : Nat) (Eq Nat n n)))
(def witness Witness (pair Witness 2 (refl Nat 2)))
(check (fst witness) Nat)
(check (snd witness) (Eq Nat 2 2))
```

Look closely at `Witness`:
- The first element is a number `n : Nat`.
- The second element is evidence that *that specific number* equals itself:
  `Eq Nat n n`!

When we construct the pair `(pair Witness 2 (refl Nat 2))`, the first element
is `2`, and the second element is a proof of `Eq Nat 2 2`.

This is how mathematicians express *"there exists"*!
When you prove "there exists an $n$ such that $P(n)$", you construct a `Sigma`
pair containing the witness $n$ and the proof that $P(n)$ holds!

=== Why Sigma is Not Impredicative

Notice where `Witness` lives: `Type 0`, not `Prop`!
Why can't a `Sigma` pair live in `Prop` like a function does?

Think about what `fst` does: it extracts the first element!
If someone could pack an arbitrary large data structure (like a 3D mesh or a big
array) into a `Sigma` pair, label the whole pair as a proposition in `Prop`, and
then use `fst` to pull that data back out into the program, they would violate
*proof irrelevance*—the foundational principle that propositions are just truth
values, not computational storage boxes.

Therefore, `Sigma` is predicative: its universe level is the maximum of its
two components: `i.max(j)`. A pair only lives in `Prop` if *both* components are
already propositions.

== Projections: Opening the Box

To use a `Sigma` pair `p`, you have two projection operators:
- `fst p` extracts the first component. Its type is the domain `A`.
- `snd p` extracts the second component. Its type is `B(fst p)`!

```text
p : Sigma (x : A). B(x)
fst p : A
snd p : B(fst p)
```

Look at the type of `snd p`: it mentions `fst p`!
If `p` is an unknown variable, `fst p` stays unevaluated inside the type.
The moment `p` is replaced by a concrete pair `(pair S 2 proof)`, `fst p`
reduces to `2`, and the type becomes `B(2)`!

== Sum Types: Choosing a Branch

What if you want to say "either $A$ is true, or $B$ is true"?
In programming, that is a tagged union or an `enum`. In type theory, it is
called a *sum type*: `Sum A B`.

To *build* a sum:
- `(inl S a)` injects value `a` into the left branch.
- `(inr S b)` injects value `b` into the right branch.

```lisp
(check (inl (Sum Nat Nat) 2) (Sum Nat Nat))
(check (inr (Sum Nat Nat) 2) (Sum Nat Nat))
```

Why does `inl` carry the full sum type `(Sum Nat Nat)`?
Because if you only wrote `inl 2`, the compiler would have no idea what type was
supposed to be on the right side! Carrying the type explicitly avoids any guessing.

To *use* a sum, we use `sumRec` (case analysis):

```lisp
(check
  (sumRec (lam (_ : (Sum Nat Nat)) Nat)
          (lam (a : Nat) a)
          (lam (b : Nat) (succ b))
          (inr (Sum Nat Nat) 2))
  Nat)
```

Look at the three parts:
1. The motive: what return type do we want? (Here, always `Nat`).
2. The left branch: what to do if the input is `inl a`.
3. The right branch: what to do if the input is `inr b`.

Because the input was `inr 2`, `sumRec` selects the right branch, adds 1,
and evaluates to `3`!

== The Extremes: Empty and Unit

Finally, we meet the two most extreme datatypes in the universe:

*`Unit` (The Trivial Type):*
`Unit` has exactly *one* constructor: `star`.
It contains no information. In logic, it represents a trivially true proposition.
Its eliminator `unitRec m h star` has only one case to handle, and computes
directly to `h`.

*`Empty` (The Impossible Type / Falsehood):*
`Empty` has *zero* constructors. There is no way to build a value of type `Empty`.
It represents an impossible contradiction.
Its eliminator is called `emptyRec`:

```text
emptyRec T h
```

If someone hands you evidence `h : Empty`, they have handed you an impossible
object. From an impossible assumption, you can conclude *anything*!
Logicians call this *ex falso quodlibet* ("from falsehood, anything follows") or
the *principle of explosion*.

Notice how clean the symmetry is:
- `Unit` has one constructor, so `unitRec` requires one case.
- `Empty` has zero constructors, so `emptyRec` requires zero cases!

== How Every Rule Meets at `check`

No matter what high-level mathematics you write—whether you are adding numbers,
inverting an equality, or projecting from a pair—every single definition and
theorem eventually funnels down to this exact six-line method in `src/kernel.rs`:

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

This is the beating heart of the entire trusted kernel.
First, it infers the type that term `t` actually synthesizes.
Then, it asks `defeq` whether that synthesized type matches what the user
claimed.
If `defeq` says yes, the theorem is proved! If not, it prints a clean error
showing where the expectation and reality diverged.

#checkpoint[
Suppose someone has a dependent pair `p : Sigma (n : Nat). Eq Nat n n`.
Before any projection computes, what is the exact type of `snd p`?

*Answer:* `Eq Nat (fst p) (fst p)`. The second projection's type substitutes
the first projection `fst p` into every occurrence of the dependent variable `n`.
]

Sources: Check out `infer` arms for Eq, EqRec, Sigma, Pair, Sum, Inl, Inr, SumRec,
Empty, and Unit in `src/kernel.rs`; and their counterparts in `csharp/Typer.cs`.
