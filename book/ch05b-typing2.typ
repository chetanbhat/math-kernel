#import "reading.typ": checkpoint, intuition, recap

= Typing II: Equality, Pairs, and Sums

#intuition[
Consider packing a value and a proof together in a pair:

```lisp
(pair Witness 2 (refl Nat 2))
```

The first component is a number (`2`); the second is evidence about that
specific number (`(refl Nat 2)`).
To introduce the pair, use `pair`.
To eliminate the pair, use projections: `fst` extracts the number `2`, and
`snd` extracts the evidence, whose type depends on `2`.

Every datatype in this chapter follows this pattern:
- `refl` introduces an equality; `eqRec` eliminates it.
- `pair` introduces a dependent pair; `fst` and `snd` eliminate it.
- `inl` and `inr` introduce a sum; `sumRec` eliminates it.
- `star` introduces the unit value; `unitRec` eliminates it.
]

#recap[
Constructors (`refl`, `pair`, `inl`, `inr`, `star`) introduce data and evidence.
Eliminators (`eqRec`, `fst`, `snd`, `sumRec`, `unitRec`, `emptyRec`) consume them.
]

In the previous chapter, we built the typing rules for functions and natural
numbers. While sufficient for arithmetic computation, a mathematical proof
assistant requires additional logical connectives: stating that two terms are
equal, packaging existential witnesses with certificates, branching on cases,
and handling contradictions.

Each type follows a consistent structure:
1. *Constructors* specify how to introduce values or evidence of that type.
2. *Eliminators* specify how to consume or eliminate that evidence.

== Equality and Reflexivity

In our kernel, `Eq A x y` is the proposition asserting that two terms `x` and `y`
(both of type `A`) are equal. It inhabits the universe `Prop`.

Evidence for equality is introduced with `refl` (reflexivity):

```lisp
(check (refl Nat zero) (Eq Nat zero zero))
(check (refl Nat ((lam (n : Nat) n) zero))
       (Eq Nat zero zero))
```

`refl A x` synthesizes evidence that `x` equals itself: `Eq A x x`.
Because type checking uses definitional equality (`defeq`), it accepts any
claimed endpoints that compute to the same value: in the second line,
`((lam (n : Nat) n) zero)` reduces to `zero`, matching the claim.

When an assumed equality holds between arbitrary variables (such as `e : Eq A x y`),
the terms cannot evaluate definitionally to each other. To reason about such
hypotheses, we use an eliminator.

== Equality Elimination: Path Induction (`eqRec`)

The eliminator for equality is `eqRec`, implementing Martin-Löf's $J$ rule
(path induction):

```text
eqRec A a m h x e
```

Path induction states that to establish a property `m` across an arbitrary endpoint
`x` and equality `e : Eq A a x`, it suffices to prove the property for the reflexive
case where `x` is `a` and `e` is `refl A a`:

#intuition[
Suppose you have an equality hypothesis `e : Eq A x y` and wish to prove symmetry:
`Eq A y x`.

Using `eqRec`:
1. *Specify the motive `m`:* State the family of theorems to prove for endpoint
   `z` and proof `q : Eq A x z`. Here, `m z q = Eq A z x`.
2. *Prove the reflexive base case `h`:* Specialize `z` to `x` and `q` to `refl A x`.
   The goal simplifies to `Eq A x x`, which is proved by `refl A x`.
3. *Apply `eqRec`:* Supplying `m`, base proof `h`, target endpoint `y`, and
   evidence `e`, `eqRec` produces evidence for `m y e`—which evaluates to `Eq A y x`.
]

When the evidence argument `e` evaluates definitionally to `refl`, `eqRec` reduces
to the base proof `h` via iota reduction.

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

== The Verification Boundary: `check`

Regardless of whether an expression constructs an equality proof, projects
from a dependent pair, or computes by recursion, top-level verification relies
on the bidirectional checking routine in `src/kernel.rs`:

```rust
pub fn check(env: &Env, ctx: &Ctx, t: &Term, expected: &Term, fuel: &mut u64) -> Result<(), String> {
    sort_of(env, ctx, expected, fuel)?;
    check_known_type(env, ctx, t, expected, fuel)
}

fn check_known_type(env: &Env, ctx: &Ctx, t: &Term, expected: &Term, fuel: &mut u64) -> Result<(), String> {
    let got = infer(env, ctx, t, fuel)?;
    if defeq(env, ctx, &got, expected, fuel)? {
        Ok(())
    } else {
        Err(format!(
            "type mismatch: inferred {} but expected {}",
            pp_short(&got), pp_short(expected)
        ))
    }
}
```

This represents the core verification boundary of the kernel:
1. It validates that the claimed type `expected` is a well-formed type via `sort_of`.
2. It infers the type `got` synthesized by evidence term `t`.
3. It asks `defeq` whether `got` and `expected` are definitionally equal.
If conversion succeeds, the judgment holds. Otherwise, it reports a type mismatch
diagnostic.

#checkpoint[
Suppose someone has a dependent pair `p : Sigma (n : Nat). Eq Nat n n`.
Before any projection computes, what is the exact type of `snd p`?

*Answer:* `Eq Nat (fst p) (fst p)`. The second projection's type substitutes
the first projection `fst p` into every occurrence of the dependent variable `n`.
]

Sources: Check out `infer` arms for Eq, EqRec, Sigma, Pair, Sum, Inl, Inr, SumRec,
Empty, and Unit in `src/kernel.rs`; and their counterparts in `csharp/Typer.cs`.
