= The language of proofs

== Propositions as types

The kernel rests on one correspondence: a proposition is a type, and a
proof of it is a term (program) of that type. Implication $A arrow B$ is
the function type from $A$ to $B$: proving it means writing a function
that turns evidence for $A$ into evidence for $B$. Conjunction is a pair;
a proof of $A mono A$ proves each side. Absurdity is the empty type, with
no constructor and hence no closed proof — which is why logic stays
consistent. Universal quantification is the dependent function type:
$(x : A) arrow B(x)$, where the result type may mention $x$.

== The three judgments

Type theory is presented as judgments — checkable claims. The kernel
implements three, and every function in it serves one of them:

- $Gamma tack.r t : T$ — *synthesis* (`infer`): given term $t$ in
  context $Gamma$, compute its type $T$.
- $Gamma tack.r t <= T$ — *checking* (`check`): verify $t$ against a
  claimed type, up to computation.
- $Gamma tack.r a equiv b$ — *conversion* (`defeq`): do $a$ and $b$
  compute to the same thing?

$Gamma$ is the context of variables in scope; the global declarations
live in a separate environment $Delta$ of axioms and definitions.

== Universes

Types need types too: the type of `Nat` is `Type 0`, whose type is
`Type 1`, and so on — a predicative hierarchy where each level only
classifies the ones below it, so no type ever contains itself.
Alongside sits `Prop`, the universe of propositions, which is
*impredicative*: a function type landing in `Prop` itself lives in
`Prop`, whatever its domain. That single rule is what lets one
proposition quantify over all numbers, all types, everything.

In code, `Sort(0)` is `Prop` and `Sort(n+1)` is `Type n`:

```rust
pub type Level = u64;
pub const PROP: Level = 0;
```

== De Bruijn indices

Bound variables are nameless: each variable is the number of binders
between its use and its binder. $lambda x. lambda y. x$ becomes
`Lam("x", _, Lam("y", _, Bound(1)))` — inside both lambdas, $x$ sits one
binder out, so it is index 1. The strings are mere printing hints;
alpha-equivalent terms with different hints are equal.

Why nameless? Named substitution must rename to avoid capture; indexed
substitution is arithmetic (Chapter 3) and equality of binders is
trivial. The price is that humans cannot read indices — hence the
surface syntax of Chapter 6 resolves names to indices exactly once, and
the kernel never sees a name again.

Sources: `Term` in `src/kernel.rs`; `Term` in `csharp/Term.cs`.
