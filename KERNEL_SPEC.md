# Mini-kernel core specification

This document records the rules implemented by `src/kernel.rs` and
`csharp/Kernel.cs`, `Typer.cs`. It is a review specification, not a proof that
either implementation satisfies the rules. The accompanying
[`metatheory/`](metatheory/README.md) work is intended to close that gap in
small, explicit steps.

## Terms and scopes

Variables are de Bruijn indices, with index 0 denoting the innermost binder.
The scope-changing constructors are the body of `Lam`, `Pi`, and `Let`, and
the codomain of `Sigma`. All other children stay in the same scope. A context
entry stores its type in the prefix where it was introduced; lookup at index
`i` lifts that type by `i + 1`.

The term constructors are `Sort(l)`, variables, constants, application,
lambda, product, let, natural numbers and recursion, identity and path
induction, empty, unit, dependent pairs and projections, and sums and case
analysis. `NatLit(k)` is an implementation-level compact representation of
`succ^k zero`, not an additional mathematical constructor.

## Universe rules

`Sort(l) : Sort(l+1)`. `Prop` abbreviates `Sort(0)` and `Type(i)` abbreviates
`Sort(i+1)`. For `A : Sort(i)` and `B : Sort(j)` in the context extended by
`x : A`:

```text
Pi (x : A), B : Sort(0)       if j = 0
Pi (x : A), B : Sort(max i j) if j > 0
Sigma (x : A), B : Sort(max i j)
Sum A B : Sort(max i j)
```

Thus `Pi` is impredicative when its codomain is a proposition; `Sigma` and
`Sum` remain predicative. There is no cumulativity or universe polymorphism.

## Function, variable, and declaration rules

The following rules describe `infer`/`check`; equality of types is conversion
(`≡`) below.

```text
x : A in Γ                         Γ ⊢ #i : lift(A, i+1)
Γ ⊢ A : Sort(i)  Γ,x:A ⊢ b : B     Γ ⊢ λx:A.b : Pi x:A.B
Γ ⊢ f : Pi x:A.B  Γ ⊢ a : A        Γ ⊢ f a : B[a/x]
Γ ⊢ A : Sort(i)  Γ ⊢ v : A  Γ,x:A ⊢ b : B
                                    Γ ⊢ let x:A := v; b : B[v/x]
Γ ⊢ t : T  Γ ⊢ T' : Sort(i)  T ≡ T'  Γ ⊢ t : T'
```

Global declarations are closed and checked against the preceding environment
before insertion. Names are unique; axioms add an explicitly trusted
assumption. Definitions are non-recursive and unfold by delta reduction.

User-facing sources use the TypeScript-like surface syntax defined in
`TYPESCRIPT_SYNTAX.md` (`def NAME: TYPE = BODY;`, `check(TERM): TYPE;`,
calls, arrows, braces). Both frontends desugar to one shared raw tree before
elaboration, so tactic shapes below (written in the legacy parenthesized
spelling, e.g. `(intro BODY)`, `(calc (step MID PROOF) ... (done PROOF))`,
`(have (NAME : TYPE) PROOF BODY)`) are the elaborator-level contract both
syntaxes denote, not user-facing text.

The surface proof form `(intro BODY)` recursively elaborates against an
expected `Pi`/`Prop.Forall`: it introduces that type's binder, checks `BODY`
against the codomain, and constructs an ordinary lambda. `(intro NAME BODY)`
does the same while naming the introduced local binder `NAME`; dependent
references to the original goal binder are renamed capture-safely. This lets
proofs refer to constructor values introduced by dependent cases. `(induction BASE
STEP)` requires an expected outer `Pi`/`Prop.Forall` over `Nat`. `(cases LEFT
RIGHT)` handles such Nat goals or an outer `Pi`/`Prop.Forall` over `Sum` or
`Prop.Or`. Both forms elaborate to the existing recursors. For Nat, the
successor branch ignores the generated induction hypothesis. For Sum, `LEFT`
and `RIGHT` are checked at `Pi` goals for each constructor, with the motive
instantiated by the corresponding injection. For `induction`, `BASE` is
checked at the motive for zero and `STEP`
at the dependent step type containing both the induction index and hypothesis.
Both branch proofs are recursively elaborated, so tactics such as `intro`,
`rfl`, and explicit `apply` can compose inside them. The expected outer binder
name is used for the step index and `ih` for the induction hypothesis.
Within an existing context, `(induction NAT_FACT BASE STEP)` performs the
same dependent Nat induction using `NatRec`: it substitutes zero and
successor into the local goal, and checks `STEP` at
`Pi (n : Nat), Pi (ih : P n), P (succ n)`. The local proof remains in the
context as the recursor target; this form adds no trusted rule.
To generalize one or more existing local bindings while inducting, write
`(induction NAT_FACT (generalize LOCAL_FACT...) BASE STEP)`. The named local
bindings must have source types available to the elaborator, be distinct, and be
listed in context order after the induction variable. The generated motive
quantifies over their types after substituting the induction variable, retaining
dependencies between generalized bindings; the resulting recursor is applied to
the original values in the same order. This adds no kernel rule, and branch
proofs introduce the generalized bindings with `intro`. Bindings introduced
by `obtain` retain their source types and can be included in this list.
Once the checked library theorems `strongInduction` (for `Type 0` families) and
`strongInductionProp` (for proposition families) are in scope,
`(strong_induction STEP)` selects the theorem matching the motive's inferred
sort and applies it to an expected universal Nat goal. `STEP`
is checked at `Pi (n : Nat), Pi (smaller : Pi (j : Nat), Lt j n -> P j),
P n`. The elaborator constructs the motive lambda and ordinary applications
of the selected theorem; it adds no recursor or kernel rule. The shared Nat
example exercises both a data-valued `Le` motive and a proposition-valued
equality motive with this form, and both ports reject an ill-typed strong step.
For Nat `cases`, `ZERO_CASE` is checked at the zero instance and
`SUCCESSOR_CASE` at `Pi (n : Nat), P (succ n)`; the generated `NatRec` step
ignores its induction-hypothesis argument. Both branches can use recursive
proof forms such as `intro`, `rfl`, and `apply`.
For Sum cases, the selected value is replaced by `inl` or `inr` in the
expected motive before each branch proof is checked. A source binder name
appearing free in its own Sum domain is rejected to avoid capture in generated
injection annotations; a same-named variable bound inside the domain is allowed.

For an expected equality `(Eq A lhs rhs)`, `rfl` constructs `refl A lhs`; the
ordinary checker still verifies `lhs` and `rhs` by definitional equality.
The proof form `(cases EQUALITY_FACT BASE)` eliminates a local equality via
the existing `EqRec`, checking `BASE` after substituting reflexivity and the
common endpoint into the expected goal. The expected goal may have any type;
the elaborator adds no equality-specific typing rule. Where that syntax would
overlap with an outer datatype `cases` goal, `(casesEq EQUALITY_FACT BASE)`
selects equality elimination explicitly. Both forms also accept
`(casesEq EQUALITY_FACT (generalize LOCAL_FACT...) BASE)` (or the unambiguous
`cases` spelling): the `EqRec`
motive quantifies over typed local bindings in context order and preserves
their dependencies through substitution. The resulting transport is applied
to their original values.
`(symm PROOF)` constructs symmetry through `EqRec`. `(trans MID LEFT RIGHT)`
checks the two equality proofs around an explicit midpoint and composes them
through `EqRec`. `(split LEFT RIGHT)` accepts an expected `(Prop.And P Q)` and
constructs its existing `Sigma` pair. `(exists WITNESS PROOF)` accepts
`Prop.Exists` and supplies its dependent Sigma pair; the ordinary checker
validates the witness and proof at the substituted codomain. `(left PROOF)` and `(right PROOF)` accept
`Prop.Or` or `Sum` goals and construct the corresponding injections.
`(absurd EMPTY_PROOF)` constructs `EmptyRec` at the expected goal type. The
atom `contradiction` first searches local facts for a type definitionally equal
to `Empty`, then uses bounded application search over available local facts
and earlier theorems whose result is `Empty`. It constructs the checked
application and `EmptyRec`; it does not invent a proof of inconsistency from
arbitrary pairs of propositions. The shared example derives zero/successor
disjointness from `NatRec` and `EqRec` and uses those checked lemmas with this
search.
The form `(by_cases P DECIDER TRUE_BRANCH FALSE_BRANCH)` eliminates an
explicit `DECIDER : Sum P (Pi (_ : P), Empty)` with the existing `SumRec`.
The branches are checked at `Pi (_ : P), GOAL` and
`Pi (_ : P -> Empty), GOAL`; the target motive is constant in the decision.
This is constructive case analysis: no excluded-middle axiom or kernel rule
is introduced, and the kernel checks both branch terms and the supplied
decision. The shared Nat example uses `eqDec` to prove `P or not P`; negative
regressions reject an invalid decision and an ill-typed branch in both ports.
The form `(by_contra NAME DECIDER CONTRADICTION_PROOF)` proves the expected
goal `P` from an explicit `Sum P (P -> Empty)`: the positive branch returns
its proof of `P`, while the negative branch checks `CONTRADICTION_PROOF :
Empty` under `NAME : P -> Empty` and eliminates it with `EmptyRec`. The
decision and refutation remain ordinary terms checked by the kernel; no
classical principle is added. Shared examples use decidable equality, and
regressions reject malformed decisions and refutations.
The ordinary checker validates every generated term. These forms are untrusted
syntax sugar: they add no typing rule or trusted kernel operation. Nested
tactic forms elaborate recursively when they take proof children. The bounded
`(auto)` form introduces Pi goals, tries both branches of Sum/Or goals, the two
components of Sigma/And goals, and the `star` constructor for Unit. It then
tries reflexivity, assumptions, and contradiction, searches up to 4096 visible local facts and
earlier declarations for an exact proof, and tries up to 64 matching-conclusion
theorem candidates whose premises can be discharged by the existing bounded
apply search. Every candidate is checked against the goal by the ordinary
kernel. This is not a
complete decision procedure, and induction over other datatypes is not
provided. In the independent
Lean model, audited typing theorems show the generated Nat-induction lambda
and Nat-cases expansion are well typed from the `NatRec` premises. The generated And pair, Or
injections, and Empty elimination are well typed when their component terms
have the stated types. Existential introduction is well typed when the witness
inhabits its domain and the proof inhabits the codomain instantiated at that
witness. A further theorem types the Sum-cases lambda from the dependent
`SumRec` rule's motive, lifted branches, and target premises in the target-
extended context. These are theorems about the model expansions; arbitrary
Rust/C# source-to-AST refinement remains open.

The proof form `(exact TERM)` elaborates `TERM` directly; its expected type is
still checked by the ordinary kernel, including definitional conversion.
The Rust and C# elaborators accept `(norm_num)` for closed Nat equalities,
`Le`/`Lt` goals, closed Nat disequalities, `Divides` goals whose definition is
a Sigma quotient with an equality `mul d q = n`, and constructive `Prop.And`
and `Prop.Or` goals, `Prop.Imp` goals by introduction, and `Prop.Iff` goals by
checking both directions. Connective components are certified recursively.
For existential goals over `Nat`, it first tries a directly exposed equality
target as witness, then tries numerals from 0 through 32, recursively
certifying the instantiated body; unsupported or false instances are rejected.
Numeral expressions may use `zero`, `succ`, `add`,
`mul`, `pow`, and truncated subtraction `sub` (where `a - b` is zero when
`b > a`), with all evaluated values bounded by 10000. Equality goals
reduce to `rfl`; successful order goals use the previously declared
`leAddRight` theorem with a computed Nat witness; successful divisibility
goals include a computed quotient and multiplication equality. False and
unsupported goals fail elaboration.
The Rust and C# elaborators also accept `(omega)` for Nat `Le`, `Lt`, and
equality goals. Equality is reduced to two order goals and closed with the
existing checked `leAntisymm` theorem. It normalizes `Lt a b` to
`Le (succ a) b`, then searches up to 64 visible
local facts and closed numeric comparisons between their endpoints for a path.
It also lifts a visible fact `Le b c` through checked `leAddLeftMono`,
`leMulRightMono`, and `leMulLeftMono` theorem applications when corresponding
addition or multiplication terms occur among the goal or context endpoints.
Visible Nat equality facts contribute both order directions through the
checked `leOfEq` and `eqSymm` theorems, allowing them to participate in order
paths.
It can introduce `Le a (add a k)` and `Le a (add k a)` with the checked
`leAddRight` and `leAddComm` theorems, and closes reflexive `Le` and normalized
`Lt` goals directly. It derives zero lower-bound edges through the checked
`zeroLe` theorem for graph endpoints. It also cancels a shared visible left or
right additive term with the checked `leAddLeftCancel` and `leAddRightCancel`
theorems, and combines two visible component bounds through the checked
`leAddMono` and `leMulMono` theorems when both composed endpoints occur among
the goal or context. Closed Nat subterms contribute `norm_num`-checked
component bounds, allowing those theorems to combine a local order fact with a
closed numeric gap. These monotonicity steps are closed transitively over the
bounded visible arithmetic subterms, so a checked edge can be lifted through
nested additions and multiplications using previously generated checked edges.
Shared additive terms can also be canceled repeatedly from these generated
edges, so nested common summands reduce through the checked left and right
cancellation theorems. Successor cancellation can expose additional shared
summands; the generated predecessor edge is fed back through checked additive
cancellation before graph search.
It lifts visible order facts through up to eight successor layers
with the checked `leSucc` theorem when matching
endpoints occur in the goal or context, and cancels matching successor layers
with checked `lePred` applications. Both directions are bounded to eight layers.
Visible strict-order facts also lift through a matching common left or right
summand using the checked `ltAddLeftMono` and `ltAddRightMono` theorems when
both endpoints occur in the goal or context. When the checked strict
cancellation lemmas are declared, a strict fact with the same visible left or
right additive term on both endpoints can also be canceled; the resulting
strict edge joins the same bounded graph as ordinary order facts. These lemmas are
proved from the existing non-strict cancellation theorems and equality
transport, so this adds no kernel rule.
When checked strict multiplication monotonicity theorems are available,
`omega` lifts a strict fact through a visible left or right multiplier with a
local `Le 1 c` positivity bound. When checked strict multiplication
cancellation theorems are available, it can also cancel a common factor from
either side of a strict product inequality. These cancellation theorems use
order trichotomy and checked monotonicity; they do not add a kernel rule. It
can cancel a factor from a non-strict product inequality when a local proof
establishes that the factor is positive (`Le 1 c`). The right-factor form uses
checked multiplication commutativity to reach the left-factor cancellation
theorem. These generated proofs are kernel checked. It adds `Le c (succ c)` bridges from checked
`leAddRight` applications so consecutive strict edges can compose.
Cancellation repeats on newly derived product bounds, allowing nested products
to be reduced one factor at a time. Each canceled factor still requires its own
visible positivity proof.
For a closed numeric factor expression that evaluates from 1 through 10000, it
can build that positivity proof with `norm_num`; zero and symbolic factors
still require a local proof.
Strict product inequalities use the same repeated process without a positivity
condition; the checked strict cancellation theorem supplies that direction.
Checked monotonicity certificates can introduce bounded intermediate graph
vertices and then lift those edges through successors. This allows mixed
strict and non-strict product bounds to compose even when the intermediate
product is absent from the source.
Numeric edges are introduced as local propositions proved by `norm_num`, and
the path is composed with checked `leTrans` applications. The graph is bounded
to 130 vertices and 4096 edges. This is a bounded fragment of
Presburger reasoning, not a complete `omega` procedure; all generated terms
are checked by the ordinary kernel.
This bounded evaluator is untrusted certificate construction: it changes no
kernel rule, and the kernel checks the resulting proof term. Shared examples
cover addition, multiplication, exponentiation, truncated subtraction, compound operands, non-strict
and strict order, and divisibility; regressions reject false goals and values
above the bound. For a disequality, the checked library lemmas `succInjective`,
`zeroNotSucc`, and `succNotZero` must be declared. The elaborator cancels
matching successors and uses the appropriate zero/successor disjointness lemma;
to bound generated certificate size it allows at most 256 cancellations.
The Rust and C# elaborators also accept `(ring)` for `Nat` equality goals
formed from `zero`, numerals through 256, `succ`, `add`, `mul`, `pow`/`Pow`
applications with a closed exponent at most 64, and opaque subterms. Larger
or open powers remain opaque. It flattens sums and products into sorted monomial multisets,
distributes multiplication, and constructs a transitivity/congruence
certificate using the checked semiring lemmas `addAssoc`, `addComm`,
`mulAssoc`, `mulComm`, `mulAddLeft`, `mulAddRight`, and their congruence and
identity lemmas. A 20,000-step normalization budget, 512-term intermediate
polynomial cap, and 512-level input-depth cap bound certificate construction.
The tactic cannot add axioms or bypass checking: every proof
still goes through ordinary elaboration and the kernel. Regression cases
cover commutativity, distributive expansion, numeral coefficients, small
closed powers, expanded cubic binomial and power-of-product identities in the
generated arithmetic example, and use `ring` as one checked subproof in the
generated strict-to-nonstrict, strict additive, positive-multiplier, and
strict multiplication order theorems, plus the divisibility difference theorem
that cancels quotient witnesses. The strict multiplication theorem composes two
ring certificates with a checked congruence step; the divisibility theorem
composes `ring` with checked congruence and cancellation. The Euclidean gcd
library now proves its two universally quantified Bézout rearrangements with
`ring`, then composes them with the recursive Bézout witness using checked
congruence and transitivity. Euclid's prime-divides-product proof likewise
uses two general checked distributive lemmas around its supplied Bezout
witness. Prime multiplicity uses a further checked ring lemma to commute a
selected prime factor through its residual product. The suite also covers the
power bound and a false polynomial identity.
The Rust and C# surface elaborators accept `(calc (step MID PROOF)...
(done PROOF))`, lowering an equality chain to nested checked transitivity.
For a binary relation, `(calc (via TRANSITIVITY)... )` accepts the same step
and done forms and lowers the chain to applications of the supplied theorem,
whose type must compose the relation proofs at the stated endpoints. For
example, `TRANSITIVITY` may have type `Pi a b c, R a b -> R b c -> R a c`.
The expected goal must be a direct binary relation application; the ordinary
kernel checks the resulting term and each relation step. This adds no kernel
rule. Both ports exercise the feature with natural-number `Le` and `Lt`
relations, and reject a chain whose supplied proof does not match its midpoint.
The elaborators also accept `(have (NAME : TYPE) PROOF BODY)`, lowering a checked local fact to the
existing `Let` term. `(have (NAME := TERM) BODY)` uses kernel inference to
synthesize `TERM`'s type in the current context before lowering through the
same `Let`. `(specialize LOCAL_FUNCTION ARGUMENT... BODY)` explicitly applies
arguments to a visible local function, binds the inferred result through the
same checked `Let`, and hygienically redirects references in `BODY` to that
specialized fact. The atom `assumption` searches active facts introduced by
`intro`, `have`, and `obtain`, choosing the nearest fact whose shifted core
type is definitionally equal to the goal type using the existing kernel
conversion checker in a reconstructed local context, including values from
proof-local `Let` bindings. It elaborates to that bound variable; the ordinary
kernel checker still verifies the resulting proof. A `have` name cannot shadow an active binder, because the
surface goal is elaborated outside the generated `Let` binder. The tactic
`(constructor FIRST SECOND)` uses the goal to build either a `Prop.And` pair
or a `Sigma` pair. For a `Sigma` goal it substitutes the witness into the
dependent codomain for the evidence goal, then emits the existing checked
`Pair` term. `(apply FUNCTION)` can consume
successive Pi premises of an earlier global theorem or a local function by
searching local facts, including dependent premises after substitution. The
search also accepts an earlier global theorem or a local function-valued fact
whose type converts to a premise, or whose own premises can be discharged
recursively from available facts. This search backtracks across candidates
and is bounded; conversion checks use kernel definitional equality, while
structural matching identifies parameter holes. Explicit `(apply FUNCTION ARGUMENT...)`
remains available. It can infer a prefix of Pi arguments from an equality
conclusion both for the requested theorem and for candidate theorems used to
discharge its premises. Matching is structural over equality, application,
successor, projections, recursors, pairs, sums, and the binder forms Pi,
lambda, Sigma, and let. A
candidate inferred beneath binders is lowered only when it is independent of
those binders; otherwise that match fails. Matching does not solve
higher-order constraints. Conversion uses the kernel's bounded-fuel
beta/delta/zeta/iota checker, so transparent definitions, beta redexes, lets,
and reducing recursors are handled consistently with type checking; axioms
stay opaque.
Equality rewriting uses
`(rewrite (Eq B FROM TO) EQUALITY_PROOF BODY)`. On equality goals, `rewrite`
rewrites the left endpoint and `rewrite-rhs` rewrites the right endpoint. On
other goals, either form replaces matching occurrences in the goal type. The
body proof is checked at that rewritten goal, then transported with `EqRec`;
the explicit equality and resulting motive are checked by the kernel. The explicit carrier
`B` permits rewriting inside an endpoint whose carrier differs from the type
of the rewritten subterm. Replacement traverses term constructors, including
applications and lambda, Pi, and Sigma binders. It skips let bodies and skips
a binder body when that binder's name appears in either raw rewrite term, a
conservative capture check. The C# surface matcher compares nested syntax
structurally, matching Rust; shared regressions prove a nested rewrite succeeds
and an absent nested expression is rejected. These are elaborator conveniences,
not additions to the trusted typing rules, and their Rust/C# source
correspondence is covered by shared examples and parity checks rather than a
formal refinement theorem.
The form `(rw-in LOCAL_FACT EQUALITY_FACT BODY)` similarly transports a local
fact across either orientation of a visible equality, then shadows the fact
name inside `BODY` with an ordinary `Let`. It rejects goals that mention the
shadowed fact name, and rejects equality or fact types whose free names would
be captured by deeper binders. The generated transport remains kernel checked.
`(simp-in LOCAL_FACT BODY)` searches visible equality facts for a bounded
sequence that rewrites the local fact type, then nests checked `rw-in`
transports around `BODY`; each equality is used at most once.
`(simp_all)` applies this process to up to 128 safely visible non-equality
local facts, using local equalities as rewrite rules, then runs `(simp)` on the
goal with the rewritten context. Facts referenced by the outer goal are skipped
so the generated `rw-in` transports cannot change the goal's dependencies.
This is bounded proof-sugar expansion, and every transport and final proof is
checked by the kernel.
The `(rw ((Eq B FROM TO) PROOF)... BODY)` and `rw-rhs` forms accept one or more
explicit rewrite-step pairs and expand them left to right into nested `rewrite`
or `rewrite-rhs` forms respectively.
Each intermediate goal is checked independently, and each step emits its own
kernel-checked `EqRec`; a malformed step or an unmatched occurrence fails
elaboration.

The `(simp H...)` form expands each named local equality to a checked rewrite
step. A hint may also be an explicit pair `((Eq B FROM TO) PROOF)`, allowing
an applied global equality theorem to rewrite without an intermediate `have`.
It then tries local assumption search, reflexivity, contradiction, and bounded
`auto` search in that order. Bare
`(simp)` also scans visible local equality facts; with explicit hints it
continues from those rewrites and uses other applicable local equalities. It
repeats context scans when a rewrite makes a previously unmatched left
endpoint applicable, uses each equality at most once to prevent cycles, and
caps context-fact visits at 4096. Before trying those closers, it rewrites
when either endpoint occurs, preferring the declared direction and otherwise
constructing a checked symmetry proof for the reverse direction.
The generated term uses only `EqRec`, local bound variables, and `Refl`; the
kernel checks it at the requested goal.

The proof form `(obtain (WITNESS : TYPE) (EVIDENCE : BODY) PAIR BODY)` checks
`PAIR` at the dependent-pair type `(Sigma (WITNESS : TYPE) BODY)`, then binds
its first and second projections using existing `Let`, `fst`, and `snd` terms.
The evidence type and continuation are elaborated with the witness in scope.
For nested dependent pairs, additional witness binders may be listed before
the final evidence binder, for example
`(obtain (x : A) (y : B x) (h : C x y) PAIR BODY)`. This form expands
recursively into the same checked projection-and-`Let` elimination, preserving
the dependent order of witnesses.
Binder names must be distinct, must not shadow active names, and must not occur
in the outer goal; these restrictions keep the generated local bindings from
capturing names in the expected type. No kernel rule is added. Shared Rust/C#
examples cover conjunction projection and repackaging a dependent existential;
they also cover extracting evidence from a local dependent-pair fact while the
goal refers to the original pair's projection. Source parity is checked, while
a formal source-to-AST refinement remains open.

The proof form `(cases SUM_FACT LEFT_BRANCH RIGHT_BRANCH)` eliminates a local
`Sum` or `Prop.Or` fact through the existing `SumRec`. Each branch is checked
at a function type from its constructor payload to the expected goal with the
scrutinee replaced by that constructor applied to the payload. It introduces
no trusted typing rule. The optional form
`(cases SUM_FACT (generalize LOCAL_FACT...) LEFT_BRANCH RIGHT_BRANCH)`
quantifies over distinct, typed local bindings listed in context order after
the selected sum fact. It preserves dependencies in the generated motive and
applies the eliminator to the original values. Branch proofs introduce the
constructor payload and then the generalized bindings.

The form `(cases UNIT_FACT BASE)` eliminates a local `Unit` fact with the
existing `UnitRec`, substituting `star` into the expected goal for the base
proof. The optional `(cases UNIT_FACT (generalize LOCAL_FACT...) BASE)` form
quantifies over typed local bindings after the Unit fact and applies the
resulting `UnitRec` to their original values, preserving their dependencies.
This supports dependent goals without adding a kernel rule.

The form `(cases NAT_FACT ZERO_CASE SUCCESSOR_CASE)` eliminates a local `Nat`
fact by `NatRec`. Branches are checked at `P zero` and `Pi (n : Nat), P
(succ n)` respectively; the generated recursion step ignores its induction
hypothesis. Thus this is dependent case analysis, not induction.
The optional form `(cases NAT_FACT (generalize LOCAL_FACT...) ZERO_CASE
SUCCESSOR_CASE)` quantifies over the listed local bindings in the motive and
applies the resulting recursor to their existing values. As with generalized
local induction, bindings must be distinct, have source types, follow the
selected Nat fact in context order, and may depend on earlier generalized
bindings. The successor branch introduces its index and then these bindings;
there is no induction hypothesis.

The proof form `(change GOAL PROOF)` checks `PROOF` against the explicitly
written `GOAL`, then emits a `Let` whose body is the bound proof. The ordinary
kernel checks that the proof has type `GOAL` and that this type converts to the
outer expected goal. It therefore supports definitional unfolding or notation
changes while introducing no conversion shortcut in the elaborator or new
kernel rule. Rust and C# tests cover a successful `Prop.And`/`Sigma` change, a
proof that does not inhabit the stated goal, and a stated goal that is not
convertible to the outer goal.

The proof form `(apply FUNCTION ARGUMENT...)` elaborates to left-associated
ordinary applications. At least one argument must be supplied explicitly;
this form performs no implicit-argument inference or premise search. The
generated term is checked against the expected goal by the kernel. Shared Rust/C# proof
examples apply the conjunction projection theorem to local propositions and
evidence, and negative tests verify result-type and arity failures.

Equality symmetry and transitivity also have independent Lean expansion
models whose erasure equations specify the dependent `EqRec` motives and
transitivity's final application. These equations establish the modeled
core-term shapes; typing for these expansions and parser refinement remain
open. The symmetry model additionally has a typing theorem from the existing
`EqRec` premises. The transitivity model proves the transported motive's
scoped conversion by its two beta steps, then types the full expansion using
the existing `EqRec` and application rules.

## Built-in type rules

`Nat : Type(0)`, with `zero : Nat`, `succ n : Nat`, and natural recursion:

```text
M : Pi n:Nat, Sort(i)   z : M zero
s : Pi n:Nat, Pi ih:M n, M (succ n)   n : Nat
natRec M z s n : M n
```

For identity elimination, if `A : Sort(i)`, `lhs : A`, and
`M : Pi (x : A), Pi (e : Eq A lhs x), Sort(j)`, then
`h : M lhs (refl A lhs)` and `e : Eq A lhs x` imply
`eqRec A lhs M h x e : M x e`. Thus equality eliminates into any sort.

`Empty : Prop` eliminates into any sort: if `C : Sort(i)` and `h : Empty`,
then `emptyRec C h : C`. `Unit : Type(0)` has `star : Unit`; with
`M : Pi (_ : Unit), Sort(i)`, `h : M star`, and `u : Unit`,
`unitRec M h u : M u`.

For `A : Sort(i)` and `B : Sort(j)`, `Sum A B : Sort(max(i,j))` has
`inl : A -> Sum A B` and `inr : B -> Sum A B`. Its dependent eliminator has
the rule:

```text
M : Pi (s : Sum A B), Sort(k)
l : Pi (a : A), M (inl a)
r : Pi (b : B), M (inr b)
s : Sum A B
sumRec M l r s : M s
```

For `A : Sort(i)` and `B : Pi (_ : A), Sort(j)`, `Sigma x:A, B x` has
universe `Sort(max(i,j))`. A pair has type `Sigma x:A, B x` when its first
component has type `A` and its second has type `B` applied to that first
component. For `p : Sigma x:A, B x`, `fst p : A` and
`snd p : B (fst p)`.

`Prop` is proof-relevant. There is no proof irrelevance rule. In particular,
`Sum` elimination into data is allowed. There are no user-declared
inductives, quotients, coercions, eta, or implicit arguments.

The surface language also provides proposition aliases. `Prop.True` expands
to `Pi (_ : Empty), Empty`; `Prop.False` to `Empty`; `Prop.And A B` to a
dependent pair whose codomain is `B` lifted under its witness binder;
`Prop.Imp A B` to a Pi with `B` lifted under its function binder; `Prop.Iff`
to the pair of implications in both directions; `Prop.Or A B` to `Sum A B`;
and `Prop.Not A` to `Pi (_ : A), Empty`. Named `Prop.Forall` and
`Prop.Exists` expand to `Pi` and `Sigma`, respectively. The Lean
`SyntaxSugar` model proves erasure equations for these encodings and exact
outer-index shift examples for conjunction and equivalence. It also proves
these expansions inhabit `Prop` from the corresponding input typing premises:
universal quantification supports domains in any universe, while existential
quantification requires a proposition domain. Rust and C# have matching
elaboration AST regression tests and an integrated source guard, but proof
that either surface elaborator implements the model remains open.

Rust and C# application regressions also pin conversion at both application
boundaries: a function may declare a domain beta-equivalent to `Nat`, accept
`zero` through conversion, and produce a result type that checks against
`Nat` through conversion. The Lean `RustInferFragment.application_ofFuelledFunctionType`
and `RustSumInferFragment.application_fuelled_successfulCheck_empty` theorems
model this application rule with explicit successful WHNF and conversion
premises. These port tests exercise the executable implementations; they do
not prove those implementations satisfy the Lean model.

## Conversion

Conversion is alpha-insensitive structural comparison after weak-head
normalization. Weak-head reduction includes:

- beta: `(lambda x. b) a → b[a/x]`;
- delta: unfold a definition;
- zeta: substitute a let value, including let-valued context variables;
- iota: compute `natRec` on naturals, `eqRec` on reflexivity, projections on
  pairs, `sumRec` on injections, and `unitRec` on `star`.

Reduction does not proceed under binders or into arguments unless a head
rule needs the argument. Stuck eliminators remain neutral and compare
structurally. Conversion has no eta, proof irrelevance, or cumulativity. Fuel
exhaustion is an error, not evidence of inequality.

## Trust boundary and known proof obligations

The trusted executable boundary is declaration insertion plus public checking:
the declared type must itself be a type, and a definition body must check at
that type before it enters the append-only environment. Conversion and
weak-head reduction are internal operations on terms already justified by
typing premises; they are not standalone proof-verification APIs. The source
parser/elaborator, arithmetic generator, and any future tactics are
untrusted producers of terms.

### Finite-index extensionality obligation

The current combinatorics library represents `Fin n` as a dependent pair of a
natural-number label and a proof that the label is below `n`. Equality in the
core is intensional. Therefore equal numeric labels do not, by definitional
equality alone, make two `Fin n` values interchangeable. This matters because
`FinFunction n A` currently accepts the full proof-carrying index, and a
function can only be transported between two such inputs after a checked
identity proof for those indices (or a checked extensionality property).
`finSuccSplit` returns a newly constructed smaller index; its value equation
alone does not justify applying an existing finite function as though that
index were definitionally the original input.

The arithmetic library now proves `natEqualityProofsUnique` by encoding Nat
equalities into a recursive code and decoding them, so this part does not rely
on a proof-irrelevance rule. That does not yet identify whole `Fin` pairs. The
current core gives Sigma projections but has no dependent Sigma eliminator or
eta law, so component equalities alone do not currently provide a checked
identity between arbitrary pair values.

Graph adjacency now uses numeric labels, avoiding proof-witness dependence in
edge relations. Graph vertex selections still use `FinFunction`, so the
neighborhood center-extension proof remains blocked on this modeling
obligation. Resolve it by adding and independently validating Sigma elimination
and eta support, or introduce a canonical finite-index/function representation
and prove its connection to the current encoding. Do not add proof irrelevance
as a kernel rule or assume the needed extensionality.

### Proposed dependent-pair eliminator contract (not implemented)

The preferred next core extension is a dependent eliminator for Sigma types.
This subsection is a design contract only: `SigmaRec` is not currently a
kernel constructor, and none of the following rules may be treated as
available in proofs until both executable kernels and the independent Lean
model implement and validate them.

Use the term shape
`SigmaRec(S, M, C, p)`, where `S` is the annotated Sigma type, `M` is the
result family, `C` is the branch, and `p` is the value being eliminated. If
weak-head reduction of `S` yields `Sigma A B`, the intended typing rule is:

```text
Γ ⊢ S : Sort(i)                         whnf(S) = Sigma A B
Γ ⊢ M : Pi (p : S), Sort(j)
Γ ⊢ C : Pi (a : A), Pi (b : B[a]), M (pair S a b)
Γ ⊢ p : S
---------------------------------------------------------------
Γ ⊢ SigmaRec(S, M, C, p) : M p
```

The motive's domain must be definitionally equal to `S`; its codomain must
reduce to a sort in the context extended by that domain. The branch is checked
against the dependent type shown, including transport of `B` by the first
component. This rule eliminates a value of `S` into any sort allowed by the
existing universe rules; it does not add proof irrelevance, cumulativity, or
an eta conversion rule.

Its only new head computation is:

```text
SigmaRec(S, M, C, pair S a b)  ↦  C a b
```

For a neutral target, weak-head reduction preserves the eliminator and the
normalized target. The four stored fields are in the current context and add
no binders for shifting or substitution. Definitional equality of two neutral
`SigmaRec` terms compares all four fields structurally through the existing
recursive conversion relation. A projection or delta/zeta/beta computation
that exposes a pair in `p` may enable the same iota step; a non-pair normal
form must remain neutral.

The independent Lean model must add the constructor to its core term syntax,
scope and substitution traversals, one-step/reachability semantics, and
conversion congruence before modeling this rule. It must then prove the
eliminator's typing and preservation cases, including reductions in each
stored field and the dependent branch type. Rust/C# tests must cover successful
dependent elimination, malformed motive and branch rejection, iota reduction,
neutral-target behavior, and reductions that expose a pair. Port comparison,
the full Lean build, axiom audit, and the repository verification suite are
required. These checks establish the rule contract and preservation in the
Lean model; executable-to-Lean correspondence remains a separate known trust
obligation and must not be claimed from matching tests alone.

After the eliminator is validated, prove Sigma eta as an ordinary equality
theorem:
`Eq S (pair S (fst p) (snd p)) p`. Do not make this equation definitional.
Use eta plus equality of the `Fin` value fields and uniqueness of their bound
proofs to derive equality of `Fin` indices, then update finite-function uses
through checked transport. The final finite-index theorem must be checked by
both kernels without any new axiom or proof-irrelevance rule.

The following remain obligations, not established facts. The independent
metatheory proves substitution, closed progress, and head-step preservation for
dependent products/functions plus basic natural-number forms, and proves
progress and preservation for a separate simply-typed fragment with
constant-motive natural recursion. It also defines full-syntax convertibility
as the equivalence and constructor-congruence closure of modeled head
computation and proves convertibility stable under substitution and lifting,
while compatible computation preserves scope. A conversion-closed dependent
typing judgment is proved stable under weakening, insertion, and substitution
with conversion-typed replacements, including beneath Pi and lambda binders.
Application syntax can be inverted through the conversion closure, recovering
a typed function Pi and argument plus conversion of the inferred result type.
Compatible reduction from a Pi term is also shown to
preserve its outer constructor over any finite forward reduction sequence, with
the resulting domain and codomain reached by corresponding reductions.
Confluence of compatible reduction is now shown sufficient:
if two Pi terms convert, then confluence lets them reach a common reduct, and
their corresponding domains and codomains are convertible. The general
lambda-application beta case is proved by
`beta_application_preserves_typing_conv`. Conversion-closed NatRec inversion
and preservation for zero, compact-zero, unary-successor, and
compact-successor computation are also proved. `HasTypeConv.headStep_preserves_typing`
assembles preservation for all modeled head steps in the dependent typing
fragment, and finite sequences of head steps preserve that judgment. Rebuild
lemmas now cover application after a function or argument
step, successor after a numeral step, and NatRec after a scrutinee step. The
application-argument lemma transports the dependent result type by conversion.
Pi-domain and lambda-domain preservation transport body derivations across the
changed binder context. A `ContextConversion` relation records
contexts with one convertible declaration and an identical newer prefix;
equal context lengths and convertible types for corresponding variable
lookups are proved. Both exact and conversion-closed dependent typing now
transport across this relation, including beneath Pi and lambda binders.
The exact and conversion-closed judgments now include Empty and dependent
`emptyRec`, Unit, `star`, and dependent `unitRec`, followed by identity types
(`Eq`, `refl`, and dependent `eqRec`). For identity, the Lean development proves scope, weakening,
substitution, inversion, compatible-step preservation, canonical forms for
closed equality values, and closed progress for both exact and
conversion-closed typing. The `eqRec` progress proof uses the equality
canonical-form theorem to reduce a reflexivity witness. The
Pi/Nat/Empty/Unit/identity fragment therefore has conversion-closed canonical forms and closed progress,
using confluence to rule out conversions between incompatible result
constructors. `HasTypeConv.compatibleStep_preserves_typing` and
`HasTypeConv.compatibleSteps_preserves_typing` prove preservation across one
step and finite compatible-step sequences for this fragment. The subject-shape
theorem justifies discharging compatible constructors for syntax that this
typing judgment cannot type. Empty has exact and conversion-closed typing,
dependent elimination into any sort, scope, weakening, substitution,
inversion, closed canonical forms and progress, and compatible-step
preservation. The closed `emptyRec` case follows by contradiction from the
Empty canonical form. Dependent Sigma formation, pairs, and both projections are now included in the
exact and conversion-closed typing judgments. Sigma canonical forms, closed progress, and compatible-step preservation are
proved. The Sum extension now has conversion-closed typing, canonical forms,
closed progress, substitution, and compatible-step preservation. The main
remaining obligations are formal correspondence proofs for Rust and C#, and a
termination/resource argument for arbitrary API-constructed terms.
Differential tests and audits are useful evidence but do not discharge these
proof obligations. See `AUDIT.md` for known resource limits and regression
history.

## Metatheory roadmap and gates

The independent Lean development should grow in the following order. A stage is
complete only when its theorems compile, use no project axioms or proof holes,
and the term-constructor parity check still passes. The reproducible repository
gate is `scripts/verify_metatheory.sh`: it builds the Lean project, evaluates
`AxiomAudit.lean`, rejects `sorryAx`, checks AST and binder parity, and runs
`git diff --check`. The audit output still reports Lean's built-in axioms where
a theorem depends on them.
For the combined executable and formal gate, run `scripts/verify_all.sh`; it
also runs the Rust test suite and C# self-tests.

Foundation expansion has an additional trust gate: establish audited
evaluator-to-conversion soundness, soundness of the executable typing checker
with respect to the declarative rules, and typing theorems for the current Nat
induction and cases expansions before broadening the supported inductive
mathematics. The Nat typing results and substantial conversion metatheory are
present; executable checker soundness and complete Rust/C# source refinement
remain open. Once the gate is met, add further inductive types and tactics in
small steps, with a Lean typing theorem and Rust/C# parity evidence for each.
Tactics remain untrusted term producers; the existing kernel remains the only
checker.

1. **Freeze the core rules and syntax correspondence.** Keep this specification
   synchronized with the Rust and C# implementations; check every constructor,
   scope-changing operation, and compact-natural-number equation against both.
   Constructor parity and binder traversal are guarded by
   `scripts/check_metatheory_terms.py` and `scripts/check_scope_binders.py`.
   `scripts/check_inference_rule_coverage.py` additionally checks all 28
   executable inference constructors have Lean rule bridges. These structural
   checks do not establish typing-rule correspondence or validator soundness.
2. **Establish the conversion metatheory needed by typing.** The conversion
   relation is symmetric and transitive, so preservation alone is not enough
   to invert converted Pi types. Raw constructor reflection is false for
   untyped conversion: a beta redex can convert to a Pi or `Nat` while having
   different outer syntax. In the Lean model, both counterexamples are
   themselves well-typed types (at `Sort 2` and `Sort 1` respectively), so
   simply restricting raw shape reflection to typed types is insufficient.
   Prove typed normalization/confluence or a
   type-injectivity result for well-typed endpoints, or redesign conversion so
   that Pi inversion follows from its rules. The head-step relation also has a
   critical overlap: a NatRec may reduce its successor scrutinee and fire its
   successor equation at the same time. Moreover, under weak-head stepping a
   neutral recursor function can leave the two branches at distinct normal
   forms with no common `HeadStep` descendant. The Lean model now defines
   `CompatibleStep`, closing its modeled head computation and compact numeral
   equations under every term constructor. Its head rules now include beta,
   let/zeta, NatRec, EqRec on reflexivity, UnitRec on `star`, Sigma
   projections, and SumRec injections, plus compact numeral equations. Delta
   unfolding is not modeled because Lean has no environment in this relation.
   Compatible one-step reduction and its reflexive-transitive closure preserve
   scope. `Conv` is proved to equal
   the reflexive, symmetric, transitive closure of `CompatibleStep`; this
   equivalence closure is stable under substitution and lifting, including
   changing a substituted replacement by conversion. The NatRec successor
   peak joins even when a compatible one-step reduction occurs anywhere inside
   its predecessor. Directed multi-step reduction is stable under changing a
   substituted replacement, and beta peaks where the function's lambda
   domain/body or application argument reduces before contraction are joined.
   UnitRec star peaks, Sigma projection peaks for selected and erased pair
   fields, EqRec-on-refl peaks across all arguments, SumRec injection peaks
   across handlers and payloads, and NatRec zero, unary-successor, and compact
   numeral peaks across motive, base, and step reductions are also joined.
   `eqRec_refl_root_overlap` packages the EqRec reflexivity overlaps into one
   classification theorem, and `eqRec_refl_locally_joinable` assembles all
   root and field-pair cases under local-join hypotheses for its fields.
   `eqRec_neutral_locally_joinable` covers non-reflexivity equations under
   local-join hypotheses for all six EqRec fields.
   `LocallyJoinableTree.all_terms` assembles the constructor results by
   structural induction and proves `CompatibleStep.locallyConfluent` for every
   source term. The later parallel-reduction proof below strengthens this local
   result to confluence of the reflexive-transitive compatible reduction
   closure, without requiring termination of the untyped relation.
   The per-source Newman theorem `confluent_from_stronglyNormalizing` shows
   that accessibility of one source under compatible reduction is enough to
   join all forward paths from that source. Proving this accessibility for
   typed terms remains open; the untyped beta loop rules out a global proof by
   termination.
   `BetaParallel` formalizes parallel beta/zeta, EqRec-on-reflexivity, NatRec
   zero, unary successor, and compact numeral computation, UnitRec-on-`star`,
   Sigma projection, and SumRec injection reduction with congruence across all core
   term constructors. Its beta rule contracts after parallel
   reduction of the body and argument, and its zeta rule contracts a let after
   parallel reduction of the value and body. `HeadStep.beta_parallel`, `HeadStep.letE_parallel`, and
   `HeadStep.eqRecRefl_parallel`, `HeadStep.natRecZero_parallel`,
   `HeadStep.natRecSucc_parallel`, `HeadStep.natRecNumeralZero_parallel`,
   `HeadStep.natRecNumeralSucc_parallel`,
   `HeadStep.unitRecStar_parallel`, `HeadStep.fstPair_parallel`,
   `HeadStep.sndPair_parallel`, `HeadStep.sumRecInl_parallel`, and
   `HeadStep.sumRecInr_parallel` embed the corresponding head rules.
   `BetaParallel.liftBy`, `substAt_same`, and `substAt_related`
   establish weakening and substitution stability, including distinct
   parallel-related replacements. Built-in eliminators have congruence cases
   except EqRec-on-reflexivity, NatRec computations, UnitRec-on-`star`, Sigma
   projections, and SumRec injections.
   `BetaParallel.development`
   computes a candidate full AST development by recursively developing
   children and contracting syntactic beta, zeta, UnitRec-on-`star`, and Sigma
   projection, SumRec injection, EqRec-on-reflexivity, and NatRec zero,
   unary successor, and compact numeral redexes.
   `BetaParallel.development_reachable` proves every
   term parallel-reduces to its candidate development. The complete-development
   triangle proof now establishes a diamond for one parallel step and
   confluence of its reflexive-transitive closure. This covers beta, zeta,
   UnitRec-on-`star`, both Sigma projections, SumRec on both injections,
   EqRec-on-reflexivity, and NatRec at zero, unary successors, and compact
   numerals. Every `HeadStep` embeds in `BetaParallel`, and
   `CompatibleStep.toBetaParallel` lifts this to every compatible one-step
   reduction. `BetaParallel.toMultiStepCompatible` proves the reverse
   simulation for every parallel step, and
   `CompatibleStep.multiStep_confluent` transfers the parallel diamond to
   confluence of compatible reduction. These theorems concern the Lean
   relation; correspondence to both executable ports remains to be proved.
   Specialized replay lemmas include compact
   numeral reductions, including recursively lifting predecessor reductions
   under `succ`. Generic helpers also replay parallel application
   congruence once its two field paths are available, and replay beta by
   reducing the body and argument in compatible contexts before contracting.
   Parameterized simulation helpers also cover NatRec zero and unary
   successor computations, reducing the selected base or the step,
   predecessor, and recursive-result fields as required. Coverage now also
   includes compact NatRec zero and successor, EqRec on reflexivity, UnitRec
   on `star`, both Sigma projections, and both SumRec injection equations.
   The zeta simulation separately establishes let congruence and contracts
   after compatible reductions in the value and body fields. Reusable
   congruence simulations cover lambda, Pi, Sigma, dependent pairs, sums,
   equality and reflexivity, successor, injections, and projections.
   `sumRec_neutral_locally_joinable` now covers SumRec terms whose target is
   neither injection, given local joins for the motive, both handlers, and
   target. The inl/inr root-overlap theorems classify computation peaks
   against handler, annotation, and payload steps. `sumRec_inl_locally_joinable`
   and `sumRec_inr_locally_joinable` assemble all root and field-pair peaks
   under local-join hypotheses for the motive, handlers, and injection fields.
   Compact NatRec zero and successor equations join their target-expansion alternatives. Let-zeta
   peaks across annotation, value, and body reductions are joined using the
   directed multi-step substitution result.
   One-step peaks from `Lam`, `Pi`, `Sigma`, `Sum`, equality type, pair,
   reflexivity, sum injection, and unary successor terms also join when their
   component peaks join: same-component reductions use their local join, and
   cross-component reductions commute. Generic one-field, two-field, and
   three-field theorems supply these constructor cases. These are
   constructor-level lemmas, not global confluence.
   Local joinability base cases are proved for inert atoms and compact
   numerals, whose only possible compatible step is their unique expansion.
   The `emptyRec` constructor also uses the generic two-field local-join rule;
   it has no head computation equation in the modeled relation.
   `unitRec` local joinability is established for every target by splitting
   on `star`: non-`star` targets use field decomposition, while `star` joins
   root computation with motive/proof reductions. `star` itself has no
   compatible step.
   `letE` local joinability is proved for arbitrary one-step pairs using the
   field-specific zeta peaks, recursive same-field joins, and commuting
   different-field reductions.
   Application local joinability covers both non-lambda functions and
   beta-redex functions, using local joins for the function/argument fields
   and lambda domain/body, plus the explicit beta-overlap certificates.
   For `fst` and `snd` on a syntactic pair, local joinability covers
   reductions in the pair type and both components by composing the projection
   overlap peaks.
   For arbitrary projection arguments, a shape split reduces the non-pair
   case to the argument's local join and the pair case to joins of its fields.
   The unary zero-target NatRec case also has a local-join theorem combining
   its root computation overlaps with recursive field joins.
   The unary successor target/predecessor overlap has a complete peak
   certificate with both source edges and joining paths.
   For compact-zero NatRec, `natRec_compactZero_components` classifies every
   compatible one-step reduction as a motive, base, step, computation, or
   target expansion. `natRec_compactZero_locally_joinable` now proves local
   joinability given local joins for the motive, base, and step. Same-field
   joins are propagated through the recursor; distinct fields commute; root
   computation overlaps and target expansion are handled by explicit peaks.
   Compact-successor NatRec steps are also classified by
   `natRec_compactSucc_components`, including the compact computation and
   expansion to a unary successor. `natRec_compactSucc_locally_joinable` now
   proves local joinability given local joins for the motive, base, and step;
   it combines field joins, commuting reductions, the compact computation
   peaks, and expansion to a unary successor.
   `natRec_numeral_locally_joinable` packages the compact-zero and
   compact-successor results into local joinability for NatRec at any compact
   numeral, under the same motive/base/step hypotheses.
   The generic four-field join theorem now covers NatRec with neutral
   targets, and its two-sided form lets each reduction carry its own
   structural decomposition. Computation-shaped targets use the zero, successor, and numeral
   cases. `natRec_locally_joinable` assembles these cases when the target and,
   for unary successors, their predecessor are locally joinable along with
   motive, base, and step. Thus all NatRec target shapes have a local-join
   theorem under their recursive field hypotheses.
   Combined with that overlap certificate and local joinability of the four
   NatRec fields, `natRec_succ_locally_joinable` proves local joinability for
   the entire unary-successor NatRec term. It classifies every compatible step
   as a motive, base, step, predecessor, or root computation; same-field
   reductions use the field's local join, cross-field reductions commute,
   and root overlaps use their explicit peak certificates.
   Confluence for the Lean `CompatibleStep` relation is now proved by
   parallel reduction and finite simulations. Correspondence to all
   executable computation rules remains open; confluence cannot be assumed
   for `HeadStep`. The untyped compatible
   relation itself has a beta self-loop (`CompatibleStep.beta_omega_loop`),
   so Newman's lemma cannot establish its global confluence without a
   separate typed termination result. The parallel-reduction route is now
   complete in the Lean model: complete developments establish a diamond,
   and both simulations transfer confluence. Generic `MultiStep` lemmas now
   formalize the closure argument: a one-step diamond gives confluence of its
   reflexive-transitive closure, and confluence transfers across two relations
   when each step is simulated by a finite path in the other. A generic Newman
   theorem also gives confluence from local confluence plus well-foundedness,
   so it remains available for a separately proved terminating typed
   subrelation. The confluence result yields `Conv.pi_components`, proving
   Pi injectivity for conversion. Generalize typing
   substitution to converted replacement terms, including Pi and lambda
   formation. The current `ContextOK` stores exact `HasType` derivations for
   binder domains, so context formation must track domains known through
   conversion. The `ContextOKConv` invariant, insertion weakening, and
   full-syntax substitution with conversion-typed replacements through binder
   domains and bodies are proved. Converted Pi inversion, conversion-aware
   preservation, and closed progress are proved for the dependent Pi/Nat
   fragment currently admitted by `HasTypeConv`; correspondence of the Lean
   metatheory to both executable implementations remains open.
3. **Complete the dependent function and NatRec fragment.** This stage is
   complete for the current syntax subset: context well-formedness, weakening,
   substitution, conversion-aware Pi inversion, canonical forms, closed
   progress, and preservation for one-step and finite compatible reduction are
   proved. `NatLit` conversion with unary numerals is covered. This does not
   cover the other eliminators in the AST.
4. **Add eliminators one at a time.** Unit (`unit`, `star`, and dependent
   `unitRec`) and identity/path (`Eq`, `refl`, and dependent `eqRec`) are
   complete in the Lean judgments. The equality stage has scope, weakening,
   substitution, inversion, canonical forms, closed progress, and
   compatible-reduction preservation; the new results are listed in
   `AxiomAudit.lean`. Empty is now complete in exact and conversion-closed
   typing, including context formation, scope, weakening, substitution,
   canonical forms, closed progress, and compatible-reduction preservation.
   Its computation rule and canonical-form/progress results are listed in
   `AxiomAudit.lean`. Dependent Sigma formation, pairs, and projections now
   pass the scope, weakening, substitution, inversion, canonical-form, closed
   progress, and compatible-reduction preservation gates in the central
   conversion-closed typing judgment. A small layered `HasTypeSigma` judgment
   remains as an independently inspectable Sigma slice; the central judgment
   is the normative stage. The Sum layer has formation, injections, dependent
   `sumRec` typing, scope preservation, and a checked eliminator example in
   `MiniKernel.Sum`. Conversion-shape separation, canonical forms, and closed
   progress are proved; variable insertion cases are established; and both
   SumRec root iota cases preserve their computed result types. General
   insertion weakening and full substitution are proved for `HasTypeSum`,
   including transport of embedded `HasTypeConv` derivations and dependent
   binders. The unified theorem `HasTypeSum.compatibleStep_preserves_typing`
   assembles compatible-step preservation for the complete conversion-closed
   judgment, including dependent pair transport, Sum injections, and `sumRec`.
   Context-scoped head-step preservation is also proved for `HasTypeSum` and
   the embedded exact and conversion-closed judgments. A typing constructor
   alone does not complete support for an eliminator.

The current roadmap stage is formal correspondence between Lean and the Rust
and C# implementations. A total Lean model of Rust's fuelled `defeq` control
flow now mirrors shared fuel, sequential WHNF, numeral value checking,
short-circuit field order, and binder context extension. Behavioral fixtures
exercise representative cases. The bounded numeral recognizer has a
kernel-checked theorems connecting recognized values to canonical Lean
numeral conversion and same-value scoped conversion. The syntax-equality
fast path now has kernel-checked theorems that it succeeds without consuming
fuel and that the successful comparison denotes reflexive conversion after runtime local
definitions are instantiated. A separate theorem proves that the modeled
bounded numeric branch returns true and yields scoped conversion under its
unchanged-WHNF and numeral-recognition premises. For an empty global
environment, a stronger theorem composes successful WHNF traces to distinct
same-value numerals into scoped conversion of the original terms, with
explicit scope premises. The result supports arbitrary runtime local-definition
contexts because recognized numerals are proved invariant under instantiation.
The post-WHNF common-target syntax branch also proves
scoped conversion for arbitrary runtime contexts. The application branch
proves its control flow and composes recursive function/argument conversions
with `Conv.app`. A field-result decomposition extracts successful recursive
calls, and the application induction step derives their conversions from a
smaller-fuel soundness hypothesis. A reusable field-fold theorem produces
pointwise scoped conversions from a true field-list result under a recursive
soundness premise. The mutual fuel induction now closes that premise for all
60 generated cases: `rustDefeqFuel_scopedSound` proves that a successful true
comparison on scoped inputs yields a scoped conversion after runtime-context
instantiation, with `rustDefeqFuel_success_scopedConv` as a direct corollary.
This theorem covers the Lean model in an empty global environment; it does not
prove completeness or executable Rust/C# correspondence. A successor-branch induction step similarly composes predecessor
conversion through `Conv.succ` when the bounded numeric path is unavailable.
The dependent-pair induction step obtains sound conversions for its three
ordered fields from the bounded field fold, then composes them through
`Conv.pair`.
The binary sum type branch composes its two field conversions through
`Conv.sum`.
The identity-type branch similarly composes its carrier and endpoint
conversions through `Conv.eq`.
The reflexivity-term branch composes the carrier and value conversions
through `Conv.reflTerm`.
The NatRec branch composes its four field conversions through `Conv.natRec`.
The SumRec branch composes its four field conversions through `Conv.sumRec`.
The UnitRec branch composes its three field conversions through `Conv.unitRec`.
The branch induction steps are assembled by the global defeq soundness theorem.
The EmptyRec branch composes motive and proof conversions through
`Conv.emptyRec` under the same conditional induction hypothesis.
EqRec composes all six ordered fields through `Conv.eqRec`, also conditional
on the smaller-fuel induction hypothesis.
The `inl` and `inr` branches compose their sum type and payload fields through
`Conv.inl` and `Conv.inr`; these remain conditional induction steps.
An unscoped runtime WHNF trace also gives `Conv` after local instantiation.
This separates recursive conversion reasoning from the scope obligations in
the final successful-comparison theorem.
The lambda branch now composes its domain and pushed-context body conversions
through `Conv.lam`, conditional on the smaller-fuel hypothesis.
The Pi and Sigma branches use the corresponding binder congruence rules and
the same conditional body hypothesis.
Their control-flow results are now proved with the same exact fuel remainder.
The ordered field fold can now lift recursive unscoped `Conv` evidence to all
fields, keeping scope obligations out of the mutual induction invariant.
The instantiated context-length equation for a pushed binder assumption is
also proved in contexts containing older runtime definitions.
The mutual-induction fast paths for a common WHNF target and equal bounded
numerals now produce unscoped `Conv` directly. The global success soundness
theorem requires scoped inputs and proves scoped conversion for successful
true results; it does not establish completeness, error correspondence, or
executable-port equivalence.
This is metatheory work and does not
change the executable kernel's trusted checker.

The discarded bridge attempt exposed a witness-alignment issue: separately
inverting a `HasTypeConv` source and its `HasTypeSum.base` wrapper can choose
distinct universe indices. The accepted bridge keeps witnesses from core
inversions in exact-index helpers, transports binder bodies through
Sum-valid contexts, and handles pair annotations by recursing on the complete
Sigma formation premise.

The application cases now have exact-index Sum-result helpers whose callbacks
retain the `HasTypeConv` inversion witnesses instead of re-inverting the
wrapped judgment. Pi, lambda, and Sigma domain reductions now have equivalent
helpers; these use Sum-aware context conversion to transport binder bodies.
Pi/lambda/Sigma codomain and lambda-body reductions now also have exact-index
helpers under Sum-valid extended contexts. First and second projection
reductions now have exact-index helpers that transport the dependent second
projection result through the reduced pair. First/second pair-component
reductions now also have exact-index helpers, with substitution transport for
the second component after the first changes. Successor, identity endpoint,
and reflexivity value reductions also have exact-index helpers. Identity carrier
reductions for `Eq` and `refl` now transport endpoint/value typings to the new
carrier and convert the generated result type back. `emptyRec` motive/proof
reductions and `unitRec` motive/proof/target reductions now also have
exact-index helpers; the motive case transports the base proof and computed
result type. These bring the audited set to twenty-three exact-index helpers.
NatRec base, inductive-step, and target reductions now also have exact-index
helpers, retaining the original motive universe and dependent step type. The
NatRec motive case now transports the base proof and twice-lifted dependent
step type to the new motive. These bring the audited set to twenty-seven
exact-index helpers. The pattern was extended to the remaining embedded-core
constructors. EqRec proof, equation, and value reductions now have
exact-index helpers; equation/value reductions transport the computed result
type through the motive applications. The EqRec left-index reduction now
transports the dependent motive, proof, and equation premise together. The
EqRec motive reduction now transports the proof premise and computed result
type. The EqRec carrier reduction now transports the left/value typings, the
indexed motive, its reflexivity proof, and the equation. These bring the
audited set to thirty-four helpers. Pair annotation domain and codomain
reductions now have exact-index helpers; they transport the binder context or
the second component's substituted type, respectively. The audited set now
contains thirty-six helpers. The embedded-core bridge and unified
`HasTypeSum` compatible-step theorem are assembled by induction and audited;
the complete Sum extension passes the verification gate.

5. **Prove the implementation correspondence.** Introduce explicit relations
   between Lean terms, contexts, and environments and their Rust/C# counterparts,
   accounting for binder-name hints and bounded machine integers. Prove the
   scope, lifting, and substitution operations preserve those relations; then
   relate weak-head reduction and conversion, followed by each typing rule and
   public declaration insertion/checking. Keep differential/regression checks
   as implementation evidence, not as substitutes for these proofs.

The first operation bridge is in `MiniKernel.PortCorrespondence`: it models
Rust terms including binder-name hints, erases those hints into Lean terms, and
proves that erasure commutes with positive lifting and arbitrary-depth
substitution. `check_scope_binders.py` now compares ordered recursive-field
traversal and binder-depth choices among Rust, C#, and this model. The scalar
bounded-index model now captures the lifted index's success/overflow condition
and Rust's depth-to-`isize` conversion bound, with machine limits represented
as parameters. `checkedLift` applies this policy to an entire term, and a Lean
theorem proves every successful result erases to the mathematical lift. It
also bounds the starting cutoff plus maximum nested binder depth, covering the
recursive depth increment checked by each implementation. This is a formal
whole-term specification; proving executable recursive error
behavior refines it remains work. A separate Lean theorem equates its
maximum-index guard with the pointwise success condition for every bound
variable occurrence. A scalar signed-shift model also covers general
substitution: locals are preserved, free results must stay above the capture
cutoff and below the target machine index bound, and successful shifts equal
the mathematical signed result. Positive signed shifts are proved equal to
the bounded-lift model. Source guards check the corresponding Rust and C#
addition and capture checks. Lean also proves the binder-depth summary
leaves headroom for recursive lambda, Pi, let, and Sigma binder visits. A
recursive safety predicate for every traversal path is proved equivalent to
that summary and to the whole-term absolute depth guard. The whole-term checked
lift theorem now exposes this recursive safety predicate directly, alongside
the shift and output-index limits. A constructor-wise callback-safety
predicate characterizes the bound at every variable occurrence, and a second
whole-term theorem exposes both recursive predicates directly. A combined
option-returning shift model recursively applies the scalar bounded-shift
rule at each variable occurrence, then uses the depth-checked traversal. Lean
proves this recursive index check matches callback safety and that every
successful checked-lift validation runs the model to the mathematical lifted
term. A recursive signed-shift check now validates each variable callback
against the fixed-width and capture bounds, and its soundness theorem connects
successful traversal to the mathematical map. Lean examples and Rust/C# tests
cover a negative shift below a binder, including a capture-rejecting boundary.
The bounded `substTop` model tracks every binder depth where a matching index
causes the replacement to be lifted. It checks those lifts with the signed
shift model and proves successful modeled substitution returns the pure
`substTop` result. Nested beta and replacement-lift overflow are covered in
Lean, Rust, and C#. Executable recursive traversal refinement remains open.
The lift-depth collector is proved equal to the traversal callback list
filtered to indices that trigger replacement lifting, and successful bounded
substitution erases to Lean's substitution operation. A further theorem shows
that every successful bounded substitution preserves `HasTypeSum` typing,
using the existing context-substitution preservation proof. This is a theorem
about the source-shaped bounded model; executable Rust/C# refinement is still
open.
The depth traversal and bounded substitution also have success iff theorems,
so their rejection conditions are characterized alongside the returned term.
Structural guards compare its field order, binder increments, and substitution
callback cases with Rust and C#. Both ports run the shared all-constructor
substitution corpus. These source checks and tests are regression evidence,
not a proof that either executable implementation refines the model; that
proof remains open.
The Lean operation bridge now also proves that its ordered variable-callback
trace visits exactly the bound indices, that applying callbacks contributes
exactly their output indices, and that callback-wise machine bounds imply the
whole traversal result is representable. This supplies a reusable output-bound
lemma for the remaining substitution refinement proof.
That lemma is now applied: every successful checked substitution is proved to
return a term whose bound indices remain within the configured machine-index
limit. The proof follows each callback case and obtains replacement-lift
bounds from the individual successful signed-shift checks. A corollary packages
this directly from the model's `isSome` success result, without requiring the
caller to restate its internal preconditions.
The context bridge
models Rust's innermost-first entries,
including their types and optional let values. Erasure commutes with home and
lifted type lookup after projecting entry types, and the variable typing
premise transports to Lean's variable rule. Optional values are partially
modeled: the selected let value erases to the lifted value Rust supplies to
WHNF, while iterative reduction remains unproved. Environments, the other
typing rules, C# integer-bound correspondence at the implementation level,
and conversion also remain to be proved. Context extension also transports
older runtime-variable typing to the incremented index and lifted type using
the Lean weakening theorem. The declarative let case transports a typed stored
value and body typing under the extended context to the substituted result
type using conversion-closed substitution preservation. Erased rule theorems
cover Pi, lambda, Sigma, and application; beta application composes
substitution erasure with the proved conversion-closed beta-preservation
theorem. A resolved beta theorem also combines name-resolution/substitution
commutation with beta preservation, including globals referenced under the
lambda binder. A resolved let theorem uses context substitution to preserve
the contracted body and inferred type under name resolution. The fixed-width
universe successor has a parameterized Lean bound,
and successful increments transport to the Sort typing rule.
The rule-erasure bridges additionally cover Nat type, zero, literals,
successor, dependent NatRec, identity formation, reflexivity, EqRec path
induction, Sum formation and injections, Sigma pairs and projections, Empty and
Unit elimination, and dependent SumRec. Universe, variable, Pi, lambda, Sigma,
and application also have direct bridges into the same Sum typing judgment.

Global environments now have an insertion-ordered declaration model whose
lookup commutes with term erasure. A newest-first name index resolves to the
matching Lean-context position and proves that type lookup returns the stored
declaration type lifted across newer entries. This structural result does not
yet establish well-typedness of the global context. Fresh insertion and
duplicate rejection are formally specified. A transactional commit model proves that failed validation
and duplicate names do not append, while success appends exactly once. Source
checks confirm both ports validate axioms and definitions against the old
environment before appending; atomic-rejection regression tests cover each port.
This establishes the commit boundary, not soundness of the validation rules. A fresh append also shifts older global indices and their looked-up types by one binder. One-step delta lookup commutes with erasure, and axioms are
proved to remain stuck; source checks cover the executable WHNF constant
branches. Rust-shaped beta and let root steps erase to Lean `HeadStep`; the
environment-aware relation adds the proved delta step. Root reductions also
cover EqRec-on-refl, projections, Sum and Unit recursors, and unary/compact-Nat
recursors. Soundness of declaration validation and source-level Rust/C# recursive WHNF
correspondence remain outside the proof. The Lean evaluator model itself has a
proved shared-fuel theorem: every successful result is connected to its input
by a finite runtime WHNF sequence and has no further runtime root step.
For a successfully validated global environment, every complete global WHNF
trace now resolves global names into the certified runtime context and
instantiates to a Lean compatible-reduction sequence. Scoped sources therefore
yield scoped conversion across global unfolding. This proves a bridge between
the formal trace relations; executable Rust/C# trace production, fuel, and
error correspondence remain open.
In the empty global and runtime contexts, this sequence also proves that
successful normalization preserves conversion-closed typing.
The theorem extends to any well-formed runtime context with no stored values,
covering ordinary local assumptions. Context-value unfolding is proved to
preserve typing for a variable and when that variable is the function of an
application. The earlier evaluator relation could not compose this typing
argument through arbitrary recursive WHNF positions, because erasing a
runtime context to assumption types forgets its stored let values. In a
dependent eliminator, unfolding a local scrutinee can change the inferred
result from `motive variable` to `motive value`; the erased assumption context
has no conversion equation relating those types. Exact context-indexed
evaluator simulation now composes these steps. In an empty global
environment, a mixed runtime trace becomes compatible Lean reduction after
instantiating local definitions, so existing preservation proves typing for
the instantiated subject and type. Well-formedness of the instantiated
context is now derived directly from every `RustRuntimeContextOK` witness.
Mixed local/global trace preservation is now proved for a certified local
context as well: each local type and optional value is checked in the older
local prefix followed by the successful global environment, and those
certificates derive the combined runtime-context invariant. Showing that the
executable local checker produces these certificates remains open. For
empty-global assumption contexts, `RustAssumptionContextFragment` now maps
algorithm-shaped sort checks for each binder domain into a local-context
certificate; the fragment is still not proved equivalent to executable
`infer` returns.

The next metatheory extension must account for local definitions in the typing
interface. The preferred route is to instantiate stored runtime definitions
through both the subject and its type, using the existing context-substitution
preservation theorem, then relate runtime WHNF to reduction of the instantiated
term. The first instantiated operations, the typing-preservation theorem for
removing one newest well-typed let, and its iteration over contexts containing
only local definitions are now proved in Lean. A single let can also be
substituted beneath a well-formed retained prefix: the target context remains
well formed, the lifted replacement remains typed, and arbitrary term typings
are preserved through the substitution. This result now iterates across
arbitrary well-formed mixed assumption/let contexts, with preservation for
both the subject and its type packaged by `instantiation_preserves_typing`.
The syntax-directed core WHNF relation now commutes with instantiation: every
core step maps to a Lean head step, and sequences map to Lean head-step
sequences. The full recursive global/syntax WHNF step now commutes with local
substitution when declaration terms are mapped at the same time. Successful
validation traces prove that declaration terms are closed, making the mapped
environment equal to the original one.
Instantiation now also has proved shape equations for every recursive WHNF
position, needed to lift stuttering local-value steps through evaluation
contexts. Every runtime WHNF step now becomes a Lean runtime step or equality
after instantiation, and runtime traces compose into Lean multi-step traces.
Successful fuelled evaluations in a successful validation trace now yield a
Lean runtime trace in the unchanged erased global environment. Runtime context
lookup at every index instantiates to equality, and evaluator values remain
Lean WHNF values under instantiation. The older head-step runtime relation
allows reduction inside `succ`; this is why the evaluator-faithful root-only
relation was added. In that exact relation, Lean WHNF values and erased Rust
WHNF values are terminal. Exact context-indexed single steps and fuelled
traces now compose and reflect to Rust modeled steps. Connecting this model to
executable Rust and C# control flow remains open.
A root-only `WhnfRootStep` relation has now been added to the independent core
model, together with a proof that it embeds into `HeadStep` and that no root
step starts from a runtime-shaped successor. It also proves all constructors
of the core `Value` predicate are terminal under root contraction, and root
contraction is deterministic. These are audited Lean theorems. The existing
environment and runtime relations have since been migrated to root-only WHNF
steps, so `succ` predecessors are left untouched as the evaluator requires.
Rust environment and runtime steps, exact context-indexed local-value lookup,
and successful fuelled traces have corresponding Lean simulations. Lean WHNF
values and erased Rust WHNF values are terminal in the narrow evaluator
relation. Root-step reflection to Rust is now proved over reified environments;
full recursive-step reflection is also proved below. These results concern the
modeled Rust semantics. They do not prove the executable C# evaluator matches
it, and source guards remain weaker than executable cross-language proofs.
Exact context-indexed Lean runtime root steps now
reflect to Rust runtime root witnesses over reified environments, covering
both syntax/global computation and local-value lookup. For syntax-only roots,
Lean terms can now be reified to
Rust terms with canonical binder hints, and every Lean `WhnfRootStep` has a
Rust root-step witness whose erasure is the exact Lean target. Together with
the Rust-to-Lean root theorem, this closes root-step reflection modulo the
reification boundary. Lean declarations and environments now reify too;
environment-aware Lean root steps, including global delta unfolding, have
Rust witnesses over the reified environment with exact erased targets. Runtime
local-value unfolding now has an exact context-indexed Lean relation: its
premise is the same executable runtime-context lookup, and erasure and
reification provide proofs in both directions with the exact lifted target.
That relation embeds into the earlier context-free simulation, while Lean
WHNF values and erased Rust WHNF values are proved terminal in the exact
context-indexed relation. A successful fuelled evaluation also produces a
finite exact-context Lean trace directly.
The full recursive Rust runtime WHNF step now erases into a Lean relation
indexed by that exact runtime context, including all evaluator positions
(function position and eliminator targets), and finite runtime traces compose
in that relation. A successful fuelled evaluation now yields such an exact
context-indexed Lean trace directly, without broadening local lookup or
requiring environment instantiation. Exact context-indexed Lean runtime steps
now reflect back to Rust runtime steps through every recursive evaluator
position, with exact erased source and target. This closes reflection for the
modeled WHNF relation modulo canonical reification; executable Rust and C#
control-flow correspondence remains open. The exact runtime root relation is
also deterministic, derived from reflected Rust root-step determinism.
The existing source guards alone do not establish executable evaluator
simulation.
Recursive contexts for function
positions and eliminator targets erase to matching Lean environment-aware
steps, and that relation is closed under finite sequences. Source checks
confirm Rust and C# recurse through those positions. Application control flow
is modeled as function normalization followed by beta contraction and body
normalization for a lambda, or return of the application with a normalized
non-lambda head. Source checks verify the executable branch shapes. An exact
beta identity fixture proves the Lean model succeeds with three shared fuel
units and fails with two; Rust runtime tests exercise both bounds, and the C#
self-test mirrors the fixture. Let/zeta on a bound variable returns its value
at fuel 2 and exhausts at fuel 1, with the same model and port assertions.
Global delta unfolding also returns a stored zero at fuel 2 and exhausts at
fuel 1 across the model and both ports. A second exact boundary is now proved for
NatRec's zero branch: fuel 3 evaluates the recursor, target, and base to the
base value, while fuel 2 returns exhaustion. The unary-successor branch now
also has an exact boundary: fuel 5 returns the generated step application
after exposing its opaque function head, while fuel 4 exhausts. This result
holds for every unary successor predecessor, and Rust/C# tests cover both zero
and a nonzero predecessor. For every positive compact numeral, the model proves the same exact boundary: fuel 5
returns the generated application with the predecessor literal, while fuel 4
exhausts. Rust and C# runtime tests pin the numeral-1 instance. These are concrete
regression slices, not a general implementation proof. Proving that the
Rust/C# fuel-driven functions implement the Lean evaluator
model, including bounded arithmetic, fallible substitution, and error outcomes,
remains open. EqRec on reflexivity has an exact boundary too: fuel 3
normalizes the equation, selects the proof, and returns its value; fuel 2
exhausts. Rust and C# tests pin the same result and bounds. First and second
projection from a constructed pair each return the selected field at fuel 3
and exhaust at fuel 2; the model and both ports check both boundaries. UnitRec
on `star` likewise returns its selected base at fuel 3 and exhausts at fuel 2,
with an exact theorem and Rust/C# tests. SumRec on either injection applies
only its selected opaque handler: fuel 4 returns the handler application and
fuel 3 exhausts, with exact model and port checks. EmptyRec with a neutral
proof preserves the recursor at fuel 2 and exhausts at fuel 1; Lean and both
ports check the boundary. Let substitution and global definition unfolding
compose their contraction or delta step with a continuation sequence; axioms
are proved to remain stuck. EqRec-on-reflexivity, projections, SumRec injections,
and UnitRec-on-star also have target-normalize/contract/continue sequence
theorems. NatRec zero, unary-successor, and compact-numeral
branches compose target normalization, contraction, and subsequent normalization
at the sequence level. Context-dependent let-value unfolding now joins the unified recursive WHNF
relation, and both single steps and finite sequences erase to the Lean-side
relation. Core WHNF sequences separately erase to Lean `HeadStep` sequences
and preserve `HasTypeSum`. EqRec with a neutral equation preserves its
recursor at fuel 2 and exhausts at fuel 1, complementing the reflexivity case.
Neutral fst and snd targets preserve their projections at fuel 2 and exhaust
at fuel 1, complementing the constructed-pair projection boundaries.
UnitRec with a neutral target also preserves the
recursor at fuel 2 and exhausts at fuel 1; Lean and both ports assert this
complementary stuck case. SumRec with a neutral target has the same fuel-2
preservation and fuel-1 exhaustion boundary, complementing the injection cases.
NatRec with a neutral target also preserves the recursor at fuel 2 and
exhausts at fuel 1 in Lean and both ports.
A `RustRuntimeContextOK` invariant certifies stored values in their home
scopes and proves that context-value unfolding preserves the variable type
after weakening. The result composes through an application
head with a Pi-typed bound value and preserves the dependent result type.
`contextValue_step_preserves_typing` now handles conversion-wrapped variable
typings, and `appFunction_contextValue_preserves_typing_general` combines it
with application inversion when the function's Pi type is known through
conversion. The global environment is viewed as a newest-first runtime context;
indexed lookup
selects the stored definition value, and `RustRuntimeContextOK` proves that its
lifted value retains the declaration type. `CertifiedGlobalEnvironment` records
axiom types and definition values as derivations in the resolved preceding
context; induction proves these certificates establish `RustRuntimeContextOK`.
For a definition validated against a certified prefix, the resolved value at
the new index zero is proved to retain its declared type after lifting into
the post-insertion context. Induction over certified environments proves
indexed lookup and runtime-context position stay synchronized across later
fresh declarations, and the selected stored value is typed at its lookup type.
`CertifiedGlobalEnvironment.globalDelta_endpoints_typed` packages the modeled
delta step with typings for its resolved constant source and lifted,
declaration-prefix-resolved body target at one shared declared type. This proves
typing of the modeled endpoints; executable resolver/WHNF simulation to those
endpoints remains open. The selected stored term is additionally proved to be
the original definition
body resolved against the environment prefix where it was checked. The same
origin theorem records the declaration type at that identical prefix, proving
that unfolding the selected global definition preserves typing at its resolved
declared type even after later declarations have shifted its index.
Resolution also commutes with binder-depth lifting. A scoped source term
remains scoped after global-name resolution in the combined local-plus-global
context; this follows from the proved in-bounds property for every resolved
global index.
Substitution also commutes with resolution for every term constructor:
resolving the source one binder deeper protects global indices while the
substitution removes its binder, and unknown constants remain unchanged.
For certified environments, indexed declaration lookup is tied to the
declaration-time resolved type in the resolved runtime context; a resolved
global constant then satisfies the Lean variable rule under any local prefix,
with the type lifted across newer globals and local binders. This is distinct
from the raw declaration-context indexing result.
Showing that executable validation produces these certificates remains open.
The operation-bridge work now includes `RustInferFragment`, a constructor-
indexed relation for successful `Sort`, `Bound`, `NatTy`, `Zero`, `NatLit`,
`Succ`, Pi, lambda, Sigma formation, annotated dependent pairs, NatRec, EmptyRec, UnitRec, identity formation,
reflexivity, and exact-shape EqRec inference results. Its soundness theorem derives the
corresponding `HasTypeSum` judgment after erasure, including transport of the
dependent second component through erased top substitution; local variable results use
modeled context lookup, binder rules extend that context, and fixed-width
universe successor success is explicit. Identity formation and reflexivity
are included. EqRec covers the shape whose motive and endpoint checks are
syntactically exact; conversion-driven shape checks remain open. The NatRec branch includes the
motive, base, doubly lifted dependent step type, and target premises. EmptyRec
and UnitRec inference have conversion-closed soundness bridges, with UnitRec's
Pi-shaped motive requirement explicit.
`fst` and dependent `snd` inference are now also included. Each case records
the recursively inferred pair type and a scoped-conversion premise that exposes
its Sigma shape. Soundness follows the dependent Sigma projection rules, and
the inferred `snd` type is transported through top substitution under erasure.
The premise models the required mathematical conversion; it does not yet prove
that executable WHNF establishes it.
`RustAppInfer` covers application
when the inferred function type is scoped-convertible to a Pi and the
inferred argument type converts to its domain, including dependent
substitution. `RustLetInfer` covers value checking when the inferred value
type is related to the annotation
by an explicit scoped conversion, and proves that substituting the value in
the body yields the inferred substituted body type, assuming a
conversion-well-formed context. Since `HasTypeSum` has no let syntax rule,
this states the contract after let contraction. These are algorithm-shaped
relations, not simulations of executable control flow, fuel, or errors. The
scoped conversion premises model mathematical convertibility, but proving the
executable WHNF/definitional-equality routines establish those premises,
global resolution during checking, conversion-driven EqRec shape checks,
Sigma pair inference with non-syntactic annotations and executable
correspondence for the new Sum branches remain open. `RustSumInferFragment`
wraps the established core inference fragment and adds Sum formation,
left/right injections, dependent `sumRec`, and `NatRec`, including their branch
types and scoped-conversion premise for the motive shape. `RustSumAppInfer` composes
those results with dependent application. Both relations have audited
soundness into `HasTypeSum`. The recursive Sum-aware reference function now
composes successful sort results into the public `SuccessfulSortOf` contract
over certified globals. Its exact-result check slice validates the expected
type separately, requires the inferred subject type to match that resolved
expected type after erasure, and derives `SuccessfulCheck`. This closes the
algorithm-to-contract bridge for exact model results across name resolution
and certified global contexts; it does not establish that executable Rust or
C# returns those results. Sum formation now uses `max(leftLevel,
rightLevel)`, matching Rust and predicative universe formation; it no longer
reuses the Pi-specific impredicative level function. An exact root Sum
reference helper now composes successful core sort inferences and has a
machine-checked soundness theorem into the Sum fragment. Exact annotated `inl`
and `inr` reference helpers now require both components to infer to sorts and
the payload type to match its selected side exactly; each success has a
machine-checked soundness theorem into the Sum fragment. WHNF and conversion
annotations remain outside these helpers. An exact-shape `sumRec` helper now
models a syntactic Sum motive domain, exact dependent branch types, and an
exact target type, returning `motive target`. Under a conversion-well-formed
context, its soundness theorem constructs the SumRec derivation. A further
bridge now replaces the motive's syntactic shape assumption with a successful
fuelled WHNF result in an empty global environment and an assumption-only
runtime context. The established evaluator simulation supplies the scoped
conversion premise; branch and target inference still require exact model
results. This proves correspondence for that modeled execution slice, not the
Rust or C# source itself. The cross-language source guard also checks the Sum
operations within their owning Rust match arms and C# methods; those checks
localize implementation drift but are not an operational simulation proof.
The fuelled trace-to-conversion argument is now factored as
`rustWhnfFuel_toScopedConversion_sum`. Given source and target scope evidence,
it turns a successful no-global, assumption-only runtime trace into scoped
conversion. The SumRec bridge uses this shared theorem, which is available for
future application and eliminator shape cases under the same context limits.
Fuelled WHNF now also preserves Sum-extended typing for resolved inputs over
any successfully validated global environment: the environment is represented
as checked runtime definitions, and local/global unfolding is covered by the
same exact runtime trace theorem. The result type is instantiated alongside
the term. This theorem establishes a Lean-model evaluator property; executable
Rust/C# control-flow correspondence remains open.
The primitive inference slice now also has a total Lean reference function for
sorts, local-variable lookup, Nat constructors, Pi, lambda, and Sigma, with a
theorem that every successful result builds `RustInferFragment` evidence and
therefore a typing derivation. Computation examples cover accepted and rejected
primitive inputs. The cross-language source guard checks the corresponding
Rust branches. This gives a small executable reference model, but the source
guard does not prove Rust execution equals that model; fuel, errors, globals,
conversion, and the remaining constructors still need an operational
correspondence proof. The reference model now also includes an exact-shape
application slice: the modeled function type must be syntactically Pi and the
modeled argument type must exactly equal its domain. Successful results are
proved to satisfy the existing dependent application typing rule. This slice
does not model WHNF or definitional equality and therefore excludes valid
applications accepted through conversion. Exact-shape application is now also
part of the recursive primitive reference function, so applications can occur
inside the modeled theorem rules rather than only at the outer boundary. The
declarative bridge now separately handles conversion-aware applications: if
the inferred function type converts to a Pi and the inferred argument type
converts to the Pi domain, application typing follows with the dependent
codomain substituted. The shared fuelled-WHNF scoped-conversion theorem can
provide the function-shape premise; executable check success still needs its
own correspondence proof. `application_ofFuelledFunctionType` now composes
that WHNF-derived function shape with the conversion-aware application bridge.
It retains the successful argument-check conversion as an explicit premise.
In the empty global environment, `RustAppInfer.successfulCheck_empty` then
turns the resulting application derivation and a well-typed expected type into
the public `SuccessfulCheck` contract, including source closure and the
mandatory expected-type validation premise.
`application_fuelled_successfulCheck_empty` composes the whole modeled slice:
primitive inference, bounded function-type WHNF, argument/result conversion
witnesses, and expected-type validation. The conversion witnesses still stand
for successful equality checks; they are not yet derived from Rust/C# checker
execution.
The
same reference function now
covers exact-shape first and second projections from inferred Sigma types,
including the dependent result type of `snd`; its fragment soundness proves
these outputs satisfy the declarative projection rules. Projection types that
require conversion to Sigma remain outside this executable slice, and the
source guard still does not establish equivalence between Rust execution and
the Lean reference function. Exact Sigma annotated pair construction is also
covered: domain and codomain must infer to universes, the first component must
have the domain type, and the second must have the dependent codomain after
substitution. Its typing proof recovers Sigma formation from the annotation's
proved typing derivation. The pair model checks the complete Sigma annotation
through the recursive reference function, matching Rust's annotation sort check
rather than independently rechecking the domain and codomain. Sigma annotations
requiring WHNF or conversion remain outside the model. A first NatRec slice is also modeled: the motive must infer
to a Nat-indexed sort, and base, step, and target types must exactly match the
recursor's substituted premises. Successful outputs build the existing NatRec
inference fragment and are therefore typed after erasure. Cases whose premises
require conversion or reduction remain outside the model. Empty and Unit
introduction and elimination now have exact-shape reference cases as well:
EmptyRec checks a sort-valued motive and an Empty proof, while UnitRec checks a
Unit-indexed motive, its base case, and a Unit target. Their results are proved
through the existing inference fragment.
Equality formation and reflexivity now have exact reference cases too: both
equality endpoints and reflexivity values must have the annotated type exactly.
Computation examples establish `Nat` equality formation and reflexivity; the
fragment soundness theorem supplies their declarative typing derivations.
EqRec now has an exact-shape reference case for path induction. It checks the
annotated carrier and left endpoint, the two binder motive shape and equality
proof domain, the reflexive base case, target value, and equality proof; its
result type is the motive applied to the target and proof. A local-context
computation example exercises the binder lifting and dependent equation type.
Motives or premises accepted only after conversion/WHNF are still excluded.
The new `rustInferPrimitiveSumTree` reference slice recursively composes exact
Sum formation and annotated `inl`/`inr` inference, including nested sums and
nested injections. Its successful results produce `RustSumInferFragment`
evidence and then `HasTypeSum` derivations. The recursive slice also includes
exact-shape `sumRec`: its motive must infer through the primitive model to a
Pi over the syntactic Sum, branch and target inference must match the
dependent rule exactly, and the typing theorem requires a `ContextOKSum`
context for the motive's scoped conversion. A successful dependent-context
computation exercises this path. Pi, Sigma, and lambda inference recurse
through their domains and bodies, extending the well-formed context under
binders; application checks the recursively inferred argument against the
function domain. Fixtures cover Sum in Pi/Sigma domains and codomains and an
application of a function over Sum. Other term constructors delegate to the
earlier core primitive model, except dependent pairs: pair inference recurses
through its Sigma annotation and both components, checking the second
component against the codomain after substituting the first. Fixtures cover
a pair whose dependent Sigma codomain is a Sum. First and second projections
also recurse through pair inference; `snd` returns the codomain with the
first projection substituted, matching the executable rule. A dependent
equality pair fixture covers this result. Other nested Sum inside recursor
subterms remain outside this slice except for `unitRec` and `NatRec`, which
recursively check their motives, bases, steps, and targets at the exact
syntactic rule boundary. `NatRec`'s dependent step check preserves the exact
single and double de Bruijn lifts. Conversion/WHNF-driven cases remain outside
this slice.
The recursive inference relation has a conversion-closed NatRec rule layered
over recursively inferred children. It carries scoped conversions for the
motive shape, base, dependent step, and target, and its soundness proof converts
those premises before applying `HasTypeSum.natRec`. A closed `Eq Nat n n`
example supplies beta-conversion witnesses for the base and both dependent
step fields and derives a `HasTypeSum` theorem. The executable Option-valued
tree function still uses exact checks; proving its operational success agrees
with the new relational rule remains open. A bridge now constructs the
conversion-closed NatRec relation from successful fuelled definitional-equality
model runs for the base, step, and target checks, provided their endpoints are
scoped. The global evaluator-to-conversion soundness theorem supplies each
premise; proving the fuelled model matches executable Rust/C# runs remains a
separate obligation. The fixture's base check now has a concrete fuel-accounted
proof: both WHNF runs reach `Eq Nat zero zero`, and `rustDefeqFuel` returns true
at fuel 6 with one unit remaining. The nested dependent-step comparison is
also concrete: `rustDefeqFuel` compares the outer and inner Pi fields, then
the equality-family beta redexes beneath their local contexts, and returns
true at fuel 16 with zero remaining. Both concrete result theorems are in the
axiom audit. These results strengthen the Lean reference model only; proving
the fuelled model matches executable Rust/C# runs remains a separate
obligation.
The three concrete comparison results are now composed through
`rustSumInferNatRec_ofFuelledDefeq` into one `RustSumInferFragment` derivation
for the closed fixture. Its recursively inferred motive and children are
Lean-model evidence; the theorem does not assert that executable Rust/C# runs
produce those exact inferred values or fuel traces. Rust and C# now also test
the exact step-type comparison directly: it succeeds with fuel 16 and
exhausts with 15 in both ports. This pins the modeled resource boundary in
the implementations but does not itself prove evaluator simulation.
This is a Lean
reference-model theorem, not yet a proof that Rust or C# execution follows
the model. The shared executable corpus now pins a genuinely dependent NatRec
case whose motive is `Eq Nat n n`: the step must return reflexivity at
`succ n`, and the same term is rejected when it returns reflexivity at `n`.
The cross-port runner checks both cases in Rust and C#. These fixtures verify
implementation parity for this rule shape, but they do not close the Lean to
executable simulation gap.
An exact-annotation let reference case now covers the Rust rule's root-zeta
result: it infers the annotation and value, requires an exact value-type match,
infers the body under the extended type context, and substitutes the value into
the body's inferred type. Its proof uses the existing `RustLetInfer` relation
and validates the contracted subject. Conversion between the value type and
annotation remains outside this slice.
One conversion path is now connected: a finite modeled Rust WHNF sequence in
an empty global environment yields Lean `ScopedConv` when both endpoints are
scoped, and the sequence preserves scope from its source. `RustAppInfer` now
composes this WHNF path with recursive function/argument results and the
dependent application rule. `RustEnvWhnfMultiStep.empty_toCompatibleMulti`
translates such traces to compatible-reduction paths, and
`empty_preserves_typing` composes the simulation with Lean's typing-preservation
theorem. The matching Sum-judgment preservation theorem and
`RustSumAppInfer.ofEmptyWhnf` extend this application slice to the Sum
fragment. `RustSumAppInfer.successfulCheck_empty` now packages that
conversion-aware Sum application derivation into the public check contract,
including expected-type validation. It still assumes modeled conversion
witnesses rather than deriving them from executable comparisons.
`RustSumInferFragment.application_fuelled_successfulCheck_empty` composes
Sum-extended function and argument inference, fuelled WHNF to Pi, those
conversion witnesses, and expected-type validation into one result. Runtime
WHNF traces in the no-global model now also yield scoped conversion
after instantiating any well-formed runtime context, including let-valued
entries. Local-value unfolding becomes a stutter in the instantiated terms;
the other trace steps become compatible reduction, and typing preservation
supplies endpoint scope. This removes the all-variable-context restriction
for this evaluator-to-conversion bridge. The application typing theorem now
uses that result for a function type in a let-valued context: Pi domains are
instantiated at the current context cutoff and codomains beneath the binder
at cutoff one. It then applies the dependent application rule after an
explicit argument conversion in the instantiated context. This still models
the checker premises; it does not establish that executable checking produces
that conversion. A direct fuelled-WHNF theorem now composes a successful
bounded evaluator result with this application preservation result. When the
argument type and Pi domain both successfully normalize to the same term, a
second theorem derives their scoped conversion after instantiation and
discharges that common-normal-form slice of the argument check. It does not
cover all conversions accepted by the executable comparator. The modeled
conversion slice now also includes structural application
congruence: function and argument subterms may each normalize to independent
common targets, after which their application terms are convertible. The
whole terms therefore need not normalize to an identical application. This
remains a theorem about modeled successful fuelled-WHNF premises and does not
prove those premises are supplied for every executable comparison. Successor
terms also compare compositionally when both whole terms reach a successor
and their fields each normalize to a common term. This proof uses an explicit
theorem that runtime instantiation preserves successor shape.
Lambda and Pi comparison now compose field conversions while preserving the
binder shift explicitly: domains are instantiated at the current cutoff and
bodies/codomains at cutoff one. The recursive field conversions remain
premises for the general theorems. Lambda and Pi theorems now derive both
field conversions from fuelled WHNF runs, including body or codomain runs
under the binder, for let-valued contexts when recursive fields are scoped in
their instantiated contexts. Sigma comparison now has the same field-wise
result for its dependent codomain, and Sum comparison composes both fields
without binder shifts. A value-based numeral theorem also converts equal
`Zero`/`Succ`/`NatLit` values to one unary numeral in Lean. The executable
comparator correspondence is still incomplete, including its checked-`u64`
resource behavior. First and second projection comparisons now also compose
their operand conversions through the corresponding congruence rules.
The current comparator branch inventory has result-agnostic scoped-conversion
wrappers for 20 successful structural cases, including the asymmetric
successor/compact-numeral cases, all recursors, binders, projections, and sum
constructors. `scripts/check_defeq_branch_soundness_coverage.py` requires every
such evaluator branch to have an audited wrapper. This is source-level
coverage only: the wrappers have not yet been assembled into one theorem that
every successful positive-fuel comparison returns convertible scoped terms.
The Lean comparator models the Rust fuelled evaluator with an empty global
environment; it is not a semantic proof of the C# implementation. Rust, C#,
and Lean currently have source-guarded parity for 28 AST constructors,
field traversal and binder behavior, lift behavior, environment lookup, and
inference-rule coverage. Their executable suites also pass, but those guards
do not establish cross-implementation semantic equivalence.
Equality-type comparison composes conversions of its carrier and endpoints;
reflexivity comparison composes its annotation and value conversions. Pair
comparison composes its dependent type and both components.
Certified global delta endpoints now also preserve arbitrary
conversion-wrapped constant typings under a well-formed local prefix, after
aligning the requested type with the actual variable lookup type. This proves
the typed delta step. A certified named delta step is now identified with the
corresponding context-value step in the resolved global runtime context; after
instantiating that context, its source and lifted body are equal. A typed
global delta step now preserves the result type through the same certified
context-value preservation theorem used for local lets. Complete traces over
a certified resolved runtime context preserve typing after instantiation;
the context contains both resolved globals and local let values, so this
covers mixed unfolding in the Lean model. Syntax-only WHNF root contractions
commute with global-name resolution at arbitrary local depth, including beta
and let substitution under binders. For a certified environment, every
modeled environment root
step now has a runtime-root witness in the resolved context: syntax steps keep
their resolved target, and named delta steps use the certified lifted context
value. Successful validation traces now expose each indexed definition's
closed source and prove that its referenced globals occur in its checking
prefix. The target-alignment lemma proves that resolving a raw delta target
yields the lifted home-scoped context value. Root steps, recursive WHNF steps,
and finite environment traces resolve into the certified context with exact
targets; typing preservation follows for those global/syntax traces.
Separately, the modeled mixed global/local WHNF relation has exact
context-indexed Lean simulation and reflection for single steps, plus fuelled
Rust-model traces. A further bridge now resolves each local runtime entry at
its home depth and proves that a successful local lookup remains at the same
index with its value resolved. The corresponding local context-value step
also simulates in the resolved local context. The remaining gap is connecting
these results in a single trace that mixes local runtime lookup with
unresolved global lookup. Local lookups now also remain valid when the
resolved global context is appended after the resolved local prefix. A
validated global definition now also has its runtime lookup step in that
combined context: its source index and lifted body account for the local
prefix. The target alignment is now proved for validated definitions using
closed-term lifting and resolver commutation. The remaining mixed-trace proof
now has an exact one-step root simulation for syntax, local values, and
validated global definitions. This simulation now lifts through recursive
WHNF evaluator contexts and composes finite mixed local/global runtime traces
in the combined resolved context. Typed preservation now follows for mixed
local/global traces when local entries carry recursive typing certificates;
the combined resolved runtime-context invariant is derived from those
certificates. In the empty-global assumption-only case, an algorithm-shaped
context-formation fragment supplies those certificates. Connecting that
fragment to executable `infer`, extending the result to local definitions and
nonempty globals, and executable Rust/C# refinement remain open.
There is also a source-term gap in the current inference soundness interface:
Rust and C# both infer a `let` by checking its annotation and value, extending
the context with the stored value, inferring the body, and substituting that
value into the result type. `RustInferFragment` has no `let` constructor, and
the current `HasTypeSum` judgment proves raw let subjects impossible. Thus
the existing successful-check contract does not cover source terms containing
`let`. A first root-let theorem now derives that the source's WHNF zeta reduct
has the inferred substituted result type, given derivations for the annotation,
value, and body plus a well-formed context. It now accepts the Sum-extended
inference fragment, including dependent Sum elimination. A runtime-context
variant also instantiates the reduct and result type through any well-typed
local definitions. It composes with successful global validation and
recursive local-context certificates in the mixed-context theorem. It does
not establish a typing derivation for the original source or handle lets
recursively under arbitrary constructors. A let-aware source typing judgment
(or equivalent typed-reduction interface) and a proof relating algorithm
returns to the fragment are still required for full-syntax inference
soundness.
As a substrate for recursive let handling, compatible multi-step reduction
is now proved stable when the same term is substituted into both endpoints.
This lets body reductions be transported through the value substitution of
an enclosing let. `RustLetChainInferFragment` now composes this with context
substitution to prove that a recursively nested chain of root lets reduces
compatibly to a term typed at the algorithm's inferred type, including after
instantiation through a well-typed runtime context. The result composes
directly with successful-global and recursive local-context certificates.
The exact-shape root-let branch in the Lean reference inference function now
constructs this fragment, and its successful result composes with let-chain
soundness to yield a typed zeta reduct. This remains a model theorem; the Rust
and C# source implementations have not been proved to refine it.
The conversion-aware `RustLetInfer` contract also composes a successful
fuelled definitional-equality model run with declarative let typing, covering
the case where the inferred value type only converts to the annotation.
The proof works in any well-formed local assumption context, encoded as an
assumptions-only runtime context. Executable checker refinement remains open.
The same fragment also proves that its unreduced source remains scoped in
the typing context. This supplies the scope premise needed to compose
let-chain reduction beneath application and other term constructors; it is
not itself a theorem about executable inference.
`RustLetChainInferFragment.application_sound` now lifts independent let-chain
reductions in both the function and argument positions through application.
It proves that the resulting application has the Rust algorithm's substituted
result type, using the argument reduction only through a proved conversion
and scoped typing conversion. The source itself can still contain only
root-let chains around the application; lets nested inside arbitrary
constructors, broader executable-inference correspondence, and induction,
recursion, and equality theorem libraries remain open. The companion
`successor_sound` theorem lifts a let-chain operand through the successor
constructor when its inferred type is `Nat`. `firstProjection_sound` also
lifts a let-chain through `fst` when the inferred pair type is scoped-convertible
to a Sigma type. `secondProjection_sound` handles the dependent `snd` result:
it transports the first-projection reduction through codomain substitution,
then converts to the algorithm's result type for the original pair.
`lambdaBody_sound` lifts reductions through a binder after validating the
extended context from the lambda domain's typing derivation.
`piCodomain_sound` similarly lifts reductions through a dependent function
codomain, using the domain's inferred sort to validate that extended context.
`sigmaCodomain_sound` does the same for dependent pair types and their
Sigma-universe level. `natRecTarget_sound` lifts let-chain reduction through
the target of natural-number elimination and transports its dependent result
type along that reduction.
`natRecBase_sound` handles let-chain reduction in the base case while keeping
the NatRec result type fixed.
`natRecStep_sound` handles the successor case and preserves the dependent
result type through the step-field reduction.
`natRecMotive_sound` transports the base and step case typings when a let-chain
reduces the motive, then converts the dependent result type back to the source
motive's inferred type.
`sumRecTarget_sound` lifts let-chain reduction through a sum elimination's
scrutinee and transports its dependent motive result type.
`sumRecCases_sound` lifts independent let-chains through both SumRec handlers;
their branch types and the eliminator's result type are preserved.
`sumRecMotive_sound` transports both handler types and the dependent result
type across a let-chain reduction in the motive.
`sumRecLeft_sound` transports the motive, both dependent handler types, and
the scrutinee typing when a let-chain reduces the left summand type.
`sumRecRight_sound` proves the corresponding transport for the right summand.
`sumFormation_sound` reduces let-chains in both components of a Sum type and
preserves its inferred universe level.
`inlType_sound` lifts let-chain reductions through both components of an
injection annotation, converting the payload and resulting Sum typings.
`inrType_sound` proves the symmetric result for right injections.
`pairComponents_sound` transports dependent second-component typing along a
let-chain reduction of the pair's first component.
`unitRecTarget_sound` proves the corresponding dependent result transport for
the Unit recursor. `unitRecProof_sound` handles let-chain reductions in its
proof field without changing the result type. `unitRecMotive_sound` transports
the proof premise and dependent result type across motive reduction.
`emptyRecProof_sound` lifts proof-term reductions under
empty elimination while retaining the motive as its result type.
`emptyRecMotive_sound` transports the eliminator's result type when its motive
contains a let-chain.
`eqRecEquation_sound` now lifts a recursive let-chain through the equality
equation field, constructs a typed EqRec at the reduct, and transports its
dependent result type back to the algorithm's inferred type. This adds one
recursor field to the let-aware inference slice. `eqRecProof_sound` handles a
let-chain in the EqRec proof field; its result type stays fixed.
`eqRecValue_sound` handles a let-chain in the value field, transporting both
the equation premise and the dependent result type across the value reduction.
`eqRecLeft_sound` converts the motive, proof, and equation premise types across
a left-endpoint reduction before constructing the typed reduct. The EqRec type
`eqRecMotive_sound` converts the proof premise and dependent result type across
a motive reduction. `eqRecType_sound` transports the carrier-indexed premises
to the reduced carrier. This completes the let-chain field cases for EqRec in
the fragment. Other nested-let positions and executable Rust/C# correspondence
remain open.

`SuccessfulSortOf` and `SuccessfulCheck` model the public API contracts,
including `check`'s separate requirement that the expected type itself
inhabits a sort. In an empty global environment, the two
`RustInferFragment.successful*` theorems derive these contracts from fragment
soundness, source closure, an explicit expected-type sort derivation, and a
scoped conversion premise. Both contracts also require raw declaration terms
to be scoped at depth zero, matching validation in an empty local context
before global-name resolution. `SuccessfulDeclarationValidation` packages
those results for
each old-environment validator branch, and
`SuccessfulValidationTrace.certifiedEnvironment` proves that a sequence of
such validated append steps yields the certified environment invariant. This
is the precise target for the still-open Rust/C# checker-return correspondence;
it does not assume the executable validators satisfy the evidence relation.
The `successfulSortOf_resolvedContext` and
`successfulCheck_resolvedContext` corollaries now derive the same semantic API
contracts from algorithm-shaped inference premises over an arbitrary resolved
global context. They retain the explicit source-closure and conversion
premises, so they extend the contract bridge without claiming executable
checker soundness.
`RustFragmentValidationTrace` composes these premises over fresh axiom and
definition appends. Its audited soundness theorem produces the semantic
validation trace and certified-global invariant for the complete environment;
the executable validator still needs a refinement proof to establish those
premises from actual Rust/C# results.
For the constructor subset represented by `rustInferPrimitive`, direct
successful-result corollaries now derive the resolved-global sort/check
contracts. The check result still assumes a successful expected-type inference
and scoped conversion, and the primitive model does not cover executable fuel,
errors, or every conversion-driven inference branch.
For certified environments, successful primitive results also preserve their
typing derivation after global definitions are instantiated into the axiom
context. This is a semantic preservation result for the modeled slice; it
does not establish that Rust/C# return the modeled result.
The contract formally rejects a source `Bound(0)` for both `sort_of` and
`check`, preventing it from becoming a seemingly valid global reference after
resolution. The trace theorem lifts this to the whole accepted environment:
every declaration's original type, and every definition body, is closed in
source form. The environment source guard checks that both implementations
follow the corresponding control flow: `sort_of` infers then WHNF-checks a
sort, public `check` validates its expected type first, and `check_known_type`
infers then compares by definitional equality. This is source-level evidence,
not a proof that those operations satisfy the semantic contracts. On the Lean
side, typing derivations are proved constant-free across their entire syntax
trees. Consequently successful `sort_of` and `check` evidence implies every
constant in the resolved term, expected type, and validated declaration type
or body names a declaration in the old environment. This extends the Lean
contract beyond root occurrences; proving that executable Rust/C# checker
returns establish these typing derivations remains part of checker soundness.
Composing that result with global delta preservation proves that every
definition selected from such a trace unfolds to a term typed at its resolved
declared type, including after later declarations shift its index.
The certified invariant also proves declaration names are unique, matching
the duplicate-name gate and making the origin of each resolved constant
unambiguous. Every successful indexed lookup is also proved to return an
index strictly below the environment length, discharging the global-variable
scope bound needed when names are resolved to de Bruijn indices. The resolved
runtime context length is proved equal to the declaration count, and every
successful declaration validation in a certified prefix yields scoped
resolved declaration types and definition bodies.
The replacement value is lifted by `index + 1`; source checks cover both ports.

The dependent Pi/Nat/Empty/Unit/identity, Sigma, and Sum fragments are proved
as described above. Lean metatheory has partial modeled correspondence with
Rust, but the executable Rust and C# checker/evaluator refinement proofs remain
open.
Do not add axioms or proof holes to make a rule appear supported.
