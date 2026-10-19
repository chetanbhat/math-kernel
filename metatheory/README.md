# Independent metatheory track

This is a Lean 4 project intended to model the mini-kernel calculus
independently of the Rust and C# implementations. It is deliberately a
separate checker: Lean compiles the proofs, and neither kernel consumes Lean
artifacts.

## Status

**Current worktree status (2026-10-18): `lake build` succeeds.** The exact and
conversion-closed typing judgments cover dependent Pi, Nat and its recursor,
Empty, Unit and its recursor, identity and its recursor, and dependent Sigma
formation, pairs, and projections. Sigma has conversion-aware inversion,
canonical forms, closed progress, and preservation for one step and finite
compatible reduction. The separate `HasTypeSigma` judgment is retained as a
small, auditable Sigma slice. The next stage has started in `MiniKernel.Sum`:
its `HasTypeSum` layer includes Sum formation, injections, and dependent
`sumRec`, plus explicit dependent Sigma, pair, projection, successor, `NatRec`,
Empty, `emptyRec`, Unit, `star`, `unitRec`, Eq, `refl`, and `eqRec` rules.
`NatRec` progress covers zero, successors, and compact numerals; `emptyRec`,
`unitRec`, and `eqRec` use the corresponding closed canonical forms. These
rules are covered by the Sum judgment's scope, canonical-form, progress,
weakening, and base-replacement substitution proofs. Unified compatible-step
preservation is proved for every `HasTypeSum` derivation, including dependent
pairs, injections, and `sumRec`.
The Sum stage also has conversion-shape separation, canonical forms, closed
progress, injection inversion, and a checked eliminator example.
Insertion weakening is proved when source and target contexts are well formed.
Substitution is now proved for full `HasTypeSum` derivations with arbitrary
`HasTypeSum` replacements. The proof replays exact core `HasType` derivations,
conversion-closed `HasTypeConv` derivations, explicit Sum rules, and weakens
replacements through dependent binders. The compatible-step gate is complete. Sum conversion
decomposes componentwise, and the typing judgment exposes typed inversion for
injected terms and `sumRec`. Root iota
steps and compatible changes to each `sumRec` field now have local
preservation lemmas; a structural dispatcher assembles arbitrary compatible
`sumRec` steps, routing root computations to the typed injection cases. Motive
changes transport both handler types by scoped conversion. Sum formation has
local preservation cases for reductions in
either component, and a structural dispatcher assembles arbitrary compatible
steps in a Sum formation from recursive component preservation. Both
injections now have structural dispatchers for arbitrary compatible steps,
including payload and annotation reductions; these use recursive preservation
of the affected payload or summand. The local cases also cover
reductions in either component of an injection annotation; the latter
transport payload typing across the component conversion and restore the
original declared Sum type. For the inherited Nat fragment, successor
inversion now works through explicit Sum typing and conversion, and a local
successor preservation case reuses the transported predecessor typing.
`unitRec` inversion likewise works through explicit Sum typing and conversion;
its motive, proof, and target reductions now have local preservation cases.
Its structural dispatcher now assembles arbitrary compatible steps and
handles the `star` computation root.
`emptyRec` has matching conversion-aware inversion, with local preservation
for its motive and proof fields; a structural dispatcher now assembles both
compatible cases. Identity formation now has local preservation
for carrier and endpoint reductions, and `refl` carrier/value reductions
transport their inputs and generated equality types. `eqRec` now has
conversion-aware inversion and local preservation for proof, equation, value,
motive, left-endpoint, and carrier reductions. The carrier case transports
the carrier, indexed motive, proof, value, and equation premises. Eq and
`refl` inversion and their local cases also accept conversion-wrapped
`HasTypeSum` derivations. Structural dispatchers assemble arbitrary compatible
reductions in both `Eq` formation and `refl` from recursive preservation of
the carrier and endpoints. Application inversion is now conversion-aware, and
function/argument compatible reductions preserve the dependent application
result type, including substitution transport when the argument changes. A
structural dispatcher handles arbitrary application steps, including beta
contraction for Sum-typed lambda bodies via the full substitution theorem.
Lambda inversion and body-step preservation also work through converted
Sum typings; a structural dispatcher now assembles arbitrary compatible
lambda domain/body steps, transporting body typing across domain changes.
Context conversion is now proved for exact core typings,
conversion-closed core typings, and explicit Sum derivations; lambda-domain
and Pi-domain reduction use it to transport derivations under changed binders.
Pi inversion is conversion-aware, and local preservation covers reductions in
both the domain and codomain of a dependent function type; a structural
dispatcher now assembles arbitrary compatible Pi steps. Sigma inversion is
likewise conversion-aware, and local preservation covers reductions in both
components of dependent pair type formation; its structural dispatcher also
handles domain-context conversion.
Dependent pair inversion now exposes both component typings through converted
derivations, and local pair preservation covers either component, including
transport of the second component's dependent type after a first-component
step.
Compatible changes to a pair's Sigma annotation also preserve pair typing;
the proof transports the first component and the substituted dependent type of
the second component. A structural dispatcher now assembles arbitrary
compatible pair steps, including changes to the annotation and dependent
binder transport.
Projection inversion is conversion-aware as well, and compatible reductions
inside either projection's pair preserve typing. The `snd` case explicitly
converts the substituted result type through the changed first projection.
Both literal-pair projection contractions now also preserve typing, with the
`snd` root case using the first-projection equation inside the dependent
codomain.
`natRec`
inversion works through Sum typing and conversions, and all four field
reductions have local preservation cases. A motive reduction
transports the base type and the doubly lifted inductive-step type.
Successor terms also have a structural dispatcher for arbitrary compatible
predecessor reductions.
Lean's metatheory is independent of and not
yet proved to correspond to the Rust and C# implementations; AST parity and
differential tests do not establish that correspondence.

The specification is in `../KERNEL_SPEC.md`. The Lean model now covers the
full term language and the explicit typing rules described above. The current
roadmap's next major obligation is a formal correspondence between Lean and
the Rust and C# checkers. The AST and binder scripts are structural guards;
they do not establish typing-rule or executable-operation correctness.
Run `../scripts/verify_all.sh` for the combined Rust tests, C# self-tests, Lean
build and axiom audit, and cross-language structural guards.

## Current roadmap status

The metatheory proves scope, context formation, weakening, substitution,
canonical forms, closed progress, and compatible-step preservation across the
conversion-closed typing judgments, including the Sum extension. The complete
set of audited theorem dependencies is limited to Lean's standard
`propext`, `Quot.sound`, and `Classical.choice`; the repository verifier now
fails on project `axiom` declarations, `sorryAx`, or any other audited axiom
dependency.

Formal correspondence to Rust and C# remains open. AST parity and differential
tests do not prove that either executable checker implements the Lean typing
rules. Resource and termination behavior for arbitrary API-constructed terms
also remains a separate system-level obligation.

The proposition aliases now have a separate Lean `SyntaxSugar` model. It
specifies the core `Pi`, `Sigma`, `Sum`, and `Empty` expansions, including the
lift under generated anonymous binders, with erasure equations and exact And
and Iff shift theorems in the audited set. It also proves the expansions are
propositions from the corresponding input typing premises; universal
quantification supports domains in any universe, while existential
quantification requires a proposition domain. Existing Rust and C# regression
tests exercise nonempty scopes, anonymous-name collision avoidance, and Iff
field shifts. A source guard checks the matching elaborator branches. This is
independent expansion evidence; it does not prove that the parsers or
elaborators refine the Lean model for arbitrary source input.

Rust and C# now accept recursive `(intro BODY)` proofs for Pi goals, Nat
induction and cases, Sum cases, `rfl`, equality symmetry/transitivity,
conjunction split, existential introduction, disjunction introductions, and
empty elimination. Each form
expands to existing core constructors such as `lambda`, `NatRec`, `SumRec`,
`EqRec`, `Pair`, injections, and `EmptyRec`; the ordinary kernel checks the
result. Nested binder examples exercise the generated lifts.

`SyntaxSugar.lean` contains an independent core-term model for the macro
expansions of conjunction split, existential introduction, disjunction
injections, empty elimination, and Sum cases. The audited erasure equations connect each model expression to
the expected core constructors, including the target-binder lifts for Sum
cases. Audited typing theorems show the generated Nat-induction lambda and Nat-cases
expansion are well typed from the existing `NatRec` premises. They also establish that the
generated And pair, existential Sigma pair, Or injections, and Empty
elimination are well typed from their component typing premises. A further Sum-cases typing theorem applies the dependent
`SumRec` rule to the generated lambda when the motive, lifted branches, and
target satisfy its premises in the target-extended context. These statements
concern the modeled expansions; arbitrary Rust/C# parser-to-AST refinement remains open. Shared examples, AST tests, and
source guards provide additional regression evidence only.

Equality symmetry and transitivity also have explicit Lean expansion models.
Their erasure equations record the dependent `EqRec` motives and transitivity's
application of the retained right proof. These equations specify the modeled
core-term shapes; they do not yet establish typing for those models or general
Rust/C# source-to-AST refinement. The symmetry model now also has a typing
theorem derived from the existing `EqRec` rule when its motive, reflexive
case, and endpoints satisfy that rule's premises. A corresponding typing
theorem for transitivity now proves the motive's scoped conversion by
contracting its two beta steps and accounting for the dependent lifts. It then
composes the existing `EqRec` typing and application rules; no conversion
premise is assumed for the macro expansion.

For the exact-shape root-let operation in the Lean reference inference model,
`rustInferPrimitiveLet_sound` constructs a `RustLetChainInferFragment` directly.
`rustInferPrimitiveLet_typedAfterZeta` composes that branch with the audited
let-chain reduction theorem. This connects a modeled inference result to the
declarative typing judgment after zeta reduction; the executable Rust and C#
branches are still not proved to refine this model.
Separately, the general `RustLetInfer` contract now consumes successful
fuelled definitional-equality evidence for a value type convertible to its
annotation, producing a typed zeta reduct without assuming syntactic equality.
The comparison context may contain any well-formed local assumptions, modeled
by an assumptions-only runtime context. This is still a Lean-model result and
does not connect the executable let branch to that comparison model.

The let-aware inference model now also covers recursive let-chains in the
equation field of `EqRec`. Its audited theorem reduces that source field under
the recursor, applies the declarative `EqRec` rule to the typed reduct, and
transports the dependent result type back to the original inferred type. The
companion `eqRecProof_sound` theorem handles lets in the EqRec proof field,
where the result type stays fixed. `eqRecValue_sound` handles lets in the
value field by converting the equation premise and the dependent result type
across the value reduction. `eqRecLeft_sound` handles lets in the left endpoint
by converting the dependent motive type, reflexive proof type, and equation
type across the endpoint reduction before applying the declarative EqRec rule.
`eqRecMotive_sound` handles lets in the motive field, converting the proof
premise and the dependent result type across the motive reduction. The EqRec
type field is now covered by `eqRecType_sound`, which transports the carrier-
indexed left endpoint, motive, proof, value, and equation premises to the
reduced carrier. This completes the let-chain field cases for EqRec in the
fragment. Other nested-let positions and correspondence to executable Rust/C#
inference remain open.
The separate `natRecBase_sound` result lifts a let-chain in NatRec's base case
under the recursor while keeping its inferred result type unchanged.
`natRecStep_sound` proves the corresponding result for the successor case,
preserving NatRec's dependent result type.
`natRecMotive_sound` transports the base and step case typings across a
let-chain reduction in the motive and converts the dependent result type back.
`sumRecTarget_sound` lifts a let-chain through SumRec's scrutinee and converts
its dependent result type back to the original scrutinee's inferred type.
`sumRecCases_sound` handles independent let-chains in the left and right
handlers, preserving the dependent result type.
`sumRecMotive_sound` transports both dependent handler types and the result
type across a let-chain reduction in SumRec's motive.
`sumRecLeft_sound` transports the motive, handlers, and scrutinee typing across
a let-chain reduction in the left summand type.
`sumRecRight_sound` covers the corresponding dependent transports for the
right summand type.
`sumFormation_sound` lifts independent let-chains through both components of
Sum formation while preserving the inferred universe level.
`inlType_sound` handles let-chains in both summands of an `inl` annotation,
transporting the payload type and inferred Sum result.
`inrType_sound` proves the symmetric transport for `inr` annotations.
`pairComponents_sound` lifts let-chains through both components of a
dependent pair, transporting the second component's codomain type along the
first component's reduction.
`unitRecProof_sound` lifts proof-field let-chains without changing the result
type, and `unitRecMotive_sound` transports the base proof and dependent result
type across a motive reduction.
`emptyRecMotive_sound` complements the existing proof-field result by
transporting EmptyRec's result type across a motive let-chain.

## Gate for broadening the foundation

The next foundation expansion is gated on audited calculus results, rather
than implementation coverage alone: evaluator-to-conversion soundness,
soundness of the executable typing checker with respect to the declarative
typing rules, and typing theorems for the existing Nat induction and cases
expansions. The Nat tactic typing results are now in place, and the Lean
development has substantial conversion metatheory. Executable checker
soundness and complete Rust/C# source refinement remain open, so the gate has
not yet been met.

After that gate, extend the allowed foundation incrementally: exercise the
existing Nat eliminator tactics against the calculus theorems, then add
induction for other inductive types only alongside an audited typing theorem
and matching Rust and C# sugar. Each tactic remains an untrusted producer of
ordinary core terms checked by the same kernel. Tactics must not add trusted
checking rules.

A total Lean `rustDefeqFuel` model now mirrors Rust's shared comparison fuel,
sequential WHNF calls, numeral fast path (including the `u64` bound),
short-circuit field order, and binder-context extension. Compiled `#guard`
fixtures and paired Rust unit tests cover exact syntax, beta, alpha-equivalent
binders, mixed numerals, and mismatch, including exact remaining-fuel values.
The bounded numeral recognizer is connected by kernel-checked theorems to
the existing numeral-to-conversion proof, including a scoped-convertibility
result for two recognized terms with the same value. The comparator model's
numeric branch is now proved to return true and yield that scoped conversion
when its two successful WHNF results are unchanged and recognized as the same
bounded value. The mutual fuel induction now closes all comparator branches:
`rustDefeqFuel_scopedSound` proves that a successful true result on scoped
inputs yields a scoped conversion after runtime-context instantiation. Its
convenience corollary is `rustDefeqFuel_success_scopedConv`. The theorem covers
the Lean model with an empty global environment; it does not prove completeness
or that the Rust and C# implementations follow the model.
For an empty global environment, a stronger theorem composes WHNF traces to
distinct same-value numerals into scoped conversion of the original inputs,
given explicit scope premises for both sources and results. This result now
supports arbitrary runtime local-definition contexts: a separate theorem
proves instantiation leaves every recognized numeral unchanged.
The common-target post-WHNF syntax branch is also connected to the model and
proves scoped conversion for arbitrary runtime contexts.
The application constructor branch now has a control-flow proof and a
compositional soundness theorem: given scoped conversions for its recursive
function and argument comparisons, `Conv.app` combines them with the outer
WHNF traces. A field-result decomposition theorem extracts the two successful
recursive calls from an ordered application-field result. The application
induction-step theorem then derives their conversions from a smaller-fuel
soundness hypothesis. A reusable field-fold theorem turns any successful true
field list into pointwise scoped conversions, given a soundness premise for
its recursive comparisons. Constructor bridges now consume the mutual
induction's field conversions, including the empty and unit recursors,
injections, and sum recursor. A successor-branch induction step also composes a smaller-fuel
predecessor conversion through `Conv.succ` when the bounded numeral fast path
does not apply. The dependent-pair branch uses a bounded field fold to obtain
conversions for its annotation and both components, then composes them through
`Conv.pair`.
The binary sum type branch obtains its two ordered field conversions with the
same bounded fold and composes them with `Conv.sum`.
The identity-type branch extends the same proof pattern to its carrier and
both endpoints, composing their conversions through `Conv.eq`.
The reflexivity-term branch handles the analogous carrier/value pair through
`Conv.reflTerm`.
The NatRec branch composes motive, base, step, and target conversions through
`Conv.natRec`.
The SumRec branch composes its motive, two handlers, and target through
`Conv.sumRec`.
The UnitRec branch composes its motive, proof, and target through
`Conv.unitRec`; like the other branch induction steps, its soundness statement
still assumes the smaller-fuel induction hypothesis.
The EmptyRec branch similarly composes motive and proof conversions through
`Conv.emptyRec` under the same induction-hypothesis condition.
EqRec now has the corresponding six-field step, including its carrier,
endpoints, motive, proof, value, and equation. It remains conditional on the
smaller-fuel induction hypothesis.
The `inl` and `inr` branches each compare their sum annotation and payload,
then use the matching conversion congruence under the same hypothesis.
For assembling the mutual induction, runtime WHNF traces now expose an
unscoped `Conv` bridge; scope is needed only for the outer theorem's
`ScopedConv` conclusion, not for recursive branch conversions.
The lambda branch conversion step now uses this bridge and the pushed-assumption
instantiation lemma; its remaining obligation is the mutual smaller-fuel
induction hypothesis.
The same argument now covers dependent Pi and Sigma codomains, preserving the
recursive body comparison under the evaluator's fresh assumption.
All three binder branches now also have matching control-flow theorems for
their returned true result and exact shared-fuel remainder.
Successful ordered field folds also now yield pointwise unscoped `Conv`
evidence from the mutual induction hypothesis, without requiring field scopes.
The instantiated context-length equation for pushing a binder assumption is
proved even in the presence of older runtime definitions.
The common-WHNF-target and equal-numeral cases now have unscoped `Conv`
lemmas, directly matching their cases in the fuelled mutual induction.
The model is audited and source-guarded. The global theorem requires scoped
source terms and concludes scoped conversion for successful true results; it
does not establish completeness, error correspondence, or executable-port
equivalence. The syntax-equality fast path separately has kernel-checked
theorems showing that it returns true without consuming fuel and that this
result denotes reflexive conversion after runtime local definitions are
instantiated.

Fuelled evaluator traces over a successfully validated global environment now
preserve Sum-extended typing after resolving global names into the runtime
context. This composes the modeled evaluator trace with certified context
preservation; it does not prove that either executable port follows the model.
The assumption-only trace to scoped-conversion proof is factored into a
reusable theorem and is exercised by the fuelled SumRec motive bridge.
The inference bridge also now composes conversion-shaped function and argument
types into the declarative application rule, retaining dependent result-type
substitution. A further theorem derives the function conversion from
successful fuelled WHNF in an assumption-only runtime context, then composes
the rule. The argument's check-conversion witness stays explicit. Executable
`check` correspondence is still open. For the empty global environment, a
conversion-aware application derivation now packages into the successful
public-check contract, including expected-type validation.
That contract now also composes with the fuelled application slice through
explicit conversion witnesses for argument checking and the caller's expected
type. The witnesses have not yet been derived from executable comparisons.
The Sum-extended application relation now has the same empty-environment
successful-check packaging, preserving coverage when recursive inference uses
Sum formation or injections. The complete fuelled application slice now also
composes through the Sum-extended fragment, with argument and result
conversions still explicit.
Separately, typed runtime WHNF traces with local definitions now produce
scoped conversion after instantiating the runtime context; value unfolding
stutters while compatible computation supplies the conversion path. This is
now composed into application typing in a let-valued context, with the Pi
codomain instantiated beneath its binder and the argument conversion supplied
in the instantiated context.
The same application theorem now accepts a successful fuelled WHNF result
directly and derives its trace from the evaluator soundness theorem.
If the argument type and domain each normalize to a common term, the model now
derives their conversion after instantiation and completes the application
typing proof for that computational check case.
The conversion model now also has a structural application case: after each
whole term reaches an application, independently established common WHNF
targets for the function and argument fields combine through application
congruence. This covers more than identical whole-term normal forms, while
remaining a model theorem about successful evaluator runs rather than a proof
that executable `defeq` always supplies those runs and premises.
Successor comparison now has the same compositional treatment: after both
whole terms reach successors, separately normalized fields combine through
successor congruence. Runtime instantiation's preservation of successor shape
is proved explicitly and included in the axiom audit.
Binder comparison now also composes lambda and dependent Pi conversions. The
domain is compared at the current context cutoff, while the body or codomain
uses cutoff one beneath its binder; runtime-instantiation lemmas and theorem
premises make that shift explicit. In assumption-only runtime contexts, the
lambda theorem now derives both field conversions from successful fuelled
WHNF runs, including a body run beneath the binder. Pi comparison now does the
same for the domain and codomain, with the codomain run under a fresh
assumption. Both results support let-valued runtime contexts when the
recursive fields are scoped in their instantiated contexts; they no longer
require an assumption-only context. Sigma comparison now has the same
domain/codomain treatment, including codomain runs beneath a fresh assumption.
Sum comparison now derives both nonbinding components through independent
fuelled WHNF runs. The numeral branch maps `Zero`, successor spines, and
compact literals to canonical unary numerals; equal values therefore produce
Lean conversion even when the syntax differs. Rust's checked-`u64` resource
limit remains outside this mathematical value theorem. First and second
projections now derive their operand conversions from fuelled WHNF and use
the matching congruence rules. Equality-type comparison now composes recursive
conversions of the carrier and both endpoints; reflexivity comparison composes
its type and value conversions. Pair comparison composes its dependent type
annotation and both components.

The dependent equality-family NatRec fixture now has concrete fuelled
comparison theorems for both its base and step types. The step theorem follows
the two nested Pi branches, including the equality-family beta comparisons
under the corresponding local contexts, and records that fuel 16 succeeds
with zero fuel remaining. These theorems prove the result of the Lean
`rustDefeqFuel` model and are included in `AxiomAudit.lean`; they do not yet
prove that either executable port returns the same result on those inputs.
The matching syntax-level positive fixture is in
`tests/soundness/accept.mk`, and the negative variant whose step returns
equality at `n` instead of `succ n` is in
`tests/soundness/reject/natrec-dependent-bad-step.mk`. `scripts/check_ports.py`
includes both fixtures in its Rust/C# differential run.

The first operation bridge is `MiniKernel.PortCorrespondence`. Its Rust-shaped
term model retains binder-name hints, and Lean proves that erasure commutes
with positive lifting and substitution at arbitrary binder depth. The static
traversal check also compares ordered recursive fields and binder-depth
changes across both executable ports and the model. A scalar bounded-index
model now proves the lift result and its overflow boundary, including Rust's
depth-to-`isize` conversion bound as a parameter. `checkedLift` applies this
policy to an entire term and separately bounds `cutoff + maximum binder depth`
for recursive depth increments. A Lean theorem proves that every successful
result erases to mathematical lifting. This is a whole-term specification, not
yet a proof that executable recursive `map_vars` error behavior refines it.
The scalar operation model now also covers signed shifts used by general
substitution: it preserves locals, enforces the capture cutoff and machine
index upper bound, and proves every successful result equals the mathematical
signed index result. The Rust/C# source guard checks their corresponding
checked-add and capture-bound branches. Four Lean lemmas show the binder
depth summary leaves headroom for each recursive binder visit in lambda, Pi,
let, and Sigma. A further theorem identifies every positive signed shift with
the existing bounded-lift model. A recursive visit-depth predicate now has a
proved equivalence to the maximum-binder summary and to the absolute depth
guard used by whole-term lifting. Whole-term checked lifting now states its
success condition directly using this recursive safety predicate, together
with representable shift amount and bounded output indices. A second
constructor-wise predicate characterizes every variable callback's shifted
index bound, and whole-term success is now stated in terms of both recursive
predicates. A recursive index-check pass calls the scalar bounded-shift rule
at each variable occurrence; its success is proved equivalent to the callback
safety predicate. The combined option-returning shift model uses this check
and the depth-checked recursive traversal. Lean proves every successful
`checkedLift` validation runs this model to the same lifted term.
The recursive signed-shift model now has the same callback-safety pass and
depth-checked traversal. Its soundness theorem establishes that, when each
variable occurrence satisfies the signed bounds, the model returns the
mathematical recursive shift. Lean examples and both port test suites cover a
negative shift under a binder that decrements an outer index and rejects the
neighboring case that would capture the local variable.
The bounded `substTop` model collects the binder depths where a matching
variable triggers `lift`, checks those replacement lifts through the signed
shift model, and checks representable source indices plus body traversal
depth. Its soundness theorem proves that successful modeled substitution
returns `substTop`; Lean examples and both port suites cover nested beta and
replacement-lift overflow. This proves the formal model's behavior, while
proof that the executable recursive traversal implements the model remains
open.
The collector is itself proved exact: `substLiftDepths_eq_callbackLiftDepths`
equates its ordered list with the recursive traversal's bound-variable
callbacks filtered to the replacement-lift branch. Successful bounded
substitution also erases to Lean's `MiniKernel.substTop` operation.
The depth-checked traversal has an iff theorem: it succeeds exactly when the
recursive binder-depth predicate holds. This composes into an iff for bounded
substitution, characterizing successful results by representable source
indices, a safe body depth, and successful checks for every required lift.
The structural traversal guard compares its field order, binder increments,
and substitution callback cases with both executable ports. Both ports run the
shared all-constructor substitution corpus. These source checks and tests are
regression evidence, not a proof that either executable implementation
refines this model; that proof remains open.
The Lean bridge also proves that the ordered callback trace visits exactly the
bound indices, that callback outputs contribute exactly the output indices,
and that callback-wise machine bounds imply a representable traversal result.
This gives a reusable output-bound lemma for the remaining substitution
refinement proof.
It is now applied to prove that successful bounded substitution returns a term
whose bound indices fit the configured machine limit; replacement-lift bounds
are derived from the corresponding signed-shift checks. A success-only
corollary exposes this bound directly from `isSome`.
The maximum-index guard is formally equivalent to checking every bound-variable
occurrence, matching the callback-level success condition. C# integer-bound
correspondence at the recursive implementation level, weak-head reduction,
conversion, and typing correspondence remain unproved. The verification gate
also checks the relevant Rust/C# shift and lift source conditions; boundary
regressions are exercised by the Rust unit tests and C# self-tests.

The context bridge models Rust's innermost-first entries, including both the
stored type and optional let value. Erasure commutes with home lookup and
lifted type lookup after projecting entry types, and a successful runtime
context lookup transports to Lean's declarative variable typing rule. The
selected optional value is also proved to erase to the same lift Rust applies
before reducing a bound variable. Older-variable typing under a pushed runtime
entry transports using the Lean weakening theorem. For let, a
conversion-closed typing theorem transports a typed stored value and body
typing under the extended context to the substituted result type. Iterated
weak-head reduction of the value, environment entries, and the non-variable
typing rules still need explicit relations and transport proofs. Pi, lambda,
Sigma, and application have erased rule theorems; beta application composes
substitution erasure with Lean's proved conversion-closed beta-preservation
result. The bounded substitution model also has a direct typing-preservation
theorem for every successful run, using `ContextSubstitution`. A resolved beta
theorem now composes the full name-resolution /
substitution correspondence with that same preservation result, covering
references to globals from within the lambda body. A resolved let theorem
uses conversion-closed context substitution to preserve both the contracted
body and its inferred type. Fixed-width universe
successor is also modeled with a parameterized bound, and successful increments
transport to Lean's Sort typing rule. Erased rule bridges now also cover Nat
type, zero, literals, successor, and the dependent NatRec step type; identity
formation, reflexivity, EqRec path induction, Sum formation, and both injections
translate to matching `HasTypeSum` derivations. Sigma pairs and projections,
Empty and Unit elimination, and dependent SumRec also have direct rule bridges.
Universe, variable, Pi, lambda, Sigma, and application also have direct
constructors in the same `HasTypeSum` erasure layer, alongside their existing
conversion-closed bridges.
Global
environments now have an insertion-ordered declaration model: lookup commutes
with erasure. The name index resolves to a newest-first Lean-context position,
and lookup at that position returns the declaration-time type lifted across
newer declarations. This is a structural context-indexing result; it does not
yet establish that the global context is well-typed. Fresh insertion/duplicate
rejection are specified. A transactional commit model proves that failed validation and duplicate names do
not append, while successful validation appends exactly once. Source checks
confirm Rust and C# validate both declaration forms against the old environment
before append; both ports retain atomic-rejection regression tests. This covers
the commit boundary, not soundness of the executable validation judgment. Appending a fresh global shifts every older name index and its looked-up type by one binder. One-step delta lookup is proved to commute with erasure, and axioms
are proved not to unfold; source checks cover both executable WHNF constant
branches. Rust-shaped beta and let root steps also erase to Lean `HeadStep`,
and the combined environment-aware root-step relation erases to Lean head
reduction plus delta. The root-step cases include EqRec-on-refl, projections,
Sum and Unit recursors, and unary/compact-Nat recursors. Soundness of
declaration validation and source-level Rust/C# recursive WHNF correspondence remain open. The Lean evaluator model has a proved shared-fuel soundness theorem. Recursive contexts for function positions and eliminator
targets now erase step-for-step to the corresponding Lean environment-aware
relation, and this simulation is closed under finite sequences. Source checks
confirm Rust and C# WHNF recurse through those same positions. Application
control flow is also modeled: normalize the function, beta-contract and then
normalize the substituted body for a lambda, or return the application with
the normalized non-lambda head. Source checks verify the Rust/C# branch shapes.
For certified declarations, complete global WHNF traces now resolve names into
the certified runtime context and then instantiate to Lean compatible
reduction; scoped source terms therefore yield scoped conversion across global
definition unfolding as well as local-let unfolding. This composes the formal
trace relations and does not prove that either executable WHNF implementation
produces the modeled traces.
Let substitution and global definition unfolding now have sequence-level
branch theorems: each contracts or unfolds once, then composes with the
continuation sequence. EqRec-on-refl, both projections, both SumRec injections,
and UnitRec-on-star now have matching target-normalize/contract/continue
theorems. Axiom constants are proved stuck. NatRec sequence-level
simulations cover the zero and unary-successor branches plus both
compact-numeral branches. They normalize the target first,
contract to the base or generated step application, and accept the remaining
normalization sequence as a premise. Context-dependent let-value unfolding uses the same unified recursive WHNF
relation as global and syntax-driven steps. The erasure theorem covers both
single steps and finite sequences, and the value step preserves lifting by
`index + 1`. `rustContextValueContract` now gives the Bound lookup/lift branch
an option-valued formal contract equivalent to `RustContextValueStep`, and
successful results erase to `LeanContextValueStep`. `rustRuntimeRootContract`
combines that case with global delta and syntax contractions; it is equivalent
to `RustRuntimeRootStep`, and successful results erase to Lean global/local
runtime root steps. The combined root relation is deterministic, and a `none`
result is equivalent to having no runtime root step. This
still does not prove the source evaluator's shared-fuel recursion. Runtime
sequence lemmas now compose root steps with continuation for local `Bound`
unfolding and for application's lambda/non-lambda branches, including when
the function trace itself uses context values. Runtime sequence lemmas now
also cover all NatRec equations, let and global definition unfolding,
EqRec-on-refl, projections, SumRec injections, UnitRec-on-star, and
EmptyRec's proof-only normalization. Each branch normalizes its demanded
target, performs its contraction when available, and continues with the
resulting term. Neutral NatRec, EqRec, projections, SumRec, and UnitRec
branches prove the returned term has no modeled runtime root step. The same is
proved for stuck applications, Bound variables with no stored value, axiom
constants, and EmptyRec after proof normalization.
`MiniKernel.WhnfEvaluator.rustWhnfFuel` now models the evaluator's shared-fuel
control flow across applications, constants, runtime Bound variables, lets,
NatRec, EqRec, projections, SumRec, UnitRec, and EmptyRec, with unchanged
fallback terms. Lean checks its termination and its definition is included in
the axiom audit. The source guard checks these recursive branches are present.
`rustWhnfFuel_sound_terminal` now proves that every successful result of the
total Lean model produces a `RustRuntimeWhnfMultiStep` trace and has no further
runtime root step, by strong induction on the shared fuel budget. Its
trace-only projection remains available as `rustWhnfFuel_sound`, and the
erasure corollary gives a Lean runtime sequence from each successful input to
its output. In empty global and runtime contexts,
`rustWhnfFuel_empty_preserves_typing` composes that sequence with compatible
reduction preservation to show that successful normalization preserves
conversion-closed typing. Proving that Rust/C# execution matches this model,
including fixed-width arithmetic and error outcomes, remains open.
The preservation theorem also covers a well-formed, nonempty runtime context
when every entry has no stored value; these contexts represent ordinary local
assumptions. Context-value unfolding remains a separate preservation case,
already proved for individual steps but not yet composed through arbitrary
recursive WHNF positions.
An exact beta identity fixture is proved separately: the model returns zero
with no fuel remaining at budget three and fails at budget two. Rust runtime
tests exercise both bounds, the C# self-test mirrors them, and the source guard
requires the fixture definitions. This aligns one concrete boundary across
the model and ports; it does not establish general source refinement.
The NatRec zero branch now has an exact model theorem as well: fuel three
normalizes the recursor, target, and base and returns the base value; fuel two
exhausts. Rust and C# runtime tests assert the same boundary. This adds a
recursor case to the concrete fuel-alignment evidence, without establishing
general evaluator refinement.
The unary-successor branch has a matching exact theorem for every predecessor:
fuel five normalizes the recursor and successor target, then the generated
application to its opaque step head; fuel four exhausts. Rust and C# test both
zero and a nonzero predecessor against that boundary.
EqRec on reflexivity now has a concrete exact-boundary theorem: fuel three
normalizes the equation, evaluates the selected proof, and returns its value;
fuel two exhausts. Rust and C# tests assert the same result and bounds.
EqRec with a neutral equation complements that computation case: fuel two
preserves the recursor and fuel one exhausts in the model and both ports.
First and second projections from a constructed pair also have exact-boundary
theorems: fuel three returns the selected component and fuel two exhausts.
Both ports assert these outcomes for the same dependent-pair fixture.
For neutral pair expressions, both projections preserve their neutral form at
fuel two and exhaust at fuel one, again checked in Lean, Rust, and C#.
UnitRec on `star` also has a concrete exact boundary: fuel three evaluates
the selected base and fuel two exhausts; Lean, Rust, and C# check the same
outcome.
SumRec on the left and right injections now has exact model boundaries too:
fuel four returns the selected opaque handler application and fuel three
exhausts. Rust and C# assert both handler selection and both fuel outcomes.
EmptyRec with a neutral proof is also pinned: fuel two preserves the recursor
and fuel one exhausts, with a Lean theorem and corresponding Rust/C# tests.
NatRec with a neutral target now has the same exact stuck boundary: fuel two
preserves the recursor and fuel one exhausts in Lean, Rust, and C#.
UnitRec with a neutral target has the same complementary stuck boundary: fuel
two preserves the recursor and fuel one exhausts in Lean, Rust, and C#.
SumRec with a neutral target now has the same exact boundary, complementing
the two injection branches: fuel two preserves the recursor and fuel one
exhausts across Lean, Rust, and C#.
Let/zeta substitution has an exact boundary: a bound-variable body reduces to
the stored value at fuel two and exhausts at fuel one in Lean, Rust, and C#.
Global delta unfolding has the same two-unit boundary for a stored definition
whose value is zero; all three implementations check success and exhaustion.
For every positive compact numeral, the model proves the same exact boundary:
fuel five returns the generated application over its predecessor literal,
while fuel four exhausts. Rust and C# tests pin the numeral-one instance and
both bounds.
Exact fuel-aware branch theorems now connect successful model equations
for lambda/non-lambda applications, definition and context-value unfolding,
let substitution, EmptyRec proof normalization, all four unary/compact NatRec
equations, EqRec on refl, both projections on pairs, both SumRec injections,
and UnitRec on star to their runtime sequence lemmas. Complementary fuel-aware
stopping theorems cover neutral NatRec/EqRec/projections/SumRec/UnitRec targets,
stuck applications/constants, unbound runtime Bound variables, and EmptyRec
after proof normalization; these also return a no-root-step proof. The
value-constructor case is proved reflexive. These compositional cases provide
used by `rustWhnfFuel_sound`, which discharges the simulation for arbitrary
recursively evaluated subterms in the Lean evaluator model.
Separately, context-closed core WHNF sequences erase to Lean
`HeadStep` sequences and preserve the full `HasTypeSum` judgment. A separate
`RustRuntimeContextOK` invariant checks stored values in their home scopes and
proves that context-value unfolding preserves the variable type after weakening.
That result composes through an application head when the bound value has a Pi
type, preserving the dependent result type. The newer
`contextValue_step_preserves_typing` theorem handles conversion-wrapped
variable typings, and `appFunction_contextValue_preserves_typing_general`
uses application inversion to preserve a dependent application even when the
function's Pi type is available through conversion. As a first foundation for
let-aware typing, `instantiateRuntimeTerm` now substitutes stored local values
from newest to oldest; `substAt` lifts each replacement across retained
assumptions, and `instantiatedRuntimeContext` retains assumptions while
instantiating their types in their home suffixes. A regression example checks
that a value referring to an older assumption is shifted exactly once across a
retained assumption. Proved no-value equations recover the ordinary
erased term and context; checked examples cover replacing the newest let and
shifting an older assumption, including an assumption type that refers to an
older let. `ContextSubstitution.of_substContextAt` proves the context-list
operation yields the independent metatheory's substitution relation at an
arbitrary retained-binder prefix. `newestLet_instantiation_preserves_typing`
proves that removing one newest well-typed let substitutes through both the
subject and its type, using the existing context-substitution metatheorem.
`substContextAt_preserves_contextOKSum` additionally proves that a let can be
substituted beneath a well-formed retained prefix: the resulting context stays
well formed, and the replacement remains typed after being lifted across that
prefix. This establishes the context-side infrastructure for mixed contexts;
`substContextAt_preserves_typing_sum` uses that result and the general
substitution theorem to preserve both a term and its type when one let is
removed beneath the prefix. `instantiateRuntimeTermAux_preserves_typing`
iterates this argument across arbitrary well-formed runtime contexts with any
mix of assumptions and definitions, and `instantiation_preserves_typing`
packages the result at the public instantiation functions. The proof and its
dependencies are in the axiom audit. `RustCoreWhnfStep.instantiate_preserves_HeadStep`
and its sequence theorem show syntax-directed evaluator reductions commute
with instantiation as Lean head steps. This covers beta and eliminator
contractions and recursive head positions. `RustEnvRootStep.instantiate_preserves_LeanEnvHeadStep`
also transports global root steps when declaration types and bodies in the Lean
environment are mapped through the same instantiation. Connecting this mapped
environment to the evaluator's unchanged global environment still requires a
closedness/lookup argument. Local context-value lookup likewise needs its
instantiation lemma before the full runtime WHNF evaluator can be related;
`newestRuntimeValueStep_instantiation_eq` establishes the equality case for a
definition at index zero. Extending that result to arbitrary indices and
composing it with recursive evaluator traces remain open.
`letOnly_instantiation_preserves_typing` iterates this result through a context
of dependent definitions, provided every entry stores a value. These
operation and preservation results build and are in the axiom audit. The global
environment is
now viewed as a newest-first runtime context: indexed
name lookup selects the stored definition value, and under `RustRuntimeContextOK`
the lifted value is proved to have the declaration type. A `CertifiedGlobalEnvironment` inductive now records each axiom type and
definition value as a typing derivation under its resolved prefix, and induction
proves those certificates establish `RustRuntimeContextOK`.
`CertifiedGlobalEnvironment.globalDelta_endpoints_typed` packages a modeled
delta step with typings for its resolved constant source and lifted,
declaration-prefix-resolved body target at one shared declared type. It proves
the endpoints of the modeled operation. The companion
`globalDelta_endpoints_typed_under_locals` lifts this result through any
well-formed local prefix and accounts for the corresponding de Bruijn index
shifts. Executable resolver/WHNF simulation
to those endpoints remains open. Showing the Rust/C# validators produce the
certificates remains open. Source checks confirm Rust and C#
use the modeled branch and lookup patterns. `rustRootContract` mirrors the
syntax-only root contractions as an option-valued function, and Lean proves
it is equivalent to `RustRootStep`; root contractions are also proved
deterministic. This relates the formal branch model to its inductive
specification, but does not yet prove branch coverage in the Rust/C# source.
The remaining evaluator gap is source-level correspondence: proving that the
Rust/C# fuel-driven functions implement this model, including bounded
arithmetic, fallible substitution, and error outcomes. `SuccessfulSortOf` and `SuccessfulCheck` specify the typing
evidence required by the public checker operations, including validation of
the expected type. They also require source terms to be scoped at depth zero,
matching validation in the empty local context before name resolution.
`SuccessfulDeclarationValidation` packages these results for the declaration branches, and
`SuccessfulValidationTrace.certifiedEnvironment` proves that a sequence of
such checks followed by fresh appends produces `CertifiedGlobalEnvironment`.
The contract has explicit theorems rejecting a source `Bound(0)` for both
operations, preventing accidental aliasing with a global after resolution.
`SuccessfulValidationTrace.allDeclarationsClosed` lifts this property to each
type and definition body in an entire accepted environment.
Lean proves that declarative typing derivations contain no constant nodes,
and that successful `sort_of`/`check` evidence therefore requires every
constant throughout the resolved term and expected type to be declared in the
old environment. The declaration-validation contract lifts this property to
the complete declared type and definition body. Establishing that executable
Rust/C# checker returns produce these typing derivations remains open.
As an algorithm-correspondence starting point, `RustInferFragment` gives
constructor-indexed successful-result rules for `Sort`, local `Bound`,
`NatTy`, `Zero`, `NatLit`, `Succ`, Pi, lambda, NatRec, EmptyRec, UnitRec,
Sigma formation, annotated dependent pairs, identity formation, reflexivity, and exact-shape EqRec inference. Its `sound`
theorem translates every such result into `HasTypeSum`; the variable case
uses modeled context lookup, binder bodies use the extended context, and the
universe case explicitly requires the fixed-width successor check to succeed. Sigma pairs preserve their dependent second-component type through the proved Rust-to-Lean substitution erasure theorem.
The NatRec branch checks the dependent motive, base, doubly lifted step type,
and target premises; EmptyRec and UnitRec now have conversion-closed soundness
bridges as well, including the Pi-shaped UnitRec motive.
`fst` and dependent `snd` cases are now included in the inference fragment with
exact and conversion-closed soundness proofs. Each records the recursively
inferred pair type plus a scoped-conversion premise exposing its Sigma shape;
the inferred `snd` type is transported through the Rust-to-Lean
top-substitution theorem. Executable WHNF correspondence for that premise
remains open.
`RustAppInfer` proves application soundness when the synthesized function type
is scoped-convertible to a Pi and the argument type converts to its domain,
including dependent substitution after erasure. These relations still do not
simulate Rust/C# execution, fuel accounting, or errors. `RustLetInfer`
records value checking when the inferred value type is related to the
annotation by an explicit scoped conversion, then proves the contracted body
has the substituted inferred type under a conversion-well-formed context.
The executable let term itself has no constructor in the current `HasTypeSum`
judgment, so this theorem deliberately states the post-contraction contract.
In an empty global environment, `RustInferFragment.successfulSortOf_empty`
and `RustInferFragment.successfulCheck_empty` lift fragment soundness into the
public `SuccessfulSortOf` and `SuccessfulCheck` contracts. The latter requires
a separate expected-type sort derivation and a scoped conversion premise. This
links the algorithm-shaped fragment to the API specification, while still
assuming the recursive inference and conversion evidence rather than deriving
it from Rust/C# execution.
The corresponding `successfulSortOf_resolvedContext` and
`successfulCheck_resolvedContext` theorems now lift those contracts to an
arbitrary resolved global context, including source-closure premises before
name resolution. They retain the same algorithm-shaped inference and
conversion assumptions; executable checker soundness is still open.
`RustFragmentValidationTrace` composes those premises across axiom and
definition appends. Its soundness theorem yields
`SuccessfulValidationTrace`, and hence the certified-global invariant, for the
whole sequence. This advances the model from isolated checker results to
multi-declaration environments; executable Rust/C# returns are not yet shown
to supply the trace evidence.
For the branch subset covered by `rustInferPrimitive`, direct corollaries now
take successful evaluator results into the resolved-global public sort/check
contracts, avoiding an intermediate fragment witness. The check corollary
still takes the expected-type result and conversion evidence explicitly; the
Lean evaluator is not yet a model of all executable fuel and error behavior.
Under a certified global environment, successful primitive inference also
preserves typing after global definitions are instantiated into the axiom
context, for both the subject and its inferred type.
The recursive Sum-aware reference computation now composes successful sort
results into `SuccessfulSortOf` under a certified global environment. Its
exact `check` theorem composes subject and expected-type inference results,
source closure, and equality of the erased inferred type with the resolved
expected type into `SuccessfulCheck`. This closes the reference-model contract
bridge across global resolution for that exact-result slice; it does not show
that Rust/C# execution follows the model or cover conversion-driven matches.
The semantic conversion premises are present, but correspondence of the
executable WHNF and definitional-equality procedures, global resolution during
checking, conversion-driven EqRec motive shapes, Sigma pair inference with
non-syntactic annotations, and executable correspondence for the Sum branches
remain open. `RustSumInferFragment` composes the core fragment with Sum
formation, both injections, dependent `sumRec`, and `NatRec`, including the dependent
branch types and a scoped-conversion premise for the motive shape.
`RustSumAppInfer` carries these results through dependent application. Their
soundness theorems target the Sum-extended judgment and are included in the
axiom audit.
Pi, Sigma, and lambda inference in the recursive evaluator now traverse
their domains and bodies using the Sum model; the body proof extends
`ContextOKSum` with the well-typed domain. Application checks a recursively
inferred argument against the function's inferred domain. Computation covers
Sum under binders and an application of a function over Sum. Pair inference
also traverses its Sigma annotation and checks both components, including the
second component after dependent substitution; a fixture pairs a Nat witness
with a disjunction proof. First and second projection cases now recurse through
the pair, and `snd` preserves the codomain with the first projection
substituted; a dependent equality fixture exercises that result.
`unitRec` now traverses a recursive motive, base, and target and constructs
the corresponding `HasTypeSum` rule. Its modeled checks remain exact syntax;
conversion-driven acceptance is left to the source/runtime correspondence
work. `NatRec` now traverses a recursive motive, base, step, and target and
constructs the corresponding `HasTypeSum` rule. Its dependent step type
preserves the single and double de Bruijn lifts from primitive inference. This
reference branch accepts exact inferred types; conversion-driven checks and
executable Rust/C# correspondence remain open. The shared port corpus also
accepts a dependent equality motive `Eq Nat n n` with a `succ n` reflexivity
step and rejects the corresponding wrong-index step in both Rust and C#. This
is executable parity evidence, not yet a simulation proof from Lean.
The recursive inference relation now also has a conversion-closed NatRec rule:
it records scoped conversions for all four premise types, and its soundness
theorem transports each inferred child before applying the declarative NatRec
rule. A closed dependent equality example supplies beta witnesses at the base
and beneath both step binders, yielding a concrete `HasTypeSum` theorem. The
Option-valued recursive reference function and operational Rust/C# simulation
remain exact-shape obligations. `rustSumInferNatRec_ofFuelledDefeq` now connects the
relational rule to successful fuelled definitional-equality runs for the base,
dependent step, and target, using the evaluator's audited scoped-conversion
theorem. Relating those fuelled runs to executable Rust/C# results remains
open. The dependent fixture's base comparison is now proved at fuel 6, with
both WHNF runs reaching `Eq Nat zero zero` and one fuel unit remaining. A
matching concrete nested-step theorem now composes the outer and inner Pi
branches with equality-family beta comparisons at both binder depths. It
proves the Lean evaluator model returns true at fuel 16 with zero remaining;
both the base and step result theorems appear in the axiom audit. This does
not yet establish that executable Rust/C# runs follow the Lean model.
The concrete base, step, and target results are now composed through
`rustSumInferNatRec_ofFuelledDefeq` to derive recursive inference evidence for
the whole closed fixture. Child inference and the fuelled comparisons are
Lean-model results; executable-port simulation remains open.
Rust and C# now also run the exact lifted step-type comparison directly,
asserting success at fuel 16 and exhaustion at 15. This verifies the resource
boundary in both implementations for this input while leaving general
evaluator simulation open.
The recursive reference evaluator now also has an exact-shape `sumRec` case.
Its premise-extraction theorem exposes the precise motive, branch, and target
inference results required by `RustSumInferFragment.sumRec`; the tree
soundness theorem takes `ContextOKSum` so the motive conversion is scoped.
Computation covers dependent branch types under a four-entry local context.
This remains an exact syntactic model: conversion/WHNF-dependent motive and
branch acceptance, and a source-level Rust/C# simulation, are not established.
For the function-type conversion specifically, a finite `RustEnvWhnfMultiStep`
sequence in an empty global environment now yields a Lean `ScopedConv`, given
scope proofs for its endpoints. Scope preservation is proved along that path,
and `RustAppInfer.ofEmptyWhnf` composes it with function inference, argument
inference, and the application rule. `RustEnvWhnfMultiStep.empty_toCompatibleMulti`
now translates these WHNF traces to typed compatible-reduction paths, and
`empty_preserves_typing` composes that simulation with the Lean preservation
theorem. The matching Sum-judgment preservation theorem is also proved, and
`RustSumAppInfer.ofEmptyWhnf` composes Sum-fragment inference with the same
finite function-type trace. For a successfully validated environment, complete
global WHNF traces now resolve into the certified runtime context and become
Lean compatible-reduction paths after instantiation; scoped sources yield
scoped conversion through global definitions and local lets. This composes
formal trace relations but does not show the executable evaluators produce
those traces or account for their fuel and errors. The certified-global delta
endpoint theorem also preserves arbitrary conversion-wrapped
constant typings under a well-formed local prefix, using the actual variable
lookup type to align with the declaration-time type. This is a typed step
result. Source-level Rust/C# evaluator simulation across mixed global and local
unfolding sequences remains open. Separately, every evaluator success on a value
constructor is proved to return that exact constructor with no runtime root
step. The general fuel soundness theorem now returns both a finite runtime
reduction trace and proof that the result has no further runtime root step.
The Lean runtime relation includes global delta and local let-value steps, so
this terminality statement covers those environment-dependent cases too.
The environment source guard checks the Rust/C# `sort_of`, public `check`,
`check_known_type`, and out-of-range bound lookup branches against this API
shape; these checks remain structural evidence, not semantic correspondence.
This gives executable soundness a precise semantic target without assuming
the current Rust/C# validators establish it. The certificate also proves
global declaration names are unique, and every successful indexed lookup is
proved in bounds for the global context. Resolved runtime-context length is
proved to match environment length; successful validation evidence in a
certified prefix therefore yields scoped resolved declaration types and
definition bodies. The trace theorem composes with indexed-definition origin
and runtime-value typing to prove global delta preservation for every
definition selected from a successful trace. For a definition newly validated against a certified prefix, a
further theorem now shows that the exact resolved value stored at index zero
has its declared type lifted into the post-insertion context, matching the
runtime unfolding operation. Induction over a certified environment also
proves that any indexed definition remains represented by a runtime value
after later fresh declarations shift the index, and that the selected value
is exactly the body resolved against the prefix where its declaration was
checked. The selected value is also proved well typed at its context lookup
type. Name resolution has a binder-depth lifting law: raising a term before
resolution agrees with lifting resolved global indices afterward. This is a
scope-translation lemma for the remaining checker correspondence proof. An
all-constructor theorem additionally proves scoped source terms remain scoped
after resolution into the combined local and global context, using the
in-bounds lookup theorem for every resolved global.
Substitution now commutes with global-name resolution for every term
constructor: the substituted term is resolved one binder deeper, so global
indices remain above the removed binder and return to their correct positions
after substitution. Unknown constants remain unchanged. For certified
environments, an indexed declaration's type lookup is now tied to its
declaration-time resolved type, and a resolved global constant receives a
variable-rule derivation in that certified context under any local prefix.
This is separate from the older structural theorem over raw declaration
types. Rust/C# validator soundness remains open.

## Run

```sh
cd metatheory
lake build
cd ..
python3 scripts/check_metatheory_terms.py
cd metatheory
$HOME/.elan/bin/lake env lean AxiomAudit.lean
```

The project has no external Lean dependencies. The Lean toolchain is pinned
in `lean-toolchain` so proof checking is reproducible. The AST comparison
script guards constructor coverage across the Rust kernel, C# port, and Lean
model; it checks correspondence, not rule correctness.
`scripts/check_scope_binders.py` checks ordered recursive-field traversal and
binder-depth changes for all constructors across Rust, C#, and the Lean port
model. It is a structural guard, not a proof of the executable operations'
semantic correspondence.
`scripts/check_inference_rule_coverage.py` also requires every term
constructor to appear in the Rust and C# inference implementations and to have
a named Lean typing bridge. It also guards the Rust and C# Sigma universe
maximum and dependent pair substitution/checking branches against the explicit
regression cases. This catches source drift but does not prove that successful
executable branches produce the corresponding Lean derivations; that
validator-soundness theorem remains open.
`scripts/check_whnf_source.py` checks the root contractions, recursive WHNF
positions, and shared-fuel call markers across Rust, C#, and the Lean root
model. This catches obvious source drift but is not a proof of evaluator
simulation or fuel accounting.
`AxiomAudit.lean` prints dependencies on Lean's standard `propext`,
`Quot.sound`, and, for scope preservation, `Classical.choice` axioms introduced
through core automation. The metatheory project declares no axioms of its own.

The Sum application bridge now composes successful recursive inference of
the function, argument, and expected type; successful fuelled WHNF of the
inferred function type; and successful fuelled definitional-equality model
results for both the argument/domain comparison and requested result type.
The resulting public contract includes expected-type sort validation. The
theorem is included in `AxiomAudit.lean` and guarded by
`check_inference_rule_coverage.py`. This closes a composition gap in the Lean
checker model; it still does not establish that either executable port follows
the model. A separate generic empty-environment `check` theorem now composes
recursive inference with a successful fuelled comparison for the inferred
type and expected type, covering every constructor implemented by that
recursive reference function rather than only application. The same check
contract now works in certified resolved environments when every global
entry is an assumption: name resolution, recursive inference, fuelled
comparison, and expected-type validation compose together. For let-valued
definitions, a separate `SuccessfulCheckAfterInstantiation` contract records
the successful check in the evaluator's unfolded runtime context. Its theorem
composes certified definition typing, global instantiation, recursive
inference, and fuelled conversion. The original `SuccessfulCheck` contract
continues to describe typing in the declaration context; the two contexts are
not conflated.

To close the recursive model's exact-shape application gap without changing
its established soundness proof, `rustInferPrimitiveSumTreeApplicationFuelled`
models the application root operation in executable order: function inference,
fuelled WHNF, argument inference, then fuelled domain comparison. Its soundness
theorem derives the declarative application rule, and a beta-domain regression
demonstrates the old exact-shape tree rejects the case while the new model
accepts it. Recursive inference of the function and argument still uses the
older unmetered reference function. WHNF and comparison share one budget: the
comparison receives exactly the remainder from function-type WHNF. This is an
explicit first slice. The root application operation and its soundness theorem
now also cover assumption contexts, with regressions for both a closed argument
and a local variable. Recursive inference correspondence and shared fuel
through inference remain open. A separate runtime-context evaluator model and
guard mirror the executable regression where global definitions unfold in
both the application domain and result type. Its compositional soundness
theorem derives declarative application typing after runtime-context
instantiation, assuming an explicit commutation law for runtime instantiation
and dependent substitution. That law is now discharged when the runtime
context has no stored values, yielding a closed soundness theorem for the
assumption-only case. The concrete alias regression now also has a closed
soundness theorem. A uniform evaluator lemma establishes that its stored Nat
alias compares successfully above the required fuel boundary; this ordinary
Nat-indexed contract avoids an untrusted evaluation shortcut. The proof then
discharges the concrete fuel result and substitution-commutation instance in
the generic bridge. These kernel-checked results do not establish
executable-port correspondence.

## Cross-implementation verification record

The latest `./scripts/verify_all.sh` run on 2026-10-19 passed the Rust suite
(42 tests), C# self-test (78 checks), release builds, 48 fixture/example
results and 176 differential cases, Lean build and axiom-hole audit, and all
structural source guards, including 28-constructor AST and binder parity.
These checks are regression evidence; the source guards do not prove that the
implementations satisfy the calculus specification, and this gate does not
establish Rust/C# semantic correspondence.

A separate earlier cross-port run on 2026-10-18 passed
`python3 scripts/check_ports.py`, matching exit status, stdout, and stderr for
174 cases (46 fixtures/examples across the two ports), when the Rust suite
had 33 tests and the C# self-test had 70 checks. Keep this historical count
separate from the latest gate. Re-run the relevant checks after rule or syntax
changes.

The current source includes dependent NatRec, identity, Sigma, and Sum typing,
with conversion-aware preservation and progress for the covered fragment.
Canonical forms discharge the `EqRec`, `EmptyRec`, Sigma projection, and
`sumRec` progress cases. `AxiomAudit.lean` lists the main theorem
dependencies. Remaining system-level work includes formal correspondence to
Rust and C# and a termination/resource argument for arbitrary API-constructed
terms.
