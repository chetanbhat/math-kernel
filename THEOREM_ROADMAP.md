# Roadmap to the five target theorems

This document tracks the requested theorem goals against the current Rust and
C# kernels. A theorem counts as proved only when its complete statement and
proof term are checked by both kernels. Definitions and computational
certificates alone do not count as the general theorem.

## What the kernels can already express

The core has dependent functions and pairs, natural numbers with recursion,
equality, empty and unit types, and sum types. The proof language supports
natural-number induction, strong induction, case analysis, and equality
transport. The arithmetic library already represents finite sequences as a
length plus a function `Nat -> Nat`, and contains bounded search proofs.
There are no general user-declared inductive types, list/vector library, finite
set library, or general computation model yet. The graph layer represents
adjacency as a relation on natural-number vertex labels, while cliques and
independent sets select labels through `Fin n`. Adjacency therefore depends on
the vertex label, not on proof data carried by a finite index. The layer also
includes simple-graph assumptions and the positive-parameter Ramsey statement.

This is enough to encode finite objects using natural-number indices and
predicates, but the encodings and their basic theorems must be built in the
proof language. Tactics may help construct proof terms; both kernels must still
check those terms independently.

## Targets and proof contracts

### Arrow's impossibility theorem

**Contract:** For at least three alternatives and at least two voters, every
social choice function from profiles of strict total rankings to a strict
total social ranking that satisfies unanimity and independence of irrelevant
alternatives has a dictator. The equivalent formulation says no such system
can also satisfy non-dictatorship.

**Prerequisites:** finite voter and alternative indices; encodings and proofs
of strict total orders; profiles and social rankings; definitions of unanimity,
IIA, and dictator; lemmas about decisive coalitions and their propagation.
Care is needed about the theorem's size assumptions: without them the
statement has small counterexamples or degeneracies.

### Finite Ramsey theorem

**Contract:** For positive integers `r` and `s`, there is an `N` such that
every simple undirected graph on `N` vertices has an `r`-clique or an
`s`-independent set. In the constructive kernel, the finite graph input also
carries a decision for each pair of vertices, represented by
`GraphAdjacencyDecision`. The proof will use induction on `r` and `s`, together
with finite pigeonhole reasoning.

**Prerequisites:** finite vertex sets, symmetric irreflexive adjacency,
clique and independent-set predicates, finite pigeonhole and finite
neighborhood arguments. The proof should establish the universal theorem,
not merely calculate a bound for selected small values.

### Sperner's lemma in dimension two

**Contract:** For a finite triangulation of a triangle, with the standard
boundary labeling rule (each boundary edge may use only its endpoint colors),
some small triangle has all three colors.

**Prerequisites:** a representation of finite planar triangulations and
incidence, boundary edges, triangle labels, and a checked parity/counting
argument. The central proof invariant counts edges labeled with the chosen
two colors and shows the boundary count is odd while interior edges contribute
in pairs.

### Halting problem undecidability

**Contract:** For a fixed effective program encoding and a universal
interpreter, there is no total computable decider that correctly decides
whether an encoded program halts on an encoded input.

**Prerequisites:** programs as data, an evaluator or small-step execution
relation, a precise notion of total computable function, a universal-program
property, and the diagonal program. This is a theorem about a formal model of
computation; it cannot be obtained by adding a bare `halts` predicate without
proving the required properties of that model.

### Gödel's first incompleteness theorem

**Contract:** For a consistent, effectively axiomatized theory extending a
sufficient arithmetic base, there is a sentence in the theory's language
that the theory neither proves nor refutes (the modern first theorem form).
The requested “true but unprovable” wording additionally needs a specified
intended model and soundness for the relevant sentence; consistency alone
does not imply that every unprovable sentence is true in the standard natural
numbers.

**Prerequisites:** coded syntax and proof checking, primitive-recursive
arithmetization, a provability predicate with verified derivability
properties, a diagonal/fixed-point lemma, and a precise consistency or
soundness assumption. The theorem statement must say which assumptions it
uses.

## Recommended build order

1. **Finite combinatorics foundation.** Establish reusable finite-index and
   finite-function encodings, then prove the finite pigeonhole lemmas needed
   by both Ramsey and the later social-choice proof. Keep every definition and
   lemma in ordinary terms checked in Rust and C#.
2. **Finite Ramsey.** It uses the first shared infrastructure directly and
   gives a substantial induction theorem about finite structures.
3. **Sperner.** Add a finite triangulation representation and verify the parity
   argument over its incidence data.
4. **Arrow.** Build rankings and profiles on the finite foundation, then
   formalize the decisive-coalition argument with the theorem's explicit size
   assumptions.
5. **Halting undecidability.** Add a verified encoding and interpreter before
   the diagonal construction.
6. **Gödel.** Reuse the formal-syntax and computation foundations, then add
   arithmetization and the fixed-point argument. This is the largest target
   and needs especially careful statement assumptions.

## Verification and milestone policy

For each milestone, record the exact new definitions and theorem names here.
Run the Rust and C# checkers on the same generated proof sources and run the
repository's port and soundness verification script. A passing build is
evidence that the two implementations accept the source; it is not by itself
a mathematical proof that the kernel implementations are sound. No target is
marked complete until its general theorem is checked without axioms added for
that target.

Current status: **finite-index encoding is implemented.** `Fin n` is a
natural-number index paired with evidence that it is below `n`; `finValue`,
`finBelow`, and `finIntro` expose that representation; `finZeroEmpty` proves
there are no indices below zero; and `finSuccSplit` proves that every index
below `n+1` is either represented by an earlier index (with an equality
connecting its value) or equals the final index `n`. `finSuccAll` then uses
that split to extend a property from every earlier index plus the final value
to every index below `n+1`. `finLast` constructs the final index,
`finWeaken` carries an earlier index into the larger finite type, and checked
lemmas say weakening preserves values, is injective on values, and never
produces the last index. `finValueTrichotomy` compares any two indices and
proves their values are equal, ordered the first way, or ordered the other
way. Rust and C# both check the generated standalone example. These order
facts are prerequisites for finite pigeonhole reasoning. `finSuccPred`
removes the final index when given evidence that it is not the final one,
and `finDropLastMap` applies that operation to every output of a finite
function that avoids the final codomain value. `finDeleteIndex` now maps an
arbitrary index other than a selected index into the smaller range: values
below the selected one stay in place, and values above it shift down by one.
The reusable branch operations `finDeleteBelow` and `finDeleteAbove` make
those two cases independently available from their order evidence. Their
value facts are now explicit too: `finDeleteBelowValue` proves that a value
before the removed position is unchanged, while `finDeleteAboveData` returns
the shifted index with an equation proving that adding one recovers the
original value; `finDeleteAboveValue` exposes that equation. Rust and C# check
the same generated proof source containing these results. The general
deletion map is not yet proved injective or onto, so it is not yet sufficient
for the pigeonhole theorem. `finDeleteIndexOrder` now exposes the strict
before/after comparison for any input known to differ from the removed index;
`finDeleteIndexData` now returns the deleted index together with a
`FinDeleteValueCert` proving which case applies and how the numeric value
relates to the original. `finDeleteIndex` is defined as the first projection,
and `finDeleteIndexCertificate` exposes the matching proof for that exact
output. `finNoSuccLeSelf` proves by induction that no natural number is at
least its successor. `finDeleteBelowInjective` and
`finDeleteAboveInjective` prove the deletion branches are each one-to-one
when both inputs fall on the same side of the removed index.
`finDeleteNoCrossValues` rules out equal outputs when the inputs lie on
opposite sides, and `finDeleteCertsInjective` combines all four branch pairs.
The resulting `finDeleteIndexInjective` theorem proves that the general map is
one-to-one on indices other than the removed index. The new
`finDeleteIndexSurjective` theorem proves that every index in the smaller
range is reached: if its value equals the removed position, use the same
position; if it is below, keep the value; if it is above, shift it up by one.
Together these show that deleting one index gives a bijection from all other
indices onto the smaller finite range. The proofs and shared generated example
are checked by Rust and C#, and the complete verification script passes,
including its Lean metatheory build and axiom audit. This supplies the central
finite-index step needed for pigeonhole arguments. The new `FinInjective` and
`FinSurjective` predicates describe one-to-one and onto maps. For an injective
self-map of `Fin n`, `finDeleteRestrict` removes the final input and its image;
`finDeleteRestrictInjective` proves the reduced map stays injective, and
`finDeleteRestrictPreimage` lifts its preimages back. Induction then proves
`finInjectiveSurjective`: every injective self-map of a finite range is onto.
The new `finNoInjectionSuccessor` proves that no injective map exists from
`Fin (n+1)` into `Fin n`: lift a hypothetical map into `Fin (n+1)`, use
surjectivity to demand a preimage of the last index, then contradict that the
lift always lands below the last index. The new declarations are checked by
both kernels. `finEmbed` includes a smaller finite range into a larger one
when given a size bound, and `finEmbedInjective` proves this inclusion
preserves distinct inputs. The resulting `finNoInjectionLarger` says that for
any `n < m`, no injective function maps `Fin m` into `Fin n`: restrict a
hypothetical injection to the first `n+1` inputs and apply the successor case.
`finInjectionBound` packages the contrapositive as a direct size inequality:
if `Fin m` injects into `Fin n`, then `m ≤ n`. `FinCollision` records an
explicit pair of different inputs with equal output values, and
`finNoCollisionInjective` proves that the absence of such a witness implies
injectivity. `finNoCollisionImpossible` applies the size theorem to show
that when `n < m`, even a proof that no collision exists leads to contradiction.
The Rust and C# kernels check these definitions and proofs. Turning that
constructive double negation into a concrete collision witness still requires
a checked decision/search procedure. The new `FinForallNat` and
`finForallNatDec` decide whether a pointwise-decidable Nat predicate holds at
all indices below `n`. The stronger `finForallNatSearch` returns either that
universal proof or a concrete finite index where the predicate fails. This constructive search result is checked by Rust and C#. `finEqImpDec`
decides implications between two Nat equalities. `finNatPairConditionDec`
uses it to decide whether equal outputs at a fixed input pair force equal
inputs, and `finNatPairFailureCollision` turns a refuted implication into a
pair of equal outputs with unequal inputs. `finNatRowSearch` searches all
second inputs for one fixed first input. Finally, `finNatAllRowsSearch`
searches every ordered pair in a finite range and returns either proof that
every equal-output pair has equal inputs, or an explicit in-range collision.
Rust and C# check the same generated source, and full repository verification
passes. The next step is to use this constructive witness with the finite
pigeonhole theorem, then build finite graph and Ramsey infrastructure.


## Finite graph foundation (in progress)

`finite/03-graphs.mk` adds `GraphAdjacency n` as a relation on natural-number
labels, with finite indices used to select in-range vertices. It defines
separate `GraphIrreflexive` and `GraphSymmetric` assumptions, and
`GraphSimple` combining those laws. `GraphClique` and
`GraphIndependentSet` encode finite selections by an injective map from a
smaller `Fin k`; the definitions require all distinct selected pairs to be
adjacent or nonadjacent, respectively. `GraphRamseyConclusion` and
`FiniteRamseyStatement` make the theorem's conclusion and its assumptions
explicit: for positive `r` and `s`, there is a size `N` that works for every
simple graph on `Fin N`. These definitions are checked by Rust and C#. They
are an encoding only. `graphSimpleIrreflexive` and `graphSimpleSymmetric`
project the stored graph laws as checked reusable lemmas. `graphCliqueZero`
and `graphIndependentZero` prove the empty witnesses in any finite graph.
`graphRamseyZeroClique` and `graphRamseyZeroIndependent` use them to prove the
Ramsey disjunction when either target size is zero, giving the induction's
zero cases. These constructions eliminate impossible indices through the
existing Empty rule. `graphCliqueRestrictVertices` selects the initial
`Fin r` segment of a clique on `Fin k`; `graphCliqueRestrictInjective` and
`graphCliqueRestrictEdges` prove that this selection retains distinct vertices
and adjacency. `graphCliqueRestrict` packages these facts as a smaller clique
whenever `r ≤ k`. `graphIndependentRestrictVertices`,
`graphIndependentRestrictInjective`, `graphIndependentRestrictNonadjacent`,
and `graphIndependentRestrict` prove the matching restriction theorem for
independent sets. `finOneValue` proves that every index below one has numeric value zero, by
splitting an index below `0+1` into the impossible below-zero case or the final
value zero. `finOneEqual` derives that any two such indices have equal values.
Rust and C# check both proofs. `graphCliqueOneVertices`,
`graphCliqueOneInjective`, and `graphCliqueOneEdges` construct an injective
one-vertex clique from any chosen graph vertex; `graphCliqueOne` packages it.
`graphIndependentOne` gives the matching independent set, and
`graphRamseyOneClique` / `graphRamseyOneIndependent` prove the disjunction
whenever a vertex is supplied and either target size is one.
`graphRamseyPositiveOneClique` and `graphRamseyPositiveOneIndependent` remove
the supplied-vertex condition by constructing index zero from a positive
vertex-count proof. `GraphNeighborhoodAdjacency` gives pairwise edges among vertices adjacent to
a selected center. `graphNeighborhoodSimple` proves the relation remains
simple, and `graphNeighborhoodAvoidsCenter` proves that a neighbor cannot have
the center's label. The types `GraphNeighborhoodClique` and
`GraphNonNeighborhoodIndependent` now carry separate evidence that every
selected vertex belongs to the relevant neighborhood. This membership evidence
is necessary because a singleton selection has no distinct pair from which to
infer membership. The Ramsey induction still needs to construct and propagate
these subset witnesses, then extend the appropriate witness by the center.
There is an additional finite-index obstacle: `FinFunction k A` receives an
entire proof-carrying `Fin k` value, so `finSuccSplit` numeric-value equations
alone do not establish that an existing selection is preserved. To keep this
obligation explicit without changing kernel rules, `GraphValueSelection` now
packages a finite vertex map with a proof that equal numeric input labels give
equal numeric output labels. `GraphValueClique` and
`GraphValueIndependentSet` use these value-respecting selections. Empty and
singleton selections are checked by both kernels, and
`graphValueSelectionRestrict` restricts such a selection to an initial segment
while preserving its respect proof. `GraphAppendSplit` and
`graphAppendVertexFromSplit` now define the raw finite-index operation that
chooses an earlier vertex or the new center. `graphValueAppendEarlierEarlier`
proves the earlier/earlier case. `finEarlierLastValueImpossible` and
`finLastEarlierValueImpossible` rule out mixed cases: an earlier index is
strictly below the final index. `graphAppendVertexLabel` describes the output
label for either an earlier index or the center, and
`graphValueAppendRespectsFromSplits` checks all four combinations of earlier
and final inputs. `graphValueSelectionAppend` packages the result as a
value-respecting selection on the enlarged finite index type, and
`graphValueSelectionAppendLastValue` proves that the new final index maps to
the selected center. `graphValueCliqueRestrict` and
`graphValueIndependentRestrict` now restrict value-respecting clique and
independent-set certificates to any smaller initial index range, preserving
injectivity and the pairwise edge or non-edge property. The neighborhood
clique and non-neighborhood independent-set interfaces now use those
value-respecting certificates, and
`graphNeighborhoodCliqueRestrict` /
`graphNonNeighborhoodIndependentRestrict` preserve per-index membership when
restricting them. `graphNeighborhoodCliqueAvoidsCenter` derives that no selected
neighbor is the center in a simple graph;
`graphNonNeighborhoodIndependentAvoidsCenter` extracts the same exclusion from
the non-neighborhood certificate. `graphNeighborhoodCliqueOriginalEdges`
extracts the original-graph edges among selected neighbors, while
`graphNeighborhoodCliqueCenterEdge` and
`graphNeighborhoodCliqueSelectedCenterEdge` provide both orientations of the
center edges. For the independent-set branch,
`graphNonNeighborhoodIndependentNoCenterEdge` excludes an edge from the
center to a selected vertex, and
`graphNonNeighborhoodIndependentNoSelectedCenterEdge` derives the reverse
exclusion from graph symmetry. These facts provide the membership, separation,
and edge premises for both center extensions. The append-injectivity argument is now fully checked.
`graphValueAppendInjectiveEarlierEarlier` uses the old selection's
injectivity; `graphValueAppendInjectiveEarlierLastImpossible` and
`graphValueAppendInjectiveLastEarlierImpossible` use center exclusion; and
`graphValueAppendInjectiveLastLast` handles the final/final case.
`graphValueSelectionAppendInjective` assembles all four cases through
dependent finite-index splits. Rust and C# check this theorem alongside the
append, restriction, center-exclusion, and graph-edge interfaces. The next
`graphValueAppendLastLastImpossible` now isolates the final/final edge case:
if both indices are the new center, the distinct-index premise is contradicted
by their two final-value equations. Rust and C# check this helper. The next
step also has explicit computation equations:
`graphAppendVertexEarlierEquation` shows that an earlier split selects its old
vertex, while `graphAppendVertexLastEquation` shows that the final split
selects the center. Both are checked by Rust and C#. These equations make
equality transport available when assembling the four adjacency cases and
packaging larger value-respecting clique and independent-set certificates.
`graphAppendVertexEarlierLabelEquation` and
`graphAppendVertexLastLabelEquation` expose those equalities at the natural
number labels used by graph adjacency. The generic
`graphAdjacencyTransportLeft` / `graphAdjacencyTransportRight` lemmas transport
edges across equal endpoint labels. `graphValueAppendEarlierLastEdge` and
`graphValueAppendLastEarlierEdge` check both mixed old/center adjacency
branches. `graphAppendEarlierIndicesDistinct` carries distinctness through two
earlier-index equations, and `graphValueAppendEarlierEarlierEdge` preserves an
old clique edge under appending. `graphValueAppendLastLastEdge` closes the
center/center case because two final indices cannot be distinct. Rust and C#
check these terms. `GraphAppendAdjacencyGoal` records the edge property for two
explicit index splits. `graphValueAppendEdgesEarlierFirst` and
`graphValueAppendEdgesLastFirst` prove the second-index cases after fixing the
first index as earlier or final. `graphValueAppendEdgesFromSplits` combines
those proofs and checks all four cases: old/old, old/center, center/old, and
center/center. Finally, `graphValueCliqueAppendFromCenterEdges` uses that
assembly to extend an existing clique when the new center is distinct from all
selected vertices and both directions of every center edge are supplied.
`graphValueCliqueAppendFromComponents` remains a lower-level packaging
constructor. `graphNeighborhoodCliqueToGraphClique` preserves a neighborhood
clique's selected vertices and injectivity while translating its pair edges to
the original graph. `graphNeighborhoodCliqueExtendCenter` then adds the center
vertex, using simplicity to rule out selecting the center twice and symmetry
to supply the reverse center edges. For the other branch,
`graphComplementAdjacency` treats non-edges as edges of the complement.
`graphValueIndependentAppendFromCenterNonedges` reuses the same four-case
append proof on that complement, and
`graphNonNeighborhoodIndependentExtendCenter` supplies its premises from the
non-neighbor membership facts and graph symmetry. Rust and C# check these terms
generated from the same source. The remaining Ramsey work is to prove the
recursive numerical bound and assemble both extensions into the general
theorem.

Finite predicate counting now has a checked starting point in
`finite/02-pigeonhole.mk`: `NatPredicate` and `NatPredicateDecision` encode a
decidable predicate on natural-number labels;
`natPredicatePrefixCountStep` makes its recursive count depend on an explicit
membership decision; `natPredicatePrefixCount` and
`natPredicatePrefixComplementCount` count the two classes below a bound; and
`natPredicatePrefixCountsPartition` proves that the two counts sum to the
prefix length. Rust and C# check the generated definitions and proof. This
establishes the arithmetic split, but it does not yet enumerate either class
as a finite vertex selection. The next prerequisite is that enumeration and
its restriction/injectivity facts so the graph induction can apply to each
class.

The graph library now defines `GraphValuePredicateSelection` for an injective
finite selection whose vertices satisfy a natural-number predicate.
`graphValuePredicateSelectionWeaken` proves that such a selection remains valid
when the available vertex range grows by one: each old selected label is
carried forward, injectivity is preserved, and predicate membership is
transported across the finite-index weakening. `graphValueSelectionAppendPredicate`
proves the predicate part of the complementary append case: when a new center
satisfies the predicate, it and every old chosen vertex do too.
`graphValuePredicateSelectionAppendLast` combines this fact with
`graphValueSelectionAppendInjective`: it lifts the old selection, appends the
new final label, proves it was not already selected, and packages the result
as a `GraphValuePredicateSelection`. This is the inductive “yes” case; the “no”
case uses weakening alone. With these pieces, the next theorem can build a
selection of exactly the predicate count and its complement count, bridging
`natPredicatePrefixCountsPartition` to the Ramsey neighborhood size split.
`graphValuePredicateSelectionPrefix` now carries out that recursion: for every
decidable predicate and every prefix bound, it constructs an injective
selection containing exactly as many labels as `natPredicatePrefixCount`.
Applying it to the complementary predicate gives the second class selection.
`graphValueSelectionCompose` now composes two finite vertex selections while
preserving value-respect, and `graphValueSelectionComposeInjective` proves the
composition remains injective when both maps are injective. These lemmas will
lift a clique or independent set found inside a selected class back to the
original graph. `graphValueCliqueMap` packages this composition for cliques,
given an explicit proof that the map preserves edges. The matching
`graphValueIndependentMap` theorem now transfers independent sets when the map
preserves non-edges. Both transfer theorems compose checked finite selections
and preserve injectivity. This supplies both alternatives needed when Ramsey
induction is applied inside a selected vertex class. The remaining bridge is
to verify the graph induced on that class. `graphSelectionTotalizeSuccessor`
extends any label to an index in a nonempty finite range by choosing the final
index when the label is too large, and
`graphSelectionTotalizeSuccessorValue` proves that in-range labels are
unchanged. `graphValueSelectionInducedAdjacency` now defines the relation
pulled back to a selected class, including an empty relation for the zero-size
case. Both kernels check these definitions and the label-preservation theorem.
`graphValueSelectionInducedVertexValue` proves that a selected vertex is
unchanged after totalization. `graphValueSelectionInducedAdjacencyValueSucc`
then proves edge agreement for a nonempty selected class, and
`graphValueSelectionInducedAdjacencyValue` proves it for every finite size by
induction, including the empty case. Rust and C# check all of these proofs.
`graphValueSelectionInducedSimple` proves that the induced graph is still
irreflexive and symmetric. `graphValueSelectionInducedMapsEdges` and
`graphValueSelectionInducedMapsNonedges` expose both directions needed for
the witness-transfer interface. `graphValueSelectionInducedCliqueMap` and
`graphValueSelectionInducedIndependentMap` now take clique or independent-set
witnesses found in the induced graph and map them back into the original
graph. Rust and C# check all these results. The remaining Ramsey work is to
use a finite adjacency decision to enumerate the neighbor and non-neighbor
classes. `GraphAdjacencyDecision` records an edge-or-nonedge answer for every
pair of valid vertices, and `graphValueSelectionInducedDecision` transfers
those answers to selected graphs. `GraphCenterNeighborPredicate` and
`graphCenterNeighborPredicateDecision` give a decidable predicate for a
chosen vertex's neighbors; `graphCenterNeighborPredicateValue` proves that
on valid labels it is exactly the original edge relation. Both kernels check
these declarations and proofs. `natPredicateAndDecision` combines two
pointwise decisions, and `GraphCenterNonNeighborPredicate` uses it to define
the vertices that are neither adjacent to the chosen center nor equal to it.
`graphCenterNonNeighborPredicateDecision` proves this class is decidable from
the graph's edge decisions and natural-number equality. Excluding the center is
important: it makes every selected vertex safe to add to an independent set.
The generic prefix selector can now enumerate both classes.
`GraphValuePredicateClique` and `GraphValuePredicateIndependentSet` package a
witness together with evidence that all its vertices came from a chosen class.
`graphValuePredicateSelectionInducedCliqueMap` and
`graphValuePredicateSelectionInducedIndependentMap` transfer recursive
witnesses back to the full graph while preserving that membership evidence.
This is the bridge from a recursive result on a selected class to the actual
neighbor or non-neighbor class in the original graph. `NatPredicatePartition3`
records an exclusive, exhaustive classification of each label into one of
three classes. The checked projections
`natPredicatePartition3PDecision`, `natPredicatePartition3QDecision`, and
`natPredicatePartition3RDecision` derive a yes/no decision for each class from
that classification, so each class can be counted with the existing finite
prefix counter. `NatCountTriple` stores three natural-number counts, and
`NatPredicatePartition3CountCertificate` builds those counts by following the
same one-of-three case for each label. Its proof carries the total at every
step; `natPredicatePartition3CountsTotal` exposes the checked result that the
three counts add up to the prefix length. The arithmetic helper
`addSuccRight` handles a count increase in the right-hand parts of that total.
`natPredicatePartition3CountStep` exposes the update as a function of one
explicit three-way choice, while `natPredicatePartition3CountStepTotal`
proves each choice increases the sum by one. Dependent elimination of that
shared choice proves the field updates agree with the ordinary predicate
counters. The step and prefix-count theorems for all three fields now check,
including `natPredicatePartition3FirstCountMatchesPrefix`,
`natPredicatePartition3SecondCountMatchesPrefix`, and
`natPredicatePartition3ThirdCountMatchesPrefix`. The theorem
`natPredicatePartition3PrefixCountsTotal` restates the certificate equation
using the three ordinary class counters. For Ramsey, `finiteRamseyBound` now
defines a recursive upper bound and `finiteRamseyBoundStep` checks its
two-variable recurrence. `graphCenterHasLargeSides` handles unequal neighbor
and non-neighbor thresholds; `graphValuePredicateSelectionRestrict` trims a
large class to the exact recursive size. `graphRamseyNeighborBranch` and
`graphRamseyNonedgeBranch` transfer the recursive clique or independent-set
result, extending it by the center when appropriate.
`graphRamseyCenterStep` now combines these branches with the finite counting
argument. `graphValueCliqueZero` and `graphValueIndependentZero` provide
value-respecting zero-size witnesses for the recursive induction base cases.
`graphValueRamseyZeroRow` handles the zero clique target for every independent
target size. `graphValueRamseySuccessorRow` performs the induction over the
independent target size for a successor clique target; its checked transport
uses the recursive bound equation and an explicit proof that adding two on the
left increments a natural number twice. `graphValueRamseyBound` carries out
the outer induction over clique sizes, and `finiteRamseyTheorem` supplies the
recursive bound as `N` and proves `FiniteRamseyStatement`. The graph input
includes explicit decisions for adjacency, matching the constructive finite
graph interface.

The Sperner encoding has begun in `finite/04-sperner.mk`: colors are `Fin 3`,
proper boundary labels are expressed through side incidences, and a finite
mesh skeleton records triangle corners and edge endpoints. Both Rust and C#
check these definitions. The marked edge test and count for one triangle are
also defined using explicit equality decisions. This is still the data and
counting layer. `SpernerEven` and `SpernerOdd` encode parity with
explicit witnesses, and `spernerParityCases` proves by induction that every
natural count has one of these forms. The new
`spernerEvenOddEquationImpossible` proves by induction that twice one natural
number cannot equal one plus twice another. `spernerEvenOddImpossible` uses it
to show the even and odd witnesses cannot both describe the same count.
`spernerFinTwoValueCases` now proves
from `finSuccSplit` and `finOneValue` that every index below two has value
zero or one. `spernerColorValueCases` lifts this result to the actual color
type and proves that every color is zero, one, or two. Rust and C# check both
lemmas in the shared generated source. The next local step is to use this
classification to prove the parity of the marked-edge count for an arbitrary
small triangle. `spernerMarkedEdge01Symmetric` now proves that swapping an
edge's endpoints preserves its marked status, which makes the count
independent of how each edge is oriented in the mesh data.
`spernerMarkedEdge01Distinct` proves that a marked edge has different colors
at its endpoints. It derives the contradiction from equality transitivity and
the checked fact that zero is not one. The count is now factored through
`spernerValuesMarkedEdgeCount`, a function of the three numeric corner colors;
`spernerValuesMarkedEdgeCountCongruence` proves that replacing those values by
equal numerals preserves the count. This creates a checked bridge from the
three-color cases to concrete edge-count calculations.
`spernerValuesMarkedEdgeCountCases` checks all 27 triples of values in
`{0,1,2}` and proves the local count is exactly 0, 1, or 2. The
`spernerTriangleMarkedEdgeCountCases` theorem applies that result to every
small triangle. This establishes that no small triangle contributes three
marked edges. `spernerValuesMarkedEdgeCountRotate` proves the local count is
unchanged by cyclically rotating the three corners.
`spernerValuesCountOneImpliesDistinct` then proves that a count of 1 forces
all three numeric corner values to be different, by ruling out each possible
repeated pair. `SpernerRainbow` is now defined directly as distinct numeric
colors at the three fixed corners. This avoids treating a function over
proof-carrying finite indices as if injectivity automatically meant distinct
corner values. `spernerTriangleCountOneImpliesDistinctValues` now concludes
directly that the triangle is rainbow. The reverse direction is checked too:
`spernerValuesDistinctImpliesCountOne` splits each corner value into 0, 1, or
2, uses distinctness to rule out repeated-color cases, and checks the six
remaining color orders. `spernerTriangleRainbowImpliesCountOne` applies that
result to any labeled triangle. Together, these lemmas show that a small
triangle is rainbow exactly when its marked-edge count is one. The new
`spernerNonRainbowTriangleMarkedCountEven` uses the 0/1/2 classification to
prove that every non-rainbow triangle contributes an even marked-edge count:
count zero contributes zero, count two contributes two, and count one would
force a rainbow. This is the local parity fact needed when summing over all
triangles. The new `spernerEvenAdd` and `spernerFiniteSumEven` prove that a
finite sum of even natural numbers remains even, with the arithmetic
rearrangement checked in the kernel. `SpernerTriangleMarkedCountAt` and
`SpernerTriangleMarkedCountSequence` define the count over in-range triangles,
using zero outside the finite range. The new
`spernerTriangleMarkedCountsEvenIfNoRainbow` and
`spernerNoRainbowImpliesTotalTriangleCountEven` prove that if every small
triangle is non-rainbow, the total number of triangle-side marked-edge
incidences is even. The sum still needs to be related to edge incidences so
interior edges pair off and the boundary contributes the odd count. Mesh
incidence consistency now has an explicit contract in
`SpernerTriangleEdgeConsistency`:
the three edge slots of each triangle must join its three corresponding corner
pairs, with endpoint order ignored. The contract compares finite-index values,
so its meaning does not depend on which bound witnesses were stored in the
indices. Global vertex labels are represented by natural-number functions,
then looked up at the numeric value of each bounded mesh vertex. This avoids
allowing a labeling to depend on proof evidence for the finite bound. The
`spernerVertexLabelsRespectValue` proves that equal finite vertex values receive
equal colors. `spernerEdgeMarkedIndicatorMatchesVertices` uses that fact to
show that a triangle side and its corresponding edge have the same marked
indicator, even when the edge endpoints are listed in reverse order. This
connects the local marked-edge count to the mesh's edge representation. The
`spernerEdgePairContributionEven` and its marked-edge specialization
`spernerMarkedEdgePairEven` show that two identical contributions are even.
`spernerSharedEdgeSidesHaveSameIndicator` then proves that any two triangle
sides matched to the endpoints of the same mesh edge have equal marked
indicators, accounting for either endpoint order. `spernerSharedEdgeSidesEven`
combines these results: two triangle sides incident to a shared edge contribute
an even total. The mesh still needs a checked incidence law showing that each
`SpernerMeshEdgeIncidenceLaw` now states the multiplicity contract: every
listed edge has exactly one or exactly two incident triangle sides, with
uniqueness excluding any additional side. `SpernerFiniteMesh` carries this
contract together with the vertex, edge, and endpoint systems. This classifies
edge multiplicity but does not identify the one-incidence edges with the
simplex boundary, or prove the boundary transition count and global parity
result. `spernerBoundarySideOppositeTwoUsesZeroOrOne` now derives one local
boundary consequence from the stated proper-labeling condition: vertices on
the side opposite color two can only have colors zero or one. It uses the
checked three-color classification and eliminates color two with the boundary
exclusion rule. This is groundwork for counting color transitions along that
side; it does not yet prove the transition count is odd or establish Sperner's
global conclusion. `spernerValueAvoidOneAndTwoIsZero` packages the small
three-color elimination used at corners. `spernerBoundaryCornerZeroHasColorZero`
then shows that a vertex on both sides opposite colors one and two is forced
to have color zero. This verifies the interaction of the two boundary
restrictions at that corner; the other corner cases, a boundary cycle, and the
global odd-transition argument still need to be formalized.
`spernerValueAvoidZeroAndTwoIsOne` and
`spernerValueAvoidZeroAndOneIsTwo` complete the remaining small color-case
eliminations. `spernerBoundaryCornerOneHasColorOne` and
`spernerBoundaryCornerTwoHasColorTwo` apply them to the proper-boundary rule.
Thus a vertex lying on the two sides that meet at each simplex corner is
forced to have that corner's color. These are local consequences of the
boundary incidence assumptions; they do not establish that an arbitrary mesh
has a boundary cycle with those incidences. With these lemmas, the side rules
now force the correct label at all three pairwise corner intersections. The
next step is to represent each outer side as a finite edge-and-vertex path and
prove the odd transition count along the path from its endpoint colors.
`SpernerBoundarySidePath` now defines such a path contract: it names the two
endpoint corners, supplies finite vertex and edge sequences, requires the
vertices to lie on the selected side, requires consecutive vertices to match
the listed edge endpoints, disallows repeated edges, and carries a checked
exactly-one-incidence certificate for every listed edge. These conditions
make an explicit side path available to a later parity proof; they are not
yet derived from the finite mesh's edge list. `SpernerBoundarySideEdge` now
states that both endpoints of an edge lie on a selected side, and
`SpernerBoundaryPathCoversSideEdges` adds a constructive coverage certificate:
every such edge with exactly one incident triangle side must have a position
in the path sequence and an equality identifying it with that listed edge.
`SpernerBoundarySidePath` now carries this certificate as data alongside the
path laws. This closes the path's edge-coverage contract, but does not yet
construct such a complete path from an arbitrary finite mesh, nor connect the
sum of triangle-side indicators to the edge-indexed sum. The new
`spernerBinaryTransitionStep` and `SpernerBinaryTransitionParity` fold an
explicit equality decision over successive labels.
The arithmetic lemmas `spernerEvenSuccessorOdd` and
`spernerOddSuccessorEven` now verify the two parity changes needed when a path
step is added to a numeric transition count: an even count becomes odd, and
an odd count becomes even. The path proof still tracks only a binary state;
the checked connection to a numeric sum of transition indicators remains to
be proved.
`spernerBinaryTransitionStepTracksNext` and
`spernerBinaryTransitionParityTracksLabel` prove by induction that, from
initial state zero, the fold state equals the current label at every prefix.
`spernerBinaryUnequalLabelsAlternate` proves that distinct binary labels are
exactly the two opposite-color cases. Together these establish the parity
state result `spernerBinaryPathTransitionParityIsOdd`: a binary path starting
at zero and ending at one finishes in state one, with every unequal edge
flipping that state. This is a checked parity-state argument, rather than a
separately defined numeric transition count. The new
`spernerBoundaryPathHasBinaryLabels` derives the pointwise binary condition
from proper labeling and the path's side-membership law, for every listed
path vertex. `spernerBoundaryPathCornerEndpointLabels` derives the first and
last path colors from the endpoint value equations and the two adjacent side
incidences at each corner. The combined theorem
`spernerBoundaryPathHasOddTransitionParity` now proves the side's parity state
directly from those binary-label and endpoint contracts. It still takes a
boundary path and its corner side incidences as inputs; these have not yet
been constructed from the mesh edge list. The new
`spernerBoundaryPathEdgeIndicatorMatchesVertices` proves, position by
position, that a listed boundary edge has the same marked status as the color
transition between the two consecutive vertices in the path. This aligns the
path and edge views locally. `SpernerTransitionIndicator` and
`SpernerTransitionCount` now define the ordinary natural-number count of label
changes along a path. `spernerTransitionIndicatorCases` checks that each edge
contributes exactly zero or one, `spernerTransitionCountStep` proves the
one-edge update equation, and `spernerTransitionCountAtMostLength` proves the
whole count cannot exceed the number of path edges. The lemmas
`spernerTransitionCountSameStep` and `spernerTransitionCountChangedStep` now
prove that equal labels leave the count unchanged and different labels add one.
Even and odd witness transport, and the zero-versus-one contradiction lemmas,
are also available for the endpoint induction. `SpernerCountParityMatchesLabel`
states the invariant: the current binary label determines whether the
accumulated numeric count is even or odd. `spernerCountParityAtZero` proves
its base case: the initial zero label has an even count of zero.
`spernerCountParitySameLabelStep`, `spernerCountParityUpLabelStep`, and
`spernerCountParityDownLabelStep` prove all three local cases of the invariant:
an equal label keeps the parity classification, while a zero-to-one or
one-to-zero change flips it. `spernerCountParityTracksBinaryLabel` composes
the three cases by induction for a natural-indexed binary label sequence, and
`spernerTransitionCountOddFromBinaryPath` proves that a path starting at zero
and ending at one has an odd numeric transition count. The finite-prefix
variant `spernerCountParityTracksBinaryPrefix` applies the same induction when
binary evidence is supplied only through the path length. The helper
`spernerBoundaryPathBinaryPrefix` converts the boundary path's finite-indexed
label facts into this prefix form, and `spernerBoundaryPathTransitionCountOdd`
proves the numeric boundary transition count is odd from the proper-labeling
and corner conditions. `spernerMarkedIndicatorEqualsTransitionForBinaryValues`
proves that for two binary labels, a marked edge contributes exactly when the
labels differ. `spernerBoundaryPathEdgeMatchesTransitionIndicator` combines
that local fact with the edge-endpoint law and finite-prefix labels at every
listed path edge. `spernerFiniteSumCongruence` sums pointwise-equal sequences, and
`spernerFiniteSumCongruenceBelowCount` needs equality only at indices below the
finite bound. `SpernerBoundaryPathMarkedEdgeSequence` records the marked-edge
indicator for each path position, and
`spernerBoundaryPathMarkedEdgeSumEqualsTransitionCount` proves that its finite
sum equals the numeric transition count, and
`spernerBoundaryPathMarkedEdgeSumOdd` transports the oddness to that sum. Thus
the boundary marked-edge total is now known to be odd. The three lemmas
`spernerTriangleFirstSideIndicatorMatchesMeshEdge`,
`spernerTriangleSecondSideIndicatorMatchesMeshEdge`, and
`spernerTriangleThirdSideIndicatorMatchesMeshEdge` use
`SpernerTriangleEdgeConsistency` to match each triangle-side indicator with
the corresponding edge-endpoint indicator, including the wraparound side from
corner two to corner zero. `spernerThreeTermSumCongruence` combines these
three local equalities, and `SpernerMeshTriangleEdgeMarkedCount` defines their
mesh-side sum. `spernerTriangleMarkedCountEqualsMeshEdgeCount` proves for each
triangle that its marked count equals the sum over its three mesh-edge slots.
`SpernerMeshTriangleMarkedCountAt` extends this edge-slot sum to the same
bounded-index representation used for triangle counts.
`spernerTriangleMarkedCountAtEqualsMeshSideCountAt` proves equality for an
explicit in-range/out-of-range decision. Both finite-sum sequences now apply
their count-at functions to the same explicit `leOrGt` decision, and
`spernerTotalTriangleCountEqualsTotalMeshSideCount` sums the pointwise equality
across all triangles. This proves equality between the all-triangle count and
the sum over all triangle-side mesh slots. The next step is to regroup those
side slots by edge and apply the one-versus-two incidence law. The supporting
arithmetic lemmas `spernerAddPairShuffle` and `spernerFiniteSumAdd` now prove,
inside the kernel, that finite sums preserve pointwise addition.
`SpernerFiniteSumZero` proves that summing zero entries gives zero, and
`spernerFiniteSumFubini` proves that a finite rectangular table has the same
total when summed by rows first or columns first. Both results are checked by
Rust and C# and provide the sum reordering machinery for the next incidence
step. `spernerFiniteSumAppend` splits a finite sum into a prefix and the
following interval, so an induction can isolate its selected index at a
prefix boundary. Rust and C# check this theorem too.
`spernerFiniteSumOnes` also proves that summing one for every entry
returns the number of entries, a useful base case for counting selected
incidences. `spernerIndicatorTrue` and `spernerIndicatorFalse` show that a
checked proof or refutation forces a decidable indicator to one or zero;
`spernerEqIndicatorTrue` and `spernerEqIndicatorFalse` specialize this to the
kernel's natural-number equality decider. These facts are checked in Rust and
C#. `spernerLtNotEqual` turns strict order into a checked refutation of
equality, and `spernerEqIndicatorRightCongruence` shows an equality indicator
does not change when its selected value is replaced by an equal value. These
support the finite-range induction. `spernerFiniteSumEqIndicatorInRange`
proves that when a selected value is in the finite range, its equality
indicators sum to exactly one. `spernerFiniteSumMulLeft` moves a fixed
contribution through a finite sum, and
`spernerFiniteSumWeightedEqIndicatorInRange` proves that weighting the
selected equality indicator by that contribution returns the contribution
exactly once. Rust, C#, and the full verification gate accept these theorems.
`SpernerMeshTriangleSideEndpointMarkedIndicator` defines the marked status
carried by a side's assigned mesh edge, and
`spernerMeshTriangleSideMarkedSumOverEdges` proves that summing this weighted
equality indicator over every edge recovers the side's mark. The companion
definitions `SpernerMeshTriangleSideEdgeContribution` and
`SpernerMeshTriangleEdgeContributionAt`, with
`spernerMeshTriangleEdgeContributionSum`, combine all three side positions:
for one triangle, summing its grouped side contributions over every edge gives
its marked-edge count. Rust and C# accept the proof.
`SpernerMeshTriangleSideMarkedCountAt` isolates one chosen side position, and
`spernerMeshTriangleMarkedCountAtIsThreeSideSum` proves that the three
positions add to the full triangle count. The sequence
`SpernerMeshTriangleSideMarkedCountSequence` and theorem
`spernerMeshSideTotalEqualsThreeSlotSums` now split the aggregate triangle-side
total into three separate finite sums, one per side position. The local
per-triangle side-to-edge count is proved. The rectangular table
`SpernerMeshTriangleEdgeContributionTableAt` and theorem
`spernerMeshTotalTriangleMarkedCountEqualsEdgeContributionTotal` now regroup
the complete aggregate by mesh edge, using the checked finite-sum row and
column interchange theorem. The remaining step is to use each edge's one-or-two
incidence certificate to show that interior-edge contributions are even while
boundary-edge contributions give the already-proved odd boundary count. The
general Sperner theorem is still not proved.

The next proof obligation is to make equality of finite indices usable by
dependent mesh functions. `eqTransportData` and `eqDependentCongruence` provide
generic checked transport and congruence for values whose types depend on an
index. `natEqualityProofsUnique` is now proved by encoding natural-number
equalities into a recursively defined code and decoding them back; this derives
uniqueness of Nat equality proofs without a proof-irrelevance rule. The whole
`Fin` equality is still open: `Fin` stores its bound proof in a Sigma pair, and
the current core has no Sigma eliminator or eta law to turn equality of the pair
components into equality of arbitrary pairs. The next foundation step is a
checked Sigma elimination/eta principle or a canonical finite-index encoding
with a proved connection to the current `Fin` representation.

The written core specification is [KERNEL_SPEC.md](KERNEL_SPEC.md). The
independent Lean development is under `metatheory/`; its build and axiom audit
are included in full verification. This provides substantial independent
metatheory evidence, while formal correspondence of the Lean judgments to
both executable kernels remains an open obligation.
