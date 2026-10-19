import MiniKernel.PortCorrespondence

/-!
An independent core-term model for the proposition aliases in the Rust and C#
surface elaborators. Arguments to these expansions are terms already resolved
at the indicated source scope; nondependent aliases lift their codomain when
they introduce the anonymous core binder used by the kernel encoding.
-/

namespace MiniKernel.PortCorrespondence

/-- `Prop.True` is encoded as the unique function from Empty to Empty. -/
def propTrueExpansion : RustTerm := .pi "_true" .empty .empty

/-- `Prop.False` is the core Empty proposition. -/
def propFalseExpansion : RustTerm := .empty

/-- A nondependent conjunction is a Sigma whose second proposition is
elaborated below the anonymous witness binder. -/
def propAndExpansion (left right : RustTerm) : RustTerm :=
  .sigma left (lift right 0 1)

/-- A nondependent implication is a Pi whose codomain is elaborated below
the anonymous function binder. -/
def propImpExpansion (domain codomain : RustTerm) : RustTerm :=
  .pi "_imp" domain (lift codomain 0 1)

/-- Equivalence is the pair of implications in the two directions. The
backward implication is itself lifted beneath the outer Sigma binder. -/
def propIffExpansion (left right : RustTerm) : RustTerm :=
  .sigma (propImpExpansion left right)
    (lift (propImpExpansion right left) 0 1)

/-- Disjunction uses the proof-relevant core sum. -/
def propOrExpansion (left right : RustTerm) : RustTerm := .sum left right

/-- Negation is implication into Empty. -/
def propNotExpansion (proposition : RustTerm) : RustTerm :=
  .pi "_not" proposition .empty

/-- Named universal quantification is dependent Pi. Its body is supplied at
the scope already extended with the named binder. -/
def propForallExpansion (name : String) (domain body : RustTerm) : RustTerm :=
  .pi name domain body

/-- Named existential quantification is dependent Sigma. Its body is supplied
at the scope already extended with the named binder. -/
def propExistsExpansion (domain body : RustTerm) : RustTerm := .sigma domain body

theorem propTrueExpansion_erases : erase propTrueExpansion =
    .pi .empty .empty := rfl

theorem propFalseExpansion_erases : erase propFalseExpansion = .empty := rfl

theorem propAndExpansion_erases (left right : RustTerm) :
    erase (propAndExpansion left right) =
      .sigma (erase left) (erase (lift right 0 1)) := rfl

theorem propImpExpansion_erases (domain codomain : RustTerm) :
    erase (propImpExpansion domain codomain) =
      .pi (erase domain) (erase (lift codomain 0 1)) := rfl

theorem propIffExpansion_erases (left right : RustTerm) :
    erase (propIffExpansion left right) =
      .sigma (erase (propImpExpansion left right))
        (erase (lift (propImpExpansion right left) 0 1)) := rfl

theorem propOrExpansion_erases (left right : RustTerm) :
    erase (propOrExpansion left right) = .sum (erase left) (erase right) := rfl

theorem propNotExpansion_erases (proposition : RustTerm) :
    erase (propNotExpansion proposition) = .pi (erase proposition) .empty := rfl

theorem propForallExpansion_erases (name : String) (domain body : RustTerm) :
    erase (propForallExpansion name domain body) =
      .pi (erase domain) (erase body) := rfl

theorem propExistsExpansion_erases (domain body : RustTerm) :
    erase (propExistsExpansion domain body) =
      .sigma (erase domain) (erase body) := rfl

/-- The nondependent aliases shift outer local indices under their generated
binders. This concrete theorem matches the Rust/C# binder-shift regression. -/
theorem propAnd_outerBound_shift :
    propAndExpansion (.bound 1) (.bound 1) =
      .sigma (.bound 1) (.bound 2) := by
  simp [propAndExpansion, lift, mapVars]

/-- The iff alias shifts its reverse implication under the outer Sigma binder
as well as shifting each implication codomain under its Pi binder. -/
theorem propIff_two_outerBounds_shift :
    propIffExpansion (.bound 1) (.bound 0) =
      .sigma (.pi "_imp" (.bound 1) (.bound 1))
        (.pi "_imp" (.bound 1) (.bound 3)) := by
  simp [propIffExpansion, propImpExpansion, lift, mapVars]

end MiniKernel.PortCorrespondence
