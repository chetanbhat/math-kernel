import MiniKernel.PortCorrespondence

/-!
An independent core-term model for the proposition aliases in the Rust and C#
surface elaborators. Arguments to these expansions are terms already resolved
at the indicated source scope; nondependent aliases lift their codomain when
they introduce the anonymous core binder used by the kernel encoding.
-/

namespace MiniKernel.PortCorrespondence

open MiniKernel.DependentPi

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

/-- The `split` proof form constructs the encoded dependent pair. -/
def proofAndSplitExpansion (left right proofLeft proofRight : RustTerm) : RustTerm :=
  .pair (propAndExpansion left right) proofLeft proofRight

/-- The `left` proof form constructs the existing Sum injection. -/
def proofOrLeftExpansion (left right proof : RustTerm) : RustTerm :=
  .inl (propOrExpansion left right) proof

/-- The `right` proof form constructs the existing Sum injection. -/
def proofOrRightExpansion (left right proof : RustTerm) : RustTerm :=
  .inr (propOrExpansion left right) proof

/-- The symmetry macro's dependent identity-elimination motive. -/
def proofSymmMotive (type right : RustTerm) : RustTerm :=
  .lam "_symm_target" type
    (.lam "_symm_eq"
      (.eq (lift type 0 1) (lift right 0 1) (.bound 0))
      (.eq (lift type 0 2) (.bound 1) (lift right 0 2)))

/-- Equality symmetry expands through the existing EqRec constructor. -/
def proofSymmExpansion (type left right proof : RustTerm) : RustTerm :=
  .eqRec type right (proofSymmMotive type right)
    (.refl type right) left proof

theorem proofSymmExpansion_erases (type left right proof : RustTerm) :
    erase (proofSymmExpansion type left right proof) =
      .eqRec (erase type) (erase right) (erase (proofSymmMotive type right))
        (.refl (erase type) (erase right)) (erase left) (erase proof) := rfl

/-- Equality symmetry is well typed whenever its motive and reflexive case
satisfy the existing EqRec premises. -/
theorem proofSymmExpansion_hasType
    {context : List CoreTerm} {type left right proof : RustTerm}
    {level motiveLevel : Nat}
    (htype : HasTypeSum context (erase type) (.sort level))
    (hright : HasTypeSum context (erase right) (erase type))
    (hmotive : HasTypeSum context (erase (proofSymmMotive type right))
      (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase right)) (.var 0))
          (.sort motiveLevel))))
    (hbase : HasTypeSum context (.refl (erase type) (erase right))
      (.app (.app (erase (proofSymmMotive type right)) (erase right))
        (.refl (erase type) (erase right))))
    (hleft : HasTypeSum context (erase left) (erase type))
    (hproof : HasTypeSum context (erase proof)
      (.eq (erase type) (erase right) (erase left))) :
    HasTypeSum context (erase (proofSymmExpansion type left right proof))
      (.app (.app (erase (proofSymmMotive type right)) (erase left)) (erase proof)) := by
  rw [proofSymmExpansion_erases]
  exact .eqRec htype hright hmotive hbase hleft hproof

/-- The transitivity macro's dependent motive eliminates the left equality
while retaining the right proof as a function argument. -/
def proofTransMotive (type left right : RustTerm) : RustTerm :=
  .lam "_trans_target" type
    (.lam "_trans_left"
      (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
      (.pi "_trans_right"
        (.eq (lift type 0 2) (.bound 1) (lift right 0 2))
        (.eq (lift type 0 3) (lift left 0 3) (lift right 0 3))))

/-- Equality transitivity expands through EqRec followed by application of the
retained right proof. -/
def proofTransExpansion
    (type left midpoint right proofLeft proofRight : RustTerm) : RustTerm :=
  .app
    (.eqRec type left (proofTransMotive type left right)
      (.lam "_trans_base" (.eq type left right) (.bound 0))
      midpoint proofLeft)
    proofRight

theorem proofTransExpansion_erases
    (type left midpoint right proofLeft proofRight : RustTerm) :
    erase (proofTransExpansion type left midpoint right proofLeft proofRight) =
      .app
        (.eqRec (erase type) (erase left) (erase (proofTransMotive type left right))
          (.lam (.eq (erase type) (erase left) (erase right)) (.var 0))
          (erase midpoint) (erase proofLeft))
        (erase proofRight) := rfl

/-- Applying the transitivity motive to the left equality proof exposes the
dependent function consumed by the right equality proof. -/
theorem proofTransMotive_application_conv
    (type left midpoint right proofLeft : RustTerm) :
    Conv
      (.app (.app (erase (proofTransMotive type left right)) (erase midpoint))
        (erase proofLeft))
      (.pi (.eq (erase type) (erase midpoint) (erase right))
        (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left))
          (MiniKernel.liftBy 1 0 (erase right)))) := by
  let motiveBody : RustTerm := .lam "_trans_left"
    (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
    (.pi "_trans_right"
      (.eq (lift type 0 2) (.bound 1) (lift right 0 2))
      (.eq (lift type 0 3) (lift left 0 3) (lift right 0 3)))
  let piBody : RustTerm := .pi "_trans_right"
    (.eq (lift type 0 2) (.bound 1) (lift right 0 2))
    (.eq (lift type 0 3) (lift left 0 3) (lift right 0 3))
  have hfirst : Conv
      (.app (.app (MiniKernel.Term.lam (erase type) (erase motiveBody)) (erase midpoint))
        (erase proofLeft))
      (.app (MiniKernel.substTop (erase midpoint) (erase motiveBody)) (erase proofLeft)) := by
    exact .step (.appFunction (.beta (erase type) (erase motiveBody) (erase midpoint)))
  have hsecond : Conv
      (.app (MiniKernel.substTop (erase midpoint) (erase motiveBody)) (erase proofLeft))
      (MiniKernel.substTop (erase proofLeft)
        (MiniKernel.substAt (erase midpoint) 1 (erase piBody))) := by
    change Conv
      (.app (MiniKernel.Term.lam
        (MiniKernel.substAt (erase midpoint) 0
          (erase (.eq (lift type 0 1) (lift left 0 1) (.bound 0))))
        (MiniKernel.substAt (erase midpoint) 1 (erase piBody)))
        (erase proofLeft)) _
    exact .step (.beta _ _ (erase proofLeft))
  have cancelLift (replacement term : CoreTerm) (depth : Nat) :
      MiniKernel.substAt replacement depth
        (MiniKernel.liftBy (depth + 1) 0 term) = MiniKernel.liftBy depth 0 term := by
    rw [← MiniKernel.liftBy_comp_after_lift 1 depth depth 0 term (Nat.le_refl _)]
    exact MiniKernel.substAt_liftBy_one_cancel replacement depth
      (MiniKernel.liftBy depth 0 term)
  have hnormalize : MiniKernel.substTop (erase proofLeft)
      (MiniKernel.substAt (erase midpoint) 1 (erase piBody)) =
      .pi (.eq (erase type) (erase midpoint) (erase right))
        (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left))
          (MiniKernel.liftBy 1 0 (erase right))) := by
    simp only [piBody, erase, erase_lift]
    change MiniKernel.Term.pi
      (MiniKernel.substAt (erase proofLeft) 0
        (MiniKernel.substAt (erase midpoint) 1
          (MiniKernel.Term.eq (MiniKernel.liftBy 2 0 (erase type))
            (.var 1) (MiniKernel.liftBy 2 0 (erase right)))))
      (MiniKernel.substAt (erase proofLeft) 1
        (MiniKernel.substAt (erase midpoint) 2
          (MiniKernel.Term.eq (MiniKernel.liftBy 3 0 (erase type))
            (MiniKernel.liftBy 3 0 (erase left))
            (MiniKernel.liftBy 3 0 (erase right))))) = _
    simp [MiniKernel.substAt, MiniKernel.liftBy, cancelLift,
      MiniKernel.substAt_liftBy_one_cancel, MiniKernel.liftBy_zero]
  have hsource : Conv
      (.app (.app (erase (proofTransMotive type left right)) (erase midpoint))
        (erase proofLeft))
      (.app (.app (MiniKernel.Term.lam (erase type) (erase motiveBody))
        (erase midpoint)) (erase proofLeft)) := by
    simp only [proofTransMotive, motiveBody, erase, erase_lift]
    exact .refl _
  rw [hnormalize] at hsecond
  exact hsource.trans (hfirst.trans hsecond)

/-- The EqRec stage of transitivity is typed by the existing eliminator rule. -/
theorem proofTransEqRec_hasType
    {context : List CoreTerm} {type left midpoint right proofLeft : RustTerm}
    {level motiveLevel : Nat}
    (htype : HasTypeSum context (erase type) (.sort level))
    (hleft : HasTypeSum context (erase left) (erase type))
    (hmotive : HasTypeSum context (erase (proofTransMotive type left right))
      (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0))
          (.sort motiveLevel))))
    (hbase : HasTypeSum context
      (.lam (.eq (erase type) (erase left) (erase right)) (.var 0))
      (.app (.app (erase (proofTransMotive type left right)) (erase left))
        (.refl (erase type) (erase left))))
    (hmidpoint : HasTypeSum context (erase midpoint) (erase type))
    (hproofLeft : HasTypeSum context (erase proofLeft)
      (.eq (erase type) (erase left) (erase midpoint))) :
    HasTypeSum context
      (erase (.eqRec type left (proofTransMotive type left right)
        (.lam "_trans_base" (.eq type left right) (.bound 0)) midpoint proofLeft))
      (.app (.app (erase (proofTransMotive type left right)) (erase midpoint))
        (erase proofLeft)) := by
  exact .eqRec htype hleft hmotive hbase hmidpoint hproofLeft

/-- The full transitivity expansion is typed by application once EqRec's
transported result is known to be the function consumed by the right proof. -/
theorem proofTransExpansion_hasType
    {context : List CoreTerm} {type left midpoint right proofLeft proofRight : RustTerm}
    {level motiveLevel : Nat}
    (hcontext : ContextScoped context)
    (htype : HasTypeSum context (erase type) (.sort level))
    (hleft : HasTypeSum context (erase left) (erase type))
    (hmotive : HasTypeSum context (erase (proofTransMotive type left right))
      (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0))
          (.sort motiveLevel))))
    (hbase : HasTypeSum context
      (.lam (.eq (erase type) (erase left) (erase right)) (.var 0))
      (.app (.app (erase (proofTransMotive type left right)) (erase left))
        (.refl (erase type) (erase left))))
    (hmidpoint : HasTypeSum context (erase midpoint) (erase type))
    (hproofLeft : HasTypeSum context (erase proofLeft)
      (.eq (erase type) (erase left) (erase midpoint)))
    (hproofRight : HasTypeSum context (erase proofRight)
      (.eq (erase type) (erase midpoint) (erase right))) :
    HasTypeSum context (erase (proofTransExpansion type left midpoint right proofLeft proofRight))
      (.eq (erase type) (erase left) (erase right)) := by
  have hrec := proofTransEqRec_hasType htype hleft hmotive hbase hmidpoint hproofLeft
  have hconversion : ScopedConv context.length
      (.app (.app (erase (proofTransMotive type left right)) (erase midpoint))
        (erase proofLeft))
      (.pi (.eq (erase type) (erase midpoint) (erase right))
        (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left))
          (MiniKernel.liftBy 1 0 (erase right)))) := by
    have htypeScope := (HasTypeSum.scoped htype hcontext).1
    have hmidpointScope := (HasTypeSum.scoped hmidpoint hcontext).1
    have hleftScope := (HasTypeSum.scoped hleft hcontext).1
    have hrightTypeScope := (HasTypeSum.scoped hproofRight hcontext).2
    simp only [MiniKernel.Scoped] at hrightTypeScope
    rcases hrightTypeScope with ⟨_, _, hrightScope⟩
    have hdomainScope : MiniKernel.Scoped context.length
        (.eq (erase type) (erase midpoint) (erase right)) := by
      simp [MiniKernel.Scoped, htypeScope, hmidpointScope, hrightScope]
    have hcodomainScope : MiniKernel.Scoped (context.length + 1)
        (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left))
          (MiniKernel.liftBy 1 0 (erase right))) := by
      simp only [MiniKernel.Scoped]
      exact ⟨MiniKernel.liftBy_preserves_scoped 1 context.length 0
          (erase type) htypeScope,
        MiniKernel.liftBy_preserves_scoped 1 context.length 0
          (erase left) hleftScope,
        MiniKernel.liftBy_preserves_scoped 1 context.length 0
          (erase right) hrightScope⟩
    have hpiScope : MiniKernel.Scoped context.length
        (.pi (.eq (erase type) (erase midpoint) (erase right))
          (.eq (MiniKernel.liftBy 1 0 (erase type))
            (MiniKernel.liftBy 1 0 (erase left))
            (MiniKernel.liftBy 1 0 (erase right)))) := by
      exact ⟨hdomainScope, hcodomainScope⟩
    exact ⟨proofTransMotive_application_conv type left midpoint right proofLeft,
      (HasTypeSum.scoped hrec hcontext).2, hpiScope⟩
  have hfunction := HasTypeSum.convert hrec hconversion
  have happ := HasTypeSum.app hfunction hproofRight
  have hresultType : MiniKernel.substTop (erase proofRight)
      (.eq (MiniKernel.liftBy 1 0 (erase type))
        (MiniKernel.liftBy 1 0 (erase left))
        (MiniKernel.liftBy 1 0 (erase right))) =
      .eq (erase type) (erase left) (erase right) := by
    change MiniKernel.Term.eq
      (MiniKernel.substAt (erase proofRight) 0
        (MiniKernel.liftBy 1 0 (erase type)))
      (MiniKernel.substAt (erase proofRight) 0
        (MiniKernel.liftBy 1 0 (erase left)))
      (MiniKernel.substAt (erase proofRight) 0
        (MiniKernel.liftBy 1 0 (erase right))) = _
    rw [MiniKernel.substAt_liftBy_one_cancel,
      MiniKernel.substAt_liftBy_one_cancel,
      MiniKernel.substAt_liftBy_one_cancel]
  simpa only [proofTransExpansion_erases, erase, hresultType] using happ

/-- Empty elimination elaborates directly to the existing EmptyRec rule. -/
def proofAbsurdExpansion (target proof : RustTerm) : RustTerm :=
  .emptyRec target proof

/-- Nat induction elaborates to a target lambda containing the core NatRec.
The motive, base, and step are lifted under the generated target binder. -/
def proofNatInductionExpansion (name : String) (motive base step : RustTerm) : RustTerm :=
  .lam name .natTy (.natRec
    (lift (.lam name .natTy motive) 0 1)
    (lift base 0 1) (lift step 0 1) (.bound 0))

theorem proofNatInductionExpansion_erases (name : String)
    (motive base step : RustTerm) :
    erase (proofNatInductionExpansion name motive base step) =
      .lam .natTy (.natRec
        (erase (lift (.lam name .natTy motive) 0 1))
        (erase (lift base 0 1)) (erase (lift step 0 1)) (.var 0)) := rfl

/-- The generated Nat-induction lambda is well typed when its lifted motive,
base, step, and target satisfy the existing NatRec rule. -/
theorem proofNatInductionExpansion_hasType
    {context : List CoreTerm} {name : String}
    {motive base step : RustTerm} {motiveLevel : Nat}
    (hnat : HasTypeSum context .natTy (.sort 1))
    (hmotive : HasTypeSum (.natTy :: context)
      (erase (lift (.lam name .natTy motive) 0 1))
      (.pi .natTy (.sort motiveLevel)))
    (hbase : HasTypeSum (.natTy :: context)
      (erase (lift base 0 1))
      (.app (erase (lift (.lam name .natTy motive) 0 1)) .zero))
    (hstep : HasTypeSum (.natTy :: context)
      (erase (lift step 0 1))
      (.pi .natTy
        (.pi (.app
          (MiniKernel.liftBy 1 0 (erase (lift (.lam name .natTy motive) 0 1)))
          (.var 0))
          (.app
            (MiniKernel.liftBy 2 0 (erase (lift (.lam name .natTy motive) 0 1)))
            (.succ (.var 1))))))
    (htarget : HasTypeSum (.natTy :: context) (.var 0) .natTy) :
    HasTypeSum context
      (erase (proofNatInductionExpansion name motive base step))
      (.pi .natTy
        (.app (erase (lift (.lam name .natTy motive) 0 1)) (.var 0))) := by
  rw [proofNatInductionExpansion_erases]
  exact .lam hnat (.natRec hmotive hbase hstep htarget)

/-- The Nat-cases successor step ignores the induction hypothesis and applies
the supplied successor-case function to the predecessor. -/
def proofNatCasesStep (name : String) (motive successorCase : RustTerm) : RustTerm :=
  .lam "_case" .natTy
    (.lam "_ignored_ih"
      (.app (lift (lift (.lam name .natTy motive) 0 1) 0 1) (.bound 0))
      (.app (lift successorCase 0 3) (.bound 1)))

/-- Nat cases use NatRec with a zero proof and the generated successor step. -/
def proofNatCasesExpansion (name : String) (motive zeroCase successorCase : RustTerm) : RustTerm :=
  .lam name .natTy (.natRec
    (lift (.lam name .natTy motive) 0 1)
    (lift zeroCase 0 1)
    (proofNatCasesStep name motive successorCase)
    (.bound 0))

theorem proofNatCasesStep_erases (name : String) (motive successorCase : RustTerm) :
    erase (proofNatCasesStep name motive successorCase) =
      .lam .natTy (.lam
        (.app
          (MiniKernel.liftBy 1 0
            (erase (lift (.lam name .natTy motive) 0 1)))
          (.var 0))
        (.app (erase (lift successorCase 0 3)) (.var 1))) := by
  simp only [proofNatCasesStep, erase]
  rw [erase_lift]

theorem proofNatCasesExpansion_erases (name : String)
    (motive zeroCase successorCase : RustTerm) :
    erase (proofNatCasesExpansion name motive zeroCase successorCase) =
      .lam .natTy (.natRec
        (erase (lift (.lam name .natTy motive) 0 1))
        (erase (lift zeroCase 0 1))
        (erase (proofNatCasesStep name motive successorCase)) (.var 0)) := rfl

/-- The generated Nat-cases expansion is well typed from the precise
NatRec-premise derivations for its motive, zero branch, ignored-IH step, and
target. The successor function's application is checked at the expected
motive result in the doubly extended step context. -/
theorem proofNatCasesExpansion_hasType
    {context : List CoreTerm} {name : String}
    {motive zeroCase successorCase : RustTerm} {motiveLevel : Nat}
    (hnat : HasTypeSum context .natTy (.sort 1))
    (hmotive : HasTypeSum (.natTy :: context)
      (erase (lift (.lam name .natTy motive) 0 1))
      (.pi .natTy (.sort motiveLevel)))
    (hzero : HasTypeSum (.natTy :: context)
      (erase (lift zeroCase 0 1))
      (.app (erase (lift (.lam name .natTy motive) 0 1)) .zero))
    (hihType : HasTypeSum (.natTy :: .natTy :: context)
      (.app
        (MiniKernel.liftBy 1 0
          (erase (lift (.lam name .natTy motive) 0 1)))
        (.var 0)) (.sort motiveLevel))
    (hsuccessorBody : HasTypeSum
      ((.app
        (MiniKernel.liftBy 1 0
          (erase (lift (.lam name .natTy motive) 0 1)))
        (.var 0)) :: .natTy :: .natTy :: context)
      (.app (erase (lift successorCase 0 3)) (.var 1))
      (.app
        (MiniKernel.liftBy 2 0
          (erase (lift (.lam name .natTy motive) 0 1)))
        (.succ (.var 1))))
    (htarget : HasTypeSum (.natTy :: context) (.var 0) .natTy) :
    HasTypeSum context
      (erase (proofNatCasesExpansion name motive zeroCase successorCase))
      (.pi .natTy
        (.app (erase (lift (.lam name .natTy motive) 0 1)) (.var 0))) := by
  rw [proofNatCasesExpansion_erases]
  have hstep : HasTypeSum (.natTy :: context)
      (erase (proofNatCasesStep name motive successorCase))
      (.pi .natTy
        (.pi
          (.app
            (MiniKernel.liftBy 1 0
              (erase (lift (.lam name .natTy motive) 0 1)))
            (.var 0))
          (.app
            (MiniKernel.liftBy 2 0
              (erase (lift (.lam name .natTy motive) 0 1)))
            (.succ (.var 1))))) := by
    rw [proofNatCasesStep_erases]
    exact .lam (.base (.exact (.natTy (.natTy :: context))))
      (.lam hihType hsuccessorBody)
  exact .lam hnat (.natRec hmotive hzero hstep htarget)

/-- Sum cases introduce the target binder and lift all generated body terms
under it before applying the core dependent SumRec eliminator. -/
def proofSumCasesExpansion (name : String) (domain motive left right : RustTerm) : RustTerm :=
  .lam name domain (.sumRec (lift (.lam name domain motive) 0 1)
    (lift left 0 1) (lift right 0 1) (.bound 0))

theorem proofAndSplitExpansion_erases (left right proofLeft proofRight : RustTerm) :
    erase (proofAndSplitExpansion left right proofLeft proofRight) =
      .pair (erase (propAndExpansion left right)) (erase proofLeft) (erase proofRight) := rfl

theorem proofOrLeftExpansion_erases (left right proof : RustTerm) :
    erase (proofOrLeftExpansion left right proof) =
      .inl (erase (propOrExpansion left right)) (erase proof) := rfl

theorem proofOrRightExpansion_erases (left right proof : RustTerm) :
    erase (proofOrRightExpansion left right proof) =
      .inr (erase (propOrExpansion left right)) (erase proof) := rfl

theorem proofAbsurdExpansion_erases (target proof : RustTerm) :
    erase (proofAbsurdExpansion target proof) = .emptyRec (erase target) (erase proof) := rfl

theorem proofSumCasesExpansion_erases (name : String) (domain motive left right : RustTerm) :
    erase (proofSumCasesExpansion name domain motive left right) =
      .lam (erase domain) (.sumRec
        (erase (lift (.lam name domain motive) 0 1))
        (erase (lift left 0 1)) (erase (lift right 0 1)) (.var 0)) := rfl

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

/-- A generated conjunction pair is well typed when both proposition proofs
are available. The second component uses substitution to cancel the alias's
anonymous-binder lift. -/
theorem proofAndSplitExpansion_hasType {context : List CoreTerm}
    {left right proofLeft proofRight : RustTerm}
    (hcontext : ContextOKSum context)
    (hleft : HasTypeSum context (erase left) (.sort 0))
    (hright : HasTypeSum context (erase right) (.sort 0))
    (hproofLeft : HasTypeSum context (erase proofLeft) (erase left))
    (hproofRight : HasTypeSum context (erase proofRight) (erase right)) :
    HasTypeSum context
      (erase (proofAndSplitExpansion left right proofLeft proofRight))
      (erase (propAndExpansion left right)) := by
  rw [proofAndSplitExpansion_erases, propAndExpansion_erases, erase_lift]
  have hbodyContext : ContextOKSum (erase left :: context) :=
    .extend hcontext hleft
  have hright' : HasTypeSum (erase left :: context)
      (MiniKernel.liftBy 1 0 (erase right)) (.sort 0) := by
    simpa [insertContextAt, MiniKernel.liftBy] using
      (HasTypeSum.weaken_insert (cutoff := 0) hcontext (Nat.zero_le _)
        (by simpa [insertContextAt] using hbodyContext) hright)
  apply HasTypeSum.pair hleft hright' hproofLeft
  rw [_root_.MiniKernel.substTop_liftBy_succ]
  rw [_root_.MiniKernel.liftBy_zero]
  exact hproofRight

/-- Existential introduction uses the expected dependent Sigma annotation. -/
def proofExistsExpansion (domain body witness proof : RustTerm) : RustTerm :=
  .pair (propExistsExpansion domain body) witness proof

theorem proofExistsExpansion_erases (domain body witness proof : RustTerm) :
    erase (proofExistsExpansion domain body witness proof) =
      .pair (erase (propExistsExpansion domain body)) (erase witness) (erase proof) := rfl

/-- A generated existential pair is well typed when its witness inhabits the
domain and its proof inhabits the codomain instantiated at that witness. -/
theorem proofExistsExpansion_hasType {context : List CoreTerm}
    {domain body witness proof : RustTerm} {domainLevel bodyLevel : Nat}
    (hdomain : HasTypeSum context (erase domain) (.sort domainLevel))
    (hbody : HasTypeSum (erase domain :: context) (erase body) (.sort bodyLevel))
    (hwitness : HasTypeSum context (erase witness) (erase domain))
    (hproof : HasTypeSum context (erase proof)
      (_root_.MiniKernel.substTop (erase witness) (erase body))) :
    HasTypeSum context (erase (proofExistsExpansion domain body witness proof))
      (erase (propExistsExpansion domain body)) := by
  rw [proofExistsExpansion_erases, propExistsExpansion_erases]
  exact .pair hdomain hbody hwitness hproof

/-- The left disjunction introduction has the encoded Sum type. -/
theorem proofOrLeftExpansion_hasType {context : List CoreTerm}
    {left right proof : RustTerm} {leftLevel rightLevel : Nat}
    (hleft : HasTypeSum context (erase left) (.sort leftLevel))
    (hright : HasTypeSum context (erase right) (.sort rightLevel))
    (hproof : HasTypeSum context (erase proof) (erase left)) :
    HasTypeSum context (erase (proofOrLeftExpansion left right proof))
      (.sum (erase left) (erase right)) := by
  rw [proofOrLeftExpansion_erases, propOrExpansion_erases]
  exact .inl hleft hright hproof

/-- The right disjunction introduction has the encoded Sum type. -/
theorem proofOrRightExpansion_hasType {context : List CoreTerm}
    {left right proof : RustTerm} {leftLevel rightLevel : Nat}
    (hleft : HasTypeSum context (erase left) (.sort leftLevel))
    (hright : HasTypeSum context (erase right) (.sort rightLevel))
    (hproof : HasTypeSum context (erase proof) (erase right)) :
    HasTypeSum context (erase (proofOrRightExpansion left right proof))
      (.sum (erase left) (erase right)) := by
  rw [proofOrRightExpansion_erases, propOrExpansion_erases]
  exact .inr hleft hright hproof

/-- Empty elimination at a generated expected type is sound in the modeled
conversion-closed typing judgment. -/
theorem proofAbsurdExpansion_hasType {context : List CoreTerm}
    {target proof : RustTerm} {level : Nat}
    (htarget : HasTypeSum context (erase target) (.sort level))
    (hproof : HasTypeSum context (erase proof) .empty) :
    HasTypeSum context (erase (proofAbsurdExpansion target proof)) (erase target) := by
  rw [proofAbsurdExpansion_erases]
  exact .emptyRec htarget hproof

/-- The Sum-cases macro's generated lambda and SumRec are well typed when
the motive, both shifted branch functions, and target carry the recursor's
required derivations in the target-extended context. -/
theorem proofSumCasesExpansion_hasType
    {context : List CoreTerm} {name : String}
    {leftDomain rightDomain motive leftCase rightCase : RustTerm}
    {leftLevel rightLevel motiveLevel : Nat}
    (hdomain : HasTypeSum context
      (erase (.sum leftDomain rightDomain)) (.sort (max leftLevel rightLevel)))
    (hleftDomain : HasTypeSum (erase (.sum leftDomain rightDomain) :: context)
      (MiniKernel.liftBy 1 0 (erase leftDomain)) (.sort leftLevel))
    (hrightDomain : HasTypeSum (erase (.sum leftDomain rightDomain) :: context)
      (MiniKernel.liftBy 1 0 (erase rightDomain)) (.sort rightLevel))
    (hmotive : HasTypeSum (erase (.sum leftDomain rightDomain) :: context)
      (erase (lift (.lam name (.sum leftDomain rightDomain) motive) 0 1))
      (.pi (MiniKernel.liftBy 1 0 (erase (.sum leftDomain rightDomain)))
        (.sort motiveLevel)))
    (hleftCase : HasTypeSum (erase (.sum leftDomain rightDomain) :: context)
      (erase (lift leftCase 0 1))
      (.pi (MiniKernel.liftBy 1 0 (erase leftDomain))
        (.app
          (MiniKernel.liftBy 1 0
            (erase (lift (.lam name (.sum leftDomain rightDomain) motive) 0 1)))
          (.inl
            (MiniKernel.liftBy 1 0
              (MiniKernel.liftBy 1 0 (erase (.sum leftDomain rightDomain))))
            (.var 0)))))
    (hrightCase : HasTypeSum (erase (.sum leftDomain rightDomain) :: context)
      (erase (lift rightCase 0 1))
      (.pi (MiniKernel.liftBy 1 0 (erase rightDomain))
        (.app
          (MiniKernel.liftBy 1 0
            (erase (lift (.lam name (.sum leftDomain rightDomain) motive) 0 1)))
          (.inr
            (MiniKernel.liftBy 1 0
              (MiniKernel.liftBy 1 0 (erase (.sum leftDomain rightDomain))))
            (.var 0)))))
    (htarget : HasTypeSum (erase (.sum leftDomain rightDomain) :: context)
      (.var 0) (MiniKernel.liftBy 1 0 (erase (.sum leftDomain rightDomain)))) :
    HasTypeSum context
      (erase (proofSumCasesExpansion name (.sum leftDomain rightDomain)
        motive leftCase rightCase))
      (.pi (erase (.sum leftDomain rightDomain))
        (.app (erase (lift (.lam name (.sum leftDomain rightDomain) motive) 0 1))
          (.var 0))) := by
  rw [proofSumCasesExpansion_erases]
  exact .lam hdomain (.sumRec hleftDomain hrightDomain hmotive hleftCase hrightCase htarget)

/-- The `Prop.True` expansion is a proposition in every context. -/
theorem propTrueExpansion_isProp (context : List CoreTerm) :
    HasTypeSum context (erase propTrueExpansion) (.sort 0) := by
  change HasTypeSum context (.pi .empty .empty) (.sort 0)
  have hdomain : HasTypeSum context .empty (.sort 0) := .empty context
  have hbody : HasTypeSum (.empty :: context) .empty (.sort 0) := .empty (.empty :: context)
  simpa [MiniKernel.DependentPi.piLevel] using HasTypeSum.pi hdomain hbody

/-- `Prop.False` is the core proposition Empty. -/
theorem propFalseExpansion_isProp (context : List CoreTerm) :
    HasTypeSum context (erase propFalseExpansion) (.sort 0) := by
  exact .empty context

/-- If both inputs are propositions, their dependent-pair conjunction is a
proposition. The weakening premise accounts for the anonymous witness binder. -/
theorem propAndExpansion_isProp {context : RustContext}
    (hcontext : ContextOKSum (context.map erase))
    {left right : RustTerm}
    (hleft : HasTypeSum (context.map erase) (erase left) (.sort 0))
    (hright : HasTypeSum (context.map erase) (erase right) (.sort 0)) :
    HasTypeSum (context.map erase) (erase (propAndExpansion left right)) (.sort 0) := by
  change HasTypeSum (context.map erase)
    (.sigma (erase left) (erase (lift right 0 1))) (.sort 0)
  rw [erase_lift]
  have hbodyContext : ContextOKSum (erase left :: context.map erase) :=
    .extend hcontext hleft
  have hright' : HasTypeSum (erase left :: context.map erase)
      (MiniKernel.liftBy 1 0 (erase right)) (.sort 0) := by
    simpa [insertContextAt, MiniKernel.liftBy] using
      (HasTypeSum.weaken_insert (cutoff := 0) hcontext (Nat.zero_le _)
        (by simpa [insertContextAt] using hbodyContext) hright)
  have hresult := HasTypeSum.sigma hleft hright'
  simpa [MiniKernel.DependentPi.sigmaLevel] using hresult

/-- If both inputs are propositions, their nondependent implication is a
proposition. Its codomain is weakened under the generated Pi binder. -/
theorem propImpExpansion_isProp {context : RustContext}
    (hcontext : ContextOKSum (context.map erase))
    {domain codomain : RustTerm}
    (hdomain : HasTypeSum (context.map erase) (erase domain) (.sort 0))
    (hcodomain : HasTypeSum (context.map erase) (erase codomain) (.sort 0)) :
    HasTypeSum (context.map erase) (erase (propImpExpansion domain codomain)) (.sort 0) := by
  change HasTypeSum (context.map erase)
    (.pi (erase domain) (erase (lift codomain 0 1))) (.sort 0)
  rw [erase_lift]
  have hbodyContext : ContextOKSum (erase domain :: context.map erase) :=
    .extend hcontext hdomain
  have hcodomain' : HasTypeSum (erase domain :: context.map erase)
      (MiniKernel.liftBy 1 0 (erase codomain)) (.sort 0) := by
    simpa [insertContextAt, MiniKernel.liftBy] using
      (HasTypeSum.weaken_insert (cutoff := 0) hcontext (Nat.zero_le _)
        (by simpa [insertContextAt] using hbodyContext) hcodomain)
  have hresult := HasTypeSum.pi hdomain hcodomain'
  simpa [MiniKernel.DependentPi.piLevel] using hresult

/-- Equivalence of propositions is the dependent pair of two propositions;
the reverse implication is weakened beneath the outer Sigma binder. -/
theorem propIffExpansion_isProp {context : RustContext}
    (hcontext : ContextOKSum (context.map erase))
    {left right : RustTerm}
    (hleft : HasTypeSum (context.map erase) (erase left) (.sort 0))
    (hright : HasTypeSum (context.map erase) (erase right) (.sort 0)) :
    HasTypeSum (context.map erase) (erase (propIffExpansion left right)) (.sort 0) := by
  have hforward := propImpExpansion_isProp hcontext hleft hright
  have hbackward := propImpExpansion_isProp hcontext hright hleft
  change HasTypeSum (context.map erase)
    (.sigma (erase (propImpExpansion left right))
      (erase (lift (propImpExpansion right left) 0 1))) (.sort 0)
  rw [erase_lift]
  have hbodyContext :
      ContextOKSum (erase (propImpExpansion left right) :: context.map erase) :=
    .extend hcontext hforward
  have hbackward' : HasTypeSum
      (erase (propImpExpansion left right) :: context.map erase)
      (MiniKernel.liftBy 1 0 (erase (propImpExpansion right left))) (.sort 0) := by
    simpa [insertContextAt, MiniKernel.liftBy] using
      (HasTypeSum.weaken_insert (cutoff := 0) hcontext (Nat.zero_le _)
        (by simpa [insertContextAt] using hbodyContext) hbackward)
  have hresult := HasTypeSum.sigma hforward hbackward'
  simpa [MiniKernel.DependentPi.sigmaLevel] using hresult

/-- Disjunction of two propositions is a proposition under the core's
proof-relevant sum rule. -/
theorem propOrExpansion_isProp {context : RustContext}
    {left right : RustTerm}
    (hleft : HasTypeSum (context.map erase) (erase left) (.sort 0))
    (hright : HasTypeSum (context.map erase) (erase right) (.sort 0)) :
    HasTypeSum (context.map erase) (erase (propOrExpansion left right)) (.sort 0) := by
  change HasTypeSum (context.map erase) (.sum (erase left) (erase right)) (.sort 0)
  simpa using HasTypeSum.sum hleft hright

/-- Negating a proposition with implication into Empty remains a proposition. -/
theorem propNotExpansion_isProp {context : RustContext}
    {proposition : RustTerm}
    (hproposition : HasTypeSum (context.map erase) (erase proposition) (.sort 0)) :
    HasTypeSum (context.map erase) (erase (propNotExpansion proposition)) (.sort 0) := by
  change HasTypeSum (context.map erase)
    (.pi (erase proposition) .empty) (.sort 0)
  have hempty : HasTypeSum (erase proposition :: context.map erase) .empty (.sort 0) :=
    .empty (erase proposition :: context.map erase)
  simpa [MiniKernel.DependentPi.piLevel] using HasTypeSum.pi hproposition hempty

/-- Universal aliases are propositions when the domain is a type and the
body is a proposition in the extended context; Pi is impredicative at Prop. -/
theorem propForallExpansion_isProp {context : RustContext}
    {name : String} {domain body : RustTerm} {domainLevel : Nat}
    (hdomain : HasTypeSum (context.map erase) (erase domain) (.sort domainLevel))
    (hbody : HasTypeSum (erase domain :: context.map erase) (erase body) (.sort 0)) :
    HasTypeSum (context.map erase)
      (erase (propForallExpansion name domain body)) (.sort 0) := by
  change HasTypeSum (context.map erase)
    (.pi (erase domain) (erase body)) (.sort 0)
  simpa [MiniKernel.DependentPi.piLevel] using HasTypeSum.pi hdomain hbody

/-- Existential aliases are propositions when both their domain and body are
propositions in the appropriate contexts. -/
theorem propExistsExpansion_isProp {context : RustContext}
    {domain body : RustTerm}
    (hdomain : HasTypeSum (context.map erase) (erase domain) (.sort 0))
    (hbody : HasTypeSum (erase domain :: context.map erase) (erase body) (.sort 0)) :
    HasTypeSum (context.map erase)
      (erase (propExistsExpansion domain body)) (.sort 0) := by
  change HasTypeSum (context.map erase)
    (.sigma (erase domain) (erase body)) (.sort 0)
  simpa [MiniKernel.DependentPi.sigmaLevel] using HasTypeSum.sigma hdomain hbody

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
