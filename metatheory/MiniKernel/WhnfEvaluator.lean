import MiniKernel.PortCorrespondence

/-!
A total, fuel-threading Lean model of the executable weak-head evaluator.
The function is introduced separately from the correspondence model so its
termination argument and exact fuel accounting can be audited independently.
-/

namespace MiniKernel.PortCorrespondence

structure WhnfFuelResult (fuel : Nat) where
  term : RustTerm
  remaining : Fin (fuel + 1)

namespace WhnfFuelResult

def mapTerm {fuel : Nat} (result : WhnfFuelResult fuel)
    (transform : RustTerm → RustTerm) : WhnfFuelResult fuel :=
  ⟨transform result.term, result.remaining⟩

def weakenTo (fuel targetFuel : Nat) (result : WhnfFuelResult fuel)
    (hbound : fuel ≤ targetFuel) : WhnfFuelResult targetFuel :=
  ⟨result.term, ⟨result.remaining.val, by omega⟩⟩

end WhnfFuelResult

/-- Terms that WHNF returns unchanged without a runtime lookup or demanded
recursive call. `Succ` and constructors intentionally leave their fields
untouched, matching the executable evaluator's weak-head behavior. -/
inductive RustWhnfValue : RustTerm → Prop where
  | sort (level : Nat) : RustWhnfValue (.sort level)
  | lam (name : String) (domain body : RustTerm) :
      RustWhnfValue (.lam name domain body)
  | pi (name : String) (domain codomain : RustTerm) :
      RustWhnfValue (.pi name domain codomain)
  | natTy : RustWhnfValue .natTy
  | zero : RustWhnfValue .zero
  | succ (predecessor : RustTerm) : RustWhnfValue (.succ predecessor)
  | natLit (number : Nat) : RustWhnfValue (.natLit number)
  | eq (type left right : RustTerm) : RustWhnfValue (.eq type left right)
  | refl (type value : RustTerm) : RustWhnfValue (.refl type value)
  | empty : RustWhnfValue .empty
  | unit : RustWhnfValue .unit
  | star : RustWhnfValue .star
  | sigma (first second : RustTerm) : RustWhnfValue (.sigma first second)
  | pair (type first second : RustTerm) :
      RustWhnfValue (.pair type first second)
  | sum (left right : RustTerm) : RustWhnfValue (.sum left right)
  | inl (right value : RustTerm) : RustWhnfValue (.inl right value)
  | inr (left value : RustTerm) : RustWhnfValue (.inr left value)

/-- Lean terms returned as WHNF by the same evaluator fragment. -/
inductive LeanWhnfValue : MiniKernel.Term → Prop where
  | sort (level : Nat) : LeanWhnfValue (.sort level)
  | lam (domain body : MiniKernel.Term) : LeanWhnfValue (.lam domain body)
  | pi (domain codomain : MiniKernel.Term) : LeanWhnfValue (.pi domain codomain)
  | natTy : LeanWhnfValue .natTy
  | zero : LeanWhnfValue .zero
  | succ (predecessor : MiniKernel.Term) : LeanWhnfValue (.succ predecessor)
  | natLit (number : Nat) : LeanWhnfValue (.natLit number)
  | eq (type left right : MiniKernel.Term) : LeanWhnfValue (.eq type left right)
  | refl (type value : MiniKernel.Term) : LeanWhnfValue (.refl type value)
  | empty : LeanWhnfValue .empty
  | unit : LeanWhnfValue .unit
  | star : LeanWhnfValue .star
  | sigma (first second : MiniKernel.Term) : LeanWhnfValue (.sigma first second)
  | pair (type first second : MiniKernel.Term) :
      LeanWhnfValue (.pair type first second)
  | sum (left right : MiniKernel.Term) : LeanWhnfValue (.sum left right)
  | inl (right value : MiniKernel.Term) : LeanWhnfValue (.inl right value)
  | inr (left value : MiniKernel.Term) : LeanWhnfValue (.inr left value)

theorem LeanWhnfValue.substAt {term : MiniKernel.Term} (hvalue : LeanWhnfValue term)
    (replacement : MiniKernel.Term) (cutoff : Nat) :
    LeanWhnfValue (MiniKernel.substAt replacement cutoff term) := by
  cases hvalue <;> simp only [MiniKernel.substAt] <;> constructor

/-- Runtime-shaped Lean values are terminal in the evaluator-faithful
runtime relation, including successors whose predecessor is not a value. -/
theorem LeanWhnfValue.noRuntimeWhnfEvalStep {environment : LeanEnvironment}
    {term target : MiniKernel.Term} (hvalue : LeanWhnfValue term) :
    ¬ LeanRuntimeWhnfEvalStep environment term target := by
  intro hstep
  cases hstep with
  | environment henv =>
      cases henv with
      | root hroot =>
          cases hroot with
          | core hcore => cases hvalue <;> cases hcore
          | delta _ _ _ => cases hvalue
      | appFunction _ => cases hvalue
      | natRecTarget _ => cases hvalue
      | eqRecTarget _ => cases hvalue
      | fstTarget _ => cases hvalue
      | sndTarget _ => cases hvalue
      | sumRecTarget _ => cases hvalue
      | sigmaRecTarget _ => cases hvalue
      | unitRecTarget _ => cases hvalue
      | emptyRecProof _ => cases hvalue
  | contextValue hcontext => cases hvalue <;> cases hcontext
  | appFunction _ => cases hvalue
  | natRecTarget _ => cases hvalue
  | eqRecTarget _ => cases hvalue
  | fstTarget _ => cases hvalue
  | sndTarget _ => cases hvalue
  | sumRecTarget _ => cases hvalue
  | sigmaRecTarget _ => cases hvalue
  | unitRecTarget _ => cases hvalue
  | emptyRecProof _ => cases hvalue

/-- Forgetting the lookup index embeds the exact evaluator relation into the
older context-free relation used by existing closed-value theorems. -/
theorem LeanRuntimeWhnfEvalStepIn.toRuntimeWhnfEvalStep
    {context : RustRuntimeContext} {environment : LeanEnvironment}
    {source target : MiniKernel.Term}
    (h : LeanRuntimeWhnfEvalStepIn context environment source target) :
    LeanRuntimeWhnfEvalStep environment source target := by
  induction h with
  | environment henv => exact .environment henv
  | contextValue hcontext =>
      cases hcontext with
      | value index stored _ => exact .contextValue (.value index (erase stored))
  | appFunction _ ih => exact .appFunction ih
  | natRecTarget _ ih => exact .natRecTarget ih
  | eqRecTarget _ ih => exact .eqRecTarget ih
  | fstTarget _ ih => exact .fstTarget ih
  | sndTarget _ ih => exact .sndTarget ih
  | sumRecTarget _ ih => exact .sumRecTarget ih
  | sigmaRecTarget _ ih => exact .sigmaRecTarget ih
  | unitRecTarget _ ih => exact .unitRecTarget ih
  | emptyRecProof _ ih => exact .emptyRecProof ih

/-- Lean WHNF values are also terminal in the exact context-indexed
evaluator relation. -/
theorem LeanWhnfValue.noRuntimeWhnfEvalStepIn
    {context : RustRuntimeContext} {environment : LeanEnvironment}
    {term target : MiniKernel.Term} (hvalue : LeanWhnfValue term) :
    ¬ LeanRuntimeWhnfEvalStepIn context environment term target := by
  intro hstep
  exact hvalue.noRuntimeWhnfEvalStep hstep.toRuntimeWhnfEvalStep

theorem instantiateRuntimeTermAux_preserves_LeanWhnfValue
    (context : RustRuntimeContext) (cutoff : Nat) {term : MiniKernel.Term}
    (hvalue : LeanWhnfValue term) :
    LeanWhnfValue (instantiateRuntimeTermAux context cutoff term) := by
  induction context generalizing cutoff term with
  | nil => simpa [instantiateRuntimeTermAux] using hvalue
  | cons entry older ih =>
      cases hentry : entry.value with
      | none =>
          simpa [instantiateRuntimeTermAux, hentry] using ih (cutoff + 1) hvalue
      | some value =>
          simpa [instantiateRuntimeTermAux, hentry] using
            ih cutoff (hvalue.substAt (erase value) cutoff)

theorem RustWhnfValue.erase_isLeanWhnfValue {term : RustTerm}
    (hvalue : RustWhnfValue term) : LeanWhnfValue (erase term) := by
  cases hvalue <;> simp only [erase] <;> constructor

theorem RustWhnfValue.instantiation_isLeanWhnfValue
    {context : RustRuntimeContext} {term : RustTerm}
    (hvalue : RustWhnfValue term) :
    LeanWhnfValue (instantiateRuntimeTerm context (erase term)) := by
  simpa [instantiateRuntimeTerm] using
    instantiateRuntimeTermAux_preserves_LeanWhnfValue context 0 hvalue.erase_isLeanWhnfValue

/-- An instantiated Rust WHNF value is terminal under every recursive
environment/runtime evaluation position in the narrow Lean relation. -/
theorem RustWhnfValue.instantiation_isLeanEvalTerminal
    (context : RustRuntimeContext) {environment : LeanEnvironment}
    {term : RustTerm} (hvalue : RustWhnfValue term) :
    LeanWhnfValue (instantiateRuntimeTerm context (erase term)) ∧
      ∀ target, ¬ LeanRuntimeWhnfEvalStep
        environment
        (instantiateRuntimeTerm context (erase term)) target := by
  have hlean := hvalue.instantiation_isLeanWhnfValue (context := context)
  refine ⟨hlean, ?_⟩
  intro target hstep
  exact hlean.noRuntimeWhnfEvalStep hstep

/-- A Rust WHNF value erased without local instantiation is terminal in the
exact context-indexed Lean relation for every runtime context. -/
theorem RustWhnfValue.erase_isExactEvalTerminal
    {context : RustRuntimeContext} {environment : LeanEnvironment}
    {term : RustTerm} (hvalue : RustWhnfValue term) :
    ∀ target, ¬ LeanRuntimeWhnfEvalStepIn context environment (erase term) target := by
  intro target hstep
  exact hvalue.erase_isLeanWhnfValue.noRuntimeWhnfEvalStepIn hstep

/-- Constructors returned immediately by the evaluator have no runtime root
transition. This states the terminal part of the evaluator contract for its
non-recursive value cases. -/
theorem RustWhnfValue.noRuntimeRootStep {context : RustRuntimeContext}
    {environment : RustEnvironment} {term : RustTerm}
    (hvalue : RustWhnfValue term) :
    ∀ next, ¬ RustRuntimeRootStep context environment term next := by
  intro next hstep
  have hcontract := RustRuntimeRootStep.iff_rustRuntimeRootContract.mp hstep
  cases hvalue <;>
    simp [rustRuntimeRootContract, rustRootContract, liftedRuntimeValue] at hcontract

/-- The current imported Lean runtime relation is broader than evaluator WHNF
at `succ`: `HeadStep` permits reducing inside its predecessor. Keep this
counterexample explicit so terminality is not claimed for the broad relation. -/
theorem leanRuntimeWhnfStep_succField_counterexample :
    LeanRuntimeWhnfStep []
      (.succ (.app (.lam .natTy (.var 0)) .zero)) (.succ .zero) := by
  exact .environment (.root (.core
    (MiniKernel.DependentPi.HeadStep.succ
      (MiniKernel.DependentPi.HeadStep.beta .natTy (.var 0) .zero))))

/-- Exact control-flow model of `whnf` with one shared fuel budget. Every
recursive call receives and returns the remainder, and each call consumes one
unit before inspecting its input. The operation-equivalence proof follows. -/
def rustWhnfFuel (context : RustRuntimeContext) (environment : RustEnvironment) :
    (fuel : Nat) → RustTerm → Option (WhnfFuelResult fuel)
  | 0, _ => none
  | fuel + 1, term =>
      match term with
      | .app fn argument =>
          match rustWhnfFuel context environment fuel fn with
          | none => none
          | some functionResult =>
              match functionResult.term with
              | .lam _ _ body =>
                  match rustWhnfFuel context environment functionResult.remaining.val
                      (substTop argument body) with
                  | none => none
                  | some bodyResult =>
                      some (WhnfFuelResult.weakenTo functionResult.remaining.val (fuel + 1) bodyResult (by
                        have h := functionResult.remaining.isLt
                        omega))
              | functionHead =>
                  some (WhnfFuelResult.weakenTo fuel (fuel + 1)
                    (functionResult.mapTerm fun head => .app head argument) (by omega))
      | .const name =>
          match deltaValue environment name with
          | none => some ⟨.const name, ⟨fuel, by omega⟩⟩
          | some value =>
              match rustWhnfFuel context environment fuel value with
              | none => none
              | some result => some (WhnfFuelResult.weakenTo fuel (fuel + 1) result (by omega))
      | .bound index =>
          match liftedRuntimeValue context index with
          | none => some ⟨.bound index, ⟨fuel, by omega⟩⟩
          | some value =>
              match rustWhnfFuel context environment fuel value with
              | none => none
              | some result => some (WhnfFuelResult.weakenTo fuel (fuel + 1) result (by omega))
      | .letE _ _ value body =>
          match rustWhnfFuel context environment fuel (substTop value body) with
          | none => none
          | some result => some (WhnfFuelResult.weakenTo fuel (fuel + 1) result (by omega))
      | .natRec motive base step target =>
          match rustWhnfFuel context environment fuel target with
          | none => none
          | some targetResult =>
              let n := targetResult.remaining.val
              match targetResult.term with
              | .zero =>
                  match rustWhnfFuel context environment n base with
                  | none => none
                  | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                      have ht := targetResult.remaining.isLt
                      omega))
              | .succ predecessor =>
                  let continuation := .app (.app step predecessor)
                    (.natRec motive base step predecessor)
                  match rustWhnfFuel context environment n continuation with
                  | none => none
                  | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                      have ht := targetResult.remaining.isLt
                      omega))
              | .natLit k =>
                  if k = 0 then
                    match rustWhnfFuel context environment n base with
                    | none => none
                    | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                        have ht := targetResult.remaining.isLt
                        omega))
                  else
                    let predecessor := .natLit (k - 1)
                    let continuation := .app (.app step predecessor)
                      (.natRec motive base step predecessor)
                    match rustWhnfFuel context environment n continuation with
                    | none => none
                    | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                        have ht := targetResult.remaining.isLt
                        omega))
              | normalizedTarget =>
                  some (WhnfFuelResult.weakenTo fuel (fuel + 1)
                    (targetResult.mapTerm fun t => .natRec motive base step t) (by
                      have ht := targetResult.remaining.isLt
                      omega))
      | .eqRec type left motive proof value equation =>
          match rustWhnfFuel context environment fuel equation with
          | none => none
          | some equationResult =>
              let n := equationResult.remaining.val
              match equationResult.term with
              | .refl _ _ =>
                  match rustWhnfFuel context environment n proof with
                  | none => none
                  | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                      have ht := equationResult.remaining.isLt
                      omega))
              | normalizedEquation =>
                  some (WhnfFuelResult.weakenTo fuel (fuel + 1)
                    (equationResult.mapTerm fun e => .eqRec type left motive proof value e) (by
                      have ht := equationResult.remaining.isLt
                      omega))
      | .fst pair =>
          match rustWhnfFuel context environment fuel pair with
          | none => none
          | some pairResult =>
              let n := pairResult.remaining.val
              match pairResult.term with
              | .pair _ first _ =>
                  match rustWhnfFuel context environment n first with
                  | none => none
                  | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                      have ht := pairResult.remaining.isLt
                      omega))
              | _ =>
                  some (WhnfFuelResult.weakenTo fuel (fuel + 1)
                    (pairResult.mapTerm RustTerm.fst) (by
                      have ht := pairResult.remaining.isLt
                      omega))
      | .snd pair =>
          match rustWhnfFuel context environment fuel pair with
          | none => none
          | some pairResult =>
              let n := pairResult.remaining.val
              match pairResult.term with
              | .pair _ _ second =>
                  match rustWhnfFuel context environment n second with
                  | none => none
                  | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                      have ht := pairResult.remaining.isLt
                      omega))
              | _ =>
                  some (WhnfFuelResult.weakenTo fuel (fuel + 1)
                    (pairResult.mapTerm RustTerm.snd) (by
                      have ht := pairResult.remaining.isLt
                      omega))
      | .sumRec motive left right target =>
          match rustWhnfFuel context environment fuel target with
          | none => none
          | some targetResult =>
              let n := targetResult.remaining.val
              match targetResult.term with
              | .inl _ value =>
                  match rustWhnfFuel context environment n (.app left value) with
                  | none => none
                  | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                      have ht := targetResult.remaining.isLt
                      omega))
              | .inr _ value =>
                  match rustWhnfFuel context environment n (.app right value) with
                  | none => none
                  | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                      have ht := targetResult.remaining.isLt
                      omega))
              | _ =>
                  some (WhnfFuelResult.weakenTo fuel (fuel + 1)
                    (targetResult.mapTerm fun t => .sumRec motive left right t) (by
                      have ht := targetResult.remaining.isLt
                      omega))
      | .sigmaRec sigmaTy motive branch target =>
          match rustWhnfFuel context environment fuel target with
          | none => none
          | some targetResult =>
              let n := targetResult.remaining.val
              match targetResult.term with
              | .pair pairTy first second =>
                  match rustWhnfFuel context environment n
                      (.app (.app branch first) second) with
                  | none => none
                  | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                      have ht := targetResult.remaining.isLt
                      omega))
              | normalizedTarget =>
                  some (WhnfFuelResult.weakenTo fuel (fuel + 1)
                    (targetResult.mapTerm fun t => .sigmaRec sigmaTy motive branch t) (by
                      have ht := targetResult.remaining.isLt
                      omega))
      | .unitRec motive proof target =>
          match rustWhnfFuel context environment fuel target with
          | none => none
          | some targetResult =>
              let n := targetResult.remaining.val
              match targetResult.term with
              | .star =>
                  match rustWhnfFuel context environment n proof with
                  | none => none
                  | some result => some (WhnfFuelResult.weakenTo n (fuel + 1) result (by
                      have ht := targetResult.remaining.isLt
                      omega))
              | _ =>
                  some (WhnfFuelResult.weakenTo fuel (fuel + 1)
                    (targetResult.mapTerm fun t => .unitRec motive proof t) (by
                      have ht := targetResult.remaining.isLt
                      omega))
      | .emptyRec motive proof =>
          match rustWhnfFuel context environment fuel proof with
          | none => none
          | some proofResult =>
              some (WhnfFuelResult.weakenTo fuel (fuel + 1)
                (proofResult.mapTerm fun p => .emptyRec motive p) (by omega))
      | other => some ⟨other, ⟨fuel, by omega⟩⟩
termination_by fuel term => fuel
decreasing_by
  all_goals
    simp_wf

/-- Concrete NatRec zero-branch fuel boundary shared with the Rust and C#
runtime tests: normalize the recursor, normalize its zero target, then
normalize the base. -/
theorem rustWhnfFuel_natRecZero_exactBoundary :
    rustWhnfFuel [] [] 3
      (.natRec (.const "m") (.natLit 9) (.const "step") .zero) =
        some (⟨.natLit 9, ⟨0, by omega⟩⟩ : WhnfFuelResult 3) ∧
    rustWhnfFuel [] [] 2
      (.natRec (.const "m") (.natLit 9) (.const "step") .zero) = none := by
  constructor <;> simp [rustWhnfFuel, WhnfFuelResult.weakenTo]

/-- Let/zeta uses one unit for the let node and the residual budget for the
substituted body. -/
theorem rustWhnfFuel_letZeta_exactBoundary :
    rustWhnfFuel [] [] 2 (.letE "x" .natTy .zero (.bound 0)) =
      some (⟨.zero, ⟨0, by omega⟩⟩ : WhnfFuelResult 2) ∧
    rustWhnfFuel [] [] 1 (.letE "x" .natTy .zero (.bound 0)) = none := by
  constructor <;> simp [rustWhnfFuel, substTop, substAt, mapVars, lift,
    WhnfFuelResult.weakenTo]

/-- Global delta reduction spends one unit at the constant and one at its
stored definition value. -/
theorem rustWhnfFuel_globalDelta_exactBoundary :
    rustWhnfFuel [] [("k", .defn .natTy .zero)] 2 (.const "k") =
      some (⟨.zero, ⟨0, by omega⟩⟩ : WhnfFuelResult 2) ∧
    rustWhnfFuel [] [("k", .defn .natTy .zero)] 1 (.const "k") = none := by
  constructor <;> simp [rustWhnfFuel, deltaValue, lookupDeclaration,
    WhnfFuelResult.weakenTo]

/-- The beta identity example consumes three shared fuel units: the outer
application, normalization of its lambda head, and normalization of the
substituted zero. This is the exact-fuel fixture mirrored by both ports. -/
theorem rustWhnfFuel_beta_identity_three_steps :
    (rustWhnfFuel [] [] 3
      (.app (.lam "x" .natTy (.bound 0)) .zero)).map
        (fun result => result.term) = some .zero := by
  simp [rustWhnfFuel, WhnfFuelResult.weakenTo, substTop, substAt, mapVars, lift]

theorem rustWhnfFuel_beta_identity_three_steps_remaining :
    (rustWhnfFuel [] [] 3
      (.app (.lam "x" .natTy (.bound 0)) .zero)).map
        (fun result => result.remaining.val) = some 0 := by
  simp [rustWhnfFuel, WhnfFuelResult.weakenTo, substTop, substAt, mapVars, lift]

/-- Two units are insufficient for the same beta example because the
post-beta continuation still has to inspect the resulting term. -/
theorem rustWhnfFuel_beta_identity_two_steps_exhausts :
    rustWhnfFuel [] [] 2
      (.app (.lam "x" .natTy (.bound 0)) .zero) = none := by
  simp [rustWhnfFuel, WhnfFuelResult.weakenTo, substTop, substAt, mapVars, lift]

/-- The fuel model is sound on the neutral sort constructor: any successful
evaluation returns the same term, which is a reflexive runtime trace. This is
the base case of the general `rustWhnfFuel_sound` theorem below. -/
theorem rustWhnfFuel_sort_sound (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel level : Nat)
    {result : WhnfFuelResult (fuel + 1)}
    (heval : rustWhnfFuel context environment (fuel + 1) (.sort level) =
      some result) :
    RustRuntimeWhnfMultiStep context environment (.sort level) result.term := by
  simp [rustWhnfFuel] at heval
  cases heval
  exact .refl _

/-- A successful call on a value constructor returns that same constructor,
and its result is terminal with respect to runtime root steps. -/
theorem rustWhnfFuel_value_is_terminal (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {term : RustTerm}
    (hvalue : RustWhnfValue term) {result : WhnfFuelResult (fuel + 1)}
    (heval : rustWhnfFuel context environment (fuel + 1) term = some result) :
    result.term = term ∧
      ∀ next, ¬ RustRuntimeRootStep context environment result.term next := by
  have hsame : result.term = term := by
    cases hvalue <;>
      simp [rustWhnfFuel] at heval <;>
      cases heval <;> rfl
  refine ⟨hsame, ?_⟩
  intro next hstep
  rw [hsame] at hstep
  exact hvalue.noRuntimeRootStep (context := context)
    (environment := environment) next hstep

/-- Every successful fuelled evaluation of a value constructor is reflexive:
the evaluator does not normalize beneath those constructors. -/
theorem rustWhnfFuel_value_sound (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {term : RustTerm}
    (hvalue : RustWhnfValue term) {result : WhnfFuelResult (fuel + 1)}
    (heval : rustWhnfFuel context environment (fuel + 1) term = some result) :
    RustRuntimeWhnfMultiStep context environment term result.term := by
  cases hvalue <;> simp [rustWhnfFuel] at heval <;> cases heval <;> exact .refl _

/-- The lambda application clause of the fuel model composes the function
trace, beta contraction, and body trace. The explicit evaluator equations tie
the result to the shared remaining-fuel values. -/
theorem rustWhnfFuel_appLambdaBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {fn arg : RustTerm}
    {functionResult : WhnfFuelResult fuel} {name : String}
    {domain body : RustTerm}
    {bodyResult : WhnfFuelResult functionResult.remaining.val}
    (hfnEval : rustWhnfFuel context environment fuel fn = some functionResult)
    (hhead : functionResult.term = .lam name domain body)
    (hbodyEval : rustWhnfFuel context environment functionResult.remaining.val
      (substTop arg body) = some bodyResult)
    (hfnTrace : RustRuntimeWhnfMultiStep context environment fn
      (.lam name domain body))
    (hbodyTrace : RustRuntimeWhnfMultiStep context environment
      (substTop arg body) bodyResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.app fn arg) =
        some (WhnfFuelResult.weakenTo functionResult.remaining.val (fuel + 1)
          bodyResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment (.app fn arg)
        (WhnfFuelResult.weakenTo functionResult.remaining.val (fuel + 1)
          bodyResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, hfnEval, hhead, hbodyEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.appLambdaBranch name domain body hfnTrace hbodyTrace)

/-- A successfully normalized non-lambda function head is returned in place;
the argument is left untouched, exactly as in the fuel evaluator. -/
theorem rustWhnfFuel_appStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {fn arg : RustTerm}
    {functionResult : WhnfFuelResult fuel}
    (hfnEval : rustWhnfFuel context environment fuel fn = some functionResult)
    (hhead : ∀ name domain body,
      functionResult.term ≠ .lam name domain body)
    (hfnTrace : RustRuntimeWhnfMultiStep context environment fn
      functionResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.app fn arg) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (functionResult.mapTerm fun head => .app head arg) (by omega)) ∧
      (RustRuntimeWhnfMultiStep context environment (.app fn arg)
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (functionResult.mapTerm fun head => .app head arg) (by omega)).term ∧
        ∀ next, ¬ RustRuntimeRootStep context environment
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (functionResult.mapTerm fun head => .app head arg) (by omega)).term next) := by
  constructor
  · simp [rustWhnfFuel, hfnEval, hhead]
  · have hresult := RustRuntimeWhnfMultiStep.appStuckResult (arg := arg) hhead hfnTrace
    simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] using hresult

/-- Successful global definition unfolding has an exact fuel equation and
composes the modeled delta step with its recursive evaluation trace. -/
theorem rustWhnfFuel_definitionBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {name : String}
    {value : RustTerm} {childResult : WhnfFuelResult fuel}
    (hdelta : deltaValue environment name = some value)
    (hchildEval : rustWhnfFuel context environment fuel value = some childResult)
    (hchildTrace : RustRuntimeWhnfMultiStep context environment value
      childResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.const name) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1) childResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment (.const name)
        (WhnfFuelResult.weakenTo fuel (fuel + 1) childResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, hdelta, hchildEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.definitionBranch hdelta hchildTrace)

/-- Let substitution uses the same fuel and trace composition pattern as the
executable implementation. -/
theorem rustWhnfFuel_letBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {name : String}
    {type value body : RustTerm} {childResult : WhnfFuelResult fuel}
    (hchildEval : rustWhnfFuel context environment fuel
      (substTop value body) = some childResult)
    (hchildTrace : RustRuntimeWhnfMultiStep context environment
      (substTop value body) childResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.letE name type value body) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1) childResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment
        (.letE name type value body)
        (WhnfFuelResult.weakenTo fuel (fuel + 1) childResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, hchildEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.letBranch hchildTrace)

/-- A runtime Bound lookup unfolds the already lifted stored value; the fuel
equation and sequence theorem agree on the same lookup result. -/
theorem rustWhnfFuel_contextValueBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel index : Nat) {value : RustTerm}
    {childResult : WhnfFuelResult fuel}
    (hlookup : liftedRuntimeValue context index = some value)
    (hchildEval : rustWhnfFuel context environment fuel value = some childResult)
    (hchildTrace : RustRuntimeWhnfMultiStep context environment value
      childResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.bound index) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1) childResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment (.bound index)
        (WhnfFuelResult.weakenTo fuel (fuel + 1) childResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, hlookup, hchildEval]
  · cases hstored : lookupRuntimeValue context index with
    | none => simp [liftedRuntimeValue, hstored] at hlookup
    | some stored =>
        simp [liftedRuntimeValue, hstored] at hlookup
        rw [← hlookup] at hchildEval hchildTrace
        simpa [WhnfFuelResult.weakenTo] using
          (RustRuntimeWhnfMultiStep.contextValueBranch hstored hchildTrace)

/-- EmptyRec normalizes only its proof and returns the stuck eliminator. -/
theorem rustWhnfFuel_emptyRecBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {motive proof : RustTerm}
    {proofResult : WhnfFuelResult fuel}
    (hproofEval : rustWhnfFuel context environment fuel proof = some proofResult)
    (hproofTrace : RustRuntimeWhnfMultiStep context environment proof
      proofResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.emptyRec motive proof) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (proofResult.mapTerm fun p => .emptyRec motive p) (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment (.emptyRec motive proof)
        (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (proofResult.mapTerm fun p => .emptyRec motive p) (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, hproofEval]
  · simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] using
      (RustRuntimeWhnfMultiStep.emptyRecProofBranch hproofTrace)

/-- NatRec's zero branch threads the target's residual budget into the base
evaluation, then composes the target trace with zero contraction and the base
trace. -/
theorem rustWhnfFuel_natRecZeroBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {motive base step target : RustTerm}
    {targetResult : WhnfFuelResult fuel}
    {baseResult : WhnfFuelResult targetResult.remaining.val}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (htargetZero : targetResult.term = .zero)
    (hbaseEval : rustWhnfFuel context environment targetResult.remaining.val base =
      some baseResult)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target .zero)
    (hbaseTrace : RustRuntimeWhnfMultiStep context environment base
      baseResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.natRec motive base step target) =
        some (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          baseResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment
        (.natRec motive base step target)
        (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          baseResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, htargetEval, htargetZero, hbaseEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.natRecZeroBranch htargetTrace hbaseTrace)

/-- Compact NatLit zero takes the same shared-fuel continuation as the unary
zero constructor. -/
theorem rustWhnfFuel_natRecNumeralZeroBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {motive base step target : RustTerm}
    {targetResult : WhnfFuelResult fuel}
    {baseResult : WhnfFuelResult targetResult.remaining.val}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (htargetZero : targetResult.term = .natLit 0)
    (hbaseEval : rustWhnfFuel context environment targetResult.remaining.val base =
      some baseResult)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target (.natLit 0))
    (hbaseTrace : RustRuntimeWhnfMultiStep context environment base
      baseResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.natRec motive base step target) =
        some (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          baseResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment
        (.natRec motive base step target)
        (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          baseResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, htargetEval, htargetZero, hbaseEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.natRecNumeralZeroBranch htargetTrace hbaseTrace)

/-- Unary-successor NatRec threads the target remainder into the generated
step application and composes that continuation after the iota contraction. -/
theorem rustWhnfFuel_natRecSuccBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {motive base step target predecessor : RustTerm}
    {targetResult : WhnfFuelResult fuel}
    {continuationResult : WhnfFuelResult targetResult.remaining.val}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (htargetSucc : targetResult.term = .succ predecessor)
    (hcontinuationEval : rustWhnfFuel context environment
      targetResult.remaining.val
      (.app (.app step predecessor) (.natRec motive base step predecessor)) =
        some continuationResult)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target
      (.succ predecessor))
    (hcontinuationTrace : RustRuntimeWhnfMultiStep context environment
      (.app (.app step predecessor) (.natRec motive base step predecessor))
      continuationResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.natRec motive base step target) =
        some (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          continuationResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment
        (.natRec motive base step target)
        (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          continuationResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, htargetEval, htargetSucc, hcontinuationEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.natRecSuccBranch htargetTrace hcontinuationTrace)

/-- Unary-successor NatRec has the same exact boundary for every predecessor
when its step head is opaque: normalize the recursor and target, then expose
the generated application's function head. -/
theorem rustWhnfFuel_natRecSucc_exactBoundary (predecessor : RustTerm) :
    rustWhnfFuel [] [] 5
      (.natRec (.const "m") (.natLit 9) (.const "step") (.succ predecessor)) =
        some (⟨.app (.app (.const "step") predecessor)
          (.natRec (.const "m") (.natLit 9) (.const "step") predecessor),
          ⟨0, by omega⟩⟩ : WhnfFuelResult 5) ∧
    rustWhnfFuel [] [] 4
      (.natRec (.const "m") (.natLit 9) (.const "step") (.succ predecessor)) = none := by
  let continuation : RustTerm :=
    .app (.app (.const "step") predecessor)
      (.natRec (.const "m") (.natLit 9) (.const "step") predecessor)
  have hfunction : rustWhnfFuel [] [] 2 (.app (.const "step") predecessor) =
      some (⟨.app (.const "step") predecessor, ⟨0, by omega⟩⟩ : WhnfFuelResult 2) := by
    simp [rustWhnfFuel, deltaValue, lookupDeclaration, WhnfFuelResult.weakenTo,
      WhnfFuelResult.mapTerm] <;> rfl
  have hcontinuation : rustWhnfFuel [] [] 3 continuation =
      some (⟨continuation, ⟨0, by omega⟩⟩ : WhnfFuelResult 3) := by
    simp [continuation, rustWhnfFuel, hfunction, deltaValue, lookupDeclaration,
      WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm]
  let targetResult : WhnfFuelResult 4 := ⟨.succ predecessor, ⟨3, by omega⟩⟩
  have htargetEval : rustWhnfFuel [] [] 4 (.succ predecessor) = some targetResult := by
    simp [rustWhnfFuel, targetResult]
  have htargetRemaining : targetResult.remaining.val = 3 := rfl
  have hcontinuationEval : rustWhnfFuel [] [] targetResult.remaining.val continuation =
      some (⟨continuation, ⟨0, by omega⟩⟩ : WhnfFuelResult targetResult.remaining.val) := by
    cases htargetRemaining
    exact hcontinuation
  have hsuccess := rustWhnfFuel_natRecSuccBranch [] [] 4
    (motive := .const "m") (base := .natLit 9) (step := .const "step")
    (target := .succ predecessor) (predecessor := predecessor)
    htargetEval (by simp [targetResult, Fin.val_mk]) hcontinuationEval (.refl _) (.refl _)
  let shortTargetResult : WhnfFuelResult 3 := ⟨.succ predecessor, ⟨2, by omega⟩⟩
  have hshortTarget : rustWhnfFuel [] [] 3 (.succ predecessor) = some shortTargetResult := by
    simp [rustWhnfFuel, shortTargetResult]
  have hshortContinuation : rustWhnfFuel [] [] shortTargetResult.remaining.val continuation = none := by
    have hshortAtTwo : rustWhnfFuel [] [] 2 continuation = none := by
      simp [continuation, rustWhnfFuel, deltaValue, lookupDeclaration]
    simpa [shortTargetResult, Fin.val_mk] using hshortAtTwo
  constructor
  · simpa [continuation, targetResult, WhnfFuelResult.weakenTo,
      WhnfFuelResult.mapTerm] using hsuccess.1
  · simp [rustWhnfFuel, hshortTarget, shortTargetResult, hshortContinuation]

/-- Every positive compact numeral uses the predecessor literal and has the
same shared fuel boundary when the step head is opaque. -/
theorem rustWhnfFuel_natRecCompactSucc_exactBoundary (number : Nat) :
    rustWhnfFuel [] [] 5
      (.natRec (.const "m") (.natLit 9) (.const "step") (.natLit (number + 1))) =
        some (⟨.app (.app (.const "step") (.natLit number))
          (.natRec (.const "m") (.natLit 9) (.const "step") (.natLit number)),
          ⟨0, by omega⟩⟩ : WhnfFuelResult 5) ∧
    rustWhnfFuel [] [] 4
      (.natRec (.const "m") (.natLit 9) (.const "step") (.natLit (number + 1))) = none := by
  let continuation : RustTerm :=
    .app (.app (.const "step") (.natLit number))
      (.natRec (.const "m") (.natLit 9) (.const "step") (.natLit number))
  have hfunction : rustWhnfFuel [] [] 2 (.app (.const "step") (.natLit number)) =
      some (⟨.app (.const "step") (.natLit number), ⟨0, by omega⟩⟩ : WhnfFuelResult 2) := by
    simp [rustWhnfFuel, WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] <;> rfl
  have hcontinuation : rustWhnfFuel [] [] 3 continuation =
      some (⟨continuation, ⟨0, by omega⟩⟩ : WhnfFuelResult 3) := by
    simp [continuation, rustWhnfFuel, hfunction, WhnfFuelResult.weakenTo,
      WhnfFuelResult.mapTerm]
  have htarget : rustWhnfFuel [] [] 4 (.natLit (number + 1)) =
      some (⟨.natLit (number + 1), ⟨3, by omega⟩⟩ : WhnfFuelResult 4) := by
    simp [rustWhnfFuel]
  have hcontinuation' : rustWhnfFuel [] [] 3
      (.app (.app (.const "step") (.natLit number))
        (.natRec (.const "m") (.natLit 9) (.const "step") (.natLit number))) =
      some (⟨.app (.app (.const "step") (.natLit number))
        (.natRec (.const "m") (.natLit 9) (.const "step") (.natLit number)),
        ⟨0, by omega⟩⟩ : WhnfFuelResult 3) := by
    simpa [continuation, Nat.add_sub_cancel] using hcontinuation
  have hshortTarget : rustWhnfFuel [] [] 3 (.natLit (number + 1)) =
      some (⟨.natLit (number + 1), ⟨2, by omega⟩⟩ : WhnfFuelResult 3) := by
    simp [rustWhnfFuel]
  have hshortContinuation : rustWhnfFuel [] [] 2 continuation = none := by
    simp [continuation, rustWhnfFuel]
  constructor
  · rw [rustWhnfFuel, htarget]
    simp only [if_neg (show ¬ (number + 1 = 0) by omega)]
    rw [show number + 1 - 1 = number by omega]
    rw [hcontinuation']
    rfl
  · rw [rustWhnfFuel, hshortTarget]
    simp only [if_neg (show ¬ (number + 1 = 0) by omega)]
    rw [show number + 1 - 1 = number by omega]
    rw [hshortContinuation]

/-- Compact positive numerals use the predecessor literal in both the
generated step application and recursive NatRec call. -/
theorem rustWhnfFuel_natRecNumeralSuccBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel number : Nat)
    {motive base step target : RustTerm}
    {targetResult : WhnfFuelResult fuel}
    {continuationResult : WhnfFuelResult targetResult.remaining.val}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (htargetSucc : targetResult.term = .natLit (number + 1))
    (hcontinuationEval : rustWhnfFuel context environment
      targetResult.remaining.val
      (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number))) = some continuationResult)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target
      (.natLit (number + 1)))
    (hcontinuationTrace : RustRuntimeWhnfMultiStep context environment
      (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number))) continuationResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.natRec motive base step target) =
        some (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          continuationResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment
        (.natRec motive base step target)
        (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          continuationResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, htargetEval, htargetSucc, hcontinuationEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.natRecNumeralSuccBranch number
        htargetTrace hcontinuationTrace)

/-- EqRec on refl evaluates its demanded equation and then continues through
the proof term with the remaining shared budget. -/
theorem rustWhnfFuel_eqRecReflBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {type left motive proof value equation reflType reflValue : RustTerm}
    {equationResult : WhnfFuelResult fuel}
    {proofResult : WhnfFuelResult equationResult.remaining.val}
    (hequationEval : rustWhnfFuel context environment fuel equation =
      some equationResult)
    (hequationRefl : equationResult.term = .refl reflType reflValue)
    (hproofEval : rustWhnfFuel context environment equationResult.remaining.val proof =
      some proofResult)
    (hequationTrace : RustRuntimeWhnfMultiStep context environment equation
      (.refl reflType reflValue))
    (hproofTrace : RustRuntimeWhnfMultiStep context environment proof proofResult.term) :
    rustWhnfFuel context environment (fuel + 1)
      (.eqRec type left motive proof value equation) =
        some (WhnfFuelResult.weakenTo equationResult.remaining.val (fuel + 1)
          proofResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment
        (.eqRec type left motive proof value equation)
        (WhnfFuelResult.weakenTo equationResult.remaining.val (fuel + 1)
          proofResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, hequationEval, hequationRefl, hproofEval]
  · exact RustRuntimeWhnfMultiStep.eqRecReflBranch hequationTrace hproofTrace

/-- Concrete EqRec-on-reflexivity boundary: normalize the equation to refl,
then normalize the selected proof using the remaining shared fuel. -/
theorem rustWhnfFuel_eqRecRefl_exactBoundary :
    rustWhnfFuel [] [] 3
      (.eqRec .natTy .zero (.const "m") (.natLit 7) .zero
        (.refl .natTy .zero)) =
      some (⟨.natLit 7, ⟨0, by omega⟩⟩ : WhnfFuelResult 3) ∧
    rustWhnfFuel [] [] 2
      (.eqRec .natTy .zero (.const "m") (.natLit 7) .zero
        (.refl .natTy .zero)) = none := by
  constructor <;> simp [rustWhnfFuel, WhnfFuelResult.weakenTo]

/-- EqRec with a neutral equation preserves the recursor after equation
normalization, with the same shared-fuel boundary as the executable ports. -/
theorem rustWhnfFuel_eqRecNeutral_exactBoundary :
    rustWhnfFuel [] [] 2
      (.eqRec .natTy .zero (.const "m") (.natLit 7) .zero (.const "h")) =
      some (⟨.eqRec .natTy .zero (.const "m") (.natLit 7) .zero (.const "h"), ⟨0, by omega⟩⟩ : WhnfFuelResult 2) ∧
    rustWhnfFuel [] [] 1
      (.eqRec .natTy .zero (.const "m") (.natLit 7) .zero (.const "h")) = none := by
  constructor <;> simp [rustWhnfFuel, deltaValue, lookupDeclaration,
    WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm]

/-- Exact boundaries for projections from an already constructed dependent
pair. The selected field is evaluated with the residual shared fuel. -/
theorem rustWhnfFuel_pairProjections_exactBoundary :
    rustWhnfFuel [] [] 3 (.fst (.pair (.const "S") .zero .star)) =
      some (⟨.zero, ⟨0, by omega⟩⟩ : WhnfFuelResult 3) ∧
    rustWhnfFuel [] [] 2 (.fst (.pair (.const "S") .zero .star)) = none ∧
    rustWhnfFuel [] [] 3 (.snd (.pair (.const "S") .zero .star)) =
      some (⟨.star, ⟨0, by omega⟩⟩ : WhnfFuelResult 3) ∧
    rustWhnfFuel [] [] 2 (.snd (.pair (.const "S") .zero .star)) = none := by
  constructor
  · simp [rustWhnfFuel, WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm]
  constructor
  · simp [rustWhnfFuel]
  constructor
  · simp [rustWhnfFuel, WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm]
  · simp [rustWhnfFuel]

/-- Neutral fst and snd targets preserve the projection after normalizing the
pair expression, with the same shared-fuel boundary as both executable ports. -/
theorem rustWhnfFuel_neutralProjections_exactBoundary :
    rustWhnfFuel [] [] 2 (.fst (.const "p")) =
      some (⟨.fst (.const "p"), ⟨0, by omega⟩⟩ : WhnfFuelResult 2) ∧
    rustWhnfFuel [] [] 1 (.fst (.const "p")) = none ∧
    rustWhnfFuel [] [] 2 (.snd (.const "p")) =
      some (⟨.snd (.const "p"), ⟨0, by omega⟩⟩ : WhnfFuelResult 2) ∧
    rustWhnfFuel [] [] 1 (.snd (.const "p")) = none := by
  constructor
  · simp [rustWhnfFuel, deltaValue, lookupDeclaration, WhnfFuelResult.weakenTo,
      WhnfFuelResult.mapTerm]
  constructor
  · simp [rustWhnfFuel]
  constructor
  · simp [rustWhnfFuel, deltaValue, lookupDeclaration, WhnfFuelResult.weakenTo,
      WhnfFuelResult.mapTerm]
  · simp [rustWhnfFuel]

/-- UnitRec on star evaluates its selected base with the remaining budget. -/
theorem rustWhnfFuel_unitRecStar_exactBoundary :
    rustWhnfFuel [] [] 3 (.unitRec (.const "m") (.natLit 7) .star) =
      some (⟨.natLit 7, ⟨0, by omega⟩⟩ : WhnfFuelResult 3) ∧
    rustWhnfFuel [] [] 2 (.unitRec (.const "m") (.natLit 7) .star) = none := by
  constructor <;> simp [rustWhnfFuel, WhnfFuelResult.weakenTo]

/-- Fst evaluates the pair expression, contracts a pair head, and continues
on the first field using its residual budget. -/
theorem rustWhnfFuel_fstPairBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {pair sigmaType first second : RustTerm}
    {pairResult : WhnfFuelResult fuel}
    {firstResult : WhnfFuelResult pairResult.remaining.val}
    (hpairEval : rustWhnfFuel context environment fuel pair = some pairResult)
    (hpairHead : pairResult.term = .pair sigmaType first second)
    (hfirstEval : rustWhnfFuel context environment pairResult.remaining.val first =
      some firstResult)
    (hpairTrace : RustRuntimeWhnfMultiStep context environment pair
      (.pair sigmaType first second))
    (hfirstTrace : RustRuntimeWhnfMultiStep context environment first firstResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.fst pair) =
        some (WhnfFuelResult.weakenTo pairResult.remaining.val (fuel + 1)
          firstResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment (.fst pair)
        (WhnfFuelResult.weakenTo pairResult.remaining.val (fuel + 1)
          firstResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, hpairEval, hpairHead, hfirstEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.fstPairBranch hpairTrace hfirstTrace)

/-- Snd mirrors Fst while continuing on the second dependent-pair field. -/
theorem rustWhnfFuel_sndPairBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {pair sigmaType first second : RustTerm}
    {pairResult : WhnfFuelResult fuel}
    {secondResult : WhnfFuelResult pairResult.remaining.val}
    (hpairEval : rustWhnfFuel context environment fuel pair = some pairResult)
    (hpairHead : pairResult.term = .pair sigmaType first second)
    (hsecondEval : rustWhnfFuel context environment pairResult.remaining.val second =
      some secondResult)
    (hpairTrace : RustRuntimeWhnfMultiStep context environment pair
      (.pair sigmaType first second))
    (hsecondTrace : RustRuntimeWhnfMultiStep context environment second secondResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.snd pair) =
        some (WhnfFuelResult.weakenTo pairResult.remaining.val (fuel + 1)
          secondResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment (.snd pair)
        (WhnfFuelResult.weakenTo pairResult.remaining.val (fuel + 1)
          secondResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, hpairEval, hpairHead, hsecondEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.sndPairBranch hpairTrace hsecondTrace)

/-- SumRec's left injection contracts to the left handler application. -/
theorem rustWhnfFuel_sumRecInlBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {motive left right target sumType value : RustTerm}
    {targetResult : WhnfFuelResult fuel}
    {handlerResult : WhnfFuelResult targetResult.remaining.val}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (htargetInl : targetResult.term = .inl sumType value)
    (hhandlerEval : rustWhnfFuel context environment targetResult.remaining.val
      (.app left value) = some handlerResult)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target
      (.inl sumType value))
    (hhandlerTrace : RustRuntimeWhnfMultiStep context environment (.app left value)
      handlerResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.sumRec motive left right target) =
        some (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          handlerResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment (.sumRec motive left right target)
        (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          handlerResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, htargetEval, htargetInl, hhandlerEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.sumRecInlBranch htargetTrace hhandlerTrace)

/-- SumRec's right injection contracts to the right handler application. -/
theorem rustWhnfFuel_sumRecInrBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {motive left right target sumType value : RustTerm}
    {targetResult : WhnfFuelResult fuel}
    {handlerResult : WhnfFuelResult targetResult.remaining.val}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (htargetInr : targetResult.term = .inr sumType value)
    (hhandlerEval : rustWhnfFuel context environment targetResult.remaining.val
      (.app right value) = some handlerResult)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target
      (.inr sumType value))
    (hhandlerTrace : RustRuntimeWhnfMultiStep context environment (.app right value)
      handlerResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.sumRec motive left right target) =
        some (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          handlerResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment (.sumRec motive left right target)
        (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          handlerResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, htargetEval, htargetInr, hhandlerEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.sumRecInrBranch htargetTrace hhandlerTrace)

/-- SumRec on either injection applies only the selected opaque handler and
shares the remaining fuel with that application. -/
theorem rustWhnfFuel_sumRecInjections_exactBoundary :
    rustWhnfFuel [] [] 4
      (.sumRec (.const "m") (.const "left") (.const "right")
        (.inl (.const "Sum") .zero)) =
      some (⟨.app (.const "left") .zero, ⟨0, by omega⟩⟩ : WhnfFuelResult 4) ∧
    rustWhnfFuel [] [] 3
      (.sumRec (.const "m") (.const "left") (.const "right")
        (.inl (.const "Sum") .zero)) = none ∧
    rustWhnfFuel [] [] 4
      (.sumRec (.const "m") (.const "left") (.const "right")
        (.inr (.const "Sum") .star)) =
      some (⟨.app (.const "right") .star, ⟨0, by omega⟩⟩ : WhnfFuelResult 4) ∧
    rustWhnfFuel [] [] 3
      (.sumRec (.const "m") (.const "left") (.const "right")
        (.inr (.const "Sum") .star)) = none := by
  let leftTarget : RustTerm := .inl (.const "Sum") .zero
  let rightTarget : RustTerm := .inr (.const "Sum") .star
  let leftHandler : RustTerm := .app (.const "left") .zero
  let rightHandler : RustTerm := .app (.const "right") .star
  let leftTargetResult : WhnfFuelResult 3 := ⟨leftTarget, ⟨2, by omega⟩⟩
  let rightTargetResult : WhnfFuelResult 3 := ⟨rightTarget, ⟨2, by omega⟩⟩
  have hleftTarget : rustWhnfFuel [] [] 3 leftTarget = some leftTargetResult := by
    simp [leftTarget, leftTargetResult, rustWhnfFuel]
  have hrightTarget : rustWhnfFuel [] [] 3 rightTarget = some rightTargetResult := by
    simp [rightTarget, rightTargetResult, rustWhnfFuel]
  have hleftHandler : rustWhnfFuel [] [] 2 leftHandler =
      some (⟨leftHandler, ⟨0, by omega⟩⟩ : WhnfFuelResult 2) := by
    simp [leftHandler, rustWhnfFuel, deltaValue, lookupDeclaration,
      WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] <;> rfl
  have hrightHandler : rustWhnfFuel [] [] 2 rightHandler =
      some (⟨rightHandler, ⟨0, by omega⟩⟩ : WhnfFuelResult 2) := by
    simp [rightHandler, rustWhnfFuel, deltaValue, lookupDeclaration,
      WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] <;> rfl
  have hleft := rustWhnfFuel_sumRecInlBranch [] [] 3
    (motive := .const "m") (left := .const "left") (right := .const "right")
    (target := leftTarget) (sumType := .const "Sum") (value := .zero)
    (targetResult := leftTargetResult)
    (handlerResult := ⟨leftHandler, ⟨0, by omega⟩⟩)
    hleftTarget (by rfl) (by simpa [leftHandler] using hleftHandler) (.refl _) (.refl _)
  have hright := rustWhnfFuel_sumRecInrBranch [] [] 3
    (motive := .const "m") (left := .const "left") (right := .const "right")
    (target := rightTarget) (sumType := .const "Sum") (value := .star)
    (targetResult := rightTargetResult)
    (handlerResult := ⟨rightHandler, ⟨0, by omega⟩⟩)
    hrightTarget (by rfl) (by simpa [rightHandler] using hrightHandler) (.refl _) (.refl _)
  constructor
  · simpa [leftTarget, leftHandler, WhnfFuelResult.weakenTo] using hleft.1
  constructor
  · simp [rustWhnfFuel, leftTarget, leftTargetResult, leftHandler,
      deltaValue, lookupDeclaration]
  constructor
  · simpa [rightTarget, rightHandler, WhnfFuelResult.weakenTo] using hright.1
  · simp [rustWhnfFuel, rightTarget, rightTargetResult, rightHandler,
      deltaValue, lookupDeclaration]

/-- EmptyRec has no proof constructor to eliminate: a neutral proof remains
inside the recursor after normalization. -/
theorem rustWhnfFuel_emptyRecNeutral_exactBoundary :
    rustWhnfFuel [] [] 2 (.emptyRec (.const "m") (.const "p")) =
      some (⟨.emptyRec (.const "m") (.const "p"), ⟨0, by omega⟩⟩ : WhnfFuelResult 2) ∧
    rustWhnfFuel [] [] 1 (.emptyRec (.const "m") (.const "p")) = none := by
  constructor <;> simp [rustWhnfFuel, deltaValue, lookupDeclaration,
    WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm]

/-- UnitRec with a neutral target preserves the recursor after normalizing
the target, with the same shared-fuel boundary as the executable ports. -/
theorem rustWhnfFuel_unitRecNeutral_exactBoundary :
    rustWhnfFuel [] [] 2 (.unitRec (.const "m") (.const "p") (.const "u")) =
      some (⟨.unitRec (.const "m") (.const "p") (.const "u"), ⟨0, by omega⟩⟩ : WhnfFuelResult 2) ∧
    rustWhnfFuel [] [] 1 (.unitRec (.const "m") (.const "p") (.const "u")) = none := by
  constructor <;> simp [rustWhnfFuel, deltaValue, lookupDeclaration,
    WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm]

/-- SumRec with a neutral target preserves its handlers and normalized
target, with the same shared-fuel boundary as the executable ports. -/
theorem rustWhnfFuel_sumRecNeutral_exactBoundary :
    rustWhnfFuel [] [] 2
      (.sumRec (.const "m") (.const "l") (.const "r") (.const "s")) =
      some (⟨.sumRec (.const "m") (.const "l") (.const "r") (.const "s"), ⟨0, by omega⟩⟩ : WhnfFuelResult 2) ∧
    rustWhnfFuel [] [] 1
      (.sumRec (.const "m") (.const "l") (.const "r") (.const "s")) = none := by
  constructor <;> simp [rustWhnfFuel, deltaValue, lookupDeclaration,
    WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm]

/-- NatRec with a neutral target preserves the recursor after target
normalization, with the same shared-fuel boundary as the executable ports. -/
theorem rustWhnfFuel_natRecNeutral_exactBoundary :
    rustWhnfFuel [] [] 2
      (.natRec (.const "m") (.const "b") (.const "step") (.const "n")) =
      some (⟨.natRec (.const "m") (.const "b") (.const "step") (.const "n"), ⟨0, by omega⟩⟩ : WhnfFuelResult 2) ∧
    rustWhnfFuel [] [] 1
      (.natRec (.const "m") (.const "b") (.const "step") (.const "n")) = none := by
  constructor <;> simp [rustWhnfFuel, deltaValue, lookupDeclaration,
    WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm]

/-- UnitRec on star returns and evaluates its proof using the shared
remaining budget. -/
theorem rustWhnfFuel_unitRecStarBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {motive proof target : RustTerm} {targetResult : WhnfFuelResult fuel}
    {proofResult : WhnfFuelResult targetResult.remaining.val}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (htargetStar : targetResult.term = .star)
    (hproofEval : rustWhnfFuel context environment targetResult.remaining.val proof =
      some proofResult)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target .star)
    (hproofTrace : RustRuntimeWhnfMultiStep context environment proof proofResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.unitRec motive proof target) =
        some (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          proofResult (by omega)) ∧
      RustRuntimeWhnfMultiStep context environment (.unitRec motive proof target)
        (WhnfFuelResult.weakenTo targetResult.remaining.val (fuel + 1)
          proofResult (by omega)).term := by
  constructor
  · simp [rustWhnfFuel, htargetEval, htargetStar, hproofEval]
  · simpa [WhnfFuelResult.weakenTo] using
      (RustRuntimeWhnfMultiStep.unitRecStarBranch htargetTrace hproofTrace)

/-- A neutral NatRec target returns the recursor with its normalized target;
the root-stuck premise selects exactly the evaluator's fallback match arm. -/
theorem rustWhnfFuel_natRecStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {motive base step target : RustTerm} {targetResult : WhnfFuelResult fuel}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (hstop : rustRuntimeRootContract context environment
      (.natRec motive base step targetResult.term) = none)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target targetResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.natRec motive base step target) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (targetResult.mapTerm fun t => .natRec motive base step t) (by omega)) ∧
      (RustRuntimeWhnfMultiStep context environment (.natRec motive base step target)
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (targetResult.mapTerm fun t => .natRec motive base step t) (by omega)).term ∧
        ∀ next, ¬ RustRuntimeRootStep context environment
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (targetResult.mapTerm fun t => .natRec motive base step t) (by omega)).term next) := by
  have hstopOriginal := hstop
  cases hterm : targetResult.term
  case natLit number =>
    cases number <;> simp [rustRuntimeRootContract, rustRootContract, hterm] at hstop
  all_goals
    simp [rustRuntimeRootContract, rustRootContract, hterm] at hstop
  all_goals
    constructor
    · simp [rustWhnfFuel, htargetEval, hterm]
    · have hstop' : rustRuntimeRootContract context environment
          (.natRec motive base step targetResult.term) = none := by
        simpa [hterm] using hstopOriginal
      simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] using
        (RustRuntimeWhnfMultiStep.natRecStuckBranch htargetTrace hstop')

/-- Neutral Fst heads return the normalized projection without contracting. -/
theorem rustWhnfFuel_fstStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {pair : RustTerm}
    {pairResult : WhnfFuelResult fuel}
    (hpairEval : rustWhnfFuel context environment fuel pair = some pairResult)
    (hstop : rustRuntimeRootContract context environment (.fst pairResult.term) = none)
    (hpairTrace : RustRuntimeWhnfMultiStep context environment pair pairResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.fst pair) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (pairResult.mapTerm RustTerm.fst) (by omega)) ∧
      (RustRuntimeWhnfMultiStep context environment (.fst pair)
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (pairResult.mapTerm RustTerm.fst) (by omega)).term ∧
        ∀ next, ¬ RustRuntimeRootStep context environment
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (pairResult.mapTerm RustTerm.fst) (by omega)).term next) := by
  have hstopOriginal := hstop
  cases hterm : pairResult.term <;>
    simp [rustRuntimeRootContract, rustRootContract, hterm] at hstop
  all_goals
    constructor
    · simp [rustWhnfFuel, hpairEval, hterm]
    · have hstop' : rustRuntimeRootContract context environment
          (.fst pairResult.term) = none := by
        simpa [hterm] using hstopOriginal
      simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] using
        (RustRuntimeWhnfMultiStep.fstStuckBranch hpairTrace hstop')

/-- Snd returns a neutral pair expression unchanged below the projection. -/
theorem rustWhnfFuel_sndStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {pair : RustTerm}
    {pairResult : WhnfFuelResult fuel}
    (hpairEval : rustWhnfFuel context environment fuel pair = some pairResult)
    (hstop : rustRuntimeRootContract context environment (.snd pairResult.term) = none)
    (hpairTrace : RustRuntimeWhnfMultiStep context environment pair pairResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.snd pair) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (pairResult.mapTerm RustTerm.snd) (by omega)) ∧
      (RustRuntimeWhnfMultiStep context environment (.snd pair)
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (pairResult.mapTerm RustTerm.snd) (by omega)).term ∧
        ∀ next, ¬ RustRuntimeRootStep context environment
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (pairResult.mapTerm RustTerm.snd) (by omega)).term next) := by
  have hstopOriginal := hstop
  cases hterm : pairResult.term <;>
    simp [rustRuntimeRootContract, rustRootContract, hterm] at hstop
  all_goals
    constructor
    · simp [rustWhnfFuel, hpairEval, hterm]
    · have hstop' : rustRuntimeRootContract context environment
          (.snd pairResult.term) = none := by
        simpa [hterm] using hstopOriginal
      simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] using
        (RustRuntimeWhnfMultiStep.sndStuckBranch hpairTrace hstop')

/-- EqRec with a neutral equation returns the cast around that normalized
equation, preserving all non-demanded fields. -/
theorem rustWhnfFuel_eqRecStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {type left motive proof value equation : RustTerm}
    {equationResult : WhnfFuelResult fuel}
    (hequationEval : rustWhnfFuel context environment fuel equation =
      some equationResult)
    (hstop : rustRuntimeRootContract context environment
      (.eqRec type left motive proof value equationResult.term) = none)
    (hequationTrace : RustRuntimeWhnfMultiStep context environment equation
      equationResult.term) :
    rustWhnfFuel context environment (fuel + 1)
      (.eqRec type left motive proof value equation) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (equationResult.mapTerm fun e => .eqRec type left motive proof value e) (by omega)) ∧
      (RustRuntimeWhnfMultiStep context environment
          (.eqRec type left motive proof value equation)
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (equationResult.mapTerm fun e => .eqRec type left motive proof value e) (by omega)).term ∧
        ∀ next, ¬ RustRuntimeRootStep context environment
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (equationResult.mapTerm fun e => .eqRec type left motive proof value e) (by omega)).term next) := by
  have hstopOriginal := hstop
  cases hterm : equationResult.term <;>
    simp [rustRuntimeRootContract, rustRootContract, hterm] at hstop
  all_goals
    constructor
    · simp [rustWhnfFuel, hequationEval, hterm]
    · have hstop' : rustRuntimeRootContract context environment
          (.eqRec type left motive proof value equationResult.term) = none := by
        simpa [hterm] using hstopOriginal
      simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] using
        (RustRuntimeWhnfMultiStep.eqRecStuckBranch hequationTrace hstop')

/-- A SumRec target that is neither injection returns with its normalized
target and no root contraction. -/
theorem rustWhnfFuel_sumRecStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {motive left right target : RustTerm} {targetResult : WhnfFuelResult fuel}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (hstop : rustRuntimeRootContract context environment
      (.sumRec motive left right targetResult.term) = none)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target targetResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.sumRec motive left right target) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (targetResult.mapTerm fun t => .sumRec motive left right t) (by omega)) ∧
      (RustRuntimeWhnfMultiStep context environment (.sumRec motive left right target)
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (targetResult.mapTerm fun t => .sumRec motive left right t) (by omega)).term ∧
        ∀ next, ¬ RustRuntimeRootStep context environment
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (targetResult.mapTerm fun t => .sumRec motive left right t) (by omega)).term next) := by
  have hstopOriginal := hstop
  cases hterm : targetResult.term <;>
    simp [rustRuntimeRootContract, rustRootContract, hterm] at hstop
  all_goals
    constructor
    · simp [rustWhnfFuel, htargetEval, hterm]
    · have hstop' : rustRuntimeRootContract context environment
          (.sumRec motive left right targetResult.term) = none := by
        simpa [hterm] using hstopOriginal
      simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] using
        (RustRuntimeWhnfMultiStep.sumRecStuckBranch htargetTrace hstop')

/-- UnitRec with a neutral target returns the eliminator around that
normalized target without evaluating the proof. -/
theorem rustWhnfFuel_unitRecStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat)
    {motive proof target : RustTerm} {targetResult : WhnfFuelResult fuel}
    (htargetEval : rustWhnfFuel context environment fuel target = some targetResult)
    (hstop : rustRuntimeRootContract context environment
      (.unitRec motive proof targetResult.term) = none)
    (htargetTrace : RustRuntimeWhnfMultiStep context environment target targetResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.unitRec motive proof target) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (targetResult.mapTerm fun t => .unitRec motive proof t) (by omega)) ∧
      (RustRuntimeWhnfMultiStep context environment (.unitRec motive proof target)
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (targetResult.mapTerm fun t => .unitRec motive proof t) (by omega)).term ∧
        ∀ next, ¬ RustRuntimeRootStep context environment
          (WhnfFuelResult.weakenTo fuel (fuel + 1)
            (targetResult.mapTerm fun t => .unitRec motive proof t) (by omega)).term next) := by
  have hstopOriginal := hstop
  cases hterm : targetResult.term <;>
    simp [rustRuntimeRootContract, rustRootContract, hterm] at hstop
  all_goals
    constructor
    · simp [rustWhnfFuel, htargetEval, hterm]
    · have hstop' : rustRuntimeRootContract context environment
          (.unitRec motive proof targetResult.term) = none := by
        simpa [hterm] using hstopOriginal
      simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] using
        (RustRuntimeWhnfMultiStep.unitRecStuckBranch htargetTrace hstop')

/-- An undefined or axiomatic constant remains unchanged and consumes only
the outer WHNF iteration. -/
theorem rustWhnfFuel_constStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) (name : String)
    (hdelta : deltaValue environment name = none) :
    rustWhnfFuel context environment (fuel + 1) (.const name) =
        some ⟨.const name, ⟨fuel, by omega⟩⟩ ∧
      (RustRuntimeWhnfMultiStep context environment (.const name) (.const name) ∧
        ∀ next, ¬ RustRuntimeRootStep context environment (.const name) next) := by
  constructor
  · simp [rustWhnfFuel, hdelta]
  · apply RustRuntimeWhnfMultiStep.endsAtStuckRoot (.refl _)
    simp [rustRuntimeRootContract, hdelta]

/-- A Bound without a stored runtime value is a stuck head and returns
unchanged. -/
theorem rustWhnfFuel_boundStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel index : Nat)
    (hlookup : lookupRuntimeValue context index = none) :
    rustWhnfFuel context environment (fuel + 1) (.bound index) =
        some ⟨.bound index, ⟨fuel, by omega⟩⟩ ∧
      (RustRuntimeWhnfMultiStep context environment (.bound index) (.bound index) ∧
        ∀ next, ¬ RustRuntimeRootStep context environment (.bound index) next) := by
  constructor
  · simp [rustWhnfFuel, liftedRuntimeValue, hlookup]
  · exact RustRuntimeWhnfMultiStep.boundStuckBranch hlookup

/-- EmptyRec's proof-normalization path returns a root-stuck eliminator; it
does not attempt to reduce an impossible case. -/
theorem rustWhnfFuel_emptyRecStuckBranch (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) {motive proof : RustTerm}
    {proofResult : WhnfFuelResult fuel}
    (hproofEval : rustWhnfFuel context environment fuel proof = some proofResult)
    (hproofTrace : RustRuntimeWhnfMultiStep context environment proof
      proofResult.term) :
    rustWhnfFuel context environment (fuel + 1) (.emptyRec motive proof) =
        some (WhnfFuelResult.weakenTo fuel (fuel + 1)
          (proofResult.mapTerm fun p => .emptyRec motive p) (by omega)) ∧
      (RustRuntimeWhnfMultiStep context environment (.emptyRec motive proof)
          (.emptyRec motive proofResult.term) ∧
        ∀ next, ¬ RustRuntimeRootStep context environment
          (.emptyRec motive proofResult.term) next) := by
  constructor
  · simp [rustWhnfFuel, hproofEval]
  · simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm] using
      (RustRuntimeWhnfMultiStep.emptyRecStuckBranch hproofTrace)

/-- Every successful result of the fuelled evaluator is represented by a
finite runtime WHNF sequence. The induction follows the shared fuel budget:
each recursive call receives a strictly smaller remainder. -/
theorem rustWhnfFuel_sound_terminal (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) (source : RustTerm)
    {result : WhnfFuelResult fuel}
    (heval : rustWhnfFuel context environment fuel source = some result) :
    RustRuntimeWhnfMultiStep context environment source result.term ∧
      ∀ next, ¬ RustRuntimeRootStep context environment result.term next := by
  induction fuel using Nat.strongRecOn generalizing source with
  | ind fuel ih =>
      cases fuel with
      | zero => simp [rustWhnfFuel] at heval
      | succ fuel =>
          have recursePair {n : Nat} (hn : n < fuel + 1) {term : RustTerm}
              {childResult : WhnfFuelResult n}
              (hcall : rustWhnfFuel context environment n term = some childResult) :
              RustRuntimeWhnfMultiStep context environment term childResult.term ∧
                ∀ next, ¬ RustRuntimeRootStep context environment childResult.term next :=
            ih n hn term hcall
          have recurse {n : Nat} (hn : n < fuel + 1) {term : RustTerm}
              {childResult : WhnfFuelResult n}
              (hcall : rustWhnfFuel context environment n term = some childResult) :
              RustRuntimeWhnfMultiStep context environment term childResult.term :=
            (recursePair hn hcall).1
          have recurseTerminal {n : Nat} (hn : n < fuel + 1) {term : RustTerm}
              {childResult : WhnfFuelResult n}
              (hcall : rustWhnfFuel context environment n term = some childResult) :
              ∀ next, ¬ RustRuntimeRootStep context environment childResult.term next :=
            (recursePair hn hcall).2
          have valueOutcome {term : RustTerm} (hvalue : RustWhnfValue term)
              {valueResult : WhnfFuelResult (fuel + 1)}
              (hvalueEval : rustWhnfFuel context environment (fuel + 1) term =
                some valueResult) :
              RustRuntimeWhnfMultiStep context environment term valueResult.term ∧
                ∀ next, ¬ RustRuntimeRootStep context environment valueResult.term next := by
            exact ⟨rustWhnfFuel_value_sound context environment fuel hvalue hvalueEval,
              (rustWhnfFuel_value_is_terminal context environment fuel hvalue hvalueEval).2⟩
          cases source with
          | sort level =>
              exact valueOutcome (RustWhnfValue.sort level) heval
          | bound index =>
              cases hlookup : lookupRuntimeValue context index with
              | none =>
                  simp [rustWhnfFuel, liftedRuntimeValue, hlookup] at heval
                  cases heval
                  have hbranch := rustWhnfFuel_boundStuckBranch
                    context environment fuel index hlookup
                  exact hbranch.2
              | some stored =>
                  let value := lift stored 0 (index + 1)
                  cases hchild : rustWhnfFuel context environment fuel value with
                  | none => simp [rustWhnfFuel, liftedRuntimeValue, hlookup, value, hchild]
                      at heval
                  | some childResult =>
                      simp [rustWhnfFuel, liftedRuntimeValue, hlookup, value, hchild]
                        at heval
                      cases heval
                      have htrace := recurse (by omega) hchild
                      have hlifted : liftedRuntimeValue context index = some value := by
                        simp [liftedRuntimeValue, hlookup, value]
                      have hbranch := rustWhnfFuel_contextValueBranch context environment fuel
                        index hlifted hchild htrace
                      exact ⟨hbranch.2, recurseTerminal (n := fuel) (by omega) hchild⟩
          | const name =>
              cases hdelta : deltaValue environment name with
              | none =>
                  simp [rustWhnfFuel, hdelta] at heval
                  cases heval
                  have hbranch := rustWhnfFuel_constStuckBranch
                    context environment fuel name hdelta
                  exact hbranch.2
              | some value =>
                  cases hchild : rustWhnfFuel context environment fuel value with
                  | none => simp [rustWhnfFuel, hdelta, hchild] at heval
                  | some childResult =>
                      simp [rustWhnfFuel, hdelta, hchild] at heval
                      cases heval
                      have hbranch := rustWhnfFuel_definitionBranch context environment fuel
                        hdelta hchild (recurse (by omega) hchild)
                      exact ⟨hbranch.2, recurseTerminal (n := fuel) (by omega) hchild⟩
          | app fn argument =>
              cases hfn : rustWhnfFuel context environment fuel fn with
              | none => simp [rustWhnfFuel, hfn] at heval
              | some functionResult =>
                  have hfnTrace := recurse (by omega) hfn
                  by_cases hLam : ∃ name domain body,
                      functionResult.term = .lam name domain body
                  · obtain ⟨name, domain, body, hhead⟩ := hLam
                    cases hbody : rustWhnfFuel context environment
                        functionResult.remaining.val (substTop argument body) with
                    | none => simp [rustWhnfFuel, hfn, hhead, hbody] at heval
                    | some bodyResult =>
                        simp [rustWhnfFuel, hfn, hhead, hbody] at heval
                        cases heval
                        have hbodyTrace := recurse
                          functionResult.remaining.isLt hbody
                        have hfnTrace' : RustRuntimeWhnfMultiStep context environment fn
                            (.lam name domain body) := by
                          simpa [hhead] using hfnTrace
                        have hbranch := rustWhnfFuel_appLambdaBranch context environment fuel
                          hfn hhead hbody hfnTrace' hbodyTrace
                        exact ⟨hbranch.2,
                          recurseTerminal functionResult.remaining.isLt hbody⟩
                  · have hnotLam : ∀ name domain body,
                        functionResult.term ≠ .lam name domain body := by
                      intro name domain body heq
                      exact hLam ⟨name, domain, body, heq⟩
                    simp [rustWhnfFuel, hfn, hnotLam] at heval
                    cases heval
                    exact (rustWhnfFuel_appStuckBranch context environment fuel
                      hfn hnotLam hfnTrace).2
          | lam name domain body =>
              exact valueOutcome (RustWhnfValue.lam name domain body) heval
          | pi name domain codomain =>
              exact valueOutcome (RustWhnfValue.pi name domain codomain) heval
          | letE name type value body =>
              cases hchild : rustWhnfFuel context environment fuel
                  (substTop value body) with
              | none => simp [rustWhnfFuel, hchild] at heval
              | some childResult =>
                  simp [rustWhnfFuel, hchild] at heval
                  cases heval
                  have hbranch := rustWhnfFuel_letBranch context environment fuel
                    (name := name) (type := type) hchild (recurse (by omega) hchild)
                  exact ⟨hbranch.2, recurseTerminal (n := fuel) (by omega) hchild⟩
          | natTy =>
              exact valueOutcome RustWhnfValue.natTy heval
          | zero =>
              exact valueOutcome RustWhnfValue.zero heval
          | succ predecessor =>
              exact valueOutcome (RustWhnfValue.succ predecessor) heval
          | natLit number =>
              exact valueOutcome (RustWhnfValue.natLit number) heval
          | natRec motive base step target =>
              cases htarget : rustWhnfFuel context environment fuel target with
              | none => simp [rustWhnfFuel, htarget] at heval
              | some targetResult =>
                  have htargetTrace := recurse (by omega) htarget
                  cases hterm : targetResult.term
                  case zero =>
                      cases hbase : rustWhnfFuel context environment
                          targetResult.remaining.val base with
                      | none => simp [rustWhnfFuel, htarget, hterm, hbase] at heval
                      | some baseResult =>
                          simp [rustWhnfFuel, htarget, hterm, hbase] at heval
                          cases heval
                          have hbaseTrace := recurse
                            targetResult.remaining.isLt hbase
                          have htargetTrace' : RustRuntimeWhnfMultiStep context environment
                              target .zero := by simpa [hterm] using htargetTrace
                          have hbranch := rustWhnfFuel_natRecZeroBranch context environment fuel
                            (motive := motive) (base := base) (step := step) (target := target)
                            htarget hterm hbase htargetTrace' hbaseTrace
                          exact ⟨hbranch.2,
                            recurseTerminal targetResult.remaining.isLt hbase⟩
                  case succ predecessor =>
                      let continuation : RustTerm := .app (.app step predecessor)
                        (.natRec motive base step predecessor)
                      cases hcontinue : rustWhnfFuel context environment
                          targetResult.remaining.val continuation with
                      | none => simp [rustWhnfFuel, htarget, hterm, continuation, hcontinue]
                          at heval
                      | some continuationResult =>
                          simp [rustWhnfFuel, htarget, hterm, continuation, hcontinue]
                            at heval
                          cases heval
                          have hcontinueTrace := recurse
                            targetResult.remaining.isLt hcontinue
                          have htargetTrace' : RustRuntimeWhnfMultiStep context environment
                              target (.succ predecessor) := by simpa [hterm] using htargetTrace
                          have hbranch := rustWhnfFuel_natRecSuccBranch context environment fuel
                            (motive := motive) (base := base) (step := step) (target := target)
                            htarget hterm hcontinue htargetTrace' hcontinueTrace
                          exact ⟨hbranch.2,
                            recurseTerminal targetResult.remaining.isLt hcontinue⟩
                  case natLit number =>
                      cases number with
                      | zero =>
                          cases hbase : rustWhnfFuel context environment
                              targetResult.remaining.val base with
                          | none => simp [rustWhnfFuel, htarget, hterm, hbase] at heval
                          | some baseResult =>
                              simp [rustWhnfFuel, htarget, hterm, hbase] at heval
                              cases heval
                              have hbaseTrace := recurse
                                targetResult.remaining.isLt hbase
                              have htargetTrace' : RustRuntimeWhnfMultiStep context environment
                                  target (.natLit 0) := by simpa [hterm] using htargetTrace
                              have hbranch := rustWhnfFuel_natRecNumeralZeroBranch context environment fuel
                                (motive := motive) (base := base) (step := step) (target := target)
                                htarget hterm hbase htargetTrace' hbaseTrace
                              exact ⟨hbranch.2,
                                recurseTerminal targetResult.remaining.isLt hbase⟩
                      | succ number =>
                          let predecessor : RustTerm := .natLit number
                          let continuation : RustTerm := .app (.app step predecessor)
                            (.natRec motive base step predecessor)
                          cases hcontinue : rustWhnfFuel context environment
                              targetResult.remaining.val continuation with
                          | none => simp [rustWhnfFuel, htarget, hterm,
                              predecessor, continuation, hcontinue] at heval
                          | some continuationResult =>
                              simp [rustWhnfFuel, htarget, hterm,
                                predecessor, continuation, hcontinue] at heval
                              cases heval
                              have hcontinueTrace := recurse
                                targetResult.remaining.isLt hcontinue
                              have htargetTrace' : RustRuntimeWhnfMultiStep context environment
                                  target (.natLit (number + 1)) := by
                                simpa [hterm] using htargetTrace
                              have hbranch := rustWhnfFuel_natRecNumeralSuccBranch context environment
                                fuel number (motive := motive) (base := base) (step := step)
                                (target := target) htarget hterm hcontinue
                                htargetTrace' hcontinueTrace
                              exact ⟨hbranch.2,
                                recurseTerminal targetResult.remaining.isLt hcontinue⟩
                  all_goals
                    have hstop : rustRuntimeRootContract context environment
                        (.natRec motive base step targetResult.term) = none := by
                      simp [rustRuntimeRootContract, rustRootContract, hterm]
                    simp [rustWhnfFuel, htarget, hterm] at heval
                    cases heval
                    exact (rustWhnfFuel_natRecStuckBranch context environment fuel
                      htarget hstop htargetTrace).2
          | eq type left right =>
              exact valueOutcome (RustWhnfValue.eq type left right) heval
          | refl type value =>
              exact valueOutcome (RustWhnfValue.refl type value) heval
          | eqRec type left motive proof value equation =>
              cases hequation : rustWhnfFuel context environment fuel equation with
              | none => simp [rustWhnfFuel, hequation] at heval
              | some equationResult =>
                  have hequationTrace := recurse (by omega) hequation
                  cases hterm : equationResult.term
                  case refl reflType reflValue =>
                      cases hproof : rustWhnfFuel context environment
                          equationResult.remaining.val proof with
                      | none => simp [rustWhnfFuel, hequation, hterm, hproof] at heval
                      | some proofResult =>
                          simp [rustWhnfFuel, hequation, hterm, hproof] at heval
                          cases heval
                          have hproofTrace := recurse
                            equationResult.remaining.isLt hproof
                          have hequationTrace' : RustRuntimeWhnfMultiStep context environment
                              equation (.refl reflType reflValue) := by
                            simpa [hterm] using hequationTrace
                          have hbranch := rustWhnfFuel_eqRecReflBranch context environment fuel
                            (type := type) (left := left) (motive := motive)
                            (proof := proof) (value := value) (equation := equation)
                            hequation hterm hproof hequationTrace' hproofTrace
                          exact ⟨hbranch.2,
                            recurseTerminal equationResult.remaining.isLt hproof⟩
                  all_goals
                    have hstop : rustRuntimeRootContract context environment
                        (.eqRec type left motive proof value equationResult.term) = none := by
                      simp [rustRuntimeRootContract, rustRootContract, hterm]
                    simp [rustWhnfFuel, hequation, hterm] at heval
                    cases heval
                    exact (rustWhnfFuel_eqRecStuckBranch context environment fuel
                      hequation hstop hequationTrace).2
          | empty =>
              exact valueOutcome RustWhnfValue.empty heval
          | emptyRec motive proof =>
              cases hproof : rustWhnfFuel context environment fuel proof with
              | none => simp [rustWhnfFuel, hproof] at heval
              | some proofResult =>
                  simp [rustWhnfFuel, hproof] at heval
                  cases heval
                  have hproofTrace := recurse (by omega) hproof
                  exact (rustWhnfFuel_emptyRecStuckBranch context environment fuel
                    hproof hproofTrace).2
          | unit =>
              exact valueOutcome RustWhnfValue.unit heval
          | star =>
              exact valueOutcome RustWhnfValue.star heval
          | unitRec motive proof target =>
              cases htarget : rustWhnfFuel context environment fuel target with
              | none => simp [rustWhnfFuel, htarget] at heval
              | some targetResult =>
                  have htargetTrace := recurse (by omega) htarget
                  cases hterm : targetResult.term
                  case star =>
                      cases hproof : rustWhnfFuel context environment
                          targetResult.remaining.val proof with
                      | none => simp [rustWhnfFuel, htarget, hterm, hproof] at heval
                      | some proofResult =>
                          simp [rustWhnfFuel, htarget, hterm, hproof] at heval
                          cases heval
                          have hproofTrace := recurse
                            targetResult.remaining.isLt hproof
                          have htargetTrace' : RustRuntimeWhnfMultiStep context environment
                              target .star := by simpa [hterm] using htargetTrace
                          have hbranch := rustWhnfFuel_unitRecStarBranch context environment fuel
                            (motive := motive) (proof := proof) (target := target)
                            htarget hterm hproof htargetTrace' hproofTrace
                          exact ⟨hbranch.2,
                            recurseTerminal targetResult.remaining.isLt hproof⟩
                  all_goals
                    have hstop : rustRuntimeRootContract context environment
                        (.unitRec motive proof targetResult.term) = none := by
                      simp [rustRuntimeRootContract, rustRootContract, hterm]
                    simp [rustWhnfFuel, htarget, hterm] at heval
                    cases heval
                    exact (rustWhnfFuel_unitRecStuckBranch context environment fuel
                      htarget hstop htargetTrace).2
          | sigma first second =>
              exact valueOutcome (RustWhnfValue.sigma first second) heval
          | pair sigmaType first second =>
              exact valueOutcome (RustWhnfValue.pair sigmaType first second) heval
          | fst pair =>
              cases hpair : rustWhnfFuel context environment fuel pair with
              | none => simp [rustWhnfFuel, hpair] at heval
              | some pairResult =>
                  have hpairTrace := recurse (by omega) hpair
                  cases hterm : pairResult.term
                  case pair sigmaType first second =>
                      cases hfirst : rustWhnfFuel context environment
                          pairResult.remaining.val first with
                      | none => simp [rustWhnfFuel, hpair, hterm, hfirst] at heval
                      | some firstResult =>
                          simp [rustWhnfFuel, hpair, hterm, hfirst] at heval
                          cases heval
                          have hfirstTrace := recurse
                            pairResult.remaining.isLt hfirst
                          have hpairTrace' : RustRuntimeWhnfMultiStep context environment pair
                              (.pair sigmaType first second) := by
                            simpa [hterm] using hpairTrace
                          have hbranch := rustWhnfFuel_fstPairBranch context environment fuel
                            hpair hterm hfirst hpairTrace' hfirstTrace
                          exact ⟨hbranch.2,
                            recurseTerminal pairResult.remaining.isLt hfirst⟩
                  all_goals
                    have hstop : rustRuntimeRootContract context environment
                        (.fst pairResult.term) = none := by
                      simp [rustRuntimeRootContract, rustRootContract, hterm]
                    simp [rustWhnfFuel, hpair, hterm] at heval
                    cases heval
                    exact (rustWhnfFuel_fstStuckBranch context environment fuel
                      hpair hstop hpairTrace).2
          | snd pair =>
              cases hpair : rustWhnfFuel context environment fuel pair with
              | none => simp [rustWhnfFuel, hpair] at heval
              | some pairResult =>
                  have hpairTrace := recurse (by omega) hpair
                  cases hterm : pairResult.term
                  case pair sigmaType first second =>
                      cases hsecond : rustWhnfFuel context environment
                          pairResult.remaining.val second with
                      | none => simp [rustWhnfFuel, hpair, hterm, hsecond] at heval
                      | some secondResult =>
                          simp [rustWhnfFuel, hpair, hterm, hsecond] at heval
                          cases heval
                          have hsecondTrace := recurse
                            pairResult.remaining.isLt hsecond
                          have hpairTrace' : RustRuntimeWhnfMultiStep context environment pair
                              (.pair sigmaType first second) := by
                            simpa [hterm] using hpairTrace
                          have hbranch := rustWhnfFuel_sndPairBranch context environment fuel
                            hpair hterm hsecond hpairTrace' hsecondTrace
                          exact ⟨hbranch.2,
                            recurseTerminal pairResult.remaining.isLt hsecond⟩
                  all_goals
                    have hstop : rustRuntimeRootContract context environment
                        (.snd pairResult.term) = none := by
                      simp [rustRuntimeRootContract, rustRootContract, hterm]
                    simp [rustWhnfFuel, hpair, hterm] at heval
                    cases heval
                    exact (rustWhnfFuel_sndStuckBranch context environment fuel
                      hpair hstop hpairTrace).2
          | sum left right =>
              exact valueOutcome (RustWhnfValue.sum left right) heval
          | inl right value =>
              exact valueOutcome (RustWhnfValue.inl right value) heval
          | inr left value =>
              exact valueOutcome (RustWhnfValue.inr left value) heval
          | sumRec motive left right target =>
              cases htarget : rustWhnfFuel context environment fuel target with
              | none => simp [rustWhnfFuel, htarget] at heval
              | some targetResult =>
                  have htargetTrace := recurse (by omega) htarget
                  cases hterm : targetResult.term
                  case inl sumType value =>
                      cases hhandler : rustWhnfFuel context environment
                          targetResult.remaining.val (.app left value) with
                      | none => simp [rustWhnfFuel, htarget, hterm, hhandler] at heval
                      | some handlerResult =>
                          simp [rustWhnfFuel, htarget, hterm, hhandler] at heval
                          cases heval
                          have hhandlerTrace := recurse
                            targetResult.remaining.isLt hhandler
                          have htargetTrace' : RustRuntimeWhnfMultiStep context environment
                              target (.inl sumType value) := by
                            simpa [hterm] using htargetTrace
                          have hbranch := rustWhnfFuel_sumRecInlBranch context environment fuel
                            (motive := motive) (left := left) (right := right)
                            (target := target) htarget hterm hhandler
                            htargetTrace' hhandlerTrace
                          exact ⟨hbranch.2,
                            recurseTerminal targetResult.remaining.isLt hhandler⟩
                  case inr sumType value =>
                      cases hhandler : rustWhnfFuel context environment
                          targetResult.remaining.val (.app right value) with
                      | none => simp [rustWhnfFuel, htarget, hterm, hhandler] at heval
                      | some handlerResult =>
                          simp [rustWhnfFuel, htarget, hterm, hhandler] at heval
                          cases heval
                          have hhandlerTrace := recurse
                            targetResult.remaining.isLt hhandler
                          have htargetTrace' : RustRuntimeWhnfMultiStep context environment
                              target (.inr sumType value) := by
                            simpa [hterm] using htargetTrace
                          have hbranch := rustWhnfFuel_sumRecInrBranch context environment fuel
                            (motive := motive) (left := left) (right := right)
                            (target := target) htarget hterm hhandler
                            htargetTrace' hhandlerTrace
                          exact ⟨hbranch.2,
                            recurseTerminal targetResult.remaining.isLt hhandler⟩
                  all_goals
                    have hstop : rustRuntimeRootContract context environment
                        (.sumRec motive left right targetResult.term) = none := by
                      simp [rustRuntimeRootContract, rustRootContract, hterm]
                    simp [rustWhnfFuel, htarget, hterm] at heval
                    cases heval
                    exact (rustWhnfFuel_sumRecStuckBranch context environment fuel
                      htarget hstop htargetTrace).2
          | sigmaRec sigmaTy motive branch target =>
              cases htarget : rustWhnfFuel context environment fuel target with
              | none => simp [rustWhnfFuel, htarget] at heval
              | some targetResult =>
                  have htargetTrace := recurse (by omega) htarget
                  cases hterm : targetResult.term with
                  | pair pairTy first second =>
                      cases hhandler : rustWhnfFuel context environment
                          targetResult.remaining.val (.app (.app branch first) second) with
                      | none => simp [rustWhnfFuel, htarget, hterm, hhandler] at heval
                      | some handlerResult =>
                          simp [rustWhnfFuel, htarget, hterm, hhandler] at heval
                          cases heval
                          have hhandlerTrace := recurse targetResult.remaining.isLt hhandler
                          have htargetTrace' : RustRuntimeWhnfMultiStep context environment
                              target (.pair pairTy first second) := by
                            simpa [hterm] using htargetTrace
                          have hbranch := RustRuntimeWhnfMultiStep.sigmaRecPairBranch
                            (sigmaTy := sigmaTy) (motive := motive) (branch := branch)
                            (target := target) (pairTy := pairTy) (first := first)
                            (second := second) (result := handlerResult.term)
                            htargetTrace' hhandlerTrace
                          exact ⟨by simpa [WhnfFuelResult.weakenTo] using hbranch,
                            recurseTerminal targetResult.remaining.isLt hhandler⟩
                  | _ =>
                      have hstop : rustRuntimeRootContract context environment
                          (.sigmaRec sigmaTy motive branch targetResult.term) = none := by
                        simp [rustRuntimeRootContract, rustRootContract, hterm]
                      simp [rustWhnfFuel, htarget, hterm] at heval
                      cases heval
                      simpa [WhnfFuelResult.weakenTo, WhnfFuelResult.mapTerm, hterm] using
                        (RustRuntimeWhnfMultiStep.sigmaRecStuckBranch htargetTrace hstop)

/-- Backwards-compatible trace projection of the stronger soundness theorem. -/
theorem rustWhnfFuel_sound (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) (source : RustTerm)
    {result : WhnfFuelResult fuel}
    (heval : rustWhnfFuel context environment fuel source = some result) :
    RustRuntimeWhnfMultiStep context environment source result.term :=
  (rustWhnfFuel_sound_terminal context environment fuel source heval).1

/-- A successful fuelled WHNF evaluation in a successfully validated global
environment yields a finite Lean runtime reduction after local instantiation.
Local-value unfolding contributes stuttering steps, while global declarations
remain in the original erased environment. -/
theorem rustWhnfFuel_instantiated_trace
    (context : RustRuntimeContext) (environment : RustEnvironment)
    (hvalidated : SuccessfulValidationTrace environment)
    (fuel : Nat) (source : RustTerm) {result : WhnfFuelResult fuel}
    (heval : rustWhnfFuel context environment fuel source = some result) :
    MiniKernel.DependentPi.MultiStep
      (LeanRuntimeWhnfStep (eraseEnvironment environment))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase result.term)) := by
  have htrace := RustRuntimeWhnfMultiStep.instantiate_toLeanMultiStep
    (rustWhnfFuel_sound context environment fuel source heval)
  rw [hvalidated.instantiate_erasedEnvironment_eq context] at htrace
  exact htrace

/-- The same fuelled evaluator simulation using the evaluator-faithful Lean
relation with root-only reductions and explicit local-value stuttering. -/
theorem rustWhnfFuel_instantiated_eval_trace
    (context : RustRuntimeContext) (environment : RustEnvironment)
    (hvalidated : SuccessfulValidationTrace environment)
    (fuel : Nat) (source : RustTerm) {result : WhnfFuelResult fuel}
    (heval : rustWhnfFuel context environment fuel source = some result) :
    MiniKernel.DependentPi.MultiStep
      (LeanRuntimeWhnfEvalStep (eraseEnvironment environment))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase result.term)) := by
  have htrace := RustRuntimeWhnfMultiStep.instantiate_toLeanEvalMultiStep
    (rustWhnfFuel_sound context environment fuel source heval)
  rw [hvalidated.instantiate_erasedEnvironment_eq context] at htrace
  exact htrace

/-- Every successful fuelled evaluation has a finite Lean trace whose local
unfolding rules are indexed by the same concrete runtime context used by the
executable model. This avoids the deliberately broader context-free rule and
does not rely on validation or environment-instantiation side conditions. -/
theorem rustWhnfFuel_exact_context_trace
    (context : RustRuntimeContext) (environment : RustEnvironment)
    (fuel : Nat) (source : RustTerm) {result : WhnfFuelResult fuel}
    (heval : rustWhnfFuel context environment fuel source = some result) :
    MiniKernel.DependentPi.MultiStep
      (LeanRuntimeWhnfEvalStepIn context (eraseEnvironment environment))
      (erase source) (erase result.term) :=
  RustRuntimeWhnfMultiStep.erase_toLeanEvalMultiStepIn
    (rustWhnfFuel_sound context environment fuel source heval)

/-- With no runtime let context, runtime WHNF steps are ordinary
environment-aware WHNF steps. The impossible context-value case is ruled out
by the empty lookup. -/
theorem RustRuntimeWhnfStep.emptyContext_toEnv {environment : RustEnvironment}
    {source target : RustTerm}
    (h : RustRuntimeWhnfStep [] environment source target) :
    RustEnvWhnfStep environment source target := by
  induction h with
  | environment hstep => exact hstep
  | contextValue hstep =>
      cases hstep with
      | value index value hlookup => simp [lookupRuntimeValue] at hlookup
  | appFunction _ ih => exact .appFunction ih
  | natRecTarget _ ih => exact .natRecTarget ih
  | eqRecTarget _ ih => exact .eqRecTarget ih
  | fstTarget _ ih => exact .fstTarget ih
  | sndTarget _ ih => exact .sndTarget ih
  | sumRecTarget _ ih => exact .sumRecTarget ih
  | sigmaRecTarget _ ih => exact .sigmaRecTarget ih
  | unitRecTarget _ ih => exact .unitRecTarget ih
  | emptyRecProof _ ih => exact .emptyRecProof ih

/-- A runtime context with no stored values cannot contribute a local
unfolding step, so its runtime WHNF relation still reduces to environment
WHNF. -/
theorem RustRuntimeWhnfStep.noValues_toEnv {context : RustRuntimeContext}
    (hvalues : ∀ index, lookupRuntimeValue context index = none)
    {environment : RustEnvironment} {source target : RustTerm}
    (h : RustRuntimeWhnfStep context environment source target) :
    RustEnvWhnfStep environment source target := by
  induction h with
  | environment hstep => exact hstep
  | contextValue hstep =>
      cases hstep with
      | value index value hlookup => rw [hvalues index] at hlookup; cases hlookup
  | appFunction _ ih => exact .appFunction ih
  | natRecTarget _ ih => exact .natRecTarget ih
  | eqRecTarget _ ih => exact .eqRecTarget ih
  | fstTarget _ ih => exact .fstTarget ih
  | sndTarget _ ih => exact .sndTarget ih
  | sumRecTarget _ ih => exact .sumRecTarget ih
  | sigmaRecTarget _ ih => exact .sigmaRecTarget ih
  | unitRecTarget _ ih => exact .unitRecTarget ih
  | emptyRecProof _ ih => exact .emptyRecProof ih

/-- The same empty-context reduction holds for finite evaluator traces. -/
theorem RustRuntimeWhnfMultiStep.emptyContext_toEnv {environment : RustEnvironment}
    {source target : RustTerm}
    (h : RustRuntimeWhnfMultiStep [] environment source target) :
    RustEnvWhnfMultiStep environment source target := by
  induction h with
  | refl term => exact .refl term
  | tail hstep _ ih => exact .tail hstep.emptyContext_toEnv ih

/-- Finite runtime WHNF traces under an all-variable context similarly
translate to global-environment WHNF traces. -/
theorem RustRuntimeWhnfMultiStep.noValues_toEnv {context : RustRuntimeContext}
    (hvalues : ∀ index, lookupRuntimeValue context index = none)
    {environment : RustEnvironment} {source target : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment source target) :
    RustEnvWhnfMultiStep environment source target := by
  induction h with
  | refl term => exact .refl term
  | tail hstep _ ih => exact .tail (hstep.noValues_toEnv hvalues) ih

/-- If a successful fuelled WHNF run reaches a known term shape, its source
type is scoped-convertible to that shape in the runtime context. The context
must be well formed and contain no let values, so the trace is interpreted as
ordinary environment WHNF and preserved by compatible reduction. -/
theorem rustWhnfFuel_toScopedConversion_sum
    (runtimeContext : RustRuntimeContext)
    (hvalues : ∀ index, lookupRuntimeValue runtimeContext index = none)
    {sourceType target : RustTerm} (fuel : Nat)
    {result : WhnfFuelResult fuel}
    (hsourceScoped : MiniKernel.Scoped (contextTypes runtimeContext).length
      (erase sourceType))
    (htargetScoped : MiniKernel.Scoped (contextTypes runtimeContext).length
      (erase target))
    (heval : rustWhnfFuel runtimeContext [] fuel sourceType = some result)
    (hshape : result.term = target) :
    MiniKernel.DependentPi.ScopedConv (contextTypes runtimeContext).length
      (erase sourceType) (erase target) := by
  have htrace := rustWhnfFuel_sound runtimeContext [] fuel sourceType heval
  have henvTrace := htrace.noValues_toEnv hvalues
  have hshapeTrace : RustEnvWhnfMultiStep [] sourceType target := by
    simpa [hshape] using henvTrace
  have hconv := hshapeTrace.empty_scopedConv
    (contextTypes runtimeContext).length hsourceScoped htargetScoped
  exact hconv

/-- If two well-scoped runtime types have successful fuelled WHNF runs to the
same syntactic result, then they are scoped-convertible after local-definition
instantiation. This models the common-normal-form slice of executable type
comparison. -/
theorem rustWhnfFuel_commonTarget_instantiated_scopedConv
    (runtimeContext : RustRuntimeContext)
    {left right common : RustTerm}
    {leftFuel rightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = common)
    (hrightShape : rightResult.term = common) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left common := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right common := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftConv := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightConv := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftConv.1
      (MiniKernel.DependentPi.Conv.symm hrightConv.1),
    hleftConv.2.1, hrightConv.2.1⟩

/-- Algorithm-shaped successor case: independently normalized numeric fields
are combined by successor congruence after both whole terms reach successors. -/
theorem rustDefeq_successor_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right numberLeft numberRight : RustTerm}
    {leftFuel rightFuel numberLeftFuel numberRightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    {numberLeftResult : WhnfFuelResult numberLeftFuel}
    {numberRightResult : WhnfFuelResult numberRightFuel}
    {numberCommon : RustTerm}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .succ numberLeft)
    (hrightShape : rightResult.term = .succ numberRight)
    (hnumberLeftWhnf : rustWhnfFuel runtimeContext [] numberLeftFuel numberLeft =
      some numberLeftResult)
    (hnumberRightWhnf : rustWhnfFuel runtimeContext [] numberRightFuel numberRight =
      some numberRightResult)
    (hnumberLeftShape : numberLeftResult.term = numberCommon)
    (hnumberRightShape : numberRightResult.term = numberCommon) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left (.succ numberLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right (.succ numberRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.succ (instantiateRuntimeTerm runtimeContext (erase numberLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.succ (instantiateRuntimeTerm runtimeContext (erase numberRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ] using
      hrightOuter.1
  have hleftNumberScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase numberLeft)) := by
    simpa [MiniKernel.Scoped, hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_succ] using
      hleftOuter.2.2
  have hrightNumberScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase numberRight)) := by
    simpa [MiniKernel.Scoped, hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_succ] using
      hrightOuter.2.2
  have hnumberConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hleftNumberScoped hrightNumberScoped hnumberLeftWhnf hnumberRightWhnf
      hnumberLeftShape hnumberRightShape
  have hsuccConv : MiniKernel.DependentPi.Conv
      (.succ (instantiateRuntimeTerm runtimeContext (erase numberLeft)))
      (.succ (instantiateRuntimeTerm runtimeContext (erase numberRight))) :=
    MiniKernel.DependentPi.Conv.succ hnumberConv.1
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hsuccConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Structural lambda comparison preserves the binder cutoff: the domain
conversion is at the current runtime context and the body conversion beneath
the lambda binder. -/
theorem rustDefeq_lambda_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftName rightName : String}
    {leftFuel rightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .lam leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .lam rightName domainRight bodyRight)
    (hdomainConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase domainLeft))
      (instantiateRuntimeTerm runtimeContext (erase domainRight)))
    (hbodyConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux runtimeContext 1 (erase bodyLeft))
      (instantiateRuntimeTermAux runtimeContext 1 (erase bodyRight))) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left
      (.lam leftName domainLeft bodyLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right
      (.lam rightName domainRight bodyRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.lam (instantiateRuntimeTerm runtimeContext (erase domainLeft))
        (instantiateRuntimeTermAux runtimeContext 1 (erase bodyLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_lam] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.lam (instantiateRuntimeTerm runtimeContext (erase domainRight))
        (instantiateRuntimeTermAux runtimeContext 1 (erase bodyRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_lam] using
      hrightOuter.1
  have hlamConv : MiniKernel.DependentPi.Conv
      (.lam (instantiateRuntimeTerm runtimeContext (erase domainLeft))
        (instantiateRuntimeTermAux runtimeContext 1 (erase bodyLeft)))
      (.lam (instantiateRuntimeTerm runtimeContext (erase domainRight))
        (instantiateRuntimeTermAux runtimeContext 1 (erase bodyRight))) :=
    MiniKernel.DependentPi.Conv.lam hdomainConv hbodyConv
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hlamConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Lambda comparison derives field conversions from successful fuelled WHNF
runs in any runtime context when the recursive sources are scoped in their
respective instantiated contexts. The body runs beneath a fresh assumption. -/
theorem rustDefeq_lambda_fields_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftName rightName : String}
    {leftFuel rightFuel domainLeftFuel domainRightFuel bodyLeftFuel bodyRightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    {domainLeftResult : WhnfFuelResult domainLeftFuel}
    {domainRightResult : WhnfFuelResult domainRightFuel}
    {bodyLeftResult : WhnfFuelResult bodyLeftFuel}
    {bodyRightResult : WhnfFuelResult bodyRightFuel}
    {domainCommon bodyCommon : RustTerm}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .lam leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .lam rightName domainRight bodyRight)
    (hdomainLeftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase domainLeft)))
    (hdomainRightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase domainRight)))
    (hdomainLeftWhnf : rustWhnfFuel runtimeContext [] domainLeftFuel domainLeft =
      some domainLeftResult)
    (hdomainRightWhnf : rustWhnfFuel runtimeContext [] domainRightFuel domainRight =
      some domainRightResult)
    (hdomainLeftShape : domainLeftResult.term = domainCommon)
    (hdomainRightShape : domainRightResult.term = domainCommon)
    (hbodyLeftScoped : MiniKernel.Scoped
      (instantiatedRuntimeContext
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)).length
      (instantiateRuntimeTerm
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)
        (erase bodyLeft)))
    (hbodyRightScoped : MiniKernel.Scoped
      (instantiatedRuntimeContext
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)).length
      (instantiateRuntimeTerm
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)
        (erase bodyRight)))
    (hbodyLeftWhnf : rustWhnfFuel
      ({ ty := domainLeft, value := none } :: runtimeContext) [] bodyLeftFuel bodyLeft =
        some bodyLeftResult)
    (hbodyRightWhnf : rustWhnfFuel
      ({ ty := domainLeft, value := none } :: runtimeContext) [] bodyRightFuel bodyRight =
        some bodyRightResult)
    (hbodyLeftShape : bodyLeftResult.term = bodyCommon)
    (hbodyRightShape : bodyRightResult.term = bodyCommon) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hdomainConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hdomainLeftScoped hdomainRightScoped hdomainLeftWhnf hdomainRightWhnf
      hdomainLeftShape hdomainRightShape
  let bodyContext : RustRuntimeContext :=
    ({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext
  have hbodyLeftInst : instantiateRuntimeTerm bodyContext (erase bodyLeft) =
      instantiateRuntimeTermAux runtimeContext 1 (erase bodyLeft) := by
    rfl
  have hbodyRightInst : instantiateRuntimeTerm bodyContext (erase bodyRight) =
      instantiateRuntimeTermAux runtimeContext 1 (erase bodyRight) := by
    rfl
  have hbodyConv := rustWhnfFuel_commonTarget_instantiated_scopedConv bodyContext
    (by simpa [bodyContext] using hbodyLeftScoped)
    (by simpa [bodyContext] using hbodyRightScoped)
    hbodyLeftWhnf hbodyRightWhnf hbodyLeftShape hbodyRightShape
  have hbodyConv' : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux runtimeContext 1 (erase bodyLeft))
      (instantiateRuntimeTermAux runtimeContext 1 (erase bodyRight)) := by
    simpa [hbodyLeftInst, hbodyRightInst] using hbodyConv.1
  exact rustDefeq_lambda_afterFuelledWhnf runtimeContext hleftScoped hrightScoped
    hleftWhnf hrightWhnf hleftShape hrightShape hdomainConv.1 hbodyConv'

/-- Structural dependent-function comparison uses the same binder-aware
instantiation as lambda comparison, retaining the codomain's shifted cutoff. -/
theorem rustDefeq_pi_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right domainLeft codomainLeft domainRight codomainRight : RustTerm}
    {leftName rightName : String}
    {leftFuel rightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .pi leftName domainLeft codomainLeft)
    (hrightShape : rightResult.term = .pi rightName domainRight codomainRight)
    (hdomainConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase domainLeft))
      (instantiateRuntimeTerm runtimeContext (erase domainRight)))
    (hcodomainConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft))
      (instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight))) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left
      (.pi leftName domainLeft codomainLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right
      (.pi rightName domainRight codomainRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.pi (instantiateRuntimeTerm runtimeContext (erase domainLeft))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pi] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.pi (instantiateRuntimeTerm runtimeContext (erase domainRight))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pi] using
      hrightOuter.1
  have hpiConv : MiniKernel.DependentPi.Conv
      (.pi (instantiateRuntimeTerm runtimeContext (erase domainLeft))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft)))
      (.pi (instantiateRuntimeTerm runtimeContext (erase domainRight))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight))) :=
    MiniKernel.DependentPi.Conv.pi hdomainConv hcodomainConv
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hpiConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Dependent Pi comparison derives field conversions from successful
fuelled WHNF runs in any runtime context when the recursive sources are scoped
in their respective instantiated contexts. The codomain runs beneath a fresh
assumption. -/
theorem rustDefeq_pi_fields_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right domainLeft codomainLeft domainRight codomainRight : RustTerm}
    {leftName rightName : String}
    {leftFuel rightFuel domainLeftFuel domainRightFuel codomainLeftFuel codomainRightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    {domainLeftResult : WhnfFuelResult domainLeftFuel}
    {domainRightResult : WhnfFuelResult domainRightFuel}
    {codomainLeftResult : WhnfFuelResult codomainLeftFuel}
    {codomainRightResult : WhnfFuelResult codomainRightFuel}
    {domainCommon codomainCommon : RustTerm}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .pi leftName domainLeft codomainLeft)
    (hrightShape : rightResult.term = .pi rightName domainRight codomainRight)
    (hdomainLeftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase domainLeft)))
    (hdomainRightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase domainRight)))
    (hdomainLeftWhnf : rustWhnfFuel runtimeContext [] domainLeftFuel domainLeft =
      some domainLeftResult)
    (hdomainRightWhnf : rustWhnfFuel runtimeContext [] domainRightFuel domainRight =
      some domainRightResult)
    (hdomainLeftShape : domainLeftResult.term = domainCommon)
    (hdomainRightShape : domainRightResult.term = domainCommon)
    (hcodomainLeftScoped : MiniKernel.Scoped
      (instantiatedRuntimeContext
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)).length
      (instantiateRuntimeTerm
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)
        (erase codomainLeft)))
    (hcodomainRightScoped : MiniKernel.Scoped
      (instantiatedRuntimeContext
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)).length
      (instantiateRuntimeTerm
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)
        (erase codomainRight)))
    (hcodomainLeftWhnf : rustWhnfFuel
      ({ ty := domainLeft, value := none } :: runtimeContext) [] codomainLeftFuel codomainLeft =
        some codomainLeftResult)
    (hcodomainRightWhnf : rustWhnfFuel
      ({ ty := domainLeft, value := none } :: runtimeContext) [] codomainRightFuel codomainRight =
        some codomainRightResult)
    (hcodomainLeftShape : codomainLeftResult.term = codomainCommon)
    (hcodomainRightShape : codomainRightResult.term = codomainCommon) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hdomainConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hdomainLeftScoped hdomainRightScoped hdomainLeftWhnf hdomainRightWhnf
      hdomainLeftShape hdomainRightShape
  let binderContext : RustRuntimeContext :=
    ({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext
  have hcodomainLeftInst : instantiateRuntimeTerm binderContext (erase codomainLeft) =
      instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft) := by
    rfl
  have hcodomainRightInst : instantiateRuntimeTerm binderContext (erase codomainRight) =
      instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight) := by
    rfl
  have hcodomainConv := rustWhnfFuel_commonTarget_instantiated_scopedConv binderContext
    (by simpa [binderContext] using hcodomainLeftScoped)
    (by simpa [binderContext] using hcodomainRightScoped)
    hcodomainLeftWhnf hcodomainRightWhnf hcodomainLeftShape hcodomainRightShape
  have hcodomainConv' : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft))
      (instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight)) := by
    simpa [hcodomainLeftInst, hcodomainRightInst] using hcodomainConv.1
  exact rustDefeq_pi_afterFuelledWhnf runtimeContext hleftScoped hrightScoped
    hleftWhnf hrightWhnf hleftShape hrightShape hdomainConv.1 hcodomainConv'

/-- Structural dependent-pair comparison combines domain and codomain
conversions, shifting the codomain beneath the binder. -/
theorem rustDefeq_sigma_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right domainLeft codomainLeft domainRight codomainRight : RustTerm}
    {leftFuel rightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .sigma domainLeft codomainLeft)
    (hrightShape : rightResult.term = .sigma domainRight codomainRight)
    (hdomainConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase domainLeft))
      (instantiateRuntimeTerm runtimeContext (erase domainRight)))
    (hcodomainConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft))
      (instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight))) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left
      (.sigma domainLeft codomainLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right
      (.sigma domainRight codomainRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.sigma (instantiateRuntimeTerm runtimeContext (erase domainLeft))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sigma] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.sigma (instantiateRuntimeTerm runtimeContext (erase domainRight))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sigma] using
      hrightOuter.1
  have hsigmaConv : MiniKernel.DependentPi.Conv
      (.sigma (instantiateRuntimeTerm runtimeContext (erase domainLeft))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft)))
      (.sigma (instantiateRuntimeTerm runtimeContext (erase domainRight))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight))) :=
    MiniKernel.DependentPi.Conv.sigma hdomainConv hcodomainConv
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hsigmaConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Sigma comparison derives field conversions from fuelled WHNF runs in any
runtime context. The codomain comparison runs beneath a fresh assumption. -/
theorem rustDefeq_sigma_fields_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right domainLeft codomainLeft domainRight codomainRight : RustTerm}
    {leftFuel rightFuel domainLeftFuel domainRightFuel codomainLeftFuel codomainRightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    {domainLeftResult : WhnfFuelResult domainLeftFuel}
    {domainRightResult : WhnfFuelResult domainRightFuel}
    {codomainLeftResult : WhnfFuelResult codomainLeftFuel}
    {codomainRightResult : WhnfFuelResult codomainRightFuel}
    {domainCommon codomainCommon : RustTerm}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .sigma domainLeft codomainLeft)
    (hrightShape : rightResult.term = .sigma domainRight codomainRight)
    (hdomainLeftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase domainLeft)))
    (hdomainRightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase domainRight)))
    (hdomainLeftWhnf : rustWhnfFuel runtimeContext [] domainLeftFuel domainLeft =
      some domainLeftResult)
    (hdomainRightWhnf : rustWhnfFuel runtimeContext [] domainRightFuel domainRight =
      some domainRightResult)
    (hdomainLeftShape : domainLeftResult.term = domainCommon)
    (hdomainRightShape : domainRightResult.term = domainCommon)
    (hcodomainLeftScoped : MiniKernel.Scoped
      (instantiatedRuntimeContext
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)).length
      (instantiateRuntimeTerm
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)
        (erase codomainLeft)))
    (hcodomainRightScoped : MiniKernel.Scoped
      (instantiatedRuntimeContext
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)).length
      (instantiateRuntimeTerm
        (({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext)
        (erase codomainRight)))
    (hcodomainLeftWhnf : rustWhnfFuel
      ({ ty := domainLeft, value := none } :: runtimeContext) [] codomainLeftFuel codomainLeft =
        some codomainLeftResult)
    (hcodomainRightWhnf : rustWhnfFuel
      ({ ty := domainLeft, value := none } :: runtimeContext) [] codomainRightFuel codomainRight =
        some codomainRightResult)
    (hcodomainLeftShape : codomainLeftResult.term = codomainCommon)
    (hcodomainRightShape : codomainRightResult.term = codomainCommon) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hdomainConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hdomainLeftScoped hdomainRightScoped hdomainLeftWhnf hdomainRightWhnf
      hdomainLeftShape hdomainRightShape
  let binderContext : RustRuntimeContext :=
    ({ ty := domainLeft, value := none } : RustContextEntry) :: runtimeContext
  have hleftCodomainInst : instantiateRuntimeTerm binderContext (erase codomainLeft) =
      instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft) := by
    rfl
  have hrightCodomainInst : instantiateRuntimeTerm binderContext (erase codomainRight) =
      instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight) := by
    rfl
  have hcodomainConv := rustWhnfFuel_commonTarget_instantiated_scopedConv binderContext
    (by simpa [binderContext] using hcodomainLeftScoped)
    (by simpa [binderContext] using hcodomainRightScoped)
    hcodomainLeftWhnf hcodomainRightWhnf hcodomainLeftShape hcodomainRightShape
  have hcodomainConv' : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux runtimeContext 1 (erase codomainLeft))
      (instantiateRuntimeTermAux runtimeContext 1 (erase codomainRight)) := by
    simpa [hleftCodomainInst, hrightCodomainInst] using hcodomainConv.1
  exact rustDefeq_sigma_afterFuelledWhnf runtimeContext hleftScoped hrightScoped
    hleftWhnf hrightWhnf hleftShape hrightShape hdomainConv.1 hcodomainConv'

/-- Sum comparison derives both component conversions from fuelled WHNF runs
in any runtime context. -/
theorem rustDefeq_sum_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right leftA leftB rightA rightB : RustTerm}
    {leftFuel rightFuel leftAFuel rightAFuel leftBFuel rightBFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    {leftAResult : WhnfFuelResult leftAFuel} {rightAResult : WhnfFuelResult rightAFuel}
    {leftBResult : WhnfFuelResult leftBFuel} {rightBResult : WhnfFuelResult rightBFuel}
    {commonA commonB : RustTerm}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .sum leftA leftB)
    (hrightShape : rightResult.term = .sum rightA rightB)
    (hleftAWhnf : rustWhnfFuel runtimeContext [] leftAFuel leftA = some leftAResult)
    (hrightAWhnf : rustWhnfFuel runtimeContext [] rightAFuel rightA = some rightAResult)
    (hleftAShape : leftAResult.term = commonA)
    (hrightAShape : rightAResult.term = commonA)
    (hleftBWhnf : rustWhnfFuel runtimeContext [] leftBFuel leftB = some leftBResult)
    (hrightBWhnf : rustWhnfFuel runtimeContext [] rightBFuel rightB = some rightBResult)
    (hleftBShape : leftBResult.term = commonB)
    (hrightBShape : rightBResult.term = commonB) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left (.sum leftA leftB) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right (.sum rightA rightB) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.sum (instantiateRuntimeTerm runtimeContext (erase leftA))
        (instantiateRuntimeTerm runtimeContext (erase leftB))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sum] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.sum (instantiateRuntimeTerm runtimeContext (erase rightA))
        (instantiateRuntimeTerm runtimeContext (erase rightB))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sum] using
      hrightOuter.1
  have hleftSumScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (.sum (instantiateRuntimeTerm runtimeContext (erase leftA))
        (instantiateRuntimeTerm runtimeContext (erase leftB))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sum] using
      hleftOuter.2.2
  have hrightSumScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (.sum (instantiateRuntimeTerm runtimeContext (erase rightA))
        (instantiateRuntimeTerm runtimeContext (erase rightB))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sum] using
      hrightOuter.2.2
  change MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase leftA)) ∧
    MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase leftB)) at hleftSumScoped
  change MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase rightA)) ∧
    MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase rightB)) at hrightSumScoped
  have hleftAConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hleftSumScoped.1 hrightSumScoped.1 hleftAWhnf hrightAWhnf hleftAShape hrightAShape
  have hleftBConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hleftSumScoped.2 hrightSumScoped.2 hleftBWhnf hrightBWhnf hleftBShape hrightBShape
  have hsumConv : MiniKernel.DependentPi.Conv
      (.sum (instantiateRuntimeTerm runtimeContext (erase leftA))
        (instantiateRuntimeTerm runtimeContext (erase leftB)))
      (.sum (instantiateRuntimeTerm runtimeContext (erase rightA))
        (instantiateRuntimeTerm runtimeContext (erase rightB))) :=
    MiniKernel.DependentPi.Conv.sum hleftAConv.1 hleftBConv.1
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hsumConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Mathematical value of the executable Nat numeral forms. The Rust
implementation uses an iterative checked-`u64` walk for resource safety. -/
def rustNatValue : RustTerm → Option Nat
  | .zero => some 0
  | .natLit value => some value
  | .succ predecessor => (rustNatValue predecessor).map Nat.succ
  | _ => none

/-- Every recognized Rust numeral converts to the canonical unary numeral of
the same value in Lean's conversion relation. -/
theorem rustNatValue_toConv {term : RustTerm} {value : Nat}
    (hvalue : rustNatValue term = some value) :
    MiniKernel.DependentPi.Conv (erase term)
      (MiniKernel.DependentPi.unaryNumeral value) := by
  induction term generalizing value with
  | zero =>
      simp only [rustNatValue] at hvalue
      cases hvalue
      simpa [erase, MiniKernel.DependentPi.unaryNumeral] using
        (MiniKernel.DependentPi.Conv.refl .zero)
  | natLit number =>
      simp only [rustNatValue] at hvalue
      cases hvalue
      simpa [erase] using MiniKernel.DependentPi.Conv.natLit_to_unary number
  | succ predecessor ih =>
      simp only [rustNatValue, Option.map_eq_some_iff] at hvalue
      rcases hvalue with ⟨innerValue, hinner, rfl⟩
      simpa [erase, MiniKernel.DependentPi.unaryNumeral] using
        MiniKernel.DependentPi.Conv.succ (ih hinner)
  | sort level => simp [rustNatValue] at hvalue
  | bound index => simp [rustNatValue] at hvalue
  | const name => simp [rustNatValue] at hvalue
  | app fn argument => simp [rustNatValue] at hvalue
  | lam name domain body => simp [rustNatValue] at hvalue
  | pi name domain codomain => simp [rustNatValue] at hvalue
  | letE name type value body => simp [rustNatValue] at hvalue
  | natTy => simp [rustNatValue] at hvalue
  | natRec motive base step target => simp [rustNatValue] at hvalue
  | eq type left right => simp [rustNatValue] at hvalue
  | refl type value => simp [rustNatValue] at hvalue
  | eqRec type left motive proof value equation => simp [rustNatValue] at hvalue
  | empty => simp [rustNatValue] at hvalue
  | emptyRec motive proof => simp [rustNatValue] at hvalue
  | unit => simp [rustNatValue] at hvalue
  | star => simp [rustNatValue] at hvalue
  | unitRec motive proof target => simp [rustNatValue] at hvalue
  | sigma domain codomain => simp [rustNatValue] at hvalue
  | pair sigma first second => simp [rustNatValue] at hvalue
  | fst pair => simp [rustNatValue] at hvalue
  | snd pair => simp [rustNatValue] at hvalue
  | sum left right => simp [rustNatValue] at hvalue
  | inl annotation value => simp [rustNatValue] at hvalue
  | inr annotation value => simp [rustNatValue] at hvalue
  | sumRec motive left right target => simp [rustNatValue] at hvalue
  | sigmaRec sigmaTy motive branch target => simp [rustNatValue] at hvalue

/-- Equal executable numeral values yield scoped conversion, including mixed
compact literals and unary successor spines. -/
theorem rustDefeq_numerals_byValue
    {left right : RustTerm} {value contextDepth : Nat}
    (hleftValue : rustNatValue left = some value)
    (hrightValue : rustNatValue right = some value)
    (hleftScoped : MiniKernel.Scoped contextDepth (erase left))
    (hrightScoped : MiniKernel.Scoped contextDepth (erase right)) :
    MiniKernel.DependentPi.ScopedConv contextDepth (erase left) (erase right) := by
  exact ⟨MiniKernel.DependentPi.Conv.trans (rustNatValue_toConv hleftValue)
      (MiniKernel.DependentPi.Conv.symm (rustNatValue_toConv hrightValue)),
    hleftScoped, hrightScoped⟩

/-- Projection comparison derives the projected-term conversion from fuelled
WHNF runs and composes it through `fst`. -/
theorem rustDefeq_fst_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right pairLeft pairRight : RustTerm}
    {leftFuel rightFuel pairLeftFuel pairRightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    {pairLeftResult : WhnfFuelResult pairLeftFuel}
    {pairRightResult : WhnfFuelResult pairRightFuel}
    {pairCommon : RustTerm}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .fst pairLeft)
    (hrightShape : rightResult.term = .fst pairRight)
    (hpairLeftWhnf : rustWhnfFuel runtimeContext [] pairLeftFuel pairLeft =
      some pairLeftResult)
    (hpairRightWhnf : rustWhnfFuel runtimeContext [] pairRightFuel pairRight =
      some pairRightResult)
    (hpairLeftShape : pairLeftResult.term = pairCommon)
    (hpairRightShape : pairRightResult.term = pairCommon) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left (.fst pairLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right (.fst pairRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.fst (instantiateRuntimeTerm runtimeContext (erase pairLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_fst] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.fst (instantiateRuntimeTerm runtimeContext (erase pairRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_fst] using
      hrightOuter.1
  have hleftPairScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase pairLeft)) := by
    simpa [MiniKernel.Scoped, hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_fst] using hleftOuter.2.2
  have hrightPairScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase pairRight)) := by
    simpa [MiniKernel.Scoped, hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_fst] using hrightOuter.2.2
  have hpairConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hleftPairScoped hrightPairScoped hpairLeftWhnf hpairRightWhnf
      hpairLeftShape hpairRightShape
  have hfstConv : MiniKernel.DependentPi.Conv
      (.fst (instantiateRuntimeTerm runtimeContext (erase pairLeft)))
      (.fst (instantiateRuntimeTerm runtimeContext (erase pairRight))) :=
    MiniKernel.DependentPi.Conv.fst hpairConv.1
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hfstConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Projection comparison derives the projected-term conversion from fuelled
WHNF runs and composes it through `snd`. -/
theorem rustDefeq_snd_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right pairLeft pairRight : RustTerm}
    {leftFuel rightFuel pairLeftFuel pairRightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    {pairLeftResult : WhnfFuelResult pairLeftFuel}
    {pairRightResult : WhnfFuelResult pairRightFuel}
    {pairCommon : RustTerm}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .snd pairLeft)
    (hrightShape : rightResult.term = .snd pairRight)
    (hpairLeftWhnf : rustWhnfFuel runtimeContext [] pairLeftFuel pairLeft =
      some pairLeftResult)
    (hpairRightWhnf : rustWhnfFuel runtimeContext [] pairRightFuel pairRight =
      some pairRightResult)
    (hpairLeftShape : pairLeftResult.term = pairCommon)
    (hpairRightShape : pairRightResult.term = pairCommon) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left (.snd pairLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right (.snd pairRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.snd (instantiateRuntimeTerm runtimeContext (erase pairLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_snd] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.snd (instantiateRuntimeTerm runtimeContext (erase pairRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_snd] using
      hrightOuter.1
  have hleftPairScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase pairLeft)) := by
    simpa [MiniKernel.Scoped, hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_snd] using hleftOuter.2.2
  have hrightPairScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase pairRight)) := by
    simpa [MiniKernel.Scoped, hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_snd] using hrightOuter.2.2
  have hpairConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hleftPairScoped hrightPairScoped hpairLeftWhnf hpairRightWhnf
      hpairLeftShape hpairRightShape
  have hsndConv : MiniKernel.DependentPi.Conv
      (.snd (instantiateRuntimeTerm runtimeContext (erase pairLeft)))
      (.snd (instantiateRuntimeTerm runtimeContext (erase pairRight))) :=
    MiniKernel.DependentPi.Conv.snd hpairConv.1
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hsndConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Structural equality comparison composes recursive conversions of the type
and both endpoints beneath equality congruence. -/
theorem rustDefeq_eq_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right typeLeft valueLeft otherLeft typeRight valueRight otherRight : RustTerm}
    {leftFuel rightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .eq typeLeft valueLeft otherLeft)
    (hrightShape : rightResult.term = .eq typeRight valueRight otherRight)
    (htypeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase typeLeft))
      (instantiateRuntimeTerm runtimeContext (erase typeRight)))
    (hvalueConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase valueLeft))
      (instantiateRuntimeTerm runtimeContext (erase valueRight)))
    (hotherConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase otherLeft))
      (instantiateRuntimeTerm runtimeContext (erase otherRight))) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left
      (.eq typeLeft valueLeft otherLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right
      (.eq typeRight valueRight otherRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.eq (instantiateRuntimeTerm runtimeContext (erase typeLeft))
        (instantiateRuntimeTerm runtimeContext (erase valueLeft))
        (instantiateRuntimeTerm runtimeContext (erase otherLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eq] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.eq (instantiateRuntimeTerm runtimeContext (erase typeRight))
        (instantiateRuntimeTerm runtimeContext (erase valueRight))
        (instantiateRuntimeTerm runtimeContext (erase otherRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eq] using
      hrightOuter.1
  have heqConv : MiniKernel.DependentPi.Conv
      (.eq (instantiateRuntimeTerm runtimeContext (erase typeLeft))
        (instantiateRuntimeTerm runtimeContext (erase valueLeft))
        (instantiateRuntimeTerm runtimeContext (erase otherLeft)))
      (.eq (instantiateRuntimeTerm runtimeContext (erase typeRight))
        (instantiateRuntimeTerm runtimeContext (erase valueRight))
        (instantiateRuntimeTerm runtimeContext (erase otherRight))) :=
    MiniKernel.DependentPi.Conv.eq htypeConv hvalueConv hotherConv
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans heqConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Reflexivity comparison composes recursive conversions of its type
annotation and value. -/
theorem rustDefeq_refl_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right typeLeft valueLeft typeRight valueRight : RustTerm}
    {leftFuel rightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .refl typeLeft valueLeft)
    (hrightShape : rightResult.term = .refl typeRight valueRight)
    (htypeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase typeLeft))
      (instantiateRuntimeTerm runtimeContext (erase typeRight)))
    (hvalueConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase valueLeft))
      (instantiateRuntimeTerm runtimeContext (erase valueRight))) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left
      (.refl typeLeft valueLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right
      (.refl typeRight valueRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.refl (instantiateRuntimeTerm runtimeContext (erase typeLeft))
        (instantiateRuntimeTerm runtimeContext (erase valueLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_refl] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.refl (instantiateRuntimeTerm runtimeContext (erase typeRight))
        (instantiateRuntimeTerm runtimeContext (erase valueRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_refl] using
      hrightOuter.1
  have hreflConv : MiniKernel.DependentPi.Conv
      (.refl (instantiateRuntimeTerm runtimeContext (erase typeLeft))
        (instantiateRuntimeTerm runtimeContext (erase valueLeft)))
      (.refl (instantiateRuntimeTerm runtimeContext (erase typeRight))
        (instantiateRuntimeTerm runtimeContext (erase valueRight))) :=
    MiniKernel.DependentPi.Conv.reflTerm htypeConv hvalueConv
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hreflConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Pair comparison composes recursive conversions of the pair annotation and
both components. -/
theorem rustDefeq_pair_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right sigmaLeft firstLeft secondLeft sigmaRight firstRight secondRight : RustTerm}
    {leftFuel rightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .pair sigmaLeft firstLeft secondLeft)
    (hrightShape : rightResult.term = .pair sigmaRight firstRight secondRight)
    (hsigmaConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase sigmaLeft))
      (instantiateRuntimeTerm runtimeContext (erase sigmaRight)))
    (hfirstConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase firstLeft))
      (instantiateRuntimeTerm runtimeContext (erase firstRight)))
    (hsecondConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase secondLeft))
      (instantiateRuntimeTerm runtimeContext (erase secondRight))) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left
      (.pair sigmaLeft firstLeft secondLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right
      (.pair sigmaRight firstRight secondRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.pair (instantiateRuntimeTerm runtimeContext (erase sigmaLeft))
        (instantiateRuntimeTerm runtimeContext (erase firstLeft))
        (instantiateRuntimeTerm runtimeContext (erase secondLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pair] using
      hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.pair (instantiateRuntimeTerm runtimeContext (erase sigmaRight))
        (instantiateRuntimeTerm runtimeContext (erase firstRight))
        (instantiateRuntimeTerm runtimeContext (erase secondRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pair] using
      hrightOuter.1
  have hpairConv : MiniKernel.DependentPi.Conv
      (.pair (instantiateRuntimeTerm runtimeContext (erase sigmaLeft))
        (instantiateRuntimeTerm runtimeContext (erase firstLeft))
        (instantiateRuntimeTerm runtimeContext (erase secondLeft)))
      (.pair (instantiateRuntimeTerm runtimeContext (erase sigmaRight))
        (instantiateRuntimeTerm runtimeContext (erase firstRight))
        (instantiateRuntimeTerm runtimeContext (erase secondRight))) :=
    MiniKernel.DependentPi.Conv.pair hsigmaConv hfirstConv hsecondConv
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hpairConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- Algorithm-shaped application case for definitional comparison. Each whole
term WHNF reaches an application; the recursive function and argument
comparisons may each normalize to their own common term. Congruence combines
those results, so the two applications need not normalize to one identical
whole term. -/
theorem rustDefeq_application_afterFuelledWhnf
    (runtimeContext : RustRuntimeContext)
    {left right functionLeft argumentLeft functionRight argumentRight : RustTerm}
    {leftFuel rightFuel functionLeftFuel functionRightFuel argumentLeftFuel argumentRightFuel : Nat}
    {leftResult : WhnfFuelResult leftFuel} {rightResult : WhnfFuelResult rightFuel}
    {functionLeftResult : WhnfFuelResult functionLeftFuel}
    {functionRightResult : WhnfFuelResult functionRightFuel}
    {argumentLeftResult : WhnfFuelResult argumentLeftFuel}
    {argumentRightResult : WhnfFuelResult argumentRightFuel}
    {functionCommon argumentCommon : RustTerm}
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase right)))
    (hleftWhnf : rustWhnfFuel runtimeContext [] leftFuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel runtimeContext [] rightFuel right = some rightResult)
    (hleftShape : leftResult.term = .app functionLeft argumentLeft)
    (hrightShape : rightResult.term = .app functionRight argumentRight)
    (hfunctionLeftWhnf : rustWhnfFuel runtimeContext [] functionLeftFuel functionLeft =
      some functionLeftResult)
    (hfunctionRightWhnf : rustWhnfFuel runtimeContext [] functionRightFuel functionRight =
      some functionRightResult)
    (hfunctionLeftShape : functionLeftResult.term = functionCommon)
    (hfunctionRightShape : functionRightResult.term = functionCommon)
    (hargumentLeftWhnf : rustWhnfFuel runtimeContext [] argumentLeftFuel argumentLeft =
      some argumentLeftResult)
    (hargumentRightWhnf : rustWhnfFuel runtimeContext [] argumentRightFuel argumentRight =
      some argumentRightResult)
    (hargumentLeftShape : argumentLeftResult.term = argumentCommon)
    (hargumentRightShape : argumentRightResult.term = argumentCommon) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase left))
      (instantiateRuntimeTerm runtimeContext (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep runtimeContext [] left
      (.app functionLeft argumentLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound runtimeContext [] leftFuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep runtimeContext [] right
      (.app functionRight argumentRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound runtimeContext [] rightFuel right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase left))
      (.app (instantiateRuntimeTerm runtimeContext (erase functionLeft))
        (instantiateRuntimeTerm runtimeContext (erase argumentLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app]
      using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm runtimeContext (erase right))
      (.app (instantiateRuntimeTerm runtimeContext (erase functionRight))
        (instantiateRuntimeTerm runtimeContext (erase argumentRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app]
      using hrightOuter.1
  have hleftAppScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (.app (instantiateRuntimeTerm runtimeContext (erase functionLeft))
        (instantiateRuntimeTerm runtimeContext (erase argumentLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app]
      using hleftOuter.2.2
  have hrightAppScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (.app (instantiateRuntimeTerm runtimeContext (erase functionRight))
        (instantiateRuntimeTerm runtimeContext (erase argumentRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app]
      using hrightOuter.2.2
  change MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase functionLeft)) ∧
    MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase argumentLeft)) at hleftAppScoped
  change MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase functionRight)) ∧
    MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase argumentRight)) at hrightAppScoped
  have hfunctionConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hleftAppScoped.1 hrightAppScoped.1 hfunctionLeftWhnf hfunctionRightWhnf
      hfunctionLeftShape hfunctionRightShape
  have hargumentConv := rustWhnfFuel_commonTarget_instantiated_scopedConv runtimeContext
    hleftAppScoped.2 hrightAppScoped.2 hargumentLeftWhnf hargumentRightWhnf
      hargumentLeftShape hargumentRightShape
  have happConv : MiniKernel.DependentPi.Conv
      (.app (instantiateRuntimeTerm runtimeContext (erase functionLeft))
        (instantiateRuntimeTerm runtimeContext (erase argumentLeft)))
      (.app (instantiateRuntimeTerm runtimeContext (erase functionRight))
        (instantiateRuntimeTerm runtimeContext (erase argumentRight))) :=
    MiniKernel.DependentPi.Conv.app hfunctionConv.1 hargumentConv.1
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans happConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩

/-- A successful fuelled Rust WHNF run on an inferred SumRec motive type
establishes the scoped conversion premise used by the SumRec typing bridge.
The branch and target checks remain exact-shape model premises. -/
theorem RustSumInferFragment.sumRec_ofFuelledMotive
    {maxLevel : Nat} {runtimeContext : RustRuntimeContext}
    (hcontext : RustRuntimeContextOK runtimeContext)
    (hvalues : ∀ index, lookupRuntimeValue runtimeContext index = none)
    {left right motive leftCase rightCase target motiveType : RustTerm}
    {motiveName : String} {motiveLevel leftLevel rightLevel : Nat}
    {fuel : Nat} {motiveResult : WhnfFuelResult fuel}
    (hmotive : rustInferPrimitive maxLevel (contextTypes runtimeContext) motive =
      some motiveType)
    (hmotiveWhnf : rustWhnfFuel runtimeContext [] fuel motiveType = some motiveResult)
    (hmotiveShape : motiveResult.term =
      .pi motiveName (.sum left right) (.sort motiveLevel))
    (hleft : rustInferPrimitive maxLevel (contextTypes runtimeContext) left =
      some (.sort leftLevel))
    (hright : rustInferPrimitive maxLevel (contextTypes runtimeContext) right =
      some (.sort rightLevel))
    (hleftCase : rustInferPrimitive maxLevel (contextTypes runtimeContext) leftCase = some
      (.pi "a" left (.app (lift motive 0 1)
        (.inl (lift (.sum left right) 0 1) (.bound 0)))))
    (hrightCase : rustInferPrimitive maxLevel (contextTypes runtimeContext) rightCase = some
      (.pi "b" right (.app (lift motive 0 1)
        (.inr (lift (.sum left right) 0 1) (.bound 0)))))
    (htarget : rustInferPrimitive maxLevel (contextTypes runtimeContext) target =
      some (.sum left right)) :
    RustSumInferFragment maxLevel (contextTypes runtimeContext)
      (.sumRec motive leftCase rightCase target) (.app motive target) := by
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum
      ((contextTypes runtimeContext).map erase) (erase motive) (erase motiveType) :=
    (rustInferPrimitive_sound hmotive).sound
  have hcontextSum : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes runtimeContext).map erase) := by
    simpa [erase_contextTypes] using hcontext.toContextOKSum
  have hmotiveScope : MiniKernel.Scoped (contextTypes runtimeContext).length
      (erase motiveType) := by
    simpa using (MiniKernel.DependentPi.HasTypeSum.scoped hmotiveTyped
      (MiniKernel.DependentPi.ContextOKSum.scoped hcontextSum)).2
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum
      ((contextTypes runtimeContext).map erase) (erase left) (.sort leftLevel) :=
    (rustInferPrimitive_sound hleft).sound
  have hrightTyped : MiniKernel.DependentPi.HasTypeSum
      ((contextTypes runtimeContext).map erase) (erase right) (.sort rightLevel) :=
    (rustInferPrimitive_sound hright).sound
  have hsumTyped : MiniKernel.DependentPi.HasTypeSum
      ((contextTypes runtimeContext).map erase) (.sum (erase left) (erase right))
      (.sort (max leftLevel rightLevel)) := .sum hleftTyped hrightTyped
  have hsumScope := (MiniKernel.DependentPi.HasTypeSum.scoped hsumTyped
    (MiniKernel.DependentPi.ContextOKSum.scoped hcontextSum)).1
  have hmotiveShapeScope : MiniKernel.Scoped (contextTypes runtimeContext).length
      (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)) := by
    simpa [MiniKernel.Scoped] using hsumScope
  have hmotiveShapeScope' : MiniKernel.Scoped (contextTypes runtimeContext).length
      (erase (.pi motiveName (.sum left right) (.sort motiveLevel))) := by
    simpa [erase] using hmotiveShapeScope
  have hshape := rustWhnfFuel_toScopedConversion_sum runtimeContext hvalues
    (target := .pi motiveName (.sum left right) (.sort motiveLevel)) fuel
    hmotiveScope hmotiveShapeScope' hmotiveWhnf hmotiveShape
  have hshape' : MiniKernel.DependentPi.ScopedConv
      (contextTypes runtimeContext).length (erase motiveType)
      (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)) := by
    simpa [erase] using hshape
  exact .sumRec (.core (rustInferPrimitive_sound hleft))
    (.core (rustInferPrimitive_sound hright)) (.core (rustInferPrimitive_sound hmotive))
    hshape' (.core (rustInferPrimitive_sound hleftCase))
    (.core (rustInferPrimitive_sound hrightCase))
    (.core (rustInferPrimitive_sound htarget))

/-- Application typing composes primitive inference, successful fuelled WHNF
of the inferred function type, and the conversion witness for a successful
argument check. The latter remains an explicit premise until executable
`check` is related to the declarative conversion judgment. -/
theorem RustInferFragment.application_ofFuelledFunctionType
    {maxLevel : Nat} {runtimeContext : RustRuntimeContext}
    (hcontext : RustRuntimeContextOK runtimeContext)
    (hvalues : ∀ index, lookupRuntimeValue runtimeContext index = none)
    {fn arg fnType argType domain codomain : RustTerm}
    {name : String} {fuel : Nat} {result : WhnfFuelResult fuel}
    (hfn : rustInferPrimitive maxLevel (contextTypes runtimeContext) fn = some fnType)
    (harg : rustInferPrimitive maxLevel (contextTypes runtimeContext) arg = some argType)
    (hwhnf : rustWhnfFuel runtimeContext [] fuel fnType = some result)
    (hshape : result.term = .pi name domain codomain)
    (hshapeScoped : MiniKernel.Scoped (contextTypes runtimeContext).length
      (erase (.pi name domain codomain)))
    (hargDomain : MiniKernel.DependentPi.ScopedConv
      (contextTypes runtimeContext).length (erase argType) (erase domain)) :
    MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes runtimeContext)
      (.app (erase fn) (erase arg))
      (MiniKernel.substTop (erase arg) (erase codomain)) := by
  have hcontextSum : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes runtimeContext).map erase) := by
    simpa [erase_contextTypes] using hcontext.toContextOKSum
  have hfnTyped : MiniKernel.DependentPi.HasTypeSum
      ((contextTypes runtimeContext).map erase) (erase fn) (erase fnType) :=
    (rustInferPrimitive_sound hfn).sound
  have hfnScoped := (MiniKernel.DependentPi.HasTypeSum.scoped hfnTyped
    (MiniKernel.DependentPi.ContextOKSum.scoped hcontextSum)).2
  have hfnScoped' : MiniKernel.Scoped (contextTypes runtimeContext).length
      (erase fnType) := by
    simpa using hfnScoped
  have hfunctionShape := rustWhnfFuel_toScopedConversion_sum runtimeContext hvalues
    (target := .pi name domain codomain) fuel hfnScoped' hshapeScoped hwhnf hshape
  have hfunctionShape' : MiniKernel.DependentPi.ScopedConv
      (contextTypes runtimeContext).length (erase fnType)
      (.pi (erase domain) (erase codomain)) := by
    simpa [erase] using hfunctionShape
  have hargResult : RustInferFragment maxLevel (contextTypes runtimeContext) arg argType :=
    rustInferPrimitive_sound harg
  have happ := RustInferFragment.application_ofScopedConversions
    (rustInferPrimitive_sound hfn) hargResult hfunctionShape' hargDomain
  simpa [eraseRuntimeContextTypes, contextTypes, Function.comp_def] using happ

/-- The empty-context application slice composes inference, bounded WHNF of
the function type, argument/result conversions, and expected-type validation
into the public successful-check contract. Conversion witnesses still model
the successful equality checks rather than proving executable `check`. -/
theorem RustInferFragment.application_fuelled_successfulCheck_empty
    {maxLevel : Nat} {fn arg fnType argType domain codomain expected : RustTerm}
    {name : String} {fuel level : Nat} {result : WhnfFuelResult fuel}
    (hfn : rustInferPrimitive maxLevel [] fn = some fnType)
    (harg : rustInferPrimitive maxLevel [] arg = some argType)
    (hwhnf : rustWhnfFuel [] [] fuel fnType = some result)
    (hshape : result.term = .pi name domain codomain)
    (hshapeScoped : MiniKernel.Scoped 0 (erase (.pi name domain codomain)))
    (hargDomain : MiniKernel.DependentPi.ScopedConv 0
      (erase argType) (erase domain))
    (hresultConv : MiniKernel.DependentPi.ScopedConv 0
      (erase (substTop arg codomain)) (erase expected))
    (hexpected : MiniKernel.DependentPi.HasTypeSum []
      (erase expected) (.sort level)) :
    SuccessfulCheck [] (.app fn arg) expected := by
  have hfnFragment : RustInferFragment maxLevel [] fn fnType :=
    rustInferPrimitive_sound hfn
  have hargFragment : RustInferFragment maxLevel [] arg argType :=
    rustInferPrimitive_sound harg
  have hfnTyped := hfnFragment.sound
  have hfnScoped := (MiniKernel.DependentPi.HasTypeSum.scoped hfnTyped
    MiniKernel.DependentPi.ContextScoped.nil).2
  have hfunctionShape := rustWhnfFuel_toScopedConversion_sum []
    (by intro index; rfl) (target := .pi name domain codomain) fuel
    hfnScoped hshapeScoped hwhnf hshape
  have happInfer : RustAppInfer maxLevel [] (.app fn arg)
      (substTop arg codomain) :=
    .app hfnFragment hfunctionShape hargFragment hargDomain
  exact happInfer.successfulCheck_empty hresultConv hexpected

/-- Sum-extended function and argument inference compose with bounded WHNF
and modeled argument/result conversions into the public empty-environment
check contract. -/
theorem RustSumInferFragment.application_fuelled_successfulCheck_empty
    {maxLevel : Nat} {fn arg fnType argType domain codomain expected : RustTerm}
    {name : String} {fuel level : Nat} {result : WhnfFuelResult fuel}
    (hfn : RustSumInferFragment maxLevel [] fn fnType)
    (harg : RustSumInferFragment maxLevel [] arg argType)
    (hwhnf : rustWhnfFuel [] [] fuel fnType = some result)
    (hshape : result.term = .pi name domain codomain)
    (hshapeScoped : MiniKernel.Scoped 0 (erase (.pi name domain codomain)))
    (hargDomain : MiniKernel.DependentPi.ScopedConv 0
      (erase argType) (erase domain))
    (hresultConv : MiniKernel.DependentPi.ScopedConv 0
      (erase (substTop arg codomain)) (erase expected))
    (hexpected : MiniKernel.DependentPi.HasTypeSum []
      (erase expected) (.sort level)) :
    SuccessfulCheck [] (.app fn arg) expected := by
  have hfnTyped := hfn.sound
  have hfnScoped := (MiniKernel.DependentPi.HasTypeSum.scoped hfnTyped
    MiniKernel.DependentPi.ContextScoped.nil).2
  have happInfer : RustSumAppInfer maxLevel [] (.app fn arg)
      (substTop arg codomain) := by
    exact .app hfn
      (rustWhnfFuel_toScopedConversion_sum [] (by intro index; rfl)
        (target := .pi name domain codomain) fuel hfnScoped hshapeScoped hwhnf hshape)
      harg hargDomain
  exact happInfer.successfulCheck_empty hresultConv hexpected

/-- Application typing also works in a let-valued runtime context. The
function type's evaluator trace is converted after instantiation, preserving
the Pi binder depth in its codomain; an instantiated argument-check
conversion then supplies the dependent application rule. -/
theorem RustRuntimeWhnfMultiStep.application_preserves_typing_afterInstantiation
    {runtimeContext : RustRuntimeContext}
    (hcontext : RustRuntimeContextOK runtimeContext)
    {fn arg fnType argType domain codomain : RustTerm}
    {name : String}
    (hfn : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext) (erase fn) (erase fnType))
    (harg : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext) (erase arg) (erase argType))
    (hfunctionWhnf : RustRuntimeWhnfMultiStep runtimeContext [] fnType
      (.pi name domain codomain))
    (hargDomain : MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase argType))
      (instantiateRuntimeTerm runtimeContext (erase domain))) :
    MiniKernel.DependentPi.HasTypeSum (instantiatedRuntimeContext runtimeContext)
      (.app (instantiateRuntimeTerm runtimeContext (erase fn))
        (instantiateRuntimeTerm runtimeContext (erase arg)))
      (MiniKernel.substTop (instantiateRuntimeTerm runtimeContext (erase arg))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomain))) := by
  have hctx := hcontext.instantiated_contextOK
  have hfnInst := hcontext.instantiation_preserves_typing hfn
  have hargInst := hcontext.instantiation_preserves_typing harg
  have hfnTypeScoped := (MiniKernel.DependentPi.HasTypeSum.scoped
    hfnInst hctx.scoped).2
  have hfnTypeScoped' : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase fnType)) := by
    simpa [instantiateRuntimeTerm] using hfnTypeScoped
  have hfunctionShape := hfunctionWhnf.empty_instantiated_scopedConv_ofSourceScope
    hfnTypeScoped'
  have hinstantiatedPi :
      instantiateRuntimeTerm runtimeContext (erase (.pi name domain codomain)) =
        .pi (instantiateRuntimeTerm runtimeContext (erase domain))
          (instantiateRuntimeTermAux runtimeContext 1 (erase codomain)) := by
    simp [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_pi]
  have hfunctionShape' : MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase fnType))
      (.pi (instantiateRuntimeTerm runtimeContext (erase domain))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomain))) := by
    simpa [hinstantiatedPi] using hfunctionShape
  have hfnPi := MiniKernel.DependentPi.HasTypeSum.convert hfnInst hfunctionShape'
  have hargDomainTyped := MiniKernel.DependentPi.HasTypeSum.convert hargInst hargDomain
  exact MiniKernel.DependentPi.HasTypeSum.app hfnPi hargDomainTyped

/-- Fuelled WHNF directly supplies the runtime trace needed for application
typing after local-definition instantiation. -/
theorem rustWhnfFuel_application_preserves_typing_afterInstantiation
    {runtimeContext : RustRuntimeContext}
    (hcontext : RustRuntimeContextOK runtimeContext)
    {fn arg fnType argType domain codomain : RustTerm}
    {name : String} {fuel : Nat} {result : WhnfFuelResult fuel}
    (hfn : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext) (erase fn) (erase fnType))
    (harg : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext) (erase arg) (erase argType))
    (hfunctionWhnf : rustWhnfFuel runtimeContext [] fuel fnType = some result)
    (hshape : result.term = .pi name domain codomain)
    (hargDomain : MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase argType))
      (instantiateRuntimeTerm runtimeContext (erase domain))) :
    MiniKernel.DependentPi.HasTypeSum (instantiatedRuntimeContext runtimeContext)
      (.app (instantiateRuntimeTerm runtimeContext (erase fn))
        (instantiateRuntimeTerm runtimeContext (erase arg)))
      (MiniKernel.substTop (instantiateRuntimeTerm runtimeContext (erase arg))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomain))) := by
  have htrace : RustRuntimeWhnfMultiStep runtimeContext [] fnType
      (.pi name domain codomain) := by
    simpa [hshape] using
      rustWhnfFuel_sound runtimeContext [] fuel fnType hfunctionWhnf
  exact htrace.application_preserves_typing_afterInstantiation
    hcontext hfn harg hargDomain

/-- Application typing can derive the argument-domain conversion when the
argument type and Pi domain each successfully normalize to the same term.
This discharges the common-normal-form slice of the argument check instead of
requiring a separate scoped-conversion premise. -/
theorem rustWhnfFuel_application_ofCommonCheckWhnf
    {runtimeContext : RustRuntimeContext}
    (hcontext : RustRuntimeContextOK runtimeContext)
    {fn arg fnType argType domain codomain common : RustTerm}
    {name : String} {functionFuel argFuel domainFuel : Nat}
    {functionResult : WhnfFuelResult functionFuel}
    {argResult : WhnfFuelResult argFuel} {domainResult : WhnfFuelResult domainFuel}
    (hfn : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext) (erase fn) (erase fnType))
    (harg : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext) (erase arg) (erase argType))
    (hfunctionWhnf : rustWhnfFuel runtimeContext [] functionFuel fnType =
      some functionResult)
    (hfunctionShape : functionResult.term = .pi name domain codomain)
    (hargWhnf : rustWhnfFuel runtimeContext [] argFuel argType = some argResult)
    (hargNormal : argResult.term = common)
    (hdomainWhnf : rustWhnfFuel runtimeContext [] domainFuel domain = some domainResult)
    (hdomainNormal : domainResult.term = common) :
    MiniKernel.DependentPi.HasTypeSum (instantiatedRuntimeContext runtimeContext)
      (.app (instantiateRuntimeTerm runtimeContext (erase fn))
        (instantiateRuntimeTerm runtimeContext (erase arg)))
      (MiniKernel.substTop (instantiateRuntimeTerm runtimeContext (erase arg))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomain))) := by
  have hctx := hcontext.instantiated_contextOK
  have hfnInst := hcontext.instantiation_preserves_typing hfn
  have hargInst := hcontext.instantiation_preserves_typing harg
  have hfnTypeScoped := (MiniKernel.DependentPi.HasTypeSum.scoped
    hfnInst hctx.scoped).2
  have hfnTypeScoped' : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase fnType)) := by
    simpa [instantiateRuntimeTerm] using hfnTypeScoped
  have hfunctionTrace : RustRuntimeWhnfMultiStep runtimeContext [] fnType
      (.pi name domain codomain) := by
    simpa [hfunctionShape] using
      rustWhnfFuel_sound runtimeContext [] functionFuel fnType hfunctionWhnf
  have hfunctionConversion :=
    hfunctionTrace.empty_instantiated_scopedConv_ofSourceScope hfnTypeScoped'
  have hinstantiatedPi :
      instantiateRuntimeTerm runtimeContext (erase (.pi name domain codomain)) =
        .pi (instantiateRuntimeTerm runtimeContext (erase domain))
          (instantiateRuntimeTermAux runtimeContext 1 (erase codomain)) := by
    simp [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_pi]
  have hpiScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (.pi (instantiateRuntimeTerm runtimeContext (erase domain))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomain))) := by
    simpa [hinstantiatedPi] using hfunctionConversion.2.2
  have hdomainScoped : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase domain)) := by
    change MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase domain)) ∧ _ at hpiScoped
    exact hpiScoped.1
  have hargTypeScoped := (MiniKernel.DependentPi.HasTypeSum.scoped
    hargInst hctx.scoped).2
  have hargTypeScoped' : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase argType)) := by
    simpa [instantiateRuntimeTerm] using hargTypeScoped
  have hargDomain := rustWhnfFuel_commonTarget_instantiated_scopedConv
    runtimeContext hargTypeScoped' hdomainScoped hargWhnf hdomainWhnf
      hargNormal hdomainNormal
  exact hfunctionTrace.application_preserves_typing_afterInstantiation
    hcontext hfn harg hargDomain

/-- In an empty global and runtime context, a successful fuelled WHNF call
preserves conversion-closed typing. This composes the evaluator's trace
theorem with compatible-reduction preservation in the independent model. -/
theorem rustWhnfFuel_empty_preserves_typing (fuel : Nat) (source : RustTerm)
    {result : WhnfFuelResult fuel} {ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeConv [] (erase source) ty)
    (heval : rustWhnfFuel [] [] fuel source = some result) :
    MiniKernel.DependentPi.HasTypeConv [] (erase result.term) ty := by
  have htrace := rustWhnfFuel_sound [] [] fuel source heval
  exact RustEnvWhnfMultiStep.empty_preserves_typing
    (context := []) (source := source) (target := result.term) (ty := ty)
    (MiniKernel.DependentPi.ContextOKConv.nil) htyping htrace.emptyContext_toEnv

/-- In an empty global environment, successful fuelled normalization also
preserves Sum-extended typing in any well-formed runtime context whose entries
are variables rather than let values. -/
theorem rustWhnfFuel_emptyGlobals_preserves_typing_sum
    (context : RustRuntimeContext) (fuel : Nat) (source : RustTerm)
    {result : WhnfFuelResult fuel} {ty : MiniKernel.Term}
    (hcontext : RustRuntimeContextOK context)
    (hvalues : ∀ index, lookupRuntimeValue context index = none)
    (htyping : MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
      (erase source) ty)
    (heval : rustWhnfFuel context [] fuel source = some result) :
    MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
      (erase result.term) ty := by
  have htrace := rustWhnfFuel_sound context [] fuel source heval
  have henvTrace := htrace.noValues_toEnv hvalues
  have hctx := hcontext.toContextOKSum
  have hctx' : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes context).map erase) := by
    simpa [contextTypes, eraseRuntimeContextTypes, Function.comp_def] using hctx
  have htyping' : MiniKernel.DependentPi.HasTypeSum
      ((contextTypes context).map erase) (erase source) ty := by
    simpa [contextTypes, eraseRuntimeContextTypes, Function.comp_def] using htyping
  have hpres := RustEnvWhnfMultiStep.empty_preserves_typing_sum
    (context := contextTypes context) (source := source) (target := result.term)
    (ty := ty) hctx' htyping' henvTrace
  simpa [contextTypes, eraseRuntimeContextTypes, Function.comp_def] using
    hpres

/-- Fuelled WHNF preserves Sum-extended typing when a validated global
environment is first resolved into the runtime context. Global constants in
the input are resolved to the matching de Bruijn entries, so both global and
local definition unfolding are covered by the same executable trace. -/
theorem rustWhnfFuel_resolvedGlobals_preserves_typing_sum
    {environment : RustEnvironment}
    (hvalidated : SuccessfulValidationTrace environment)
    (fuel : Nat) (source : RustTerm) {result : WhnfFuelResult fuel}
    {ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment 0 source)) ty)
    (heval : rustWhnfFuel (resolvedRuntimeContext environment) [] fuel
      (resolveGlobalNames environment 0 source) = some result) :
    MiniKernel.DependentPi.HasTypeSum
      (instantiatedRuntimeContext (resolvedRuntimeContext environment))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment)
        (erase result.term))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment) ty) := by
  exact hvalidated.certifiedEnvironment.resolvedContext_trace_preserves_typing
    htyping
    (rustWhnfFuel_sound (resolvedRuntimeContext environment) [] fuel
      (resolveGlobalNames environment 0 source) heval)

/-- Successful fuelled WHNF results erase to finite Lean runtime reductions,
including global and local value unfolding. -/
theorem rustWhnfFuel_erases_to_lean (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) (source : RustTerm)
    {result : WhnfFuelResult fuel}
    (heval : rustWhnfFuel context environment fuel source = some result) :
    MiniKernel.DependentPi.MultiStep
      (LeanRuntimeWhnfStep (eraseEnvironment environment))
      (erase source) (erase result.term) :=
  erase_runtimeWhnfMultiStep (rustWhnfFuel_sound context environment fuel source heval)

end MiniKernel.PortCorrespondence
