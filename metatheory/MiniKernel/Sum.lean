import MiniKernel.DependentPi

/-!
An additive dependent-sum stage over the verified Pi/Nat/Empty/Unit/identity/
Sigma fragment. The judgment embeds the old conversion-closed fragment and
adds Sum formation, injections, and dependent elimination.
-/

namespace MiniKernel.DependentPi

open MiniKernel

/-- A syntax-wide predicate for terms that contain no global constant node.
This is useful when the Rust-shaped resolver leaves unknown names as
constants: typing the resolved syntax will force every name occurrence to
have been found in the declaration environment. -/
def ConstantFree : CoreTerm → Prop
  | .sort _ | .var _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => True
  | .const _ => False
  | .app fn arg => ConstantFree fn ∧ ConstantFree arg
  | .lam domain body | .pi domain body => ConstantFree domain ∧ ConstantFree body
  | .letE ty value body => ConstantFree ty ∧ ConstantFree value ∧ ConstantFree body
  | .sigma domain codomain => ConstantFree domain ∧ ConstantFree codomain
  | .sigmaRec sigmaTy motive branch target =>
      ConstantFree sigmaTy ∧ ConstantFree motive ∧
        ConstantFree branch ∧ ConstantFree target
  | .succ number => ConstantFree number
  | .natRec motive base step target =>
      ConstantFree motive ∧ ConstantFree base ∧ ConstantFree step ∧ ConstantFree target
  | .eq ty left right => ConstantFree ty ∧ ConstantFree left ∧ ConstantFree right
  | .refl ty value => ConstantFree ty ∧ ConstantFree value
  | .eqRec ty left motive proof value equation =>
      ConstantFree ty ∧ ConstantFree left ∧ ConstantFree motive ∧
        ConstantFree proof ∧ ConstantFree value ∧ ConstantFree equation
  | .emptyRec motive proof => ConstantFree motive ∧ ConstantFree proof
  | .unitRec motive proof target =>
      ConstantFree motive ∧ ConstantFree proof ∧ ConstantFree target
  | .pair sigmaTy first second => ConstantFree sigmaTy ∧ ConstantFree first ∧ ConstantFree second
  | .fst pair | .snd pair => ConstantFree pair
  | .sum left right => ConstantFree left ∧ ConstantFree right
  | .inl sumTy value | .inr sumTy value => ConstantFree sumTy ∧ ConstantFree value
  | .sumRec motive left right target =>
      ConstantFree motive ∧ ConstantFree left ∧ ConstantFree right ∧ ConstantFree target

theorem HasType.constantFree {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasType ctx term ty) : ConstantFree term := by
  induction h <;> simp_all [ConstantFree]

theorem HasTypeConv.constantFree {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeConv ctx term ty) : ConstantFree term := by
  induction h with
  | exact h => exact HasType.constantFree h
  | convert _ _ ih => exact ih
  | _ => simp_all [ConstantFree]

/-- The verified base fragment plus dependent functions and dependent sums. -/
inductive HasTypeSum : List CoreTerm → CoreTerm → CoreTerm → Prop where
  | base {ctx : List CoreTerm} {term ty : CoreTerm} :
      HasTypeConv ctx term ty → HasTypeSum ctx term ty
  | convert {ctx : List CoreTerm} {term sourceType targetType : CoreTerm} :
      HasTypeSum ctx term sourceType →
      ScopedConv ctx.length sourceType targetType →
      HasTypeSum ctx term targetType
  | pi {ctx : List CoreTerm} {domain codomain : CoreTerm} {i j : Nat} :
      HasTypeSum ctx domain (.sort i) →
      HasTypeSum (domain :: ctx) codomain (.sort j) →
      HasTypeSum ctx (.pi domain codomain) (.sort (piLevel i j))
  | sigma {ctx : List CoreTerm} {domain codomain : CoreTerm} {i j : Nat} :
      HasTypeSum ctx domain (.sort i) →
      HasTypeSum (domain :: ctx) codomain (.sort j) →
      HasTypeSum ctx (.sigma domain codomain) (.sort (sigmaLevel i j))
  | pair {ctx : List CoreTerm} {domain codomain first second : CoreTerm} {i j : Nat} :
      HasTypeSum ctx domain (.sort i) →
      HasTypeSum (domain :: ctx) codomain (.sort j) →
      HasTypeSum ctx first domain →
      HasTypeSum ctx second (_root_.MiniKernel.substTop first codomain) →
      HasTypeSum ctx (.pair (.sigma domain codomain) first second) (.sigma domain codomain)
  | fst {ctx : List CoreTerm} {pair domain codomain : CoreTerm} :
      HasTypeSum ctx pair (.sigma domain codomain) → HasTypeSum ctx (.fst pair) domain
  | snd {ctx : List CoreTerm} {pair domain codomain : CoreTerm} :
      HasTypeSum ctx pair (.sigma domain codomain) →
      HasTypeSum ctx (.snd pair) (_root_.MiniKernel.substTop (.fst pair) codomain)
  | succ {ctx : List CoreTerm} {number : CoreTerm} :
      HasTypeSum ctx number .natTy → HasTypeSum ctx (.succ number) .natTy
  | natRec {ctx : List CoreTerm} {motive base step target : CoreTerm} {level : Nat} :
      HasTypeSum ctx motive (.pi .natTy (.sort level)) →
      HasTypeSum ctx base (.app motive .zero) →
      HasTypeSum ctx step (.pi .natTy
        (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
          (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1))))) →
      HasTypeSum ctx target .natTy →
      HasTypeSum ctx (.natRec motive base step target) (.app motive target)
  | empty (ctx : List CoreTerm) : HasTypeSum ctx .empty (.sort 0)
  | emptyRec {ctx : List CoreTerm} {motive proof : CoreTerm} {level : Nat} :
      HasTypeSum ctx motive (.sort level) → HasTypeSum ctx proof .empty →
      HasTypeSum ctx (.emptyRec motive proof) motive
  | unit (ctx : List CoreTerm) : HasTypeSum ctx .unit (.sort 1)
  | star (ctx : List CoreTerm) : HasTypeSum ctx .star .unit
  | unitRec {ctx : List CoreTerm} {motive proof target : CoreTerm} {level : Nat} :
      HasTypeSum ctx motive (.pi .unit (.sort level)) →
      HasTypeSum ctx proof (.app motive .star) →
      HasTypeSum ctx target .unit →
      HasTypeSum ctx (.unitRec motive proof target) (.app motive target)
  | eq {ctx : List CoreTerm} {type left right : CoreTerm} {level : Nat} :
      HasTypeSum ctx type (.sort level) → HasTypeSum ctx left type →
      HasTypeSum ctx right type → HasTypeSum ctx (.eq type left right) (.sort level)
  | refl {ctx : List CoreTerm} {type value : CoreTerm} {level : Nat} :
      HasTypeSum ctx type (.sort level) → HasTypeSum ctx value type →
      HasTypeSum ctx (.refl type value) (.eq type value value)
  | eqRec {ctx : List CoreTerm} {type left motive proof value equation : CoreTerm}
      {level motiveLevel : Nat} :
      HasTypeSum ctx type (.sort level) → HasTypeSum ctx left type →
      HasTypeSum ctx motive (.pi type
        (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel))) →
      HasTypeSum ctx proof (.app (.app motive left) (.refl type left)) →
      HasTypeSum ctx value type → HasTypeSum ctx equation (.eq type left value) →
      HasTypeSum ctx (.eqRec type left motive proof value equation)
        (.app (.app motive value) equation)
  | lam {ctx : List CoreTerm} {domain body codomain : CoreTerm} {i : Nat} :
      HasTypeSum ctx domain (.sort i) →
      HasTypeSum (domain :: ctx) body codomain →
      HasTypeSum ctx (.lam domain body) (.pi domain codomain)
  | app {ctx : List CoreTerm} {domain codomain fn arg : CoreTerm} :
      HasTypeSum ctx fn (.pi domain codomain) →
      HasTypeSum ctx arg domain →
      HasTypeSum ctx (.app fn arg) (_root_.MiniKernel.substTop arg codomain)
  | sum {ctx : List CoreTerm} {left right : CoreTerm} {i j : Nat} :
      HasTypeSum ctx left (.sort i) →
      HasTypeSum ctx right (.sort j) →
      HasTypeSum ctx (.sum left right) (.sort (max i j))
  | inl {ctx : List CoreTerm} {left right value : CoreTerm} {i j : Nat} :
      HasTypeSum ctx left (.sort i) →
      HasTypeSum ctx right (.sort j) →
      HasTypeSum ctx value left →
      HasTypeSum ctx (.inl (.sum left right) value) (.sum left right)
  | inr {ctx : List CoreTerm} {left right value : CoreTerm} {i j : Nat} :
      HasTypeSum ctx left (.sort i) →
      HasTypeSum ctx right (.sort j) →
      HasTypeSum ctx value right →
      HasTypeSum ctx (.inr (.sum left right) value) (.sum left right)
  | sumRec {ctx : List CoreTerm} {left right motive leftCase rightCase target : CoreTerm}
      {leftLevel rightLevel motiveLevel : Nat} :
      HasTypeSum ctx left (.sort leftLevel) →
      HasTypeSum ctx right (.sort rightLevel) →
      HasTypeSum ctx motive (.pi (.sum left right) (.sort motiveLevel)) →
      HasTypeSum ctx leftCase
        (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
          (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) →
      HasTypeSum ctx rightCase
        (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
          (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) →
      HasTypeSum ctx target (.sum left right) →
      HasTypeSum ctx (.sumRec motive leftCase rightCase target)
        (.app motive target)

theorem HasTypeSum.constantFree {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeSum ctx term ty) : ConstantFree term := by
  induction h with
  | base h => exact HasTypeConv.constantFree h
  | convert _ _ ih => exact ih
  | _ => simp_all [ConstantFree]

inductive ContextOKSum : List CoreTerm → Prop where
  | base {ctx : List CoreTerm} : ContextOKConv ctx → ContextOKSum ctx
  | extend {ctx : List CoreTerm} {domain : CoreTerm} {level : Nat} :
      ContextOKSum ctx →
      HasTypeSum ctx domain (.sort level) →
      ContextOKSum (domain :: ctx)

/-- Every conversion-closed core derivation is available in the explicit Sum
judgment. This bridge lets later metatheory replay core derivations using the
same constructors as genuinely Sum-typed terms. -/
theorem HasTypeConv.toHasTypeSum {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeConv ctx term ty) : HasTypeSum ctx term ty := by
  induction h with
  | exact h => exact .base (.exact h)
  | convert h _ ih => exact .convert ih ‹_›
  | pi _ _ ih₁ ih₂ => exact .pi ih₁ ih₂
  | sigma _ _ ih₁ ih₂ => exact .sigma ih₁ ih₂
  | lam _ _ ih₁ ih₂ => exact .lam ih₁ ih₂
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂
  | pair _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .pair ih₁ ih₂ ih₃ ih₄
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | succ _ ih => exact .succ ih
  | natRec _ _ _ _ ih₁ ih₂ ih₃ ih₄ => exact .natRec ih₁ ih₂ ih₃ ih₄
  | empty _ => exact .base (.exact (.empty _))
  | emptyRec _ _ ih₁ ih₂ => exact .emptyRec ih₁ ih₂
  | unit _ => exact .base (.exact (.unit _))
  | star _ => exact .base (.exact (.star _))
  | unitRec _ _ _ ih₁ ih₂ ih₃ => exact .unitRec ih₁ ih₂ ih₃
  | eq _ _ _ ih₁ ih₂ ih₃ => exact .eq ih₁ ih₂ ih₃
  | refl _ _ ih₁ ih₂ => exact .refl ih₁ ih₂
  | eqRec _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ =>
      exact .eqRec ih₁ ih₂ ih₃ ih₄ ih₅ ih₆


inductive ValueSum : CoreTerm → Prop where
  | base {term : CoreTerm} : Value term → ValueSum term
  | sum (left right : CoreTerm) : ValueSum (.sum left right)
  | inl (type value : CoreTerm) : ValueSum (.inl type value)
  | inr (type value : CoreTerm) : ValueSum (.inr type value)

theorem CompatibleSteps.sum_components {source target : CoreTerm}
    (h : MultiStep CompatibleStep source target) {left right : CoreTerm}
    (hsource : source = .sum left right) :
    ∃ left' right', target = .sum left' right' ∧
      MultiStep CompatibleStep left left' ∧ MultiStep CompatibleStep right right' := by
  induction h generalizing left right with
  | refl term =>
      subst term
      exact ⟨left, right, rfl, .refl _, .refl _⟩
  | @tail source middle target hstep hrest ih =>
      subst source
      rcases hstep.sum_components with hleft | hright
      · obtain ⟨left₁, hmiddle, hleftStep⟩ := hleft
        subst middle
        obtain ⟨left', right', htarget, hleftRest, hright⟩ :=
          ih (left := left₁) (right := right) rfl
        exact ⟨left', right', htarget, .tail hleftStep hleftRest, hright⟩
      · obtain ⟨right₁, hmiddle, hrightStep⟩ := hright
        subst middle
        obtain ⟨left', right', htarget, hleft, hrightRest⟩ :=
          ih (left := left) (right := right₁) rfl
        exact ⟨left', right', htarget, hleft, .tail hrightStep hrightRest⟩

/-- Conversion between Sum types implies componentwise conversion. This is
needed to transport injection payloads when a Sum annotation has reduced. -/
theorem Conv.sum_components {left right left' right' : CoreTerm}
    (h : Conv (.sum left right) (.sum left' right')) :
    Conv left left' ∧ Conv right right' := by
  obtain ⟨common, hleft, hright⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨left₁, right₁, hleftForm, hleftSteps, hrightSteps⟩ :=
    CompatibleSteps.sum_components hleft rfl
  obtain ⟨left₂, right₂, hrightForm, hleftSteps', hrightSteps'⟩ :=
    CompatibleSteps.sum_components hright rfl
  have hcomponents : _root_.MiniKernel.Term.sum left₁ right₁ =
      _root_.MiniKernel.Term.sum left₂ right₂ :=
    hleftForm.symm.trans hrightForm
  cases hcomponents
  exact ⟨(hleftSteps.toCompatibleConv.trans hleftSteps'.toCompatibleConv.symm).toConv,
    (hrightSteps.toCompatibleConv.trans hrightSteps'.toCompatibleConv.symm).toConv⟩

theorem Conv.sum_not_sort {left right : CoreTerm} {level : Nat}
    (h : Conv (.sum left right) (.sort level)) : False := by
  obtain ⟨common, hsum, hsort⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨left', right', hsum', _, _⟩ := CompatibleSteps.sum_components hsum rfl
  have hsort' := hsort.atomic_terminal (fun _ => CompatibleStep.sort_stuck)
  have hbad : _root_.MiniKernel.Term.sort level = .sum left' right' :=
    hsort'.trans hsum'
  cases hbad

theorem Conv.sort_not_sum {level : Nat} {left right : CoreTerm}
    (h : Conv (.sort level) (.sum left right)) : False :=
  Conv.sum_not_sort h.symm

theorem Conv.pi_not_sum {domain codomain left right : CoreTerm}
    (h : Conv (.pi domain codomain) (.sum left right)) : False := by
  obtain ⟨common, hpi, hsum⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨domain', codomain', hpi', _, _⟩ := CompatibleSteps.pi_components hpi rfl
  obtain ⟨left', right', hsum', _, _⟩ := CompatibleSteps.sum_components hsum rfl
  have hbad : _root_.MiniKernel.Term.pi domain' codomain' = .sum left' right' :=
    hpi'.symm.trans hsum'
  cases hbad

theorem Conv.sum_not_pi {left right domain codomain : CoreTerm}
    (h : Conv (.sum left right) (.pi domain codomain)) : False :=
  Conv.pi_not_sum h.symm

theorem Conv.sigma_not_sum {domain codomain left right : CoreTerm}
    (h : Conv (.sigma domain codomain) (.sum left right)) : False := by
  obtain ⟨common, hsigma, hsum⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨domain', codomain', hsigma', _, _⟩ := CompatibleSteps.sigma_components hsigma rfl
  obtain ⟨left', right', hsum', _, _⟩ := CompatibleSteps.sum_components hsum rfl
  have hbad : _root_.MiniKernel.Term.sigma domain' codomain' = .sum left' right' :=
    hsigma'.symm.trans hsum'
  cases hbad

theorem Conv.sum_not_sigma {left right domain codomain : CoreTerm}
    (h : Conv (.sum left right) (.sigma domain codomain)) : False :=
  Conv.sigma_not_sum h.symm

theorem Conv.eq_not_sum {type lhs rhs left right : CoreTerm}
    (h : Conv (.eq type lhs rhs) (.sum left right)) : False := by
  obtain ⟨common, heq, hsum⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨type', lhs', rhs', heq', _, _, _⟩ := CompatibleSteps.eq_components heq rfl
  obtain ⟨left', right', hsum', _, _⟩ := CompatibleSteps.sum_components hsum rfl
  have hbad : _root_.MiniKernel.Term.eq type' lhs' rhs' = .sum left' right' :=
    heq'.symm.trans hsum'
  cases hbad

theorem Conv.sum_not_eq {left right type lhs rhs : CoreTerm}
    (h : Conv (.sum left right) (.eq type lhs rhs)) : False :=
  Conv.eq_not_sum h.symm

theorem Conv.natTy_not_sum {left right : CoreTerm}
    (h : Conv .natTy (.sum left right)) : False := by
  obtain ⟨common, hnat, hsum⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hnat' := hnat.atomic_terminal (fun _ => CompatibleStep.natTy_stuck)
  obtain ⟨left', right', hsum', _, _⟩ := CompatibleSteps.sum_components hsum rfl
  have hbad : _root_.MiniKernel.Term.natTy = .sum left' right' :=
    hnat'.trans hsum'
  cases hbad

theorem Conv.sum_not_natTy {left right : CoreTerm}
    (h : Conv (.sum left right) .natTy) : False :=
  Conv.natTy_not_sum h.symm

theorem Conv.unitType_not_sum {left right : CoreTerm}
    (h : Conv .unit (.sum left right)) : False := by
  obtain ⟨common, hunit, hsum⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hunit' := hunit.atomic_terminal (fun _ => CompatibleStep.unit_stuck)
  obtain ⟨left', right', hsum', _, _⟩ := CompatibleSteps.sum_components hsum rfl
  have hbad : _root_.MiniKernel.Term.unit = .sum left' right' :=
    hunit'.trans hsum'
  cases hbad

theorem Conv.sum_not_unitType {left right : CoreTerm}
    (h : Conv (.sum left right) .unit) : False :=
  Conv.unitType_not_sum h.symm

theorem Conv.empty_not_sum {left right : CoreTerm}
    (h : Conv .empty (.sum left right)) : False := by
  obtain ⟨common, hempty, hsum⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hempty' := hempty.atomic_terminal (fun _ => CompatibleStep.empty_stuck)
  obtain ⟨left', right', hsum', _, _⟩ := CompatibleSteps.sum_components hsum rfl
  have hbad : _root_.MiniKernel.Term.empty = .sum left' right' :=
    hempty'.trans hsum'
  cases hbad

theorem Conv.sum_not_empty {left right : CoreTerm}
    (h : Conv (.sum left right) .empty) : False :=
  Conv.empty_not_sum h.symm

theorem HasTypeConv.value_sum_is_injection
    {ctx : List CoreTerm} {value ty left right : CoreTerm}
    (htype : HasTypeConv ctx value ty) (hvalue : Value value)
    (hty : Conv ty (.sum left right)) :
    (∃ type payload, value = .inl type payload) ∨
      (∃ type payload, value = .inr type payload) := by
  induction htype generalizing left right with
  | exact hbase =>
      cases hvalue with
      | sort _ => cases hbase with
          | sort _ _ => exact False.elim (Conv.sort_not_sum hty)
      | pi _ _ => cases hbase with
          | pi _ _ => exact False.elim (Conv.sort_not_sum hty)
      | sigma _ _ => cases hbase with
          | sigma _ _ => exact False.elim (Conv.sort_not_sum hty)
      | lam _ _ => cases hbase with
          | lam _ _ => exact False.elim (Conv.pi_not_sum hty)
      | natTy => cases hbase with
          | natTy _ => exact False.elim (Conv.sort_not_sum hty)
      | zero => cases hbase with
          | zero _ => exact False.elim (Conv.natTy_not_sum hty)
      | natLit _ => cases hbase with
          | natLit _ _ => exact False.elim (Conv.natTy_not_sum hty)
      | succ _ => cases hbase with
          | succ _ => exact False.elim (Conv.natTy_not_sum hty)
      | empty => cases hbase with
          | empty _ => exact False.elim (Conv.sort_not_sum hty)
      | unit => cases hbase with
          | unit _ => exact False.elim (Conv.sort_not_sum hty)
      | star => cases hbase with
          | star _ => exact False.elim (Conv.unitType_not_sum hty)
      | eqType _ _ _ => cases hbase with
          | eq _ _ _ => exact False.elim (Conv.sort_not_sum hty)
      | reflTerm _ _ => cases hbase with
          | refl _ _ => exact False.elim (Conv.eq_not_sum hty)
      | pair _ _ _ => cases hbase with
          | pair _ _ _ _ => exact False.elim (Conv.sigma_not_sum hty)
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact ih hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => cases hvalue with
      | pi _ _ => exact False.elim (Conv.sort_not_sum hty)
  | sigma _ _ => cases hvalue with
      | sigma _ _ => exact False.elim (Conv.sort_not_sum hty)
  | lam _ _ => cases hvalue with
      | lam _ _ => exact False.elim (Conv.pi_not_sum hty)
  | app => cases hvalue
  | pair _ _ _ => cases hvalue with
      | pair _ _ _ => exact False.elim (Conv.sigma_not_sum hty)
  | fst => cases hvalue
  | snd => cases hvalue
  | succ => cases hvalue with
      | succ _ => exact False.elim (Conv.natTy_not_sum hty)
  | natRec => cases hvalue
  | empty _ => cases hvalue with
      | empty => exact False.elim (Conv.sort_not_sum hty)
  | emptyRec => cases hvalue
  | unit _ => cases hvalue with
      | unit => exact False.elim (Conv.sort_not_sum hty)
  | star _ => cases hvalue with
      | star => exact False.elim (Conv.unitType_not_sum hty)
  | unitRec => cases hvalue
  | eq _ _ _ => cases hvalue with
      | eqType _ _ _ => exact False.elim (Conv.sort_not_sum hty)
  | refl _ _ => cases hvalue with
      | reflTerm _ _ => exact False.elim (Conv.eq_not_sum hty)
  | eqRec => cases hvalue

theorem HasTypeSum.value_sum_is_injection
    {ctx : List CoreTerm} {value ty left right : CoreTerm}
    (htype : HasTypeSum ctx value ty) (hvalue : ValueSum value)
    (hty : Conv ty (.sum left right)) :
    (∃ type payload, value = .inl type payload) ∨
      (∃ type payload, value = .inr type payload) := by
  induction htype generalizing left right with
  | base hbase =>
      cases hvalue with
      | base hvalue => exact HasTypeConv.value_sum_is_injection hbase hvalue hty
      | sum _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
      | inl _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
      | inr _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact ih hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => cases hvalue with
      | base hv => cases hv with
          | pi _ _ => exact False.elim (Conv.sort_not_sum hty)
  | sigma _ _ => cases hvalue with
      | base hv => cases hv with
          | sigma _ _ => exact False.elim (Conv.sort_not_sum hty)
  | lam _ _ => cases hvalue with
      | base hv => cases hv with
          | lam _ _ => exact False.elim (Conv.pi_not_sum hty)
  | app => cases hvalue with
      | base hv => cases hv
  | pair _ _ _ _ => cases hvalue with
      | base hv => cases hv with
          | pair _ _ _ => exact False.elim (Conv.sigma_not_sum hty)
  | fst => cases hvalue with
      | base hv => cases hv
  | snd => cases hvalue with
      | base hv => cases hv
  | succ => cases hvalue with
      | base hv => cases hv with
          | succ _ => exact False.elim (Conv.natTy_not_sum hty)
  | natRec => cases hvalue with
      | base hv => cases hv
  | empty _ => cases hvalue with
      | base hv => cases hv with
          | empty => exact False.elim (Conv.sort_not_sum hty)
  | emptyRec => cases hvalue with
      | base hv => cases hv
  | unit _ => cases hvalue with
      | base hv => cases hv with
          | unit => exact False.elim (Conv.sort_not_sum hty)
  | star _ => cases hvalue with
      | base hv => cases hv with
          | star => exact False.elim (Conv.unitType_not_sum hty)
  | unitRec _ _ _ => cases hvalue with
      | base hv => cases hv
  | eq _ _ _ => cases hvalue with
      | base hv => cases hv with
          | eqType _ _ _ => exact False.elim (Conv.sort_not_sum hty)
  | refl _ _ => cases hvalue with
      | base hv => cases hv with
          | reflTerm _ _ => exact False.elim (Conv.eq_not_sum hty)
  | eqRec _ _ _ _ _ _ => cases hvalue with | base hv => cases hv
  | sum _ _ => cases hvalue with
      | base hv => cases hv
      | sum _ _ => exact False.elim (Conv.sort_not_sum hty)
  | inl => cases hvalue with
      | base hv => cases hv
      | inl _ _ => exact Or.inl ⟨_, _, rfl⟩
  | inr => cases hvalue with
      | base hv => cases hv
      | inr _ _ => exact Or.inr ⟨_, _, rfl⟩
  | sumRec => cases hvalue with
      | base hv => cases hv

theorem HasTypeSum.value_sigma_is_pair
    {ctx : List CoreTerm} {value ty domain codomain : CoreTerm}
    (htype : HasTypeSum ctx value ty) (hvalue : ValueSum value)
    (hty : Conv ty (.sigma domain codomain)) :
    ∃ type first second, value = .pair type first second := by
  induction htype generalizing domain codomain with
  | base hbase =>
      cases hvalue with
      | base hv => exact HasTypeConv.value_sigma_is_pair hbase hv hty
      | sum _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
      | inl _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
      | inr _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact ih hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => cases hvalue with
      | base hv => cases hv with
          | pi _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | sigma _ _ => cases hvalue with
      | base hv => cases hv with
          | sigma _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | lam _ _ => cases hvalue with
      | base hv => cases hv with
          | lam _ _ => exact False.elim (Conv.pi_not_sigma hty)
  | app => cases hvalue with
      | base hv => cases hv
  | pair _ _ _ _ => cases hvalue with
      | base hv => cases hv with
          | pair _ _ _ => exact ⟨_, _, _, rfl⟩
  | fst => cases hvalue with
      | base hv => cases hv
  | snd => cases hvalue with
      | base hv => cases hv
  | succ => cases hvalue with
      | base hv => cases hv with
          | succ _ => exact False.elim (Conv.natTy_not_sigma hty)
  | natRec => cases hvalue with
      | base hv => cases hv
  | empty _ => cases hvalue with
      | base hv => cases hv with
          | empty => exact False.elim (Conv.sort_not_sigma hty)
  | emptyRec => cases hvalue with
      | base hv => cases hv
  | unit _ => cases hvalue with
      | base hv => cases hv with
          | unit => exact False.elim (Conv.sort_not_sigma hty)
  | star _ => cases hvalue with
      | base hv => cases hv with
          | star => exact False.elim (Conv.unitType_not_sigma hty)
  | unitRec _ _ _ => cases hvalue with
      | base hv => cases hv
  | eq _ _ _ => cases hvalue with
      | base hv => cases hv with
          | eqType _ _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | refl _ _ => cases hvalue with
      | base hv => cases hv with
          | reflTerm _ _ => exact False.elim (Conv.eq_not_sigma hty)
  | eqRec _ _ _ _ _ _ => cases hvalue with | base hv => cases hv
  | sum _ _ => cases hvalue with
      | base hv => cases hv
      | sum _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | inl => cases hvalue with
      | base hv => cases hv
      | inl _ _ => exact False.elim (Conv.sum_not_sigma hty)
  | inr => cases hvalue with
      | base hv => cases hv
      | inr _ _ => exact False.elim (Conv.sum_not_sigma hty)
  | sumRec => cases hvalue with
      | base hv => cases hv

theorem HasTypeSum.value_nat_is_value
    {ctx : List CoreTerm} {value ty : CoreTerm}
    (htype : HasTypeSum ctx value ty) (hvalue : ValueSum value)
    (hty : Conv ty .natTy) : Value value := by
  induction htype with
  | base hbase =>
      cases hvalue with
      | base hv => exact hv
      | sum _ _ | inl _ _ | inr _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
  | convert _ hconv ih => exact ih hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => cases hvalue with
      | base hv => cases hv with
          | pi _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | sigma _ _ => cases hvalue with
      | base hv => cases hv with
          | sigma _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | pair _ _ _ _ => cases hvalue with
      | base hv => cases hv with
          | pair _ _ _ => exact False.elim (Conv.sigma_not_natTy hty)
  | fst _ => cases hvalue with
      | base hv => cases hv
  | snd _ => cases hvalue with
      | base hv => cases hv
  | succ hnumber ihnumber =>
      cases hvalue with
      | base hv =>
          cases hv with
          | succ hpred => exact Value.succ (ihnumber (.base hpred) (Conv.refl _))
  | natRec _ _ _ _ => cases hvalue with
      | base hv => cases hv
  | empty _ => cases hvalue with
      | base hv => cases hv with
          | empty => exact False.elim (Conv.sort_not_natTy hty)
  | emptyRec => cases hvalue with
      | base hv => cases hv
  | unit _ => cases hvalue with
      | base hv => cases hv with
          | unit => exact False.elim (Conv.sort_not_natTy hty)
  | star _ => cases hvalue with
      | base hv => cases hv with
          | star => exact False.elim (Conv.unit_not_natTy hty)
  | unitRec _ _ _ => cases hvalue with
      | base hv => cases hv
  | eq _ _ _ => cases hvalue with
      | base hv => cases hv with
          | eqType _ _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | refl _ _ => cases hvalue with
      | base hv => cases hv with
          | reflTerm _ _ => exact False.elim (Conv.eq_not_natTy hty)
  | eqRec _ _ _ _ _ _ => cases hvalue with | base hv => cases hv
  | lam _ _ => cases hvalue with
      | base hv => cases hv with
          | lam _ _ => exact False.elim (Conv.pi_not_natTy hty)
  | app => cases hvalue with
      | base hv => cases hv
  | sum _ _ => cases hvalue with
      | base hv => cases hv
      | sum _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | inl _ _ _ => cases hvalue with
      | base hv => cases hv
      | inl _ _ => exact False.elim (Conv.sum_not_natTy hty)
  | inr _ _ _ => cases hvalue with
      | base hv => cases hv
      | inr _ _ => exact False.elim (Conv.sum_not_natTy hty)
  | sumRec _ _ _ _ _ _ => cases hvalue with
      | base hv => cases hv

theorem HasTypeSum.value_nat_is_constructor
    {ctx : List CoreTerm} {value ty : CoreTerm}
    (htype : HasTypeSum ctx value ty) (hvalue : ValueSum value)
    (hty : Conv ty .natTy) :
    value = .zero ∨ (∃ number, value = .succ number) ∨
      (∃ numeral, value = .natLit numeral) := by
  induction htype with
  | base hbase =>
      cases hvalue with
      | base hv => exact HasTypeConv.value_nat_is_constructor hbase hv hty
      | sum _ _ | inl _ _ | inr _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
  | convert _ hconv ih => exact ih hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => cases hvalue with
      | base hv => cases hv with
          | pi _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | sigma _ _ => cases hvalue with
      | base hv => cases hv with
          | sigma _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | pair _ _ _ _ => cases hvalue with
      | base hv => cases hv with
          | pair _ _ _ => exact False.elim (Conv.sigma_not_natTy hty)
  | fst _ => cases hvalue with
      | base hv => cases hv
  | snd _ => cases hvalue with
      | base hv => cases hv
  | succ _ => cases hvalue with
      | base hv => cases hv with
          | succ _ => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | natRec _ _ _ _ => cases hvalue with
      | base hv => cases hv
  | empty _ => cases hvalue with
      | base hv => cases hv with
          | empty => exact False.elim (Conv.sort_not_natTy hty)
  | emptyRec => cases hvalue with
      | base hv => cases hv
  | unit _ => cases hvalue with
      | base hv => cases hv with
          | unit => exact False.elim (Conv.sort_not_natTy hty)
  | star _ => cases hvalue with
      | base hv => cases hv with
          | star => exact False.elim (Conv.unit_not_natTy hty)
  | unitRec _ _ _ => cases hvalue with
      | base hv => cases hv
  | eq _ _ _ => cases hvalue with
      | base hv => cases hv with
          | eqType _ _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | refl _ _ => cases hvalue with
      | base hv => cases hv with
          | reflTerm _ _ => exact False.elim (Conv.eq_not_natTy hty)
  | eqRec _ _ _ _ _ _ => cases hvalue with | base hv => cases hv
  | lam _ _ => cases hvalue with
      | base hv => cases hv with
          | lam _ _ => exact False.elim (Conv.pi_not_natTy hty)
  | app => cases hvalue with
      | base hv => cases hv
  | sum _ _ => cases hvalue with
      | base hv => cases hv
      | sum _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | inl _ _ _ => cases hvalue with
      | base hv => cases hv
      | inl _ _ => exact False.elim (Conv.sum_not_natTy hty)
  | inr _ _ _ => cases hvalue with
      | base hv => cases hv
      | inr _ _ => exact False.elim (Conv.sum_not_natTy hty)
  | sumRec _ _ _ _ _ _ => cases hvalue with
      | base hv => cases hv

theorem HasTypeSum.closed_empty_absurd {ctx : List CoreTerm} {term ty : CoreTerm}
    (hctx : ctx = []) (htype : HasTypeSum ctx term ty)
    (hvalue : ValueSum term) (hty : Conv ty .empty) : False := by
  revert hctx hvalue hty
  induction htype with
  | base hbase =>
      intro hctx hvalue hty
      cases hvalue with
      | base hv => exact HasTypeConv.closed_empty_absurd hctx hbase hv hty
      | sum _ _ | inl _ _ | inr _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
  | convert _ hconv ih => intro hctx hvalue hty; exact ih hctx hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | pi _ _ => exact Conv.sort_not_empty hty
  | sigma _ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | sigma _ _ => exact Conv.sort_not_empty hty
  | pair _ _ _ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | pair _ _ _ => exact Conv.sigma_not_empty hty
  | fst _ => intro _ hvalue _; cases hvalue with | base hv => cases hv
  | snd _ => intro _ hvalue _; cases hvalue with | base hv => cases hv
  | succ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | succ _ => exact Conv.natTy_not_empty hty
  | natRec _ _ _ _ => intro _ hvalue _; cases hvalue with | base hv => cases hv
  | empty _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | empty => exact Conv.sort_not_empty hty
  | emptyRec _ _ => intro _ hvalue _; cases hvalue with | base hv => cases hv
  | unit _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | unit => exact Conv.sort_not_empty hty
  | star _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | star => exact Conv.unit_not_empty hty
  | unitRec _ _ _ => intro _ hvalue _; cases hvalue with | base hv => cases hv
  | eq _ _ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | eqType _ _ _ => exact Conv.sort_not_empty hty
  | refl _ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | reflTerm _ _ => exact Conv.eq_not_empty hty
  | eqRec _ _ _ _ _ _ => intro _ hvalue _; cases hvalue with | base hv => cases hv
  | lam _ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv with
          | lam _ _ => exact Conv.pi_not_empty hty
  | app => intro _ hvalue _; cases hvalue with | base hv => cases hv
  | sum _ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv
      | sum _ _ => exact Conv.sort_not_empty hty
  | inl _ _ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv
      | inl _ _ => exact Conv.sum_not_empty hty
  | inr _ _ _ => intro _ hvalue hty; cases hvalue with
      | base hv => cases hv
      | inr _ _ => exact Conv.sum_not_empty hty
  | sumRec _ _ _ _ _ _ => intro _ hvalue _; cases hvalue with | base hv => cases hv

theorem HasTypeSum.value_unit_is_star
    {ctx : List CoreTerm} {value ty : CoreTerm}
    (htype : HasTypeSum ctx value ty) (hvalue : ValueSum value)
    (hty : Conv ty .unit) : value = .star := by
  induction htype with
  | base hbase =>
      cases hvalue with
      | base hv => exact HasTypeConv.value_unit_is_star hbase hv hty
      | sum _ _ | inl _ _ | inr _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
  | convert _ hconv ih => exact ih hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => cases hvalue with
      | base hv => cases hv with
          | pi _ _ => exact False.elim (Conv.sort_not_unit hty)
  | sigma _ _ => cases hvalue with
      | base hv => cases hv with
          | sigma _ _ => exact False.elim (Conv.sort_not_unit hty)
  | pair _ _ _ _ => cases hvalue with
      | base hv => cases hv with
          | pair _ _ _ => exact False.elim (Conv.sigma_not_unit hty)
  | fst _ => cases hvalue with | base hv => cases hv
  | snd _ => cases hvalue with | base hv => cases hv
  | succ _ => cases hvalue with
      | base hv => cases hv with
          | succ _ => exact False.elim (Conv.natTy_not_unit hty)
  | natRec _ _ _ _ => cases hvalue with | base hv => cases hv
  | empty _ => cases hvalue with
      | base hv => cases hv with
          | empty => exact False.elim (Conv.sort_not_unit hty)
  | emptyRec _ _ => cases hvalue with | base hv => cases hv
  | unit _ => cases hvalue with
      | base hv => cases hv with
          | unit => exact False.elim (Conv.sort_not_unit hty)
  | star _ => cases hvalue with
      | base hv => cases hv with
          | star => rfl
  | unitRec _ _ _ => cases hvalue with | base hv => cases hv
  | eq _ _ _ => cases hvalue with
      | base hv => cases hv with
          | eqType _ _ _ => exact False.elim (Conv.sort_not_unit hty)
  | refl _ _ => cases hvalue with
      | base hv => cases hv with
          | reflTerm _ _ => exact False.elim (Conv.eq_not_unit hty)
  | eqRec _ _ _ _ _ _ => cases hvalue with | base hv => cases hv
  | lam _ _ => cases hvalue with
      | base hv => cases hv with
          | lam _ _ => exact False.elim (Conv.pi_not_unit hty)
  | app => cases hvalue with | base hv => cases hv
  | sum _ _ => cases hvalue with
      | base hv => cases hv
      | sum _ _ => exact False.elim (Conv.sort_not_unit hty)
  | inl _ _ _ => cases hvalue with
      | base hv => cases hv
      | inl _ _ => exact False.elim (Conv.sum_not_unitType hty)
  | inr _ _ _ => cases hvalue with
      | base hv => cases hv
      | inr _ _ => exact False.elim (Conv.sum_not_unitType hty)
  | sumRec _ _ _ _ _ _ => cases hvalue with | base hv => cases hv

theorem HasTypeSum.value_eq_is_refl
    {ctx : List CoreTerm} {value ty type left right : CoreTerm}
    (htype : HasTypeSum ctx value ty) (hvalue : ValueSum value)
    (hty : Conv ty (.eq type left right)) :
    ∃ reflType reflValue, value = .refl reflType reflValue := by
  induction htype generalizing type left right with
  | base hbase =>
      cases hvalue with
      | base hv => exact HasTypeConv.value_eq_is_refl hbase hv hty
      | sum _ _ | inl _ _ | inr _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
  | convert _ hconv ih => exact ih hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => cases hvalue with
      | base hv => cases hv with
          | pi _ _ => exact False.elim (Conv.sort_not_eq hty)
  | sigma _ _ => cases hvalue with
      | base hv => cases hv with
          | sigma _ _ => exact False.elim (Conv.sort_not_eq hty)
  | pair _ _ _ _ => cases hvalue with
      | base hv => cases hv with
          | pair _ _ _ => exact False.elim (Conv.sigma_not_eq hty)
  | fst _ => cases hvalue with | base hv => cases hv
  | snd _ => cases hvalue with | base hv => cases hv
  | succ _ => cases hvalue with
      | base hv => cases hv with
          | succ _ => exact False.elim (Conv.natTy_not_eq hty)
  | natRec _ _ _ _ => cases hvalue with | base hv => cases hv
  | empty _ => cases hvalue with
      | base hv => cases hv with
          | empty => exact False.elim (Conv.sort_not_eq hty)
  | emptyRec _ _ => cases hvalue with | base hv => cases hv
  | unit _ => cases hvalue with
      | base hv => cases hv with
          | unit => exact False.elim (Conv.sort_not_eq hty)
  | star _ => cases hvalue with
      | base hv => cases hv with
          | star => exact False.elim (Conv.unit_not_eq hty)
  | unitRec _ _ _ => cases hvalue with | base hv => cases hv
  | eq _ _ _ => cases hvalue with
      | base hv => cases hv with
          | eqType _ _ _ => exact False.elim (Conv.sort_not_eq hty)
  | refl _ _ => cases hvalue with
      | base hv => cases hv with
          | reflTerm _ _ => exact ⟨_, _, rfl⟩
  | eqRec _ _ _ _ _ _ => cases hvalue with | base hv => cases hv
  | lam _ _ => cases hvalue with
      | base hv => cases hv with
          | lam _ _ => exact False.elim (Conv.pi_not_eq hty)
  | app => cases hvalue with | base hv => cases hv
  | sum _ _ => cases hvalue with
      | base hv => cases hv
      | sum _ _ => exact False.elim (Conv.sort_not_eq hty)
  | inl _ _ _ => cases hvalue with
      | base hv => cases hv
      | inl _ _ => exact False.elim (Conv.sum_not_eq hty)
  | inr _ _ _ => cases hvalue with
      | base hv => cases hv
      | inr _ _ => exact False.elim (Conv.sum_not_eq hty)
  | sumRec _ _ _ _ _ _ => cases hvalue with | base hv => cases hv

theorem HasTypeSum.invert_inl
    {ctx : List CoreTerm} {term ty annotation payload : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .inl annotation payload) :
    ∃ left right, annotation = .sum left right ∧
      HasTypeSum ctx payload left ∧ Conv (.sum left right) ty := by
  induction h generalizing annotation payload with
  | base hbase =>
      cases hterm
      have hsubject := hbase.subject_in_typing_fragment
      cases hsubject
  | @convert _ _ sourceType targetType hbase hconv ih =>
      obtain ⟨left, right, hann, hpayload, hsource⟩ := ih hterm
      exact ⟨left, right, hann, hpayload, Conv.trans hsource hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | sum => cases hterm
  | inl hleft hright hpayload =>
      cases hterm
      exact ⟨_, _, rfl, hpayload, Conv.refl _⟩
  | inr => cases hterm
  | sumRec => cases hterm

theorem HasTypeSum.invert_inr
    {ctx : List CoreTerm} {term ty annotation payload : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .inr annotation payload) :
    ∃ left right, annotation = .sum left right ∧
      HasTypeSum ctx payload right ∧ Conv (.sum left right) ty := by
  induction h generalizing annotation payload with
  | base hbase =>
      cases hterm
      have hsubject := hbase.subject_in_typing_fragment
      cases hsubject
  | @convert _ _ sourceType targetType hbase hconv ih =>
      obtain ⟨left, right, hann, hpayload, hsource⟩ := ih hterm
      exact ⟨left, right, hann, hpayload, Conv.trans hsource hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr hleft hright hpayload =>
      cases hterm
      exact ⟨_, _, rfl, hpayload, Conv.refl _⟩
  | sumRec => cases hterm

/-- Full inversion for a typed left injection, retaining the formation
derivations needed by reduction-preservation arguments. -/
theorem HasTypeSum.invert_inl_full
    {ctx : List CoreTerm} {term ty annotation payload : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .inl annotation payload) :
    ∃ left right i j, annotation = .sum left right ∧
      HasTypeSum ctx left (.sort i) ∧ HasTypeSum ctx right (.sort j) ∧
      HasTypeSum ctx payload left ∧ Conv (.sum left right) ty := by
  induction h generalizing annotation payload with
  | base hbase =>
      cases hterm
      have hsubject := hbase.subject_in_typing_fragment
      cases hsubject
  | @convert _ _ sourceType targetType hbase hconv ih =>
      obtain ⟨left, right, i, j, hann, hleft, hright, hpayload, hsource⟩ :=
        ih hterm
      exact ⟨left, right, i, j, hann, hleft, hright, hpayload,
        Conv.trans hsource hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | sum => cases hterm
  | inl hleft hright hpayload =>
      cases hterm
      exact ⟨_, _, _, _, rfl, hleft, hright, hpayload, Conv.refl _⟩
  | inr => cases hterm
  | sumRec => cases hterm

/-- Full inversion for a typed right injection, retaining its component
formation derivations. -/
theorem HasTypeSum.invert_inr_full
    {ctx : List CoreTerm} {term ty annotation payload : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .inr annotation payload) :
    ∃ left right i j, annotation = .sum left right ∧
      HasTypeSum ctx left (.sort i) ∧ HasTypeSum ctx right (.sort j) ∧
      HasTypeSum ctx payload right ∧ Conv (.sum left right) ty := by
  induction h generalizing annotation payload with
  | base hbase =>
      cases hterm
      have hsubject := hbase.subject_in_typing_fragment
      cases hsubject
  | @convert _ _ sourceType targetType hbase hconv ih =>
      obtain ⟨left, right, i, j, hann, hleft, hright, hpayload, hsource⟩ :=
        ih hterm
      exact ⟨left, right, i, j, hann, hleft, hright, hpayload,
        Conv.trans hsource hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr hleft hright hpayload =>
      cases hterm
      exact ⟨_, _, _, _, rfl, hleft, hright, hpayload, Conv.refl _⟩
  | sumRec => cases hterm

theorem HasTypeSum.invert_inl_sum
    {ctx : List CoreTerm} {term annotation payload left right : CoreTerm}
    (h : HasTypeSum ctx term (.sum left right))
    (hterm : term = .inl annotation payload) :
    ∃ annotatedLeft annotatedRight,
      annotation = .sum annotatedLeft annotatedRight ∧
      HasTypeSum ctx payload annotatedLeft ∧
      Conv annotatedLeft left ∧ Conv annotatedRight right := by
  obtain ⟨annotatedLeft, annotatedRight, hann, hpayload, htype⟩ := h.invert_inl hterm
  subst annotation
  obtain ⟨hleft, hright⟩ := htype.sum_components
  exact ⟨annotatedLeft, annotatedRight, rfl, hpayload, hleft, hright⟩

theorem HasTypeSum.invert_inr_sum
    {ctx : List CoreTerm} {term annotation payload left right : CoreTerm}
    (h : HasTypeSum ctx term (.sum left right))
    (hterm : term = .inr annotation payload) :
    ∃ annotatedLeft annotatedRight,
      annotation = .sum annotatedLeft annotatedRight ∧
      HasTypeSum ctx payload annotatedRight ∧
      Conv annotatedLeft left ∧ Conv annotatedRight right := by
  obtain ⟨annotatedLeft, annotatedRight, hann, hpayload, htype⟩ := h.invert_inr hterm
  subst annotation
  obtain ⟨hleft, hright⟩ := htype.sum_components
  exact ⟨annotatedLeft, annotatedRight, rfl, hpayload, hleft, hright⟩

/-- A successor typed at any convertible type has a Nat-typed predecessor. -/
theorem HasTypeSum.invert_succ_general
    {ctx : List CoreTerm} {term ty number : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .succ number) :
    HasTypeSum ctx number .natTy ∧ Conv .natTy ty := by
  induction h generalizing number with
  | base hbase =>
      obtain ⟨hnumber, hresult⟩ := hbase.invert_succ_general hterm
      exact ⟨.base hnumber, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨hnumber, hresult⟩ := ih hterm
      exact ⟨hnumber, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ hnumber => cases hterm; exact ⟨hnumber, Conv.refl _⟩
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Sum typing exposes the premises and result conversion of `natRec`. -/
theorem HasTypeSum.invert_natRec_general
    {ctx : List CoreTerm} {term ty motive base step target : CoreTerm}
    (h : HasTypeSum ctx term ty)
    (hterm : term = .natRec motive base step target) :
    ∃ level,
      HasTypeSum ctx motive (.pi .natTy (.sort level)) ∧
      HasTypeSum ctx base (.app motive .zero) ∧
      HasTypeSum ctx step (.pi .natTy
        (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
          (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1))))) ∧
      HasTypeSum ctx target .natTy ∧ Conv (.app motive target) ty := by
  induction h generalizing motive base step target with
  | base hbase =>
      obtain ⟨level, hm, hb, hs, ht, hresult⟩ := hbase.invert_natRec_general hterm
      exact ⟨level, .base hm, .base hb, .base hs, .base ht, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨level, hm, hb, hs, ht, hresult⟩ := ih hterm
      exact ⟨level, hm, hb, hs, ht, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec hm hb hs ht => cases hterm; exact ⟨_, hm, hb, hs, ht, Conv.refl _⟩
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Sum typing exposes all fields and the result conversion for `unitRec`. -/
theorem HasTypeSum.invert_unitRec_general
    {ctx : List CoreTerm} {term ty motive proof target : CoreTerm}
    (h : HasTypeSum ctx term ty)
    (hterm : term = .unitRec motive proof target) :
    ∃ level, HasTypeSum ctx motive (.pi .unit (.sort level)) ∧
      HasTypeSum ctx proof (.app motive .star) ∧
      HasTypeSum ctx target .unit ∧ Conv (.app motive target) ty := by
  induction h generalizing motive proof target with
  | base hbase =>
      obtain ⟨level, hm, hp, ht, hresult⟩ := hbase.invert_unitRec_general hterm
      exact ⟨level, .base hm, .base hp, .base ht, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨level, hm, hp, ht, hresult⟩ := ih hterm
      exact ⟨level, hm, hp, ht, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec hm hp ht => cases hterm; exact ⟨_, hm, hp, ht, Conv.refl _⟩
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Sum typing exposes the fields and result conversion for `emptyRec`. -/
theorem HasTypeSum.invert_emptyRec_general
    {ctx : List CoreTerm} {term ty motive proof : CoreTerm}
    (h : HasTypeSum ctx term ty)
    (hterm : term = .emptyRec motive proof) :
    ∃ level, HasTypeSum ctx motive (.sort level) ∧
      HasTypeSum ctx proof .empty ∧ Conv motive ty := by
  induction h generalizing motive proof with
  | base hbase =>
      obtain ⟨level, hm, hp, hresult⟩ := hbase.invert_emptyRec_general hterm
      exact ⟨level, .base hm, .base hp, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨level, hm, hp, hresult⟩ := ih hterm
      exact ⟨level, hm, hp, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec hm hp => cases hterm; exact ⟨_, hm, hp, Conv.refl _⟩
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Sum typing exposes all dependent premises and the result conversion of
`eqRec`. -/
theorem HasTypeSum.invert_eqRec_general
    {ctx : List CoreTerm} {term ty type left motive proof value equation : CoreTerm}
    (h : HasTypeSum ctx term ty)
    (hterm : term = .eqRec type left motive proof value equation) :
    ∃ level motiveLevel,
      HasTypeSum ctx type (.sort level) ∧ HasTypeSum ctx left type ∧
      HasTypeSum ctx motive (.pi type
        (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel))) ∧
      HasTypeSum ctx proof (.app (.app motive left) (.refl type left)) ∧
      HasTypeSum ctx value type ∧
      HasTypeSum ctx equation (.eq type left value) ∧
      Conv (.app (.app motive value) equation) ty := by
  induction h generalizing type left motive proof value equation with
  | base hbase =>
      obtain ⟨level, motiveLevel, htype, hleft, hmotive, hproof, hvalue,
        hequation, hresult⟩ := hbase.invert_eqRec_general hterm
      exact ⟨level, motiveLevel, .base htype, .base hleft, .base hmotive,
        .base hproof, .base hvalue, .base hequation, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨level, motiveLevel, htype, hleft, hmotive, hproof, hvalue,
        hequation, hresult⟩ := ih hterm
      exact ⟨level, motiveLevel, htype, hleft, hmotive, hproof, hvalue,
        hequation, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec htype hleft hmotive hproof hvalue hequation =>
      cases hterm
      exact ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, Conv.refl _⟩
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for identity-type formation in `HasTypeSum`. -/
theorem HasTypeSum.invert_eq_general
    {ctx : List CoreTerm} {term ty type left right : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .eq type left right) :
    ∃ level, HasTypeSum ctx type (.sort level) ∧
      HasTypeSum ctx left type ∧ HasTypeSum ctx right type ∧
      Conv (.sort level) ty := by
  induction h generalizing type left right with
  | base hbase =>
      obtain ⟨level, htype, hleft, hright, hresult⟩ :=
        hbase.invert_eq_general hterm
      exact ⟨level, .base htype, .base hleft, .base hright, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨level, htype, hleft, hright, hresult⟩ := ih hterm
      exact ⟨level, htype, hleft, hright, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq htype hleft hright =>
      cases hterm
      exact ⟨_, htype, hleft, hright, Conv.refl _⟩
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for reflexivity in `HasTypeSum`. -/
theorem HasTypeSum.invert_refl_general
    {ctx : List CoreTerm} {term ty type value : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .refl type value) :
    ∃ level, HasTypeSum ctx type (.sort level) ∧
      HasTypeSum ctx value type ∧ Conv (.eq type value value) ty := by
  induction h generalizing type value with
  | base hbase =>
      obtain ⟨level, htype, hvalue, hresult⟩ :=
        hbase.invert_refl_general hterm
      exact ⟨level, .base htype, .base hvalue, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨level, htype, hvalue, hresult⟩ := ih hterm
      exact ⟨level, htype, hvalue, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl htype hvalue =>
      cases hterm
      exact ⟨_, htype, hvalue, Conv.refl _⟩
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for applications in `HasTypeSum`. -/
theorem HasTypeSum.invert_application_general
    {ctx : List CoreTerm} {term ty fn arg : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .app fn arg) :
    ∃ domain codomain, HasTypeSum ctx fn (.pi domain codomain) ∧
      HasTypeSum ctx arg domain ∧
      Conv (_root_.MiniKernel.substTop arg codomain) ty := by
  induction h generalizing fn arg with
  | base hbase =>
      obtain ⟨domain, codomain, hfn, harg, hresult⟩ :=
        hbase.invert_application_general hterm
      exact ⟨domain, codomain, .base hfn, .base harg, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨domain, codomain, hfn, harg, hresult⟩ := ih hterm
      exact ⟨domain, codomain, hfn, harg, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app hfn harg => cases hterm; exact ⟨_, _, hfn, harg, Conv.refl _⟩
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for lambdas in `HasTypeSum`. -/
theorem HasTypeSum.invert_lambda_general
    {ctx : List CoreTerm} {term ty domain body : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .lam domain body) :
    ∃ level codomain, HasTypeSum ctx domain (.sort level) ∧
      HasTypeSum (domain :: ctx) body codomain ∧ Conv (.pi domain codomain) ty := by
  induction h generalizing domain body with
  | base hbase =>
      obtain ⟨level, codomain, hdomain, hbody, hresult⟩ :=
        hbase.invert_lambda_general hterm
      exact ⟨level, codomain, .base hdomain, .base hbody, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨level, codomain, hdomain, hbody, hresult⟩ := ih hterm
      exact ⟨level, codomain, hdomain, hbody, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam hdomain hbody => cases hterm; exact ⟨_, _, hdomain, hbody, Conv.refl _⟩
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for dependent function types. -/
theorem HasTypeSum.invert_pi_general
    {ctx : List CoreTerm} {term ty domain codomain : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .pi domain codomain) :
    ∃ i j, HasTypeSum ctx domain (.sort i) ∧
      HasTypeSum (domain :: ctx) codomain (.sort j) ∧
      Conv (.sort (piLevel i j)) ty := by
  induction h generalizing domain codomain with
  | base hbase =>
      obtain ⟨i, j, hdomain, hcodomain, hresult⟩ := hbase.invert_pi_general hterm
      exact ⟨i, j, .base hdomain, .base hcodomain, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨i, j, hdomain, hcodomain, hresult⟩ := ih hterm
      exact ⟨i, j, hdomain, hcodomain, Conv.trans hresult hconv.1⟩
  | pi hdomain hcodomain =>
      cases hterm
      exact ⟨_, _, hdomain, hcodomain, Conv.refl _⟩
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for dependent pair types. -/
theorem HasTypeSum.invert_sigma_general
    {ctx : List CoreTerm} {term ty domain codomain : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .sigma domain codomain) :
    ∃ i j, HasTypeSum ctx domain (.sort i) ∧
      HasTypeSum (domain :: ctx) codomain (.sort j) ∧
      Conv (.sort (sigmaLevel i j)) ty := by
  induction h generalizing domain codomain with
  | base hbase =>
      obtain ⟨i, j, hdomain, hcodomain, hresult⟩ := hbase.invert_sigma_general hterm
      exact ⟨i, j, .base hdomain, .base hcodomain, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨i, j, hdomain, hcodomain, hresult⟩ := ih hterm
      exact ⟨i, j, hdomain, hcodomain, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | sigma hdomain hcodomain =>
      cases hterm
      exact ⟨_, _, hdomain, hcodomain, Conv.refl _⟩
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for Sum types. -/
theorem HasTypeSum.invert_sum_general
    {ctx : List CoreTerm} {term ty left right : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .sum left right) :
    ∃ i j, HasTypeSum ctx left (.sort i) ∧ HasTypeSum ctx right (.sort j) ∧
      Conv (.sort (max i j)) ty := by
  induction h generalizing left right with
  | base hbase =>
      cases hterm
      have hsubject := hbase.subject_in_typing_fragment
      cases hsubject
  | convert _ hconv ih =>
      obtain ⟨i, j, hleft, hright, hresult⟩ := ih hterm
      exact ⟨i, j, hleft, hright, Conv.trans hresult hconv.1⟩
  | sum hleft hright => cases hterm; exact ⟨_, _, hleft, hright, Conv.refl _⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for dependent pairs. -/
theorem HasTypeSum.invert_pair_general
    {ctx : List CoreTerm} {term ty annotation first second : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .pair annotation first second) :
    ∃ i j domain codomain, annotation = .sigma domain codomain ∧
      HasTypeSum ctx domain (.sort i) ∧
      HasTypeSum (domain :: ctx) codomain (.sort j) ∧
      HasTypeSum ctx first domain ∧
      HasTypeSum ctx second (_root_.MiniKernel.substTop first codomain) ∧
      Conv (.sigma domain codomain) ty := by
  induction h generalizing annotation first second with
  | base hbase =>
      obtain ⟨i, j, domain, codomain, htype, hdomain, hcodomain,
        hfirst, hsecond, hresult⟩ := hbase.invert_pair_general hterm
      exact ⟨i, j, domain, codomain, htype, .base hdomain, .base hcodomain,
        .base hfirst, .base hsecond, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨i, j, domain, codomain, htype, hdomain, hcodomain,
        hfirst, hsecond, hresult⟩ := ih hterm
      exact ⟨i, j, domain, codomain, htype, hdomain, hcodomain,
        hfirst, hsecond, Conv.trans hresult hconv.1⟩
  | pair hdomain hcodomain hfirst hsecond =>
      cases hterm
      exact ⟨_, _, _, _, rfl, hdomain, hcodomain, hfirst, hsecond, Conv.refl _⟩
  | pi => cases hterm
  | sigma => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for first projections. -/
theorem HasTypeSum.invert_fst_general
    {ctx : List CoreTerm} {term ty pair : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .fst pair) :
    ∃ domain codomain, HasTypeSum ctx pair (.sigma domain codomain) ∧
      Conv domain ty := by
  induction h generalizing pair with
  | base hbase =>
      obtain ⟨domain, codomain, hpair, hresult⟩ := hbase.invert_fst_general hterm
      exact ⟨domain, codomain, .base hpair, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨domain, codomain, hpair, hresult⟩ := ih hterm
      exact ⟨domain, codomain, hpair, Conv.trans hresult hconv.1⟩
  | fst hpair => cases hterm; exact ⟨_, _, hpair, Conv.refl _⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

/-- Conversion-aware inversion for second projections. -/
theorem HasTypeSum.invert_snd_general
    {ctx : List CoreTerm} {term ty pair : CoreTerm}
    (h : HasTypeSum ctx term ty) (hterm : term = .snd pair) :
    ∃ domain codomain, HasTypeSum ctx pair (.sigma domain codomain) ∧
      Conv (_root_.MiniKernel.substTop (.fst pair) codomain) ty := by
  induction h generalizing pair with
  | base hbase =>
      obtain ⟨domain, codomain, hpair, hresult⟩ := hbase.invert_snd_general hterm
      exact ⟨domain, codomain, .base hpair, hresult⟩
  | convert _ hconv ih =>
      obtain ⟨domain, codomain, hpair, hresult⟩ := ih hterm
      exact ⟨domain, codomain, hpair, Conv.trans hresult hconv.1⟩
  | snd hpair => cases hterm; exact ⟨_, _, hpair, Conv.refl _⟩
  | pi => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm
  | sumRec => cases hterm

theorem HasTypeSum.invert_sumRec
    {ctx : List CoreTerm} {term ty motive leftCase rightCase target : CoreTerm}
    (h : HasTypeSum ctx term ty)
    (hterm : term = .sumRec motive leftCase rightCase target) :
    ∃ left right i j k,
      HasTypeSum ctx left (.sort i) ∧
      HasTypeSum ctx right (.sort j) ∧
      HasTypeSum ctx motive (.pi (.sum left right) (.sort k)) ∧
      HasTypeSum ctx leftCase
        (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
          (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) ∧
      HasTypeSum ctx rightCase
        (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
          (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) ∧
      HasTypeSum ctx target (.sum left right) ∧
      Conv (.app motive target) ty := by
  induction h generalizing motive leftCase rightCase target with
  | base hbase =>
      cases hterm
      have hsubject := hbase.subject_in_typing_fragment
      cases hsubject
  | @convert _ _ sourceType targetType hsource hconv ih =>
      obtain ⟨left, right, i, j, k, hleft, hright, hmotive, hleftCase,
        hrightCase, htarget, hresult⟩ := ih hterm
      exact ⟨left, right, i, j, k, hleft, hright, hmotive, hleftCase,
        hrightCase, htarget, Conv.trans hresult hconv.1⟩
  | sumRec hleft hright hmotive hleftCase hrightCase htarget =>
      cases hterm
      exact ⟨_, _, _, _, _, hleft, hright, hmotive, hleftCase,
        hrightCase, htarget, Conv.refl _⟩
  | pi => cases hterm
  | sigma => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm
  | sum => cases hterm
  | inl => cases hterm
  | inr => cases hterm

theorem HasTypeSum.value_pi_is_lambda
    {ctx : List CoreTerm} {value ty domain codomain : CoreTerm}
    (htype : HasTypeSum ctx value ty) (hvalue : ValueSum value)
    (hty : Conv ty (.pi domain codomain)) :
    ∃ lambdaDomain body, value = .lam lambdaDomain body := by
  induction htype generalizing domain codomain with
  | base hbase =>
      cases hvalue with
      | base hv => exact HasTypeConv.value_pi_is_lambda hbase hv hty
      | sum _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
      | inl _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
      | inr _ _ =>
          have hsubject := hbase.subject_in_typing_fragment
          cases hsubject
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact ih hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => cases hvalue with
      | base hv => cases hv with
          | pi _ _ => exact False.elim (Conv.sort_not_pi hty)
  | sigma _ _ => cases hvalue with
      | base hv => cases hv with
          | sigma _ _ => exact False.elim (Conv.sort_not_pi hty)
  | lam _ _ => cases hvalue with
      | base hv => cases hv with
          | lam _ _ => exact ⟨_, _, rfl⟩
  | app => cases hvalue with
      | base hv => cases hv
  | pair _ _ _ _ => cases hvalue with
      | base hv => cases hv with
          | pair _ _ _ => exact False.elim (Conv.sigma_not_pi hty)
  | fst => cases hvalue with
      | base hv => cases hv
  | snd => cases hvalue with
      | base hv => cases hv
  | succ => cases hvalue with
      | base hv => cases hv with
          | succ _ => exact False.elim (Conv.natTy_not_pi hty)
  | natRec => cases hvalue with
      | base hv => cases hv
  | empty _ => cases hvalue with
      | base hv => cases hv with
          | empty => exact False.elim (Conv.sort_not_pi hty)
  | emptyRec => cases hvalue with
      | base hv => cases hv
  | unit _ => cases hvalue with
      | base hv => cases hv with
          | unit => exact False.elim (Conv.sort_not_pi hty)
  | star _ => cases hvalue with
      | base hv => cases hv with
          | star => exact False.elim (Conv.unit_not_pi hty)
  | unitRec _ _ _ => cases hvalue with
      | base hv => cases hv
  | eq _ _ _ => cases hvalue with
      | base hv => cases hv with
          | eqType _ _ _ => exact False.elim (Conv.sort_not_pi hty)
  | refl _ _ => cases hvalue with
      | base hv => cases hv with
          | reflTerm _ _ => exact False.elim (Conv.eq_not_pi hty)
  | eqRec _ _ _ _ _ _ => cases hvalue with | base hv => cases hv
  | sum _ _ => cases hvalue with
      | base hv => cases hv
      | sum _ _ => exact False.elim (Conv.sort_not_pi hty)
  | inl => cases hvalue with
      | base hv => cases hv
      | inl _ _ => exact False.elim (Conv.sum_not_pi hty)
  | inr => cases hvalue with
      | base hv => cases hv
      | inr _ _ => exact False.elim (Conv.sum_not_pi hty)
  | sumRec => cases hvalue with
      | base hv => cases hv

theorem HasTypeSum.progress_when_empty {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeSum ctx term ty) : ctx = [] →
    ValueSum term ∨ ∃ next, HeadStep term next := by
  induction h with
  | base hbase =>
      intro hctx
      cases HasTypeConv.progress_when_empty hbase hctx with
      | inl hvalue => exact Or.inl (.base hvalue)
      | inr hstep => exact Or.inr hstep
  | convert htyping hconv ih => exact ih
  | pi hdomain hcodomain ihdomain ihcodomain =>
      intro _
      exact Or.inl (.base (.pi _ _))
  | sigma hdomain hcodomain ihdomain ihcodomain =>
      intro _
      exact Or.inl (.base (.sigma _ _))
  | lam hdomain hbody ihdomain ihbody =>
      intro _
      exact Or.inl (.base (.lam _ _))
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      intro hctx
      cases ihfn hctx with
      | inl hvalue =>
          obtain ⟨lambdaDomain, body, heq⟩ :=
            HasTypeSum.value_pi_is_lambda hfn hvalue (Conv.refl _)
          have hbeta : HeadStep (.app fn arg) (_root_.MiniKernel.substTop arg body) := by
            rw [heq]
            exact .beta lambdaDomain body arg
          exact Or.inr ⟨_, hbeta⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, .appFunction hnext⟩
  | @pair ctx domain codomain first second i j hd hc hf hs ihd ihc ihf ihs =>
      intro _
      exact Or.inl (.base (.pair _ _ _))
  | @fst ctx pair domain codomain hpair ihpair =>
      intro hctx
      cases ihpair hctx with
      | inl hvalue =>
          obtain ⟨type, first, second, heq⟩ :=
            HasTypeSum.value_sigma_is_pair hpair hvalue (Conv.refl _)
          rw [heq]
          exact Or.inr ⟨first, .fstPair type first second⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨.fst next, .fstTarget hnext⟩
  | @snd ctx pair domain codomain hpair ihpair =>
      intro hctx
      cases ihpair hctx with
      | inl hvalue =>
          obtain ⟨type, first, second, heq⟩ :=
            HasTypeSum.value_sigma_is_pair hpair hvalue (Conv.refl _)
          rw [heq]
          exact Or.inr ⟨second, .sndPair type first second⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨.snd next, .sndTarget hnext⟩
  | succ hnumber ihn =>
      intro hctx
      cases ihn hctx with
      | inl hvalue =>
          exact Or.inl (.base (.succ
            (HasTypeSum.value_nat_is_value hnumber hvalue (Conv.refl _))))
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨.succ next, .succ hnext⟩
  | @natRec ctx motive base step target level hm hb hs ht ihm ihb ihs iht =>
      intro hctx
      cases iht hctx with
      | inl hvalue =>
          rcases HasTypeSum.value_nat_is_constructor ht hvalue (Conv.refl _) with
            hzero | ⟨number, hsucc⟩ | ⟨numeral, hliteral⟩
          · subst target
            exact Or.inr ⟨base, .natRecZero motive base step⟩
          · subst target
            exact Or.inr ⟨.app (.app step number) (.natRec motive base step number),
              .natRecSucc motive base step number⟩
          · subst target
            cases numeral with
            | zero => exact Or.inr ⟨base, .natRecNumeralZero motive base step⟩
            | succ numeral =>
                exact Or.inr ⟨.app (.app step (.natLit numeral))
                  (.natRec motive base step (.natLit numeral)),
                  .natRecNumeralSucc motive base step numeral⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨.natRec motive base step next, .natRecTarget hnext⟩
  | empty ctx => intro _; exact Or.inl (.base .empty)
  | @emptyRec ctx motive proof level hm hp ihm ihp =>
      intro hctx
      have hproofClosed : HasTypeSum [] proof .empty := by simpa [hctx] using hp
      cases ihp hctx with
      | inl hvalue =>
          exact False.elim (HasTypeSum.closed_empty_absurd rfl hproofClosed hvalue (Conv.refl _))
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨.emptyRec motive next, .emptyRecProof hnext⟩
  | unit ctx => intro _; exact Or.inl (.base .unit)
  | star ctx => intro _; exact Or.inl (.base .star)
  | @unitRec ctx motive proof target level hm hp ht ihm ihp iht =>
      intro hctx
      cases iht hctx with
      | inl hvalue =>
          have htargetStar := HasTypeSum.value_unit_is_star ht hvalue (Conv.refl _)
          rw [htargetStar]
          exact Or.inr ⟨proof, .unitRecStar motive proof⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨.unitRec motive proof next, .unitRecTarget hnext⟩
  | eq htype hleft hright => intro _; exact Or.inl (.base (.eqType _ _ _))
  | refl htype hvalue => intro _; exact Or.inl (.base (.reflTerm _ _))
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof
      ihvalue ihequation =>
      intro hctx
      cases ihequation hctx with
      | inl hequationValue =>
          obtain ⟨reflType, reflValue, heq⟩ :=
            HasTypeSum.value_eq_is_refl hequation hequationValue (Conv.refl _)
          rw [heq]
          exact Or.inr ⟨proof,
            .eqRecRefl type left motive proof value reflType reflValue⟩
      | inr hequationStep =>
          obtain ⟨next, hnext⟩ := hequationStep
          exact Or.inr ⟨.eqRec type left motive proof value next, .eqRecTarget hnext⟩
  | sum hleft hright => intro _; exact Or.inl (.sum _ _)
  | inl hleft hright hvalue => intro _; exact Or.inl (.inl _ _)
  | inr hleft hright hvalue => intro _; exact Or.inl (.inr _ _)
  | @sumRec ctx left right motive leftCase rightCase target leftLevel rightLevel motiveLevel
      hleft hright hmotive hleftCase hrightCase htarget ihleft ihright ihmotive ihleftCase
      ihrightCase ihtarget =>
      intro hctx
      cases ihtarget hctx with
      | inl hvalue =>
          obtain leftInjection | rightInjection :=
            HasTypeSum.value_sum_is_injection htarget hvalue (Conv.refl _)
          · obtain ⟨type, payload, heq⟩ := leftInjection
            rw [heq]
            exact Or.inr ⟨.app leftCase payload,
              .sumRecInl motive leftCase rightCase type payload⟩
          · obtain ⟨type, payload, heq⟩ := rightInjection
            rw [heq]
            exact Or.inr ⟨.app rightCase payload,
              .sumRecInr motive leftCase rightCase type payload⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, .sumRecTarget hnext⟩

theorem HasTypeSum.closed_progress {term ty : CoreTerm}
    (h : HasTypeSum [] term ty) :
    ValueSum term ∨ ∃ next, HeadStep term next :=
  HasTypeSum.progress_when_empty h rfl

mutual
theorem ContextOKSum.scoped {ctx : List CoreTerm} (h : ContextOKSum ctx) :
    ContextScoped ctx := by
  induction h with
  | base h => exact h.scoped
  | extend hctx hdomain ih =>
      exact .cons ih (HasTypeSum.scoped hdomain ih).1

theorem HasTypeSum.scoped {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeSum ctx term ty) (hctx : ContextScoped ctx) :
    _root_.MiniKernel.Scoped ctx.length term ∧ _root_.MiniKernel.Scoped ctx.length ty := by
  induction h with
  | base h => exact h.scoped hctx
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact ⟨(ih hctx).1, hconv.2.2⟩
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      constructor
      · simpa [_root_.MiniKernel.Scoped, List.length] using And.intro hd.1 hc.1
      · simp [_root_.MiniKernel.Scoped]
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      constructor
      · simpa [_root_.MiniKernel.Scoped, List.length] using And.intro hd.1 hc.1
      · simp [_root_.MiniKernel.Scoped]
  | @pair ctx domain codomain first second i j hdomain hcodomain hfirst hsecond
      ihdomain ihcodomain ihfirst ihsecond =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      have hf := ihfirst hctx
      have hs := ihsecond hctx
      have hcodomainScope : _root_.MiniKernel.Scoped (ctx.length + 1) codomain := by
        simpa [List.length] using hc.1
      simpa [_root_.MiniKernel.Scoped, List.length, hcodomainScope] using
        And.intro (And.intro hd.1 (And.intro hc.1 (And.intro hf.1 hs.1)))
          (And.intro hd.1 hc.1)
  | fst hpair ihpair =>
      have hp := ihpair hctx
      exact ⟨by simpa [_root_.MiniKernel.Scoped] using hp.1,
        by simpa [_root_.MiniKernel.Scoped] using hp.2.1⟩
  | @snd ctx pair domain codomain hpair ihpair =>
      have hp := ihpair hctx
      refine ⟨by simpa [_root_.MiniKernel.Scoped] using hp.1, ?_⟩
      have hfst : _root_.MiniKernel.Scoped ctx.length (.fst pair) := by
        simpa [_root_.MiniKernel.Scoped] using hp.1
      exact _root_.MiniKernel.substTop_preserves_scoped ctx.length
        (.fst pair) codomain hfst hp.2.2
  | succ hnumber ihn =>
      have hn := ihn hctx
      exact ⟨by simpa [_root_.MiniKernel.Scoped] using hn.1,
        by simp [_root_.MiniKernel.Scoped]⟩
  | @natRec ctx motive base step target level hm hb hs ht ihm ihb ihs iht =>
      have hM := (ihm hctx).1
      have hB := (ihb hctx).1
      have hS := (ihs hctx).1
      have hT := (iht hctx).1
      simpa [_root_.MiniKernel.Scoped] using
        And.intro (And.intro hM (And.intro hB (And.intro hS hT))) (And.intro hM hT)
  | empty _ => simp [_root_.MiniKernel.Scoped]
  | emptyRec hm hp ihm ihp => simp_all [_root_.MiniKernel.Scoped]
  | unit _ => simp [_root_.MiniKernel.Scoped]
  | star _ => simp [_root_.MiniKernel.Scoped]
  | unitRec hm hp ht ihm ihp iht => simp_all [_root_.MiniKernel.Scoped]
  | eq htype hleft hright ihtype ihleft ihright =>
      simp_all [_root_.MiniKernel.Scoped]
  | refl htype hvalue ihtype ihvalue => simp_all [_root_.MiniKernel.Scoped]
  | eqRec htype hleft hmotive hproof hvalue hequation
      ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      simp_all [_root_.MiniKernel.Scoped]
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hd := ihdomain hctx
      have hb := ihbody (.cons hctx hd.1)
      constructor
      · simpa [_root_.MiniKernel.Scoped, List.length] using And.intro hd.1 hb.1
      · simpa [_root_.MiniKernel.Scoped, List.length] using And.intro hd.1 hb.2
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hf := ihfn hctx
      have ha := iharg hctx
      refine ⟨by simpa [_root_.MiniKernel.Scoped] using And.intro hf.1 ha.1, ?_⟩
      exact _root_.MiniKernel.substTop_preserves_scoped ctx.length arg codomain
        ha.1 hf.2.2
  | @sum ctx left right i j hleft hright ihleft ihright =>
      have hl := ihleft hctx
      have hr := ihright hctx
      exact ⟨by simp [_root_.MiniKernel.Scoped, hl.1, hr.1], by simp [_root_.MiniKernel.Scoped]⟩
  | @inl ctx left right value i j hleft hright hvalue ihleft ihright ihvalue =>
      have hl := ihleft hctx
      have hr := ihright hctx
      have hv := ihvalue hctx
      exact ⟨by simp [_root_.MiniKernel.Scoped, hl.1, hr.1, hv.1],
        by simp [_root_.MiniKernel.Scoped, hl.1, hr.1]⟩
  | @inr ctx left right value i j hleft hright hvalue ihleft ihright ihvalue =>
      have hl := ihleft hctx
      have hr := ihright hctx
      have hv := ihvalue hctx
      exact ⟨by simp [_root_.MiniKernel.Scoped, hl.1, hr.1, hv.1],
        by simp [_root_.MiniKernel.Scoped, hl.1, hr.1]⟩
  | @sumRec ctx left right motive leftCase rightCase target leftLevel rightLevel motiveLevel
      hleft hright hmotive hleftCase hrightCase htarget ihleft ihright ihmotive ihleftCase
      ihrightCase ihtarget =>
      have hl := ihleft hctx
      have hr := ihright hctx
      have hm := ihmotive hctx
      have hlc := ihleftCase hctx
      have hrc := ihrightCase hctx
      have ht := ihtarget hctx
      exact ⟨⟨hm.1, hlc.1, hrc.1, ht.1⟩, ⟨hm.1, ht.1⟩⟩

end

/-- Exact core typings can be transported across a context conversion whose
source and target are well formed in the extended Sum judgment. -/
theorem HasType.contextConversion_sum
    {source target : List CoreTerm} {term ty : CoreTerm}
    (hrel : ContextConversion source target)
    (hsource : ContextOKSum source) (htarget : ContextOKSum target)
    (htyping : HasType source term ty) : HasTypeSum target term ty := by
  induction htyping generalizing target with
  | sort _ level => exact .base (.exact (.sort target level))
  | @var source index ty hlookup =>
      obtain ⟨targetTy, htargetLookup, htypeConv⟩ :=
        hrel.lookupType hsource.scoped htarget.scoped hlookup
      have htargetVariable : HasTypeSum target (.var index) targetTy :=
        .base (.exact (.var htargetLookup))
      have htargetTypeScope : _root_.MiniKernel.Scoped target.length targetTy := by
        simpa [hrel.length_eq] using htypeConv.2.2
      have htypeConv' : ScopedConv target.length targetTy ty := by
        refine ⟨htypeConv.1.symm, htargetTypeScope, ?_⟩
        simpa [hrel.length_eq] using htypeConv.2.1
      exact .convert htargetVariable htypeConv'
  | @pi source domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: source) (domain :: target) :=
        .cons hrel
      have hsource' : ContextOKSum (domain :: source) :=
        .extend hsource (.base (.exact hdomain))
      have htarget' : ContextOKSum (domain :: target) :=
        .extend htarget hdomain'
      exact .pi hdomain' (ihcodomain hrel' hsource' htarget')
  | @sigma source domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: source) (domain :: target) :=
        .cons hrel
      have hsource' : ContextOKSum (domain :: source) :=
        .extend hsource (.base (.exact hdomain))
      have htarget' : ContextOKSum (domain :: target) :=
        .extend htarget hdomain'
      exact .sigma hdomain' (ihcodomain hrel' hsource' htarget')
  | @lam source domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: source) (domain :: target) :=
        .cons hrel
      have hsource' : ContextOKSum (domain :: source) :=
        .extend hsource (.base (.exact hdomain))
      have htarget' : ContextOKSum (domain :: target) :=
        .extend htarget hdomain'
      exact .lam hdomain' (ihbody hrel' hsource' htarget')
  | @app source domain codomain fn arg hfn harg ihfn iharg =>
      exact .app (ihfn hrel hsource htarget) (iharg hrel hsource htarget)
  | @pair source domain codomain first second i j hdomain hcodomain hfirst hsecond
      ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: source) (domain :: target) :=
        .cons hrel
      have hsource' : ContextOKSum (domain :: source) :=
        .extend hsource (.base (.exact hdomain))
      have htarget' : ContextOKSum (domain :: target) :=
        .extend htarget hdomain'
      exact .pair hdomain' (ihcodomain hrel' hsource' htarget')
        (ihfirst hrel hsource htarget) (ihsecond hrel hsource htarget)
  | @fst source pair domain codomain hpair ihpair =>
      exact .fst (ihpair hrel hsource htarget)
  | @snd source pair domain codomain hpair ihpair =>
      exact .snd (ihpair hrel hsource htarget)
  | natTy _ => exact .base (.exact (.natTy target))
  | zero _ => exact .base (.exact (.zero target))
  | natLit _ value => exact .base (.exact (.natLit target value))
  | @succ source number hnumber ihn => exact .succ (ihn hrel hsource htarget)
  | @natRec source motive base step targetTerm level hm hb hs hn ihm ihb ihs ihn =>
      exact .natRec (ihm hrel hsource htarget) (ihb hrel hsource htarget)
        (ihs hrel hsource htarget) (ihn hrel hsource htarget)
  | empty _ => exact .empty target
  | emptyRec hm hp ihm ihp =>
      exact HasTypeSum.emptyRec (ihm hrel hsource htarget) (ihp hrel hsource htarget)
  | unit _ => exact .unit target
  | star _ => exact .star target
  | @unitRec source motive proof targetTerm level hm hp hu ihm ihp ihu =>
      exact .unitRec (ihm hrel hsource htarget) (ihp hrel hsource htarget)
        (ihu hrel hsource htarget)
  | eq htype hleft hright ihtype ihleft ihright =>
      exact .eq (ihtype hrel hsource htarget) (ihleft hrel hsource htarget)
        (ihright hrel hsource htarget)
  | refl htype hvalue ihtype ihvalue =>
      exact .refl (ihtype hrel hsource htarget) (ihvalue hrel hsource htarget)
  | eqRec htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      exact .eqRec (ihtype hrel hsource htarget) (ihleft hrel hsource htarget)
        (ihmotive hrel hsource htarget) (ihproof hrel hsource htarget)
        (ihvalue hrel hsource htarget) (ihequation hrel hsource htarget)

/-- Conversion-closed core typings can also be transported across Sum-valid
contexts, producing explicit Sum typing. -/
theorem HasTypeConv.contextConversion_sum
    {source target : List CoreTerm} {term ty : CoreTerm}
    (hrel : ContextConversion source target)
    (hsource : ContextOKSum source) (htarget : ContextOKSum target)
    (htyping : HasTypeConv source term ty) : HasTypeSum target term ty := by
  induction htyping generalizing target with
  | exact hexact => exact HasType.contextConversion_sum hrel hsource htarget hexact
  | @convert _ _ sourceType targetType hbase hconv ih =>
      have hbase' := ih hrel hsource htarget
      have hconv' : ScopedConv target.length sourceType targetType := by
        simpa [hrel.length_eq] using hconv
      exact .convert hbase' hconv'
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKSum (domain :: ctx) :=
        .extend hsource (.base hdomain)
      have htarget' : ContextOKSum (domain :: target) := .extend htarget hdomain'
      exact .pi hdomain' (ihcodomain hrel' hsource' htarget')
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKSum (domain :: ctx) :=
        .extend hsource (.base hdomain)
      have htarget' : ContextOKSum (domain :: target) := .extend htarget hdomain'
      exact .sigma hdomain' (ihcodomain hrel' hsource' htarget')
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKSum (domain :: ctx) :=
        .extend hsource (.base hdomain)
      have htarget' : ContextOKSum (domain :: target) := .extend htarget hdomain'
      exact .lam hdomain' (ihbody hrel' hsource' htarget')
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      exact .app (ihfn hrel hsource htarget) (iharg hrel hsource htarget)
  | @pair ctx domain codomain first second i j hdomain hcodomain hfirst hsecond
      ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKSum (domain :: ctx) :=
        .extend hsource (.base hdomain)
      have htarget' : ContextOKSum (domain :: target) := .extend htarget hdomain'
      exact .pair hdomain' (ihcodomain hrel' hsource' htarget')
        (ihfirst hrel hsource htarget) (ihsecond hrel hsource htarget)
  | fst hpair ihpair => exact .fst (ihpair hrel hsource htarget)
  | snd hpair ihpair => exact .snd (ihpair hrel hsource htarget)
  | succ hnumber ihnumber => exact .succ (ihnumber hrel hsource htarget)
  | @natRec ctx motive base step targetTerm level hmotive hbase hstep htarget
      ihmotive ihbase ihstep ihtarget =>
      exact .natRec (ihmotive hrel hsource htarget) (ihbase hrel hsource htarget)
        (ihstep hrel hsource htarget) (ihtarget hrel hsource htarget)
  | empty _ => exact .empty target
  | emptyRec hmotive hproof ihmotive ihproof =>
      exact .emptyRec (ihmotive hrel hsource htarget) (ihproof hrel hsource htarget)
  | unit _ => exact .unit target
  | star _ => exact .star target
  | @unitRec ctx motive proof targetTerm level hmotive hproof htarget
      ihmotive ihproof ihtarget =>
      exact .unitRec (ihmotive hrel hsource htarget) (ihproof hrel hsource htarget)
        (ihtarget hrel hsource htarget)
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      exact .eq (ihtype hrel hsource htarget) (ihleft hrel hsource htarget)
        (ihright hrel hsource htarget)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      exact .refl (ihtype hrel hsource htarget) (ihvalue hrel hsource htarget)
  | @eqRec ctx type left motive proof value equation level motiveLevel htype hleft
      hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      exact .eqRec (ihtype hrel hsource htarget) (ihleft hrel hsource htarget)
        (ihmotive hrel hsource htarget) (ihproof hrel hsource htarget)
        (ihvalue hrel hsource htarget) (ihequation hrel hsource htarget)

/-- Sum typing is preserved when corresponding context declarations are
changed along a conversion, including derivations that use explicit Sum rules. -/
theorem HasTypeSum.contextConversion
    {source target : List CoreTerm} {term ty : CoreTerm}
    (hrel : ContextConversion source target)
    (hsource : ContextOKSum source) (htarget : ContextOKSum target)
    (htyping : HasTypeSum source term ty) : HasTypeSum target term ty := by
  induction htyping generalizing target with
  | base hbase => exact HasTypeConv.contextConversion_sum hrel hsource htarget hbase
  | @convert _ _ sourceType targetType hbase hconv ih =>
      have hbase' := ih hrel hsource htarget
      have hconv' : ScopedConv target.length sourceType targetType := by
        simpa [hrel.length_eq] using hconv
      exact .convert hbase' hconv'
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKSum (domain :: ctx) := .extend hsource hdomain
      have htarget' : ContextOKSum (domain :: target) := .extend htarget hdomain'
      exact .pi hdomain' (ihcodomain hrel' hsource' htarget')
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKSum (domain :: ctx) := .extend hsource hdomain
      have htarget' : ContextOKSum (domain :: target) := .extend htarget hdomain'
      exact .sigma hdomain' (ihcodomain hrel' hsource' htarget')
  | @pair ctx domain codomain first second i j hdomain hcodomain hfirst hsecond
      ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKSum (domain :: ctx) := .extend hsource hdomain
      have htarget' : ContextOKSum (domain :: target) := .extend htarget hdomain'
      exact .pair hdomain' (ihcodomain hrel' hsource' htarget')
        (ihfirst hrel hsource htarget) (ihsecond hrel hsource htarget)
  | fst hpair ihpair => exact .fst (ihpair hrel hsource htarget)
  | snd hpair ihpair => exact .snd (ihpair hrel hsource htarget)
  | succ hnumber ihnumber => exact .succ (ihnumber hrel hsource htarget)
  | @natRec _ motive base step targetTerm level hmotive hbase hstep htarget
      ihmotive ihbase ihstep ihtarget =>
      exact .natRec (ihmotive hrel hsource htarget) (ihbase hrel hsource htarget)
        (ihstep hrel hsource htarget) (ihtarget hrel hsource htarget)
  | empty _ => exact .empty target
  | emptyRec hmotive hproof ihmotive ihproof =>
      exact .emptyRec (ihmotive hrel hsource htarget) (ihproof hrel hsource htarget)
  | unit _ => exact .unit target
  | star _ => exact .star target
  | @unitRec _ motive proof targetTerm level hmotive hproof htarget
      ihmotive ihproof ihtarget =>
      exact .unitRec (ihmotive hrel hsource htarget) (ihproof hrel hsource htarget)
        (ihtarget hrel hsource htarget)
  | @eq _ type left right level htype hleft hright ihtype ihleft ihright =>
      exact .eq (ihtype hrel hsource htarget) (ihleft hrel hsource htarget)
        (ihright hrel hsource htarget)
  | @refl _ type value level htype hvalue ihtype ihvalue =>
      exact .refl (ihtype hrel hsource htarget) (ihvalue hrel hsource htarget)
  | @eqRec _ type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive
      ihproof ihvalue ihequation =>
      exact .eqRec (ihtype hrel hsource htarget) (ihleft hrel hsource htarget)
        (ihmotive hrel hsource htarget) (ihproof hrel hsource htarget)
        (ihvalue hrel hsource htarget) (ihequation hrel hsource htarget)
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKSum (domain :: ctx) := .extend hsource hdomain
      have htarget' : ContextOKSum (domain :: target) := .extend htarget hdomain'
      exact .lam hdomain' (ihbody hrel' hsource' htarget')
  | @app _ domain codomain fn arg hfn harg ihfn iharg =>
      exact .app (ihfn hrel hsource htarget) (iharg hrel hsource htarget)
  | @sum _ left right i j hleft hright ihleft ihright =>
      exact .sum (ihleft hrel hsource htarget) (ihright hrel hsource htarget)
  | @inl _ left right value i j hleft hright hvalue ihleft ihright ihvalue =>
      exact .inl (ihleft hrel hsource htarget) (ihright hrel hsource htarget)
        (ihvalue hrel hsource htarget)
  | @inr _ left right value i j hleft hright hvalue ihleft ihright ihvalue =>
      exact .inr (ihleft hrel hsource htarget) (ihright hrel hsource htarget)
        (ihvalue hrel hsource htarget)
  | @sumRec _ left right motive leftCase rightCase targetTerm leftLevel rightLevel
      motiveLevel hleft hright hmotive hleftCase hrightCase htarget
      ihleft ihright ihmotive ihleftCase ihrightCase ihtarget =>
      exact .sumRec (ihleft hrel hsource htarget) (ihright hrel hsource htarget)
        (ihmotive hrel hsource htarget) (ihleftCase hrel hsource htarget)
        (ihrightCase hrel hsource htarget) (ihtarget hrel hsource htarget)

/-- A compatible reduction in a successor preserves its (possibly converted)
typing whenever the predecessor reduction does. -/
theorem HasTypeSum.succ_step_preserves
    {ctx : List CoreTerm} {number number' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.succ number) ty)
    (hstep : CompatibleStep number number')
    (hnumber' : HasTypeSum ctx number' .natTy) :
    CompatibleStep (.succ number) (.succ number') ∧
      HasTypeSum ctx (.succ number') ty := by
  obtain ⟨_, hresult⟩ := htyping.invert_succ_general rfl
  have hsucc' := HasTypeSum.succ hnumber'
  have hresultScoped : ScopedConv ctx.length .natTy ty := by
    exact ⟨hresult, (HasTypeSum.scoped hsucc' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.succ hstep, .convert hsucc' hresultScoped⟩

/-- Assemble preservation for every compatible reduction in a successor. -/
theorem HasTypeSum.succ_compatibleStep_preserves
    {ctx : List CoreTerm} {number target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.succ number) ty)
    (hstep : CompatibleStep (.succ number) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨hnumber, _⟩ := htyping.invert_succ_general rfl
  obtain ⟨number', htarget, hnumberStep⟩ := CompatibleStep.succ_components hstep
  cases htarget
  exact (HasTypeSum.succ_step_preserves hctx htyping hnumberStep
    (hpreserves hctx hnumber hnumberStep)).2

/-- A compatible reduction in an application function preserves typing. -/
theorem HasTypeSum.appFunction_step_preserves
    {ctx : List CoreTerm} {fn fn' arg ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.app fn arg) ty)
    (hstep : CompatibleStep fn fn')
    (hfn' : ∀ {domain codomain}, HasTypeSum ctx fn (.pi domain codomain) →
      HasTypeSum ctx fn' (.pi domain codomain)) :
    CompatibleStep (.app fn arg) (.app fn' arg) ∧
      HasTypeSum ctx (.app fn' arg) ty := by
  obtain ⟨domain, codomain, hfn, harg, hresult⟩ :=
    htyping.invert_application_general rfl
  have happ' := HasTypeSum.app (hfn' hfn) harg
  have hresultScoped : ScopedConv ctx.length
      (_root_.MiniKernel.substTop arg codomain) ty := by
    exact ⟨hresult, (HasTypeSum.scoped happ' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.appFunction hstep, .convert happ' hresultScoped⟩

/-- A compatible reduction in an application argument transports the
dependent result type by substituting the changed argument. -/
theorem HasTypeSum.appArgument_step_preserves
    {ctx : List CoreTerm} {fn arg arg' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.app fn arg) ty)
    (hstep : CompatibleStep arg arg')
    (harg' : ∀ {domain}, HasTypeSum ctx arg domain →
      HasTypeSum ctx arg' domain) :
    CompatibleStep (.app fn arg) (.app fn arg') ∧
      HasTypeSum ctx (.app fn arg') ty := by
  obtain ⟨domain, codomain, hfn, harg, hresult⟩ :=
    htyping.invert_application_general rfl
  have happ' := HasTypeSum.app hfn (harg' harg)
  have hresultStep : Conv
      (_root_.MiniKernel.substTop arg' codomain)
      (_root_.MiniKernel.substTop arg codomain) := by
    simpa only [_root_.MiniKernel.substTop] using
      hstep.toConv.symm.substAt_replacement (term := codomain) 0
  have hresultScoped : ScopedConv ctx.length
      (_root_.MiniKernel.substTop arg' codomain) ty := by
    exact ⟨hresultStep.trans hresult,
      (HasTypeSum.scoped happ' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.appArgument hstep, .convert happ' hresultScoped⟩

/-- Exact-index application preservation for an embedded core derivation.
Unlike the general Sum dispatcher, this keeps the domain and codomain
witnesses from the core inversion, so recursive preservation callbacks need
not reconcile a second, independent inversion. -/
theorem HasTypeConv.appFunction_step_preserves_typing_sum
    {ctx : List CoreTerm} {fn fn' arg ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.app fn arg) ty)
    (hstep : CompatibleStep fn fn')
    (hfn' : ∀ {domain codomain}, HasTypeConv ctx fn (.pi domain codomain) →
      HasTypeSum ctx fn' (.pi domain codomain)) :
    HasTypeSum ctx (.app fn' arg) ty := by
  obtain ⟨domain, codomain, hfn, harg, hresult⟩ :=
    htyping.invert_application_general rfl
  have happ' := HasTypeSum.app (hfn' hfn) (.base harg)
  have hresultScoped : ScopedConv ctx.length
      (_root_.MiniKernel.substTop arg codomain) ty := by
    exact ⟨hresult, (HasTypeSum.scoped happ' hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert happ' hresultScoped

/-- Exact-index argument preservation for an embedded core application. The
dependent result type is transported along the argument step. -/
theorem HasTypeConv.appArgument_step_preserves_typing_sum
    {ctx : List CoreTerm} {fn arg arg' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.app fn arg) ty)
    (hstep : CompatibleStep arg arg')
    (harg' : ∀ {domain}, HasTypeConv ctx arg domain →
      HasTypeSum ctx arg' domain) :
    HasTypeSum ctx (.app fn arg') ty := by
  obtain ⟨domain, codomain, hfn, harg, hresult⟩ :=
    htyping.invert_application_general rfl
  have happ' := HasTypeSum.app (.base hfn) (harg' harg)
  have hresultStep : Conv
      (_root_.MiniKernel.substTop arg' codomain)
      (_root_.MiniKernel.substTop arg codomain) := by
    simpa only [_root_.MiniKernel.substTop] using
      hstep.toConv.symm.substAt_replacement (term := codomain) 0
  have hresultScoped : ScopedConv ctx.length
      (_root_.MiniKernel.substTop arg' codomain) ty := by
    exact ⟨hresultStep.trans hresult,
      (HasTypeSum.scoped happ' hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert happ' hresultScoped

/-- Exact-index Pi-domain preservation for an embedded core derivation. The
codomain is transported across the changed binder using Sum-valid contexts. -/
theorem HasTypeConv.piDomain_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain domain' codomain ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.pi domain codomain) ty)
    (hstep : CompatibleStep domain domain')
    (hdomain' : ∀ {level}, HasTypeConv ctx domain (.sort level) →
      HasTypeSum ctx domain' (.sort level)) :
    HasTypeSum ctx (.pi domain' codomain) ty := by
  obtain ⟨domainLevel, codomainLevel, hdomain, hcodomain, hresult⟩ :=
    htyping.invert_pi_general rfl
  have hdomainNext := hdomain' hdomain
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hstep.toConv, (HasTypeConv.scoped hdomain hctx.scoped).1,
      (HasTypeSum.scoped hdomainNext hctx.scoped).1⟩
  have hbodySource : ContextOKSum (domain :: ctx) :=
    .extend hctx (.base hdomain)
  have hbodyTarget : ContextOKSum (domain' :: ctx) :=
    .extend hctx hdomainNext
  have hcodomainNext := HasTypeConv.contextConversion_sum
    (ContextConversion.change hdomainConv) hbodySource hbodyTarget hcodomain
  have hpiNext := HasTypeSum.pi hdomainNext hcodomainNext
  have hresultScoped : ScopedConv ctx.length (.sort (piLevel domainLevel codomainLevel)) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hpiNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hpiNext hresultScoped

/-- Exact-index lambda-domain preservation for an embedded core derivation. -/
theorem HasTypeConv.lamDomain_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain domain' body ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.lam domain body) ty)
    (hstep : CompatibleStep domain domain')
    (hdomain' : ∀ {level}, HasTypeConv ctx domain (.sort level) →
      HasTypeSum ctx domain' (.sort level)) :
    HasTypeSum ctx (.lam domain' body) ty := by
  obtain ⟨_, codomain, hdomain, hbody, hfunctionType⟩ :=
    htyping.invert_lambda_general rfl
  have hdomainNext := hdomain' hdomain
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hstep.toConv, (HasTypeConv.scoped hdomain hctx.scoped).1,
      (HasTypeSum.scoped hdomainNext hctx.scoped).1⟩
  have hbodySource : ContextOKSum (domain :: ctx) :=
    .extend hctx (.base hdomain)
  have hbodyTarget : ContextOKSum (domain' :: ctx) :=
    .extend hctx hdomainNext
  have hbodyNext := HasTypeConv.contextConversion_sum
    (ContextConversion.change hdomainConv) hbodySource hbodyTarget hbody
  have hlamNext := HasTypeSum.lam hdomainNext hbodyNext
  have hresultType : Conv (.pi domain' codomain) ty :=
    (Conv.pi hstep.toConv.symm (.refl codomain)).trans hfunctionType
  have hresultScoped : ScopedConv ctx.length (.pi domain' codomain) ty := by
    exact ⟨hresultType, (HasTypeSum.scoped hlamNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hlamNext hresultScoped

/-- Exact-index Sigma-domain preservation for an embedded core derivation. -/
theorem HasTypeConv.sigmaDomain_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain domain' codomain ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.sigma domain codomain) ty)
    (hstep : CompatibleStep domain domain')
    (hdomain' : ∀ {level}, HasTypeConv ctx domain (.sort level) →
      HasTypeSum ctx domain' (.sort level)) :
    HasTypeSum ctx (.sigma domain' codomain) ty := by
  obtain ⟨domainLevel, codomainLevel, hdomain, hcodomain, hresult⟩ :=
    htyping.invert_sigma_general rfl
  have hdomainNext := hdomain' hdomain
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hstep.toConv, (HasTypeConv.scoped hdomain hctx.scoped).1,
      (HasTypeSum.scoped hdomainNext hctx.scoped).1⟩
  have hbodySource : ContextOKSum (domain :: ctx) :=
    .extend hctx (.base hdomain)
  have hbodyTarget : ContextOKSum (domain' :: ctx) :=
    .extend hctx hdomainNext
  have hcodomainNext := HasTypeConv.contextConversion_sum
    (ContextConversion.change hdomainConv) hbodySource hbodyTarget hcodomain
  have hsigmaNext := HasTypeSum.sigma hdomainNext hcodomainNext
  have hresultScoped : ScopedConv ctx.length (.sort (sigmaLevel domainLevel codomainLevel)) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hsigmaNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hsigmaNext hresultScoped

/-- Exact-index Pi-codomain preservation under a Sum-valid extended context. -/
theorem HasTypeConv.piCodomain_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain codomain codomain' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.pi domain codomain) ty)
    (hstep : CompatibleStep codomain codomain')
    (hcodomain' : ∀ {level}, HasTypeConv (domain :: ctx) codomain (.sort level) →
      HasTypeSum (domain :: ctx) codomain' (.sort level)) :
    HasTypeSum ctx (.pi domain codomain') ty := by
  obtain ⟨domainLevel, codomainLevel, hdomain, hcodomain, hresult⟩ :=
    htyping.invert_pi_general rfl
  have hbodyCtx : ContextOKSum (domain :: ctx) := .extend hctx (.base hdomain)
  have hcodomainNext := hcodomain' hcodomain
  have hpiNext := HasTypeSum.pi (.base hdomain) hcodomainNext
  have hresultScoped : ScopedConv ctx.length (.sort (piLevel domainLevel codomainLevel)) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hpiNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hpiNext hresultScoped

/-- Exact-index lambda-body preservation under a Sum-valid extended context. -/
theorem HasTypeConv.lamBody_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain body body' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.lam domain body) ty)
    (hstep : CompatibleStep body body')
    (hbody' : ∀ {codomain}, HasTypeConv (domain :: ctx) body codomain →
      HasTypeSum (domain :: ctx) body' codomain) :
    HasTypeSum ctx (.lam domain body') ty := by
  obtain ⟨_, codomain, hdomain, hbody, hfunctionType⟩ :=
    htyping.invert_lambda_general rfl
  have hbodyCtx : ContextOKSum (domain :: ctx) := .extend hctx (.base hdomain)
  have hbodyNext := hbody' hbody
  have hlamNext := HasTypeSum.lam (.base hdomain) hbodyNext
  have hresultScoped : ScopedConv ctx.length (.pi domain codomain) ty := by
    exact ⟨hfunctionType, (HasTypeSum.scoped hlamNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hlamNext hresultScoped

/-- Exact-index Sigma-codomain preservation under a Sum-valid extended context. -/
theorem HasTypeConv.sigmaCodomain_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain codomain codomain' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.sigma domain codomain) ty)
    (hstep : CompatibleStep codomain codomain')
    (hcodomain' : ∀ {level}, HasTypeConv (domain :: ctx) codomain (.sort level) →
      HasTypeSum (domain :: ctx) codomain' (.sort level)) :
    HasTypeSum ctx (.sigma domain codomain') ty := by
  obtain ⟨domainLevel, codomainLevel, hdomain, hcodomain, hresult⟩ :=
    htyping.invert_sigma_general rfl
  have hbodyCtx : ContextOKSum (domain :: ctx) := .extend hctx (.base hdomain)
  have hcodomainNext := hcodomain' hcodomain
  have hsigmaNext := HasTypeSum.sigma (.base hdomain) hcodomainNext
  have hresultScoped : ScopedConv ctx.length (.sort (sigmaLevel domainLevel codomainLevel)) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hsigmaNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hsigmaNext hresultScoped

/-- Exact-index preservation for a first projection whose pair reduces. -/
theorem HasTypeConv.fst_step_preserves_typing_sum
    {ctx : List CoreTerm} {pair pair' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.fst pair) ty)
    (hstep : CompatibleStep pair pair')
    (hpair' : ∀ {domain codomain}, HasTypeConv ctx pair (.sigma domain codomain) →
      HasTypeSum ctx pair' (.sigma domain codomain)) :
    HasTypeSum ctx (.fst pair') ty := by
  obtain ⟨domain, codomain, hpair, hresult⟩ := htyping.invert_fst_general rfl
  have hfstNext := HasTypeSum.fst (hpair' hpair)
  have hresultScoped : ScopedConv ctx.length domain ty := by
    exact ⟨hresult, (HasTypeSum.scoped hfstNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hfstNext hresultScoped

/-- Exact-index preservation for a second projection whose pair reduces. The
dependent result type follows the converted first projection. -/
theorem HasTypeConv.snd_step_preserves_typing_sum
    {ctx : List CoreTerm} {pair pair' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.snd pair) ty)
    (hstep : CompatibleStep pair pair')
    (hpair' : ∀ {domain codomain}, HasTypeConv ctx pair (.sigma domain codomain) →
      HasTypeSum ctx pair' (.sigma domain codomain)) :
    HasTypeSum ctx (.snd pair') ty := by
  obtain ⟨domain, codomain, hpair, hresult⟩ := htyping.invert_snd_general rfl
  have hsndNext := HasTypeSum.snd (hpair' hpair)
  have hresultStep : Conv
      (_root_.MiniKernel.substTop (.fst pair') codomain)
      (_root_.MiniKernel.substTop (.fst pair) codomain) := by
    simpa only [_root_.MiniKernel.substTop] using
      (Conv.fst hstep.toConv.symm).substAt_replacement (term := codomain) 0
  have hresultScoped : ScopedConv ctx.length
      (_root_.MiniKernel.substTop (.fst pair') codomain) ty := by
    exact ⟨hresultStep.trans hresult, (HasTypeSum.scoped hsndNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hsndNext hresultScoped

/-- Exact-index preservation when the first component of an embedded core
dependent pair reduces; the second component's dependent type is transported
along that reduction. -/
theorem HasTypeConv.pairFirst_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain codomain first first' second ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx
      (.pair (.sigma domain codomain) first second) ty)
    (hstep : CompatibleStep first first')
    (hfirst' : HasTypeConv ctx first domain → HasTypeSum ctx first' domain) :
    HasTypeSum ctx (.pair (.sigma domain codomain) first' second) ty := by
  obtain ⟨_, _, _, _, hannotation, hdomain, hcodomain, hfirst, hsecond, hresult⟩ :=
    htyping.invert_pair_general rfl
  cases hannotation
  have hfirstNext := hfirst' hfirst
  have hdomainScope := (HasTypeConv.scoped hdomain hctx.scoped).1
  have hbodyScoped : ContextScoped (domain :: ctx) := .cons hctx.scoped hdomainScope
  have hcodomainScope := (HasTypeConv.scoped hcodomain hbodyScoped).1
  have hfirstScope := (HasTypeSum.scoped hfirstNext hctx.scoped).1
  have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
      (_root_.MiniKernel.substTop first' codomain) :=
    _root_.MiniKernel.substTop_preserves_scoped ctx.length first' codomain
      hfirstScope hcodomainScope
  have hsecondConv : ScopedConv ctx.length
      (_root_.MiniKernel.substTop first codomain)
      (_root_.MiniKernel.substTop first' codomain) := by
    refine ⟨?_, (HasTypeConv.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
    simpa only [_root_.MiniKernel.substTop] using
      hstep.toConv.substAt_replacement (term := codomain) 0
  have hsecondNext := HasTypeSum.convert (.base hsecond) hsecondConv
  have hpairNext := HasTypeSum.pair (.base hdomain) (.base hcodomain)
    hfirstNext hsecondNext
  have hresultScoped : ScopedConv ctx.length (.sigma domain codomain) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hpairNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hpairNext hresultScoped

/-- Exact-index preservation when the second component of an embedded core
dependent pair reduces. -/
theorem HasTypeConv.pairSecond_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain codomain first second second' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx
      (.pair (.sigma domain codomain) first second) ty)
    (hstep : CompatibleStep second second')
    (hsecond' : HasTypeConv ctx second
      (_root_.MiniKernel.substTop first codomain) →
        HasTypeSum ctx second' (_root_.MiniKernel.substTop first codomain)) :
    HasTypeSum ctx (.pair (.sigma domain codomain) first second') ty := by
  obtain ⟨_, _, _, _, hannotation, hdomain, hcodomain, hfirst, hsecond, hresult⟩ :=
    htyping.invert_pair_general rfl
  cases hannotation
  have hpairNext := HasTypeSum.pair (.base hdomain) (.base hcodomain)
    (.base hfirst) (hsecond' hsecond)
  have hresultScoped : ScopedConv ctx.length (.sigma domain codomain) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hpairNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hpairNext hresultScoped

/-- Exact-index preservation when the domain in an embedded pair's Sigma
annotation reduces. The codomain formation is transported to the new binder
context. -/
theorem HasTypeConv.pairTypeDomain_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain domain' codomain first second ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx
      (.pair (.sigma domain codomain) first second) ty)
    (hstep : CompatibleStep domain domain')
    (hdomain' : ∀ {level}, HasTypeConv ctx domain (.sort level) →
      HasTypeSum ctx domain' (.sort level)) :
    HasTypeSum ctx (.pair (.sigma domain' codomain) first second) ty := by
  obtain ⟨_, _, _, _, hannotation, hdomain, hcodomain, hfirst, hsecond, hresult⟩ :=
    htyping.invert_pair_general rfl
  cases hannotation
  have hdomainNext := hdomain' hdomain
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hstep.toConv, (HasTypeConv.scoped hdomain hctx.scoped).1,
      (HasTypeSum.scoped hdomainNext hctx.scoped).1⟩
  have hsourceCtx : ContextOKSum (domain :: ctx) := .extend hctx (.base hdomain)
  have htargetCtx : ContextOKSum (domain' :: ctx) := .extend hctx hdomainNext
  have hcodomainNext := HasTypeConv.contextConversion_sum
    (ContextConversion.change hdomainConv) hsourceCtx htargetCtx hcodomain
  have hfirstNext := HasTypeSum.convert (.base hfirst) hdomainConv
  have hpairNext := HasTypeSum.pair hdomainNext hcodomainNext hfirstNext (.base hsecond)
  have hresultScoped : ScopedConv ctx.length (.sigma domain' codomain) ty := by
    exact ⟨(Conv.sigma hstep.toConv.symm (.refl codomain)).trans hresult,
      (HasTypeSum.scoped hpairNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hpairNext hresultScoped

/-- Exact-index preservation when the codomain in an embedded pair's Sigma
annotation reduces. The second component is transported through `substTop`. -/
theorem HasTypeConv.pairTypeCodomain_step_preserves_typing_sum
    {ctx : List CoreTerm} {domain codomain codomain' first second ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx
      (.pair (.sigma domain codomain) first second) ty)
    (hstep : CompatibleStep codomain codomain')
    (hcodomain' : ∀ {level}, HasTypeConv (domain :: ctx) codomain (.sort level) →
      HasTypeSum (domain :: ctx) codomain' (.sort level)) :
    HasTypeSum ctx (.pair (.sigma domain codomain') first second) ty := by
  obtain ⟨_, _, _, _, hannotation, hdomain, hcodomain, hfirst, hsecond, hresult⟩ :=
    htyping.invert_pair_general rfl
  cases hannotation
  have hbodyCtx : ContextOKSum (domain :: ctx) := .extend hctx (.base hdomain)
  have hcodomainNext := hcodomain' hcodomain
  have hfirstScope := (HasTypeConv.scoped hfirst hctx.scoped).1
  have hbodyScope : ContextScoped (domain :: ctx) := by
    exact .cons hctx.scoped ((HasTypeConv.scoped hdomain hctx.scoped).1)
  have hcodomainNextScope := (HasTypeSum.scoped hcodomainNext hbodyScope).1
  have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
      (_root_.MiniKernel.substTop first codomain') :=
    _root_.MiniKernel.substTop_preserves_scoped ctx.length first codomain'
      hfirstScope hcodomainNextScope
  have hsecondConv : ScopedConv ctx.length
      (_root_.MiniKernel.substTop first codomain)
      (_root_.MiniKernel.substTop first codomain') := by
    refine ⟨hstep.toConv.substAt first 0,
      (HasTypeConv.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
  have hsecondNext := HasTypeSum.convert (.base hsecond) hsecondConv
  have hpairNext := HasTypeSum.pair (.base hdomain) hcodomainNext
    (.base hfirst) hsecondNext
  have hresultScoped : ScopedConv ctx.length (.sigma domain codomain') ty := by
    exact ⟨(Conv.sigma (.refl domain) hstep.toConv.symm).trans hresult,
      (HasTypeSum.scoped hpairNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hpairNext hresultScoped

/-- Exact-index preservation for a successor whose numeral reduces. -/
theorem HasTypeConv.succ_step_preserves_typing_sum
    {ctx : List CoreTerm} {number number' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.succ number) ty)
    (hstep : CompatibleStep number number')
    (hnumber' : HasTypeConv ctx number .natTy → HasTypeSum ctx number' .natTy) :
    HasTypeSum ctx (.succ number') ty := by
  obtain ⟨hnumber, hresult⟩ := htyping.invert_succ_general rfl
  have hsuccNext := HasTypeSum.succ (hnumber' hnumber)
  have hresultScoped : ScopedConv ctx.length .natTy ty := by
    exact ⟨hresult, (HasTypeSum.scoped hsuccNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hsuccNext hresultScoped

/-- Exact-index preservation for a changing left endpoint of an embedded
core identity type. -/
theorem HasTypeConv.eqLeft_step_preserves_typing_sum
    {ctx : List CoreTerm} {type left left' right ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.eq type left right) ty)
    (hstep : CompatibleStep left left')
    (hleft' : HasTypeConv ctx left type → HasTypeSum ctx left' type) :
    HasTypeSum ctx (.eq type left' right) ty := by
  obtain ⟨level, htype, hleft, hright, hresult⟩ := htyping.invert_eq_general rfl
  have heqNext := HasTypeSum.eq (.base htype) (hleft' hleft) (.base hright)
  have hresultScoped : ScopedConv ctx.length (.sort level) ty := by
    exact ⟨hresult, (HasTypeSum.scoped heqNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert heqNext hresultScoped

/-- Exact-index preservation for a changing right endpoint of an embedded
core identity type. -/
theorem HasTypeConv.eqRight_step_preserves_typing_sum
    {ctx : List CoreTerm} {type left right right' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.eq type left right) ty)
    (hstep : CompatibleStep right right')
    (hright' : HasTypeConv ctx right type → HasTypeSum ctx right' type) :
    HasTypeSum ctx (.eq type left right') ty := by
  obtain ⟨level, htype, hleft, hright, hresult⟩ := htyping.invert_eq_general rfl
  have heqNext := HasTypeSum.eq (.base htype) (.base hleft) (hright' hright)
  have hresultScoped : ScopedConv ctx.length (.sort level) ty := by
    exact ⟨hresult, (HasTypeSum.scoped heqNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert heqNext hresultScoped

/-- Exact-index preservation for a changing value in an embedded `refl`. -/
theorem HasTypeConv.reflValue_step_preserves_typing_sum
    {ctx : List CoreTerm} {type value value' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.refl type value) ty)
    (hstep : CompatibleStep value value')
    (hvalue' : HasTypeConv ctx value type → HasTypeSum ctx value' type) :
    HasTypeSum ctx (.refl type value') ty := by
  obtain ⟨_, htype, hvalue, hresult⟩ := htyping.invert_refl_general rfl
  have hreflNext := HasTypeSum.refl (.base htype) (hvalue' hvalue)
  have hresultType : Conv (.eq type value' value') ty :=
    (Conv.eq (.refl type) hstep.toConv.symm hstep.toConv.symm).trans hresult
  have hresultScoped : ScopedConv ctx.length (.eq type value' value') ty := by
    exact ⟨hresultType, (HasTypeSum.scoped hreflNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hreflNext hresultScoped

/-- Exact-index preservation when the carrier of an embedded core identity
type reduces; both endpoint typings are transported to the new carrier. -/
theorem HasTypeConv.eqType_step_preserves_typing_sum
    {ctx : List CoreTerm} {type type' left right ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.eq type left right) ty)
    (hstep : CompatibleStep type type')
    (htype' : ∀ {level}, HasTypeConv ctx type (.sort level) →
      HasTypeSum ctx type' (.sort level)) :
    HasTypeSum ctx (.eq type' left right) ty := by
  obtain ⟨level, htype, hleft, hright, hresult⟩ := htyping.invert_eq_general rfl
  have htypeNext := htype' htype
  have hcarrierConv : ScopedConv ctx.length type type' := by
    exact ⟨hstep.toConv, (HasTypeConv.scoped htype hctx.scoped).1,
      (HasTypeSum.scoped htypeNext hctx.scoped).1⟩
  have hleftNext : HasTypeSum ctx left type' := .convert (.base hleft) hcarrierConv
  have hrightNext : HasTypeSum ctx right type' := .convert (.base hright) hcarrierConv
  have heqNext := HasTypeSum.eq htypeNext hleftNext hrightNext
  have hresultScoped : ScopedConv ctx.length (.sort level) ty := by
    exact ⟨hresult, (HasTypeSum.scoped heqNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert heqNext hresultScoped

/-- Exact-index preservation when the carrier of an embedded `refl` reduces. -/
theorem HasTypeConv.reflType_step_preserves_typing_sum
    {ctx : List CoreTerm} {type type' value ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.refl type value) ty)
    (hstep : CompatibleStep type type')
    (htype' : ∀ {level}, HasTypeConv ctx type (.sort level) →
      HasTypeSum ctx type' (.sort level)) :
    HasTypeSum ctx (.refl type' value) ty := by
  obtain ⟨_, htype, hvalue, hresult⟩ := htyping.invert_refl_general rfl
  have htypeNext := htype' htype
  have hcarrierConv : ScopedConv ctx.length type type' := by
    exact ⟨hstep.toConv, (HasTypeConv.scoped htype hctx.scoped).1,
      (HasTypeSum.scoped htypeNext hctx.scoped).1⟩
  have hvalueNext : HasTypeSum ctx value type' := .convert (.base hvalue) hcarrierConv
  have hreflNext := HasTypeSum.refl htypeNext hvalueNext
  have hresultType : Conv (.eq type' value value) ty :=
    (Conv.eq hstep.toConv.symm (.refl _) (.refl _)).trans hresult
  have hresultScoped : ScopedConv ctx.length (.eq type' value value) ty := by
    exact ⟨hresultType, (HasTypeSum.scoped hreflNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hreflNext hresultScoped

/-- Exact-index preservation for an `emptyRec` motive reduction. -/
theorem HasTypeConv.emptyRecMotive_step_preserves_typing_sum
    {ctx : List CoreTerm} {motive motive' proof ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.emptyRec motive proof) ty)
    (hstep : CompatibleStep motive motive')
    (hmotive' : ∀ {level}, HasTypeConv ctx motive (.sort level) →
      HasTypeSum ctx motive' (.sort level)) :
    HasTypeSum ctx (.emptyRec motive' proof) ty := by
  obtain ⟨_, hmotive, hproof, hresult⟩ := htyping.invert_emptyRec_general rfl
  have hrecNext := HasTypeSum.emptyRec (hmotive' hmotive) (.base hproof)
  have hresultScoped : ScopedConv ctx.length motive' ty := by
    exact ⟨hstep.toConv.symm.trans hresult,
      (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for an `emptyRec` proof reduction. -/
theorem HasTypeConv.emptyRecProof_step_preserves_typing_sum
    {ctx : List CoreTerm} {motive proof proof' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.emptyRec motive proof) ty)
    (hstep : CompatibleStep proof proof')
    (hproof' : HasTypeConv ctx proof .empty → HasTypeSum ctx proof' .empty) :
    HasTypeSum ctx (.emptyRec motive proof') ty := by
  obtain ⟨_, hmotive, hproof, hresult⟩ := htyping.invert_emptyRec_general rfl
  have hrecNext := HasTypeSum.emptyRec (.base hmotive) (hproof' hproof)
  have hresultScoped : ScopedConv ctx.length motive ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for a `unitRec` motive reduction, including
conversion of its base proof to the new motive. -/
theorem HasTypeConv.unitRecMotive_step_preserves_typing_sum
    {ctx : List CoreTerm} {motive motive' proof target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.unitRec motive proof target) ty)
    (hstep : CompatibleStep motive motive')
    (hmotive' : ∀ {level}, HasTypeConv ctx motive (.pi .unit (.sort level)) →
      HasTypeSum ctx motive' (.pi .unit (.sort level))) :
    HasTypeSum ctx (.unitRec motive' proof target) ty := by
  obtain ⟨_, hmotive, hproof, htarget, hresult⟩ := htyping.invert_unitRec_general rfl
  have hmotiveNext := hmotive' hmotive
  have hproofTargetType := HasTypeSum.app hmotiveNext
    (.base (.exact (.star ctx)))
  have hproofConv : ScopedConv ctx.length (.app motive .star) (.app motive' .star) := by
    exact ⟨Conv.app hstep.toConv (.refl _),
      (HasTypeConv.scoped hproof hctx.scoped).2,
      (HasTypeSum.scoped hproofTargetType hctx.scoped).1⟩
  have hproofNext := HasTypeSum.convert (.base hproof) hproofConv
  have hrecNext := HasTypeSum.unitRec hmotiveNext hproofNext (.base htarget)
  have hresultScoped : ScopedConv ctx.length (.app motive' target) ty := by
    exact ⟨(Conv.app hstep.toConv.symm (.refl target)).trans hresult,
      (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for a `unitRec` proof reduction. -/
theorem HasTypeConv.unitRecProof_step_preserves_typing_sum
    {ctx : List CoreTerm} {motive proof proof' target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.unitRec motive proof target) ty)
    (hstep : CompatibleStep proof proof')
    (hproof' : HasTypeConv ctx proof (.app motive .star) →
      HasTypeSum ctx proof' (.app motive .star)) :
    HasTypeSum ctx (.unitRec motive proof' target) ty := by
  obtain ⟨_, hmotive, hproof, htarget, hresult⟩ := htyping.invert_unitRec_general rfl
  have hrecNext := HasTypeSum.unitRec (.base hmotive) (hproof' hproof) (.base htarget)
  have hresultScoped : ScopedConv ctx.length (.app motive target) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for a `unitRec` target reduction. -/
theorem HasTypeConv.unitRecTarget_step_preserves_typing_sum
    {ctx : List CoreTerm} {motive proof target target' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.unitRec motive proof target) ty)
    (hstep : CompatibleStep target target')
    (htarget' : HasTypeConv ctx target .unit → HasTypeSum ctx target' .unit) :
    HasTypeSum ctx (.unitRec motive proof target') ty := by
  obtain ⟨_, hmotive, hproof, htarget, hresult⟩ := htyping.invert_unitRec_general rfl
  have hrecNext := HasTypeSum.unitRec (.base hmotive) (.base hproof) (htarget' htarget)
  have hresultScoped : ScopedConv ctx.length (.app motive target') ty := by
    exact ⟨(Conv.app (.refl motive) hstep.toConv.symm).trans hresult,
      (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for a `natRec` base reduction. -/
theorem HasTypeConv.natRecBase_step_preserves_typing_sum
    {ctx : List CoreTerm} {motive base base' step target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep base base')
    (hbase' : HasTypeConv ctx base (.app motive .zero) →
      HasTypeSum ctx base' (.app motive .zero)) :
    HasTypeSum ctx (.natRec motive base' step target) ty := by
  obtain ⟨_, hmotive, hbase, hstepType, htarget, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hrecNext := HasTypeSum.natRec (.base hmotive) (hbase' hbase)
    (.base hstepType) (.base htarget)
  have hresultScoped : ScopedConv ctx.length (.app motive target) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for the inductive-step function of `natRec`. -/
theorem HasTypeConv.natRecStep_step_preserves_typing_sum
    {ctx : List CoreTerm} {motive base step step' target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep step step')
    (hstep' : HasTypeConv ctx step
      (.pi .natTy
        (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
          (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1))))) →
      HasTypeSum ctx step'
        (.pi .natTy
          (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
            (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) :
    HasTypeSum ctx (.natRec motive base step' target) ty := by
  obtain ⟨_, hmotive, hbase, hstepType, htarget, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hrecNext := HasTypeSum.natRec (.base hmotive) (.base hbase)
    (hstep' hstepType) (.base htarget)
  have hresultScoped : ScopedConv ctx.length (.app motive target) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for the target argument of `natRec`. -/
theorem HasTypeConv.natRecTarget_step_preserves_typing_sum
    {ctx : List CoreTerm} {motive base step target target' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep target target')
    (htarget' : HasTypeConv ctx target .natTy → HasTypeSum ctx target' .natTy) :
    HasTypeSum ctx (.natRec motive base step target') ty := by
  obtain ⟨_, hmotive, hbase, hstepType, htarget, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hrecNext := HasTypeSum.natRec (.base hmotive) (.base hbase)
    (.base hstepType) (htarget' htarget)
  have hresultScoped : ScopedConv ctx.length (.app motive target') ty := by
    exact ⟨(Conv.app (.refl motive) hstep.toConv.symm).trans hresult,
      (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for a `natRec` motive reduction. It transports
the base typing and the step function's twice-lifted dependent type. -/
theorem HasTypeConv.natRecMotive_step_preserves_typing_sum
    {ctx : List CoreTerm} {motive motive' base step target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep motive motive')
    (hmotive' : ∀ {level}, HasTypeConv ctx motive (.pi .natTy (.sort level)) →
      HasTypeSum ctx motive' (.pi .natTy (.sort level))) :
    HasTypeSum ctx (.natRec motive' base step target) ty := by
  obtain ⟨level, hmotive, hbase, hstepType, htarget, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hmotiveNext := hmotive' hmotive
  have hzero : HasTypeSum ctx .zero .natTy := .base (.exact (.zero ctx))
  have hbaseTargetType := HasTypeSum.app hmotiveNext hzero
  have hbaseConv : ScopedConv ctx.length (.app motive .zero) (.app motive' .zero) := by
    exact ⟨Conv.app hstep.toConv (.refl .zero),
      (HasTypeConv.scoped hbase hctx.scoped).2,
      (HasTypeSum.scoped hbaseTargetType hctx.scoped).1⟩
  have hbaseNext := HasTypeSum.convert (.base hbase) hbaseConv
  have hmotiveScope := (HasTypeSum.scoped hmotiveNext hctx.scoped).1
  have hmotive1Scope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 motive') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 motive'
      (by simpa using hmotiveScope)
    simpa using h
  have hmotive2Scope : _root_.MiniKernel.Scoped (ctx.length + 2)
      (_root_.MiniKernel.liftBy 2 0 motive') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 2 ctx.length 0 motive'
      (by simpa using hmotiveScope)
    simpa using h
  have hstepTypeTargetScope : _root_.MiniKernel.Scoped ctx.length
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
    simp only [_root_.MiniKernel.Scoped]
    exact ⟨trivial, ⟨⟨hmotive1Scope, by omega⟩,
      ⟨hmotive2Scope, by omega⟩⟩⟩
  have hstepTypeConv : Conv
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
    apply Conv.pi
    · exact .refl _
    · apply Conv.pi
      · exact Conv.app (hstep.toConv.liftBy 1 0) (.refl _)
      · exact Conv.app (hstep.toConv.liftBy 2 0) (.refl _)
  have hstepTypeScoped : ScopedConv ctx.length
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
    exact ⟨hstepTypeConv, (HasTypeConv.scoped hstepType hctx.scoped).2,
      hstepTypeTargetScope⟩
  have hstepTypeNext := HasTypeSum.convert (.base hstepType) hstepTypeScoped
  have hrecNext := HasTypeSum.natRec hmotiveNext hbaseNext hstepTypeNext (.base htarget)
  have hresultScoped : ScopedConv ctx.length (.app motive' target) ty := by
    exact ⟨(Conv.app hstep.toConv.symm (.refl target)).trans hresult,
      (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for a reduction in an `eqRec` proof field. -/
theorem HasTypeConv.eqRecProof_step_preserves_typing_sum
    {ctx : List CoreTerm}
    {type left motive proof proof' value equation ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep proof proof')
    (hproof' : HasTypeConv ctx proof
      (.app (.app motive left) (.refl type left)) →
      HasTypeSum ctx proof' (.app (.app motive left) (.refl type left))) :
    HasTypeSum ctx (.eqRec type left motive proof' value equation) ty := by
  obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, hresult⟩ :=
    htyping.invert_eqRec_general rfl
  have hrecNext := HasTypeSum.eqRec (.base htype) (.base hleft) (.base hmotive)
    (hproof' hproof) (.base hvalue) (.base hequation)
  have hresultScoped : ScopedConv ctx.length (.app (.app motive value) equation) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for a reduction in an `eqRec` equation field. -/
theorem HasTypeConv.eqRecEquation_step_preserves_typing_sum
    {ctx : List CoreTerm}
    {type left motive proof value equation equation' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep equation equation')
    (hequation' : HasTypeConv ctx equation (.eq type left value) →
      HasTypeSum ctx equation' (.eq type left value)) :
    HasTypeSum ctx (.eqRec type left motive proof value equation') ty := by
  obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, hresult⟩ :=
    htyping.invert_eqRec_general rfl
  have hrecNext := HasTypeSum.eqRec (.base htype) (.base hleft) (.base hmotive)
    (.base hproof) (.base hvalue) (hequation' hequation)
  have hresultScoped : ScopedConv ctx.length
      (.app (.app motive value) equation') ty := by
    exact ⟨(Conv.app (.app (.refl motive) (.refl value)) hstep.toConv.symm).trans hresult,
      (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for a reduction in an `eqRec` value field. -/
theorem HasTypeConv.eqRecValue_step_preserves_typing_sum
    {ctx : List CoreTerm}
    {type left motive proof value value' equation ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep value value')
    (hvalue' : HasTypeConv ctx value type → HasTypeSum ctx value' type) :
    HasTypeSum ctx (.eqRec type left motive proof value' equation) ty := by
  obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, hresult⟩ :=
    htyping.invert_eqRec_general rfl
  have hequationTargetType := HasTypeSum.eq (.base htype) (.base hleft) (hvalue' hvalue)
  have hequationConv : ScopedConv ctx.length (.eq type left value)
      (.eq type left value') := by
    exact ⟨Conv.eq (.refl type) (.refl left) hstep.toConv,
      (HasTypeConv.scoped hequation hctx.scoped).2,
      (HasTypeSum.scoped hequationTargetType hctx.scoped).1⟩
  have hequationNext := HasTypeSum.convert (.base hequation) hequationConv
  have hrecNext := HasTypeSum.eqRec (.base htype) (.base hleft) (.base hmotive)
    (.base hproof) (hvalue' hvalue) hequationNext
  have hresultScoped : ScopedConv ctx.length (.app (.app motive value') equation) ty := by
    exact ⟨(Conv.app (Conv.app (.refl motive) hstep.toConv.symm) (.refl equation)).trans hresult,
      (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for reducing the left index of an embedded core
`eqRec`. The motive, proof, and equation typings are transported together. -/
theorem HasTypeConv.eqRecLeft_step_preserves_typing_sum
    {ctx : List CoreTerm}
    {type left left' motive proof value equation ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep left left')
    (hleft' : HasTypeConv ctx left type → HasTypeSum ctx left' type) :
    HasTypeSum ctx (.eqRec type left' motive proof value equation) ty := by
  obtain ⟨_, motiveLevel, htype, hleft, hmotive, hproof, hvalue,
    hequation, hresult⟩ := htyping.invert_eqRec_general rfl
  have htypeScope := (HasTypeConv.scoped htype hctx.scoped).1
  have hleftNext := hleft' hleft
  have hleftNextScope := (HasTypeSum.scoped hleftNext hctx.scoped).1
  have htypeLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 type) := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 type
      (by simpa using htypeScope)
    simpa using h
  have hleftLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 left') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 left'
      (by simpa using hleftNextScope)
    simpa using h
  let motiveType' : CoreTerm := .pi type
      (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
        (_root_.MiniKernel.liftBy 1 0 left') (.var 0)) (.sort motiveLevel))
  have hmotiveTypeConv : ScopedConv ctx.length
      (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
        (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))
      motiveType' := by
    refine ⟨Conv.pi (.refl type) (Conv.pi
      (Conv.eq (.refl (_root_.MiniKernel.liftBy 1 0 type))
        (hstep.toConv.liftBy 1 0) (.refl (.var 0))) (.refl (.sort motiveLevel))),
      (HasTypeConv.scoped hmotive hctx.scoped).2, ?_⟩
    simp [motiveType', _root_.MiniKernel.Scoped, htypeScope,
      htypeLiftScope, hleftLiftScope]
  have hmotiveNext := HasTypeSum.convert (.base hmotive) hmotiveTypeConv
  have hproofType : ScopedConv ctx.length
      (.app (.app motive left) (.refl type left))
      (.app (.app motive left') (.refl type left')) := by
    refine ⟨Conv.app (Conv.app (.refl motive) hstep.toConv)
      (Conv.reflTerm (.refl type) hstep.toConv),
      (HasTypeConv.scoped hproof hctx.scoped).2, ?_⟩
    simp [_root_.MiniKernel.Scoped,
      (HasTypeSum.scoped hmotiveNext hctx.scoped).1,
      hleftNextScope, htypeScope]
  have hproofNext := HasTypeSum.convert (.base hproof) hproofType
  have hequationTargetType := HasTypeSum.eq (.base htype) hleftNext (.base hvalue)
  have hequationConv : ScopedConv ctx.length (.eq type left value)
      (.eq type left' value) := by
    exact ⟨Conv.eq (.refl type) hstep.toConv (.refl value),
      (HasTypeConv.scoped hequation hctx.scoped).2,
      (HasTypeSum.scoped hequationTargetType hctx.scoped).1⟩
  have hequationNext := HasTypeSum.convert (.base hequation) hequationConv
  have hrecNext := HasTypeSum.eqRec (.base htype) hleftNext hmotiveNext hproofNext
    (.base hvalue) hequationNext
  have hresultScoped : ScopedConv ctx.length (.app (.app motive value) equation) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for an `eqRec` motive reduction. -/
theorem HasTypeConv.eqRecMotive_step_preserves_typing_sum
    {ctx : List CoreTerm}
    {type left motive motive' proof value equation ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep motive motive')
    (hmotive' : ∀ {motiveLevel}, HasTypeConv ctx motive
      (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
        (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel))) →
      HasTypeSum ctx motive'
        (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) :
    HasTypeSum ctx (.eqRec type left motive' proof value equation) ty := by
  obtain ⟨_, motiveLevel, htype, hleft, hmotive, hproof, hvalue, hequation,
    hresult⟩ := htyping.invert_eqRec_general rfl
  have hmotiveNext := hmotive' hmotive
  have hproofType : ScopedConv ctx.length
      (.app (.app motive left) (.refl type left))
      (.app (.app motive' left) (.refl type left)) := by
    refine ⟨Conv.app (Conv.app hstep.toConv (.refl left))
      (.refl (.refl type left)), (HasTypeConv.scoped hproof hctx.scoped).2, ?_⟩
    simp [_root_.MiniKernel.Scoped,
      (HasTypeConv.scoped hleft hctx.scoped).1,
      (HasTypeConv.scoped htype hctx.scoped).1,
      (HasTypeSum.scoped hmotiveNext hctx.scoped).1]
  have hproofNext := HasTypeSum.convert (.base hproof) hproofType
  have hrecNext := HasTypeSum.eqRec (.base htype) (.base hleft) hmotiveNext hproofNext
    (.base hvalue) (.base hequation)
  have hresultScoped : ScopedConv ctx.length
      (.app (.app motive' value) equation) ty := by
    exact ⟨(Conv.app (Conv.app hstep.toConv.symm (.refl value))
      (.refl equation)).trans hresult,
      (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- Exact-index preservation for reducing the carrier of an embedded core
`eqRec`; all dependent premises are transported to the new carrier. -/
theorem HasTypeConv.eqRecType_step_preserves_typing_sum
    {ctx : List CoreTerm}
    {type type' left motive proof value equation ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeConv ctx (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep type type')
    (htype' : ∀ {level}, HasTypeConv ctx type (.sort level) →
      HasTypeSum ctx type' (.sort level)) :
    HasTypeSum ctx (.eqRec type' left motive proof value equation) ty := by
  obtain ⟨_, motiveLevel, htype, hleft, hmotive, hproof, hvalue, hequation,
    hresult⟩ := htyping.invert_eqRec_general rfl
  have htypeNext := htype' htype
  have htypeConv : ScopedConv ctx.length type type' := by
    exact ⟨hstep.toConv, (HasTypeConv.scoped htype hctx.scoped).1,
      (HasTypeSum.scoped htypeNext hctx.scoped).1⟩
  have hleftNext := HasTypeSum.convert (.base hleft) htypeConv
  have hvalueNext := HasTypeSum.convert (.base hvalue) htypeConv
  have htypeLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 type') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 type'
      (HasTypeSum.scoped htypeNext hctx.scoped).1
    simpa using h
  have hleftLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 left) := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 left
      (HasTypeSum.scoped hleftNext hctx.scoped).1
    simpa using h
  let motiveType' : CoreTerm := .pi type'
      (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type')
        (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel))
  have hmotiveTypeConv : ScopedConv ctx.length
      (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
        (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))
      motiveType' := by
    have hconv : Conv
        (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))
        motiveType' := by
      apply Conv.pi
      · exact hstep.toConv
      · apply Conv.pi
        · exact Conv.eq (hstep.toConv.liftBy 1 0)
            (.refl (_root_.MiniKernel.liftBy 1 0 left)) (.refl (.var 0))
        · exact .refl _
    refine ⟨hconv, (HasTypeConv.scoped hmotive hctx.scoped).2, ?_⟩
    simp [motiveType', _root_.MiniKernel.Scoped,
      (HasTypeSum.scoped htypeNext hctx.scoped).1,
      htypeLiftScope, hleftLiftScope]
  have hmotiveNext := HasTypeSum.convert (.base hmotive) hmotiveTypeConv
  have hproofType : ScopedConv ctx.length
      (.app (.app motive left) (.refl type left))
      (.app (.app motive left) (.refl type' left)) := by
    refine ⟨Conv.app (Conv.app (.refl motive) (.refl left))
      (Conv.reflTerm hstep.toConv (.refl left)),
      (HasTypeConv.scoped hproof hctx.scoped).2, ?_⟩
    simp [_root_.MiniKernel.Scoped,
      (HasTypeSum.scoped hmotiveNext hctx.scoped).1,
      (HasTypeSum.scoped hleftNext hctx.scoped).1,
      (HasTypeSum.scoped htypeNext hctx.scoped).1]
  have hproofNext := HasTypeSum.convert (.base hproof) hproofType
  have hequationTargetType := HasTypeSum.eq htypeNext hleftNext hvalueNext
  have hequationConv : ScopedConv ctx.length (.eq type left value)
      (.eq type' left value) := by
    exact ⟨Conv.eq hstep.toConv (.refl left) (.refl value),
      (HasTypeConv.scoped hequation hctx.scoped).2,
      (HasTypeSum.scoped hequationTargetType hctx.scoped).1⟩
  have hequationNext := HasTypeSum.convert (.base hequation) hequationConv
  have hrecNext := HasTypeSum.eqRec htypeNext hleftNext hmotiveNext hproofNext
    hvalueNext hequationNext
  have hresultScoped : ScopedConv ctx.length (.app (.app motive value) equation) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrecNext hctx.scoped).2,
      (HasTypeConv.scoped htyping hctx.scoped).2⟩
  exact .convert hrecNext hresultScoped

/-- A compatible reduction in a lambda body preserves typing under the
extended Sum-valid context. -/
theorem HasTypeSum.lamBody_step_preserves
    {ctx : List CoreTerm} {domain body body' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.lam domain body) ty)
    (hstep : CompatibleStep body body')
    (hbody' : ∀ {codomain}, HasTypeSum (domain :: ctx) body codomain →
      HasTypeSum (domain :: ctx) body' codomain) :
    CompatibleStep (.lam domain body) (.lam domain body') ∧
      HasTypeSum ctx (.lam domain body') ty := by
  obtain ⟨_, codomain, hdomain, hbody, hresult⟩ :=
    htyping.invert_lambda_general rfl
  have hbody' := hbody' hbody
  have hlam' := HasTypeSum.lam hdomain hbody'
  have hresultScoped : ScopedConv ctx.length (.pi domain codomain) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hlam' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.lamBody hstep, .convert hlam' hresultScoped⟩

/-- A compatible reduction in a lambda domain transports the body derivation
across the changed binder declaration. -/
theorem HasTypeSum.lamDomain_step_preserves
    {ctx : List CoreTerm} {domain domain' body ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.lam domain body) ty)
    (hstep : CompatibleStep domain domain')
    (hdomainNext : ∀ {level}, HasTypeSum ctx domain (.sort level) →
      HasTypeSum ctx domain' (.sort level)) :
    CompatibleStep (.lam domain body) (.lam domain' body) ∧
      HasTypeSum ctx (.lam domain' body) ty := by
  obtain ⟨level, codomain, hdomain, hbody, hresult⟩ :=
    htyping.invert_lambda_general rfl
  have hdomain' := hdomainNext hdomain
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hstep.toConv, (HasTypeSum.scoped hdomain hctx.scoped).1,
      (HasTypeSum.scoped hdomain' hctx.scoped).1⟩
  have hbodySource : ContextOKSum (domain :: ctx) := .extend hctx hdomain
  have hbodyTarget : ContextOKSum (domain' :: ctx) := .extend hctx hdomain'
  have hbody' := HasTypeSum.contextConversion
    (ContextConversion.change hdomainConv) hbodySource hbodyTarget hbody
  have hlam' := HasTypeSum.lam hdomain' hbody'
  have hresultConv : Conv (.pi domain' codomain) ty :=
    (Conv.pi hstep.toConv.symm (.refl codomain)).trans hresult
  have hresultScoped : ScopedConv ctx.length (.pi domain' codomain) ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hlam' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.lamDomain hstep, .convert hlam' hresultScoped⟩

/-- Assemble preservation for arbitrary compatible changes to a lambda's
domain or body, transporting body typing under the changed binder. -/
theorem HasTypeSum.lam_compatibleStep_preserves
    {ctx : List CoreTerm} {domain body target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.lam domain body) ty)
    (hstep : CompatibleStep (.lam domain body) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨_, _, hdomain, hbody, _⟩ := htyping.invert_lambda_general rfl
  rcases CompatibleStep.lam_components hstep with
    ⟨domain', htarget, hdomainStep⟩ | ⟨body', htarget, hbodyStep⟩
  · cases htarget
    exact (HasTypeSum.lamDomain_step_preserves hctx htyping hdomainStep
      (fun hdomain => hpreserves hctx hdomain hdomainStep)).2
  · cases htarget
    exact (HasTypeSum.lamBody_step_preserves hctx htyping hbodyStep
      (fun hbody => hpreserves (.extend hctx hdomain) hbody hbodyStep)).2

/-- A compatible reduction in a Pi domain transports the codomain derivation
across the changed dependent binder. -/
theorem HasTypeSum.piDomain_step_preserves
    {ctx : List CoreTerm} {domain domain' codomain ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.pi domain codomain) ty)
    (hstep : CompatibleStep domain domain')
    (hdomainNext : ∀ {level}, HasTypeSum ctx domain (.sort level) →
      HasTypeSum ctx domain' (.sort level)) :
    CompatibleStep (.pi domain codomain) (.pi domain' codomain) ∧
      HasTypeSum ctx (.pi domain' codomain) ty := by
  obtain ⟨i, j, hdomain, hcodomain, hresult⟩ :=
    htyping.invert_pi_general rfl
  have hdomain' := hdomainNext hdomain
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hstep.toConv, (HasTypeSum.scoped hdomain hctx.scoped).1,
      (HasTypeSum.scoped hdomain' hctx.scoped).1⟩
  have hsource : ContextOKSum (domain :: ctx) := .extend hctx hdomain
  have htarget : ContextOKSum (domain' :: ctx) := .extend hctx hdomain'
  have hcodomain' := HasTypeSum.contextConversion
    (ContextConversion.change hdomainConv) hsource htarget hcodomain
  have hpi' := HasTypeSum.pi hdomain' hcodomain'
  have hresultScoped : ScopedConv ctx.length (.sort (piLevel i j)) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hpi' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.piDomain hstep, .convert hpi' hresultScoped⟩

/-- A compatible reduction in a Pi codomain preserves formation. -/
theorem HasTypeSum.piCodomain_step_preserves
    {ctx : List CoreTerm} {domain codomain codomain' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.pi domain codomain) ty)
    (hstep : CompatibleStep codomain codomain')
    (hcodomainNext : ∀ {level},
      HasTypeSum (domain :: ctx) codomain (.sort level) →
      HasTypeSum (domain :: ctx) codomain' (.sort level)) :
    CompatibleStep (.pi domain codomain) (.pi domain codomain') ∧
      HasTypeSum ctx (.pi domain codomain') ty := by
  obtain ⟨i, j, hdomain, hcodomain, hresult⟩ :=
    htyping.invert_pi_general rfl
  have hcodomain' := hcodomainNext hcodomain
  have hpi' := HasTypeSum.pi hdomain hcodomain'
  have hresultScoped : ScopedConv ctx.length (.sort (piLevel i j)) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hpi' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.piCodomain hstep, .convert hpi' hresultScoped⟩

/-- Assemble preservation for arbitrary compatible changes to a Pi domain or
codomain, transporting the dependent codomain across changed binders. -/
theorem HasTypeSum.pi_compatibleStep_preserves
    {ctx : List CoreTerm} {domain codomain target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.pi domain codomain) ty)
    (hstep : CompatibleStep (.pi domain codomain) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨_, _, hdomain, hcodomain, _⟩ := htyping.invert_pi_general rfl
  rcases CompatibleStep.pi_components hstep with
    ⟨domain', htarget, hdomainStep⟩ | ⟨codomain', htarget, hcodomainStep⟩
  · cases htarget
    exact (HasTypeSum.piDomain_step_preserves hctx htyping hdomainStep
      (fun hdomain => hpreserves hctx hdomain hdomainStep)).2
  · cases htarget
    exact (HasTypeSum.piCodomain_step_preserves hctx htyping hcodomainStep
      (fun hcodomain => hpreserves (.extend hctx hdomain) hcodomain hcodomainStep)).2

/-- A compatible reduction in a Sigma domain transports its codomain under
the changed dependent binder. -/
theorem HasTypeSum.sigmaDomain_step_preserves
    {ctx : List CoreTerm} {domain domain' codomain ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.sigma domain codomain) ty)
    (hstep : CompatibleStep domain domain')
    (hdomainNext : ∀ {level}, HasTypeSum ctx domain (.sort level) →
      HasTypeSum ctx domain' (.sort level)) :
    CompatibleStep (.sigma domain codomain) (.sigma domain' codomain) ∧
      HasTypeSum ctx (.sigma domain' codomain) ty := by
  obtain ⟨i, j, hdomain, hcodomain, hresult⟩ :=
    htyping.invert_sigma_general rfl
  have hdomain' := hdomainNext hdomain
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hstep.toConv, (HasTypeSum.scoped hdomain hctx.scoped).1,
      (HasTypeSum.scoped hdomain' hctx.scoped).1⟩
  have hsource : ContextOKSum (domain :: ctx) := .extend hctx hdomain
  have htarget : ContextOKSum (domain' :: ctx) := .extend hctx hdomain'
  have hcodomain' := HasTypeSum.contextConversion
    (ContextConversion.change hdomainConv) hsource htarget hcodomain
  have hsigma' := HasTypeSum.sigma hdomain' hcodomain'
  have hresultScoped : ScopedConv ctx.length (.sort (sigmaLevel i j)) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hsigma' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.sigmaDomain hstep, .convert hsigma' hresultScoped⟩

/-- A compatible reduction in a Sigma codomain preserves formation. -/
theorem HasTypeSum.sigmaCodomain_step_preserves
    {ctx : List CoreTerm} {domain codomain codomain' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.sigma domain codomain) ty)
    (hstep : CompatibleStep codomain codomain')
    (hcodomainNext : ∀ {level},
      HasTypeSum (domain :: ctx) codomain (.sort level) →
      HasTypeSum (domain :: ctx) codomain' (.sort level)) :
    CompatibleStep (.sigma domain codomain) (.sigma domain codomain') ∧
      HasTypeSum ctx (.sigma domain codomain') ty := by
  obtain ⟨i, j, hdomain, hcodomain, hresult⟩ :=
    htyping.invert_sigma_general rfl
  have hcodomain' := hcodomainNext hcodomain
  have hsigma' := HasTypeSum.sigma hdomain hcodomain'
  have hresultScoped : ScopedConv ctx.length (.sort (sigmaLevel i j)) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hsigma' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.sigmaCodomain hstep, .convert hsigma' hresultScoped⟩

/-- Assemble preservation for arbitrary compatible changes to dependent
Sigma formation, transporting the codomain under changed domains. -/
theorem HasTypeSum.sigma_compatibleStep_preserves
    {ctx : List CoreTerm} {domain codomain target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.sigma domain codomain) ty)
    (hstep : CompatibleStep (.sigma domain codomain) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨_, _, hdomain, hcodomain, _⟩ := htyping.invert_sigma_general rfl
  rcases CompatibleStep.sigma_components hstep with
    ⟨domain', htarget, hdomainStep⟩ | ⟨codomain', htarget, hcodomainStep⟩
  · cases htarget
    exact (HasTypeSum.sigmaDomain_step_preserves hctx htyping hdomainStep
      (fun hdomain => hpreserves hctx hdomain hdomainStep)).2
  · cases htarget
    exact (HasTypeSum.sigmaCodomain_step_preserves hctx htyping hcodomainStep
      (fun hcodomain => hpreserves (.extend hctx hdomain) hcodomain hcodomainStep)).2

/-- A compatible reduction in a dependent pair's first component preserves
typing when the second component is transported to the new substituted type. -/
theorem HasTypeSum.pairFirst_step_preserves
    {ctx : List CoreTerm} {domain codomain first first' second ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.pair (.sigma domain codomain) first second) ty)
    (hstep : CompatibleStep first first')
    (hfirst' : HasTypeSum ctx first' domain)
    (hsecond' : HasTypeSum ctx second
      (_root_.MiniKernel.substTop first' codomain)) :
    CompatibleStep (.pair (.sigma domain codomain) first second)
        (.pair (.sigma domain codomain) first' second) ∧
      HasTypeSum ctx (.pair (.sigma domain codomain) first' second) ty := by
  obtain ⟨_, _, _, _, hannotation, hdomain, hcodomain, _, _, hresult⟩ :=
    htyping.invert_pair_general rfl
  cases hannotation
  have hpair' := HasTypeSum.pair hdomain hcodomain hfirst' hsecond'
  have hresultScoped : ScopedConv ctx.length (.sigma domain codomain) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hpair' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.pairFirst hstep, .convert hpair' hresultScoped⟩

/-- A compatible reduction in a dependent pair's second component preserves
typing at the unchanged substituted result type. -/
theorem HasTypeSum.pairSecond_step_preserves
    {ctx : List CoreTerm} {domain codomain first second second' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.pair (.sigma domain codomain) first second) ty)
    (hstep : CompatibleStep second second')
    (hsecond' : HasTypeSum ctx second'
      (_root_.MiniKernel.substTop first codomain)) :
    CompatibleStep (.pair (.sigma domain codomain) first second)
        (.pair (.sigma domain codomain) first second') ∧
      HasTypeSum ctx (.pair (.sigma domain codomain) first second') ty := by
  obtain ⟨_, _, _, _, hannotation, hdomain, hcodomain, hfirst, _, hresult⟩ :=
    htyping.invert_pair_general rfl
  cases hannotation
  have hpair' := HasTypeSum.pair hdomain hcodomain hfirst hsecond'
  have hresultScoped : ScopedConv ctx.length (.sigma domain codomain) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hpair' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.pairSecond hstep, .convert hpair' hresultScoped⟩

/-- Compatible reduction in a dependent pair's Sigma annotation transports both
components and the second component's substituted dependent type. -/
theorem HasTypeSum.pairType_step_preserves
    {ctx : List CoreTerm} {domain codomain domain' codomain' first second ty : CoreTerm}
    {i j : Nat}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.pair (.sigma domain codomain) first second) ty)
    (hstep : CompatibleStep (.sigma domain codomain) (.sigma domain' codomain'))
    (hdomain' : HasTypeSum ctx domain' (.sort i))
    (hcodomain' : HasTypeSum (domain' :: ctx) codomain' (.sort j)) :
    CompatibleStep (.pair (.sigma domain codomain) first second)
        (.pair (.sigma domain' codomain') first second) ∧
      HasTypeSum ctx (.pair (.sigma domain' codomain') first second) ty := by
  obtain ⟨_, _, _, _, hannotation, hdomain, hcodomain, hfirst, hsecond, hresult⟩ :=
    htyping.invert_pair_general rfl
  cases hannotation
  obtain ⟨hdomainRaw, hcodomainRaw⟩ := Conv.sigma_components hstep.toConv
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hdomainRaw, (HasTypeSum.scoped hdomain hctx.scoped).1,
      (HasTypeSum.scoped hdomain' hctx.scoped).1⟩
  have hfirst' := HasTypeSum.convert hfirst hdomainConv
  have hfirstScope := (HasTypeSum.scoped hfirst hctx.scoped).1
  have hcodomainTargetCtx : ContextScoped (domain' :: ctx) :=
    .cons hctx.scoped (HasTypeSum.scoped hdomain' hctx.scoped).1
  have hcodomainScope := (HasTypeSum.scoped hcodomain' hcodomainTargetCtx).1
  have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
      (_root_.MiniKernel.substTop first codomain') :=
    _root_.MiniKernel.substTop_preserves_scoped ctx.length first codomain'
      hfirstScope hcodomainScope
  have hsecondConv : ScopedConv ctx.length
      (_root_.MiniKernel.substTop first codomain)
      (_root_.MiniKernel.substTop first codomain') := by
    refine ⟨?_, (HasTypeSum.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
    simpa only [_root_.MiniKernel.substTop] using hcodomainRaw.substAt first 0
  have hsecond' := HasTypeSum.convert hsecond hsecondConv
  have hpair' := HasTypeSum.pair hdomain' hcodomain' hfirst' hsecond'
  have hresultConv : Conv (.sigma domain' codomain') ty :=
    (Conv.sigma hdomainRaw.symm hcodomainRaw.symm).trans hresult
  have hresultScoped : ScopedConv ctx.length (.sigma domain' codomain') ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hpair' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.pairType hstep, .convert hpair' hresultScoped⟩

/-- Assemble preservation for every compatible step in a dependent pair from
recursive preservation of its annotation and components. -/
theorem HasTypeSum.pair_compatibleStep_preserves
    {ctx : List CoreTerm} {domain codomain first second target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.pair (.sigma domain codomain) first second) ty)
    (hstep : CompatibleStep (.pair (.sigma domain codomain) first second) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨i, j, pairDomain, pairCodomain, hannotation, hdomain, hcodomain,
    hfirst, hsecond, hresult⟩ := htyping.invert_pair_general rfl
  cases hannotation
  rcases CompatibleStep.pair_components hstep with
    ⟨annotation', htarget, hannotationStep⟩ |
    ⟨first', htarget, hfirstStep⟩ |
    ⟨second', htarget, hsecondStep⟩
  · rcases CompatibleStep.sigma_components hannotationStep with
      ⟨domain', hannotationTarget, hdomainStep⟩ |
      ⟨codomain', hannotationTarget, hcodomainStep⟩
    · cases htarget
      cases hannotationTarget
      have hdomain' := hpreserves hctx hdomain hdomainStep
      have hdomainConv : ScopedConv ctx.length domain domain' := by
        exact ⟨hdomainStep.toConv, (HasTypeSum.scoped hdomain hctx.scoped).1,
          (HasTypeSum.scoped hdomain' hctx.scoped).1⟩
      have hsourceCtx : ContextOKSum (domain :: ctx) := .extend hctx hdomain
      have htargetCtx : ContextOKSum (domain' :: ctx) := .extend hctx hdomain'
      have hcodomain' := HasTypeSum.contextConversion
        (ContextConversion.change hdomainConv) hsourceCtx htargetCtx hcodomain
      exact (HasTypeSum.pairType_step_preserves hctx htyping
        (.sigmaDomain hdomainStep) hdomain' hcodomain').2
    · cases htarget
      cases hannotationTarget
      have hbodyCtx : ContextOKSum (domain :: ctx) := .extend hctx hdomain
      exact (HasTypeSum.pairType_step_preserves hctx htyping
        (.sigmaCodomain hcodomainStep) hdomain
        (hpreserves hbodyCtx hcodomain hcodomainStep)).2
  · cases htarget
    have hfirst' := hpreserves hctx hfirst hfirstStep
    have hdomainScope := (HasTypeSum.scoped hdomain hctx.scoped).1
    have hbodyCtx : ContextScoped (domain :: ctx) :=
      .cons hctx.scoped hdomainScope
    have hcodomainScope := (HasTypeSum.scoped hcodomain hbodyCtx).1
    have hfirstScope := (HasTypeSum.scoped hfirst' hctx.scoped).1
    have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
        (_root_.MiniKernel.substTop first' codomain) :=
      _root_.MiniKernel.substTop_preserves_scoped ctx.length first' codomain
        hfirstScope hcodomainScope
    have hsecondConv : ScopedConv ctx.length
        (_root_.MiniKernel.substTop first codomain)
        (_root_.MiniKernel.substTop first' codomain) := by
      refine ⟨?_, (HasTypeSum.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
      simpa only [_root_.MiniKernel.substTop] using hfirstStep.toConv.substAt_replacement
        (term := codomain) 0
    have hsecond' := HasTypeSum.convert hsecond hsecondConv
    exact (HasTypeSum.pairFirst_step_preserves hctx htyping hfirstStep
      hfirst' hsecond').2
  · cases htarget
    exact (HasTypeSum.pairSecond_step_preserves hctx htyping hsecondStep
      (hpreserves hctx hsecond hsecondStep)).2


/-- Assemble preservation for every compatible step in a dependent pair from
recursive preservation of its annotation and components. -/
theorem HasTypeSum.pair_compatibleStep_preserves_fields
    {ctx : List CoreTerm} {domain codomain first second target ty : CoreTerm} {i j : Nat}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.pair (.sigma domain codomain) first second) ty)
    (hstep : CompatibleStep (.pair (.sigma domain codomain) first second) target)
    (hdomain : HasTypeSum ctx domain (.sort i))
    (hcodomain : HasTypeSum (domain :: ctx) codomain (.sort j))
    (hfirst : HasTypeSum ctx first domain)
    (hsecond : HasTypeSum ctx second (_root_.MiniKernel.substTop first codomain))
    (hdomainNext : ∀ {domain'}, CompatibleStep domain domain' →
      HasTypeSum ctx domain (.sort i) → HasTypeSum ctx domain' (.sort i))
    (hcodomainNext : ∀ {codomain'}, CompatibleStep codomain codomain' →
      HasTypeSum (domain :: ctx) codomain (.sort j) →
        HasTypeSum (domain :: ctx) codomain' (.sort j))
    (hfirstNext : ∀ {first'}, CompatibleStep first first' →
      HasTypeSum ctx first domain → HasTypeSum ctx first' domain)
    (hsecondNext : ∀ {second'}, CompatibleStep second second' →
      HasTypeSum ctx second (_root_.MiniKernel.substTop first codomain) →
        HasTypeSum ctx second' (_root_.MiniKernel.substTop first codomain)) :
    HasTypeSum ctx target ty := by
  obtain ⟨_, _, _, _, hannotation, _, _, _, _, hresult⟩ :=
    htyping.invert_pair_general rfl
  cases hannotation
  rcases CompatibleStep.pair_components hstep with
    ⟨annotation', htarget, hannotationStep⟩ |
    ⟨first', htarget, hfirstStep⟩ |
    ⟨second', htarget, hsecondStep⟩
  · rcases CompatibleStep.sigma_components hannotationStep with
      ⟨domain', hannotationTarget, hdomainStep⟩ |
      ⟨codomain', hannotationTarget, hcodomainStep⟩
    · cases htarget
      cases hannotationTarget
      have hdomain' := hdomainNext hdomainStep hdomain
      have hdomainConv : ScopedConv ctx.length domain domain' := by
        exact ⟨hdomainStep.toConv, (HasTypeSum.scoped hdomain hctx.scoped).1,
          (HasTypeSum.scoped hdomain' hctx.scoped).1⟩
      have hsourceCtx : ContextOKSum (domain :: ctx) := .extend hctx hdomain
      have htargetCtx : ContextOKSum (domain' :: ctx) := .extend hctx hdomain'
      have hcodomain' := HasTypeSum.contextConversion
        (ContextConversion.change hdomainConv) hsourceCtx htargetCtx hcodomain
      exact (HasTypeSum.pairType_step_preserves hctx htyping
        (.sigmaDomain hdomainStep) hdomain' hcodomain').2
    · cases htarget
      cases hannotationTarget
      have hbodyCtx : ContextOKSum (domain :: ctx) := .extend hctx hdomain
      exact (HasTypeSum.pairType_step_preserves hctx htyping
        (.sigmaCodomain hcodomainStep) hdomain
        (hcodomainNext hcodomainStep hcodomain)).2
  · cases htarget
    have hfirst' := hfirstNext hfirstStep hfirst
    have hdomainScope := (HasTypeSum.scoped hdomain hctx.scoped).1
    have hbodyCtx : ContextScoped (domain :: ctx) :=
      .cons hctx.scoped hdomainScope
    have hcodomainScope := (HasTypeSum.scoped hcodomain hbodyCtx).1
    have hfirstScope := (HasTypeSum.scoped hfirst' hctx.scoped).1
    have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
        (_root_.MiniKernel.substTop first' codomain) :=
      _root_.MiniKernel.substTop_preserves_scoped ctx.length first' codomain
        hfirstScope hcodomainScope
    have hsecondConv : ScopedConv ctx.length
        (_root_.MiniKernel.substTop first codomain)
        (_root_.MiniKernel.substTop first' codomain) := by
      refine ⟨?_, (HasTypeSum.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
      simpa only [_root_.MiniKernel.substTop] using hfirstStep.toConv.substAt_replacement
        (term := codomain) 0
    have hsecond' := HasTypeSum.convert hsecond hsecondConv
    exact (HasTypeSum.pairFirst_step_preserves hctx htyping hfirstStep
      hfirst' hsecond').2
  · cases htarget
    exact (HasTypeSum.pairSecond_step_preserves hctx htyping hsecondStep
      (hsecondNext hsecondStep hsecond)).2

/-- Compatible reduction in a first projection's pair preserves typing. -/
theorem HasTypeSum.fst_step_preserves
    {ctx : List CoreTerm} {pair pair' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.fst pair) ty)
    (hstep : CompatibleStep pair pair')
    (hpair' : ∀ {domain codomain},
      HasTypeSum ctx pair (.sigma domain codomain) →
      HasTypeSum ctx pair' (.sigma domain codomain)) :
    CompatibleStep (.fst pair) (.fst pair') ∧
      HasTypeSum ctx (.fst pair') ty := by
  obtain ⟨domain, codomain, hpair, hresult⟩ := htyping.invert_fst_general rfl
  have hpair' := hpair' hpair
  have hfst' := HasTypeSum.fst hpair'
  have hresultScoped : ScopedConv ctx.length domain ty := by
    exact ⟨hresult, (HasTypeSum.scoped hfst' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.fst hstep, .convert hfst' hresultScoped⟩

/-- Compatible reduction in a second projection's pair preserves its
dependent result type by converting the changed first projection. -/
theorem HasTypeSum.snd_step_preserves
    {ctx : List CoreTerm} {pair pair' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.snd pair) ty)
    (hstep : CompatibleStep pair pair')
    (hpair' : ∀ {domain codomain},
      HasTypeSum ctx pair (.sigma domain codomain) →
      HasTypeSum ctx pair' (.sigma domain codomain)) :
    CompatibleStep (.snd pair) (.snd pair') ∧
      HasTypeSum ctx (.snd pair') ty := by
  obtain ⟨domain, codomain, hpair, hresult⟩ := htyping.invert_snd_general rfl
  have hpair' := hpair' hpair
  have hsnd' := HasTypeSum.snd hpair'
  have hresultStep : Conv
      (_root_.MiniKernel.substTop (.fst pair') codomain)
      (_root_.MiniKernel.substTop (.fst pair) codomain) := by
    simpa only [_root_.MiniKernel.substTop] using
      (Conv.fst hstep.toConv.symm).substAt_replacement (term := codomain) 0
  have hresultScoped : ScopedConv ctx.length
      (_root_.MiniKernel.substTop (.fst pair') codomain) ty := by
    exact ⟨hresultStep.trans hresult, (HasTypeSum.scoped hsnd' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.snd hstep, .convert hsnd' hresultScoped⟩

/-- The root first-projection contraction on a literal pair preserves typing. -/
theorem HasTypeSum.fstPair_root_preserves
    {ctx : List CoreTerm} {annotation first second ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.fst (.pair annotation first second)) ty) :
    CompatibleStep (.fst (.pair annotation first second)) first ∧
      HasTypeSum ctx first ty := by
  obtain ⟨domain, codomain, hpair, hresult⟩ := htyping.invert_fst_general rfl
  obtain ⟨_, _, pairDomain, pairCodomain, hannotation, hdomain, hcodomain,
    hfirst, _, hpairResult⟩ := hpair.invert_pair_general rfl
  cases hannotation
  obtain ⟨hdomainConv, _⟩ := Conv.sigma_components hpairResult
  have hresultConv : Conv pairDomain ty := hdomainConv.trans hresult
  have hresultScoped : ScopedConv ctx.length pairDomain ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hfirst hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.head (.fstPair (.sigma pairDomain pairCodomain) first second),
    .convert hfirst hresultScoped⟩

/-- The root second-projection contraction on a literal pair preserves its
dependent result type, using the pair equation for the first projection. -/
theorem HasTypeSum.sndPair_root_preserves
    {ctx : List CoreTerm} {annotation first second ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.snd (.pair annotation first second)) ty) :
    CompatibleStep (.snd (.pair annotation first second)) second ∧
      HasTypeSum ctx second ty := by
  obtain ⟨domain, codomain, hpair, hresult⟩ := htyping.invert_snd_general rfl
  obtain ⟨_, _, pairDomain, pairCodomain, hannotation, hdomain, hcodomain,
    _, hsecond, hpairResult⟩ := hpair.invert_pair_general rfl
  cases hannotation
  obtain ⟨_, hcodomainConv⟩ := Conv.sigma_components hpairResult
  have hcodomainSubst : Conv
      (_root_.MiniKernel.substTop first pairCodomain)
      (_root_.MiniKernel.substTop first codomain) := by
    simpa only [_root_.MiniKernel.substTop] using hcodomainConv.substAt first 0
  have hfstStep : CompatibleStep
      (.fst (.pair (.sigma pairDomain pairCodomain) first second)) first :=
    .head (.fstPair (.sigma pairDomain pairCodomain) first second)
  have hfstSubst : Conv
      (_root_.MiniKernel.substTop first codomain)
      (_root_.MiniKernel.substTop
        (.fst (.pair (.sigma pairDomain pairCodomain) first second)) codomain) := by
    simpa only [_root_.MiniKernel.substTop] using
      (hfstStep.toConv.symm).substAt_replacement (term := codomain) 0
  have htotal : Conv (_root_.MiniKernel.substTop first pairCodomain) ty :=
    hcodomainSubst.trans (hfstSubst.trans hresult)
  have htotalScoped : ScopedConv ctx.length
      (_root_.MiniKernel.substTop first pairCodomain) ty := by
    exact ⟨htotal, (HasTypeSum.scoped hsecond hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.head (.sndPair (.sigma pairDomain pairCodomain) first second),
    .convert hsecond htotalScoped⟩

/-- Assemble preservation for every compatible reduction beneath `fst`, as
well as its literal-pair computation. -/
theorem HasTypeSum.fst_compatibleStep_preserves
    {ctx : List CoreTerm} {pair target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.fst pair) ty)
    (hstep : CompatibleStep (.fst pair) target)
    (hpairNext : ∀ {next domain codomain}, CompatibleStep pair next →
      HasTypeSum ctx pair (.sigma domain codomain) →
        HasTypeSum ctx next (.sigma domain codomain)) :
    HasTypeSum ctx target ty := by
  cases hstep with
  | fst hpairStep =>
      exact (HasTypeSum.fst_step_preserves hctx htyping hpairStep
        (fun hpair => hpairNext hpairStep hpair)).2
  | head hhead =>
      cases hhead with
      | fstTarget hpairStep =>
          exact (HasTypeSum.fst_step_preserves hctx htyping (.head hpairStep)
            (fun hpair => hpairNext (.head hpairStep) hpair)).2
      | fstPair annotation first second =>
          exact (HasTypeSum.fstPair_root_preserves hctx htyping).2

/-- Assemble preservation for every compatible reduction beneath `snd`, as
well as its literal-pair computation. -/
theorem HasTypeSum.snd_compatibleStep_preserves
    {ctx : List CoreTerm} {pair target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.snd pair) ty)
    (hstep : CompatibleStep (.snd pair) target)
    (hpairNext : ∀ {next domain codomain}, CompatibleStep pair next →
      HasTypeSum ctx pair (.sigma domain codomain) →
        HasTypeSum ctx next (.sigma domain codomain)) :
    HasTypeSum ctx target ty := by
  cases hstep with
  | snd hpairStep =>
      exact (HasTypeSum.snd_step_preserves hctx htyping hpairStep
        (fun hpair => hpairNext hpairStep hpair)).2
  | head hhead =>
      cases hhead with
      | sndTarget hpairStep =>
          exact (HasTypeSum.snd_step_preserves hctx htyping (.head hpairStep)
            (fun hpair => hpairNext (.head hpairStep) hpair)).2
      | sndPair annotation first second =>
          exact (HasTypeSum.sndPair_root_preserves hctx htyping).2

/-- A compatible reduction in the base case of `natRec` preserves typing. -/
theorem HasTypeSum.natRecBase_step_preserves
    {ctx : List CoreTerm} {motive base base' step target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep base base')
    (hbase' : HasTypeSum ctx base' (.app motive .zero)) :
    CompatibleStep (.natRec motive base step target)
        (.natRec motive base' step target) ∧
      HasTypeSum ctx (.natRec motive base' step target) ty := by
  obtain ⟨_, hmotive, _, hstepType, htarget, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hrec' := HasTypeSum.natRec hmotive hbase' hstepType htarget
  have hresultScoped : ScopedConv ctx.length (.app motive target) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.natRecBase hstep, .convert hrec' hresultScoped⟩

/-- A compatible reduction in the inductive case of `natRec` preserves typing. -/
theorem HasTypeSum.natRecStep_step_preserves
    {ctx : List CoreTerm} {motive base step step' target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep step step')
    (hstepType' : HasTypeSum ctx step'
      (.pi .natTy
        (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
          (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) :
    CompatibleStep (.natRec motive base step target)
        (.natRec motive base step' target) ∧
      HasTypeSum ctx (.natRec motive base step' target) ty := by
  obtain ⟨_, hmotive, hbase, _, htarget, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hrec' := HasTypeSum.natRec hmotive hbase hstepType' htarget
  have hresultScoped : ScopedConv ctx.length (.app motive target) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.natRecStep hstep, .convert hrec' hresultScoped⟩

/-- A compatible reduction in the target of `natRec` preserves typing. -/
theorem HasTypeSum.natRecTarget_step_preserves
    {ctx : List CoreTerm} {motive base step target target' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep target target')
    (htarget' : HasTypeSum ctx target' .natTy) :
    CompatibleStep (.natRec motive base step target)
        (.natRec motive base step target') ∧
      HasTypeSum ctx (.natRec motive base step target') ty := by
  obtain ⟨_, hmotive, hbase, hstepType, _, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hrec' := HasTypeSum.natRec hmotive hbase hstepType htarget'
  have hresultConv : Conv (.app motive target') ty :=
    (Conv.app (.refl motive) hstep.toConv.symm).trans hresult
  have hresultScoped : ScopedConv ctx.length (.app motive target') ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.natRecTarget hstep, .convert hrec' hresultScoped⟩

/-- The unary zero computation of `natRec` preserves the result type in the
extended Sum judgment. -/
theorem HasTypeSum.natRecZero_root_preserves
    {ctx : List CoreTerm} {motive base step ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.natRec motive base step .zero) ty) :
    CompatibleStep (.natRec motive base step .zero) base ∧
      HasTypeSum ctx base ty := by
  obtain ⟨_, _, hbase, _, _, hresult⟩ := htyping.invert_natRec_general rfl
  have hbaseScoped := (HasTypeSum.scoped hbase hctx.scoped).2
  have htargetScoped := (HasTypeSum.scoped htyping hctx.scoped).2
  exact ⟨.head (.natRecZero motive base step),
    .convert hbase ⟨hresult, hbaseScoped, htargetScoped⟩⟩

/-- The compact numeral-zero computation of `natRec` preserves the result
type in the extended Sum judgment. -/
theorem HasTypeSum.natRecNumeralZero_root_preserves
    {ctx : List CoreTerm} {motive base step ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.natRec motive base step (.natLit 0)) ty) :
    CompatibleStep (.natRec motive base step (.natLit 0)) base ∧
      HasTypeSum ctx base ty := by
  obtain ⟨_, _, hbase, _, _, hresult⟩ := htyping.invert_natRec_general rfl
  have hzero : Conv (.app motive .zero) (.app motive (.natLit 0)) :=
    .app (.refl motive) (.symm Conv.natLitZero)
  have hbaseScoped := (HasTypeSum.scoped hbase hctx.scoped).2
  have htargetScoped := (HasTypeSum.scoped htyping hctx.scoped).2
  exact ⟨.head (.natRecNumeralZero motive base step),
    .convert hbase ⟨hzero.trans hresult, hbaseScoped, htargetScoped⟩⟩

/-- Unary successor computation for `natRec` preserves its dependent result
type in the extended Sum judgment. -/
theorem HasTypeSum.natRecSucc_root_preserves
    {ctx : List CoreTerm} {motive base step number ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx
      (.natRec motive base step (.succ number)) ty) :
    CompatibleStep (.natRec motive base step (.succ number))
      (.app (.app step number) (.natRec motive base step number)) ∧
      HasTypeSum ctx
        (.app (.app step number) (.natRec motive base step number)) ty := by
  obtain ⟨_, hmotive, hbase, hstep, htarget, hresultType⟩ :=
    htyping.invert_natRec_general rfl
  obtain ⟨hnumber, _⟩ := htarget.invert_succ_general rfl
  have hrecursive := HasTypeSum.natRec hmotive hbase hstep hnumber
  have hcod : _root_.MiniKernel.substAt number 1
      (_root_.MiniKernel.liftBy 2 0 motive) =
        _root_.MiniKernel.liftBy 1 0 motive := by
    rw [← _root_.MiniKernel.liftBy_comp_after_lift 1 1 1 0 motive (by omega)]
    exact _root_.MiniKernel.substAt_liftBy_one_cancel number 1
      (_root_.MiniKernel.liftBy 1 0 motive)
  have hdom : _root_.MiniKernel.substAt number 0
      (_root_.MiniKernel.liftBy 1 0 motive) = motive :=
    _root_.MiniKernel.substAt_liftBy_one_cancel number 0 motive
  have hstepAtNumber : HasTypeSum ctx (.app step number)
      (.pi (.app motive number)
        (.app (_root_.MiniKernel.liftBy 1 0 motive)
          (.succ (_root_.MiniKernel.liftBy 1 0 number)))) := by
    simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero, hcod, hdom] using
      (HasTypeSum.app hstep hnumber)
  have hresult := HasTypeSum.app hstepAtNumber hrecursive
  have hresult' : HasTypeSum ctx
      (.app (.app step number) (.natRec motive base step number))
      (.app motive (.succ number)) := by
    simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.substTop_liftBy_succ,
      _root_.MiniKernel.substAt_liftBy_one_cancel] using hresult
  have hsourceScope := (HasTypeSum.scoped hresult' hctx.scoped).2
  have htargetScope := (HasTypeSum.scoped htyping hctx.scoped).2
  exact ⟨.head (.natRecSucc motive base step number),
    .convert hresult' ⟨hresultType, hsourceScope, htargetScope⟩⟩

/-- Compact numeral successor computation for `natRec` preserves its
dependent result type in the extended Sum judgment. -/
theorem HasTypeSum.natRecNumeralSucc_root_preserves
    {ctx : List CoreTerm} {motive base step ty : CoreTerm} {number : Nat}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx
      (.natRec motive base step (.natLit (number + 1))) ty) :
    CompatibleStep (.natRec motive base step (.natLit (number + 1)))
      (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number))) ∧
      HasTypeSum ctx
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number))) ty := by
  obtain ⟨_, hmotive, hbase, hstep, _, hresultType⟩ :=
    htyping.invert_natRec_general rfl
  let numeral : CoreTerm := .natLit number
  have hnumber : HasTypeSum ctx numeral .natTy := .base (.exact (.natLit ctx number))
  have hrecursive := HasTypeSum.natRec hmotive hbase hstep hnumber
  have hcod : _root_.MiniKernel.substAt numeral 1
      (_root_.MiniKernel.liftBy 2 0 motive) =
        _root_.MiniKernel.liftBy 1 0 motive := by
    rw [← _root_.MiniKernel.liftBy_comp_after_lift 1 1 1 0 motive (by omega)]
    exact _root_.MiniKernel.substAt_liftBy_one_cancel numeral 1
      (_root_.MiniKernel.liftBy 1 0 motive)
  have hdom : _root_.MiniKernel.substAt numeral 0
      (_root_.MiniKernel.liftBy 1 0 motive) = motive :=
    _root_.MiniKernel.substAt_liftBy_one_cancel numeral 0 motive
  have hstepAtNumber : HasTypeSum ctx (.app step numeral)
      (.pi (.app motive numeral)
        (.app (_root_.MiniKernel.liftBy 1 0 motive)
          (.succ (_root_.MiniKernel.liftBy 1 0 numeral)))) := by
    simpa [numeral, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero, hcod, hdom] using
      (HasTypeSum.app hstep hnumber)
  have hresult := HasTypeSum.app hstepAtNumber hrecursive
  have hresult' : HasTypeSum ctx
      (.app (.app step numeral) (.natRec motive base step numeral))
      (.app motive (.succ numeral)) := by
    simpa [numeral, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.substTop_liftBy_succ,
      _root_.MiniKernel.substAt_liftBy_one_cancel] using hresult
  have hcompactEq : Conv (.app motive (.succ numeral))
      (.app motive (.natLit (number + 1))) :=
    .app (.refl motive) (.symm (Conv.natLitSucc number))
  have hresultType' := hcompactEq.trans hresultType
  have hsourceScope := (HasTypeSum.scoped hresult' hctx.scoped).2
  have htargetScope := (HasTypeSum.scoped htyping hctx.scoped).2
  exact ⟨.head (.natRecNumeralSucc motive base step number),
    .convert hresult' ⟨hresultType', hsourceScope, htargetScope⟩⟩

/-- A compatible reduction in a `natRec` motive transports both the base and
inductive-step typings to the new motive. -/
theorem HasTypeSum.natRecMotive_step_preserves
    {ctx : List CoreTerm} {motive motive' base step target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep motive motive')
    (hmotivePreserves : ∀ {next sourceType : CoreTerm},
      CompatibleStep motive next → HasTypeSum ctx motive sourceType →
        HasTypeSum ctx next sourceType) :
    CompatibleStep (.natRec motive base step target)
        (.natRec motive' base step target) ∧
      HasTypeSum ctx (.natRec motive' base step target) ty := by
  obtain ⟨level, hmotive, hbase, hstepType, htarget, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hmotive' := hmotivePreserves hstep hmotive
  have hzero : HasTypeSum ctx .zero .natTy := .base (.exact (.zero ctx))
  have hbaseAtNew : HasTypeSum ctx base (.app motive' .zero) := by
    have hbaseType := HasTypeSum.app hmotive' hzero
    have hconv : ScopedConv ctx.length (.app motive .zero)
        (.app motive' .zero) := by
      exact ⟨Conv.app hstep.toConv (.refl .zero),
        (HasTypeSum.scoped hbase hctx.scoped).2,
        (HasTypeSum.scoped hbaseType hctx.scoped).1⟩
    exact HasTypeSum.convert hbase hconv
  have hmotiveScope := (HasTypeSum.scoped hmotive' hctx.scoped).1
  have hmotive1Scope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 motive') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 motive'
      (by simpa using hmotiveScope)
    simpa using h
  have hmotive2Scope : _root_.MiniKernel.Scoped (ctx.length + 2)
      (_root_.MiniKernel.liftBy 2 0 motive') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 2 ctx.length 0 motive'
      (by simpa using hmotiveScope)
    simpa using h
  have hstepTypeScope : _root_.MiniKernel.Scoped ctx.length
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
    simp only [_root_.MiniKernel.Scoped]
    exact ⟨trivial, ⟨⟨hmotive1Scope, by omega⟩,
      ⟨hmotive2Scope, by omega⟩⟩⟩
  have hstepTypeConv : Conv
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
    apply Conv.pi
    · exact .refl _
    · apply Conv.pi
      · exact Conv.app (hstep.toConv.liftBy 1 0) (.refl _)
      · exact Conv.app (hstep.toConv.liftBy 2 0) (.refl _)
  have hstepTypeScoped : ScopedConv ctx.length
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
    exact ⟨hstepTypeConv, (HasTypeSum.scoped hstepType hctx.scoped).2,
      hstepTypeScope⟩
  have hstepType' := HasTypeSum.convert hstepType hstepTypeScoped
  have hrec' := HasTypeSum.natRec hmotive' hbaseAtNew hstepType' htarget
  have hresultConv : Conv (.app motive' target) ty :=
    (Conv.app hstep.toConv.symm (.refl target)).trans hresult
  have hresultScoped : ScopedConv ctx.length (.app motive' target) ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.natRecMotive hstep, .convert hrec' hresultScoped⟩


/-- A field-indexed NatRec motive step transports its base and inductive-step
typings to the new motive. -/
theorem HasTypeSum.natRecMotive_field_step_preserves
    {ctx : List CoreTerm} {motive motive' base step target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep motive motive')
    (hmotive' : HasTypeSum ctx motive' (.pi .natTy (.sort level))) :
    CompatibleStep (.natRec motive base step target)
        (.natRec motive' base step target) ∧
      HasTypeSum ctx (.natRec motive' base step target) ty := by
  obtain ⟨level, hmotive, hbase, hstepType, htarget, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hzero : HasTypeSum ctx .zero .natTy := .base (.exact (.zero ctx))
  have hbaseAtNew : HasTypeSum ctx base (.app motive' .zero) := by
    have hbaseType := HasTypeSum.app hmotive' hzero
    have hconv : ScopedConv ctx.length (.app motive .zero)
        (.app motive' .zero) := by
      exact ⟨Conv.app hstep.toConv (.refl .zero),
        (HasTypeSum.scoped hbase hctx.scoped).2,
        (HasTypeSum.scoped hbaseType hctx.scoped).1⟩
    exact HasTypeSum.convert hbase hconv
  have hmotiveScope := (HasTypeSum.scoped hmotive' hctx.scoped).1
  have hmotive1Scope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 motive') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 motive'
      (by simpa using hmotiveScope)
    simpa using h
  have hmotive2Scope : _root_.MiniKernel.Scoped (ctx.length + 2)
      (_root_.MiniKernel.liftBy 2 0 motive') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 2 ctx.length 0 motive'
      (by simpa using hmotiveScope)
    simpa using h
  have hstepTypeScope : _root_.MiniKernel.Scoped ctx.length
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
    simp only [_root_.MiniKernel.Scoped]
    exact ⟨trivial, ⟨⟨hmotive1Scope, by omega⟩,
      ⟨hmotive2Scope, by omega⟩⟩⟩
  have hstepTypeConv : Conv
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
    apply Conv.pi
    · exact .refl _
    · apply Conv.pi
      · exact Conv.app (hstep.toConv.liftBy 1 0) (.refl _)
      · exact Conv.app (hstep.toConv.liftBy 2 0) (.refl _)
  have hstepTypeScoped : ScopedConv ctx.length
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))
      (.pi .natTy (.pi
        (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
        (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
    exact ⟨hstepTypeConv, (HasTypeSum.scoped hstepType hctx.scoped).2,
      hstepTypeScope⟩
  have hstepType' := HasTypeSum.convert hstepType hstepTypeScoped
  have hrec' := HasTypeSum.natRec hmotive' hbaseAtNew hstepType' htarget
  have hresultConv : Conv (.app motive' target) ty :=
    (Conv.app hstep.toConv.symm (.refl target)).trans hresult
  have hresultScoped : ScopedConv ctx.length (.app motive' target) ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.natRecMotive hstep, .convert hrec' hresultScoped⟩

/-- Structural `natRec` preservation, parameterized by preservation for its
four recursive fields. This is the eliminator case used by the eventual
whole-judgment induction. -/
theorem HasTypeSum.natRec_compatibleStep_preserves
    {ctx : List CoreTerm} {motive base step target ty targetTerm : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.natRec motive base step target) ty)
    (hstep : CompatibleStep (.natRec motive base step target) targetTerm)
    (hmotivePreserves : ∀ {next sourceType : CoreTerm},
      CompatibleStep motive next → HasTypeSum ctx motive sourceType →
        HasTypeSum ctx next sourceType)
    (hbasePreserves : ∀ {next sourceType : CoreTerm},
      CompatibleStep base next → HasTypeSum ctx base sourceType →
        HasTypeSum ctx next sourceType)
    (hstepPreserves : ∀ {next sourceType : CoreTerm},
      CompatibleStep step next → HasTypeSum ctx step sourceType →
        HasTypeSum ctx next sourceType)
    (htargetPreserves : ∀ {next sourceType : CoreTerm},
      CompatibleStep target next → HasTypeSum ctx target sourceType →
        HasTypeSum ctx next sourceType) :
    HasTypeSum ctx targetTerm ty := by
  cases hstep with
  | head hhead =>
      cases hhead with
      | natRecZero =>
          exact (HasTypeSum.natRecZero_root_preserves hctx htyping).2
      | natRecSucc =>
          exact (HasTypeSum.natRecSucc_root_preserves hctx htyping).2
      | natRecNumeralZero =>
          exact (HasTypeSum.natRecNumeralZero_root_preserves hctx htyping).2
      | natRecNumeralSucc =>
          exact (HasTypeSum.natRecNumeralSucc_root_preserves hctx htyping).2
      | natRecTarget htargetStep =>
          obtain ⟨_, _, _, _, htarget, _⟩ := htyping.invert_natRec_general rfl
          exact (HasTypeSum.natRecTarget_step_preserves hctx htyping
            (.head htargetStep) (htargetPreserves (.head htargetStep) htarget)).2
  | natRecMotive hfield =>
      obtain ⟨level, hmotive, _, _, _, _⟩ := htyping.invert_natRec_general rfl
      exact (HasTypeSum.natRecMotive_field_step_preserves hctx htyping hfield
        (hmotivePreserves hfield hmotive)).2
  | natRecBase hfield =>
      obtain ⟨_, _, hbase, _, _, _⟩ := htyping.invert_natRec_general rfl
      exact (HasTypeSum.natRecBase_step_preserves hctx htyping hfield
        (hbasePreserves hfield hbase)).2
  | natRecStep hfield =>
      obtain ⟨_, _, _, hstepType, _, _⟩ := htyping.invert_natRec_general rfl
      exact (HasTypeSum.natRecStep_step_preserves hctx htyping hfield
        (hstepPreserves hfield hstepType)).2
  | natRecTarget hfield =>
      obtain ⟨_, _, _, _, htarget, _⟩ := htyping.invert_natRec_general rfl
      exact (HasTypeSum.natRecTarget_step_preserves hctx htyping hfield
        (htargetPreserves hfield htarget)).2

/-- A compatible reduction in the proof field of `unitRec` preserves typing. -/
theorem HasTypeSum.eqRecProof_step_preserves
    {ctx : List CoreTerm}
    {type left motive proof proof' value equation ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx
      (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep proof proof')
    (hproof' : HasTypeSum ctx proof'
      (.app (.app motive left) (.refl type left))) :
    CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof' value equation) ∧
      HasTypeSum ctx (.eqRec type left motive proof' value equation) ty := by
  obtain ⟨_, _, htype, hleft, hmotive, _, hvalue, hequation, hresult⟩ :=
    htyping.invert_eqRec_general rfl
  have hrec' := HasTypeSum.eqRec htype hleft hmotive hproof' hvalue hequation
  have hresultScoped : ScopedConv ctx.length
      (.app (.app motive value) equation) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.eqRecProof hstep, .convert hrec' hresultScoped⟩

theorem HasTypeSum.eqRecEquation_step_preserves
    {ctx : List CoreTerm}
    {type left motive proof value equation equation' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx
      (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep equation equation')
    (hequation' : HasTypeSum ctx equation' (.eq type left value)) :
    CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation') ∧
      HasTypeSum ctx (.eqRec type left motive proof value equation') ty := by
  obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, _, hresult⟩ :=
    htyping.invert_eqRec_general rfl
  have hrec' := HasTypeSum.eqRec htype hleft hmotive hproof hvalue hequation'
  have hresultConv : Conv (.app (.app motive value) equation') ty :=
    (Conv.app (.app (.refl motive) (.refl value)) hstep.toConv.symm).trans hresult
  have hresultScoped : ScopedConv ctx.length
      (.app (.app motive value) equation') ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.eqRecEquation hstep, .convert hrec' hresultScoped⟩

/-- Changing the value transported by `eqRec` also changes the required
equation type; convert that premise and the resulting dependent result type. -/
theorem HasTypeSum.eqRecValue_step_preserves
    {ctx : List CoreTerm}
    {type left motive proof value value' equation ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx
      (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep value value')
    (hvalue' : HasTypeSum ctx value' type) :
    CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value' equation) ∧
      HasTypeSum ctx (.eqRec type left motive proof value' equation) ty := by
  obtain ⟨level, _, htype, hleft, hmotive, hproof, _, hequation, hresult⟩ :=
    htyping.invert_eqRec_general rfl
  have hequationType : ScopedConv ctx.length (.eq type left value)
      (.eq type left value') := by
    have hequationOld := HasTypeSum.eq htype hleft hvalue'
    exact ⟨Conv.eq (.refl type) (.refl left) hstep.toConv,
      (HasTypeSum.scoped hequation hctx.scoped).2,
      (HasTypeSum.scoped hequationOld hctx.scoped).1⟩
  have hequation' := HasTypeSum.convert hequation hequationType
  have hrec' := HasTypeSum.eqRec htype hleft hmotive hproof hvalue' hequation'
  have hresultConv : Conv (.app (.app motive value') equation) ty :=
    (Conv.app (Conv.app (.refl motive) hstep.toConv.symm) (.refl equation)).trans hresult
  have hresultScoped : ScopedConv ctx.length (.app (.app motive value') equation) ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.eqRecValue hstep, .convert hrec' hresultScoped⟩

/-- A reduction in an `eqRec` motive transports the proof premise and the
dependent result type to the new motive. -/
theorem HasTypeSum.eqRecMotive_step_preserves
    {ctx : List CoreTerm}
    {type left motive motive' proof value equation ty : CoreTerm}
    {motiveLevel : Nat}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx
      (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep motive motive')
    (hmotive' : HasTypeSum ctx motive'
      (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
        (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) :
    CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive' proof value equation) ∧
      HasTypeSum ctx (.eqRec type left motive' proof value equation) ty := by
  obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, hresult⟩ :=
    htyping.invert_eqRec_general rfl
  have hproofType : ScopedConv ctx.length
      (.app (.app motive left) (.refl type left))
      (.app (.app motive' left) (.refl type left)) := by
    refine ⟨Conv.app (Conv.app hstep.toConv (.refl left))
      (.refl (.refl type left)), (HasTypeSum.scoped hproof hctx.scoped).2, ?_⟩
    simp [_root_.MiniKernel.Scoped,
      (HasTypeSum.scoped hleft hctx.scoped).1,
      (HasTypeSum.scoped htype hctx.scoped).1,
      (HasTypeSum.scoped hmotive' hctx.scoped).1]
  have hproof' := HasTypeSum.convert hproof hproofType
  have hrec' := HasTypeSum.eqRec htype hleft hmotive' hproof' hvalue hequation
  have hresultConv : Conv (.app (.app motive' value) equation) ty :=
    (Conv.app (Conv.app hstep.toConv.symm (.refl value)) (.refl equation)).trans hresult
  have hresultScoped : ScopedConv ctx.length (.app (.app motive' value) equation) ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.eqRecMotive hstep, .convert hrec' hresultScoped⟩

/-- Reducing the left index of `eqRec` transports the dependent motive, proof,
and equation premise to the new index. -/
theorem HasTypeSum.eqRecLeft_step_preserves
    {ctx : List CoreTerm}
    {type left left' motive proof value equation ty : CoreTerm}
    {motiveLevel : Nat}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx
      (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep left left')
    (hleft' : HasTypeSum ctx left' type) :
    CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left' motive proof value equation) ∧
      HasTypeSum ctx (.eqRec type left' motive proof value equation) ty := by
  obtain ⟨_, motiveLevel', htype, hleft, hmotive, hproof, hvalue,
    hequation, hresult⟩ := htyping.invert_eqRec_general rfl
  have htypeScope := (HasTypeSum.scoped htype hctx.scoped).1
  have hleft'Scope := (HasTypeSum.scoped hleft' hctx.scoped).1
  have htypeLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 type) := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 type
      (by simpa using htypeScope)
    simpa using h
  have hleftLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 left') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 left'
      (by simpa using hleft'Scope)
    simpa using h
  let motiveType' : CoreTerm := .pi type
      (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
        (_root_.MiniKernel.liftBy 1 0 left') (.var 0)) (.sort motiveLevel'))
  have hmotiveTypeConv : ScopedConv ctx.length
      (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
        (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel')))
      motiveType' := by
    refine ⟨Conv.pi (.refl type) (Conv.pi
      (Conv.eq (.refl (_root_.MiniKernel.liftBy 1 0 type))
        (hstep.toConv.liftBy 1 0) (.refl (.var 0))) (.refl (.sort motiveLevel'))),
      (HasTypeSum.scoped hmotive hctx.scoped).2, ?_⟩
    simp [motiveType', _root_.MiniKernel.Scoped, htypeScope,
      htypeLiftScope, hleftLiftScope]
  have hmotive' := HasTypeSum.convert hmotive hmotiveTypeConv
  have hproofType : ScopedConv ctx.length
      (.app (.app motive left) (.refl type left))
      (.app (.app motive left') (.refl type left')) := by
    refine ⟨Conv.app (Conv.app (.refl motive) hstep.toConv)
      (Conv.reflTerm (.refl type) hstep.toConv),
      (HasTypeSum.scoped hproof hctx.scoped).2, ?_⟩
    simp [_root_.MiniKernel.Scoped,
      (HasTypeSum.scoped hmotive' hctx.scoped).1,
      (HasTypeSum.scoped hleft' hctx.scoped).1,
      (HasTypeSum.scoped htype hctx.scoped).1]
  have hproof' := HasTypeSum.convert hproof hproofType
  have hequationType : ScopedConv ctx.length (.eq type left value)
      (.eq type left' value) := by
    have hequationNew := HasTypeSum.eq htype hleft' hvalue
    exact ⟨Conv.eq (.refl type) hstep.toConv (.refl value),
      (HasTypeSum.scoped hequation hctx.scoped).2,
      (HasTypeSum.scoped hequationNew hctx.scoped).1⟩
  have hequation' := HasTypeSum.convert hequation hequationType
  have hrec' := HasTypeSum.eqRec htype hleft' hmotive' hproof' hvalue hequation'
  have hresultScoped : ScopedConv ctx.length
      (.app (.app motive value) equation) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.eqRecLeft hstep, .convert hrec' hresultScoped⟩

/-- A reduction in the carrier of `eqRec` transports the indexed motive,
value, proof, and equation premises to the new carrier. -/
theorem HasTypeSum.eqRecType_step_preserves
    {ctx : List CoreTerm}
    {type type' left motive proof value equation ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx
      (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep type type')
    (htypeNext : ∀ {level}, HasTypeSum ctx type (.sort level) →
      HasTypeSum ctx type' (.sort level)) :
    CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type' left motive proof value equation) ∧
      HasTypeSum ctx (.eqRec type' left motive proof value equation) ty := by
  obtain ⟨level, motiveLevel', htype, hleft, hmotive, hproof, hvalue,
    hequation, hresult⟩ := htyping.invert_eqRec_general rfl
  have htype' := htypeNext htype
  have htypeConv : ScopedConv ctx.length type type' := by
    exact ⟨hstep.toConv, (HasTypeSum.scoped htype hctx.scoped).1,
      (HasTypeSum.scoped htype' hctx.scoped).1⟩
  have hleft' := HasTypeSum.convert hleft htypeConv
  have hvalue' := HasTypeSum.convert hvalue htypeConv
  have htypeLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 type') := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 type'
      (HasTypeSum.scoped htype' hctx.scoped).1
    simpa using h
  have hleftLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 left) := by
    have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 left
      (HasTypeSum.scoped hleft' hctx.scoped).1
    simpa using h
  let motiveType' : CoreTerm := .pi type'
      (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type')
        (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel'))
  have hmotiveTypeConv : ScopedConv ctx.length
      (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
        (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel')))
      motiveType' := by
    have hconv : Conv
        (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel')))
        motiveType' := by
      apply Conv.pi
      · exact hstep.toConv
      · apply Conv.pi
        · exact Conv.eq (hstep.toConv.liftBy 1 0)
            (.refl (_root_.MiniKernel.liftBy 1 0 left)) (.refl (.var 0))
        · exact .refl _
    refine ⟨hconv, (HasTypeSum.scoped hmotive hctx.scoped).2, ?_⟩
    simp [motiveType', _root_.MiniKernel.Scoped,
      (HasTypeSum.scoped htype' hctx.scoped).1,
      htypeLiftScope, hleftLiftScope]
  have hmotive' := HasTypeSum.convert hmotive hmotiveTypeConv
  have hproofType : ScopedConv ctx.length
      (.app (.app motive left) (.refl type left))
      (.app (.app motive left) (.refl type' left)) := by
    refine ⟨Conv.app (Conv.app (.refl motive) (.refl left))
      (Conv.reflTerm hstep.toConv (.refl left)),
      (HasTypeSum.scoped hproof hctx.scoped).2, ?_⟩
    simp [_root_.MiniKernel.Scoped,
      (HasTypeSum.scoped hmotive' hctx.scoped).1,
      (HasTypeSum.scoped hleft' hctx.scoped).1,
      (HasTypeSum.scoped htype' hctx.scoped).1]
  have hproof' := HasTypeSum.convert hproof hproofType
  have hequationType : ScopedConv ctx.length (.eq type left value)
      (.eq type' left value) := by
    have hequationNew := HasTypeSum.eq htype' hleft' hvalue'
    exact ⟨Conv.eq hstep.toConv (.refl left) (.refl value),
      (HasTypeSum.scoped hequation hctx.scoped).2,
      (HasTypeSum.scoped hequationNew hctx.scoped).1⟩
  have hequation' := HasTypeSum.convert hequation hequationType
  have hrec' := HasTypeSum.eqRec htype' hleft' hmotive' hproof' hvalue' hequation'
  have hresultScoped : ScopedConv ctx.length
      (.app (.app motive value) equation) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.eqRecType hstep, .convert hrec' hresultScoped⟩

/-- The reflexive equation computation of `eqRec` preserves the eliminator's
dependent result type, even when the equation's reflexivity annotation is
convertible rather than syntactically identical. -/
theorem HasTypeSum.eqRecRefl_root_preserves
    {ctx : List CoreTerm} {type left motive proof value reflType reflValue ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx
      (.eqRec type left motive proof value (.refl reflType reflValue)) ty) :
    CompatibleStep
      (.eqRec type left motive proof value (.refl reflType reflValue)) proof ∧
      HasTypeSum ctx proof ty := by
  obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, hresult⟩ :=
    htyping.invert_eqRec_general rfl
  obtain ⟨_, _, _, hequationResult⟩ :=
    hequation.invert_refl_general rfl
  obtain ⟨hcarrierConv, hleftConv, hvalueConv⟩ :=
    Conv.eq_components hequationResult
  have hleftValueConv : Conv left value := hleftConv.symm.trans hvalueConv
  have hproofTypeConv : Conv
      (.app (.app motive left) (.refl type left))
      (.app (.app motive value) (.refl reflType reflValue)) := by
    exact Conv.app (Conv.app (.refl motive) hleftValueConv)
      (Conv.reflTerm hcarrierConv.symm hleftConv.symm)
  have hresultConv : Conv (.app (.app motive left) (.refl type left)) ty :=
    hproofTypeConv.trans hresult
  have hresultScoped : ScopedConv ctx.length
      (.app (.app motive left) (.refl type left)) ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hproof hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.head (.eqRecRefl type left motive proof value reflType reflValue),
    .convert hproof hresultScoped⟩

/-- Assemble preservation for every compatible step from `eqRec`, including
its reflexivity computation. -/
theorem HasTypeSum.eqRec_compatibleStep_preserves
    {ctx : List CoreTerm}
    {type left motive proof value equation target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.eqRec type left motive proof value equation) ty)
    (hstep : CompatibleStep (.eqRec type left motive proof value equation) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨_, motiveLevel, htype, hleft, hmotive, hproof, hvalue,
    hequation, _⟩ := htyping.invert_eqRec_general rfl
  cases hstep with
  | head hhead =>
      cases hhead with
      | eqRecTarget hequationStep =>
          exact (HasTypeSum.eqRecEquation_step_preserves hctx htyping
            (.head hequationStep)
            (hpreserves hctx hequation (.head hequationStep))).2
      | eqRecRefl _ _ _ _ _ reflType reflValue =>
          exact (HasTypeSum.eqRecRefl_root_preserves hctx htyping).2
      | _ => cases htyping
  | eqRecType htypeStep =>
      exact (HasTypeSum.eqRecType_step_preserves hctx htyping htypeStep
        (fun htype => hpreserves hctx htype htypeStep)).2
  | eqRecLeft hleftStep =>
      exact (HasTypeSum.eqRecLeft_step_preserves (motiveLevel := motiveLevel)
        hctx htyping hleftStep
        (hpreserves hctx hleft hleftStep)).2
  | eqRecMotive hmotiveStep =>
      exact (HasTypeSum.eqRecMotive_step_preserves hctx htyping hmotiveStep
        (hpreserves hctx hmotive hmotiveStep)).2
  | eqRecProof hproofStep =>
      exact (HasTypeSum.eqRecProof_step_preserves hctx htyping hproofStep
        (hpreserves hctx hproof hproofStep)).2
  | eqRecValue hvalueStep =>
      exact (HasTypeSum.eqRecValue_step_preserves hctx htyping hvalueStep
        (hpreserves hctx hvalue hvalueStep)).2
  | eqRecEquation hequationStep =>
      exact (HasTypeSum.eqRecEquation_step_preserves hctx htyping hequationStep
        (hpreserves hctx hequation hequationStep)).2

theorem HasTypeSum.unitRecProof_step_preserves
    {ctx : List CoreTerm} {motive proof proof' target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.unitRec motive proof target) ty)
    (hstep : CompatibleStep proof proof')
    (hproof' : HasTypeSum ctx proof' (.app motive .star)) :
    CompatibleStep (.unitRec motive proof target)
        (.unitRec motive proof' target) ∧
      HasTypeSum ctx (.unitRec motive proof' target) ty := by
  obtain ⟨_, hmotive, _, htarget, hresult⟩ :=
    htyping.invert_unitRec_general rfl
  have hrec' := HasTypeSum.unitRec hmotive hproof' htarget
  have hresultScoped : ScopedConv ctx.length (.app motive target) ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.unitRecProof hstep, .convert hrec' hresultScoped⟩

/-- A compatible reduction in the target of `unitRec` preserves typing. -/
theorem HasTypeSum.unitRecTarget_step_preserves
    {ctx : List CoreTerm} {motive proof target target' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.unitRec motive proof target) ty)
    (hstep : CompatibleStep target target')
    (htarget' : HasTypeSum ctx target' .unit) :
    CompatibleStep (.unitRec motive proof target)
        (.unitRec motive proof target') ∧
      HasTypeSum ctx (.unitRec motive proof target') ty := by
  obtain ⟨_, hmotive, hproof, _, hresult⟩ :=
    htyping.invert_unitRec_general rfl
  have hrec' := HasTypeSum.unitRec hmotive hproof htarget'
  have hresultConv : Conv (.app motive target') ty :=
    (Conv.app (.refl motive) hstep.toConv.symm).trans hresult
  have hresultScoped : ScopedConv ctx.length (.app motive target') ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.unitRecValue hstep, .convert hrec' hresultScoped⟩

/-- A compatible reduction in the motive field of `unitRec` transports the
base proof along the new motive and preserves the original result type. -/
theorem HasTypeSum.unitRecMotive_step_preserves
    {ctx : List CoreTerm} {motive motive' proof target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.unitRec motive proof target) ty)
    (hstep : CompatibleStep motive motive')
    (hmotiveNext : ∀ {level},
      HasTypeSum ctx motive (.pi .unit (.sort level)) →
      HasTypeSum ctx motive' (.pi .unit (.sort level))) :
    CompatibleStep (.unitRec motive proof target)
        (.unitRec motive' proof target) ∧
      HasTypeSum ctx (.unitRec motive' proof target) ty := by
  obtain ⟨level, hmotive, hproof, htarget, hresult⟩ :=
    htyping.invert_unitRec_general rfl
  have hmotive' := hmotiveNext hmotive
  have hproofType : ScopedConv ctx.length (.app motive .star)
      (.app motive' .star) := by
    exact ⟨Conv.app hstep.toConv (.refl _),
      (HasTypeSum.scoped hproof hctx.scoped).2,
      (HasTypeSum.scoped
        (HasTypeSum.app hmotive' (.base (.star ctx))) hctx.scoped).1⟩
  have hproof' := HasTypeSum.convert hproof hproofType
  have hrec' := HasTypeSum.unitRec hmotive' hproof' htarget
  have hresultConv : Conv (.app motive' target) ty :=
    (Conv.app hstep.toConv.symm (.refl target)).trans hresult
  have hresultScoped : ScopedConv ctx.length (.app motive' target) ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.unitRecMotive hstep, .convert hrec' hresultScoped⟩

/-- Assemble preservation for arbitrary compatible steps in a `unitRec`,
including its `star` computation. -/
theorem HasTypeSum.unitRec_compatibleStep_preserves
    {ctx : List CoreTerm} {motive proof value target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.unitRec motive proof value) ty)
    (hstep : CompatibleStep (.unitRec motive proof value) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨_, hmotive, hproof, hvalue, hresult⟩ :=
    htyping.invert_unitRec_general rfl
  rcases CompatibleStep.unitRec_components hstep with
    ⟨motive', htarget, hmotiveStep⟩ |
    ⟨proof', htarget, hproofStep⟩ |
    ⟨value', htarget, hvalueStep⟩ |
    ⟨hstar, htarget⟩
  · cases htarget
    exact (HasTypeSum.unitRecMotive_step_preserves hctx htyping hmotiveStep
      (fun hmotive => hpreserves hctx hmotive hmotiveStep)).2
  · cases htarget
    exact (HasTypeSum.unitRecProof_step_preserves hctx htyping hproofStep
      (hpreserves hctx hproof hproofStep)).2
  · cases htarget
    exact (HasTypeSum.unitRecTarget_step_preserves hctx htyping hvalueStep
      (hpreserves hctx hvalue hvalueStep)).2
  · cases hstar
    cases htarget
    have hresultScoped : ScopedConv ctx.length (.app motive .star) ty := by
      exact ⟨hresult, (HasTypeSum.scoped hproof hctx.scoped).2,
        (HasTypeSum.scoped htyping hctx.scoped).2⟩
    exact .convert hproof hresultScoped

/-- A compatible reduction in an `emptyRec` proof field preserves typing. -/
theorem HasTypeSum.emptyRecProof_step_preserves
    {ctx : List CoreTerm} {motive proof proof' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.emptyRec motive proof) ty)
    (hstep : CompatibleStep proof proof')
    (hproof' : HasTypeSum ctx proof' .empty) :
    CompatibleStep (.emptyRec motive proof) (.emptyRec motive proof') ∧
      HasTypeSum ctx (.emptyRec motive proof') ty := by
  obtain ⟨_, hmotive, _, hresult⟩ :=
    htyping.invert_emptyRec_general rfl
  have hrec' := HasTypeSum.emptyRec hmotive hproof'
  have hresultScoped : ScopedConv ctx.length motive ty := by
    exact ⟨hresult, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.emptyRecProof hstep, .convert hrec' hresultScoped⟩

/-- A compatible reduction in an `emptyRec` motive preserves typing. -/
theorem HasTypeSum.emptyRecMotive_step_preserves
    {ctx : List CoreTerm} {motive motive' proof ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.emptyRec motive proof) ty)
    (hstep : CompatibleStep motive motive')
    (hmotiveNext : ∀ {level}, HasTypeSum ctx motive (.sort level) →
      HasTypeSum ctx motive' (.sort level)) :
    CompatibleStep (.emptyRec motive proof) (.emptyRec motive' proof) ∧
      HasTypeSum ctx (.emptyRec motive' proof) ty := by
  obtain ⟨level, hmotive, hproof, hresult⟩ :=
    htyping.invert_emptyRec_general rfl
  have hmotive' := hmotiveNext hmotive
  have hrec' := HasTypeSum.emptyRec hmotive' hproof
  have hresultConv : Conv motive' ty := hstep.toConv.symm.trans hresult
  have hresultScoped : ScopedConv ctx.length motive' ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrec' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.emptyRecMotive hstep, .convert hrec' hresultScoped⟩

/-- Assemble preservation for arbitrary compatible reductions in `emptyRec`'s
motive or impossible proof. -/
theorem HasTypeSum.emptyRec_compatibleStep_preserves
    {ctx : List CoreTerm} {motive proof target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.emptyRec motive proof) ty)
    (hstep : CompatibleStep (.emptyRec motive proof) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨_, hmotive, hproof, hresult⟩ :=
    htyping.invert_emptyRec_general rfl
  rcases CompatibleStep.emptyRec_components hstep with
    ⟨motive', htarget, hmotiveStep⟩ | ⟨proof', htarget, hproofStep⟩
  · cases htarget
    exact (HasTypeSum.emptyRecMotive_step_preserves hctx htyping hmotiveStep
      (fun hmotive => hpreserves hctx hmotive hmotiveStep)).2
  · cases htarget
    exact (HasTypeSum.emptyRecProof_step_preserves hctx htyping hproofStep
      (hpreserves hctx hproof hproofStep)).2

/-- A variable before an inserted declaration keeps its index; its lookup
type is lifted over the new declaration. -/
theorem HasTypeSum.insertedEarlierVariable_typed
    {ctx : List CoreTerm} {cutoff index : Nat} {fresh ty : CoreTerm}
    (hcut : cutoff ≤ ctx.length) (hbefore : index < cutoff)
    (hvariable : HasType ctx (.var index) ty) :
    HasTypeSum (insertContextAt cutoff fresh ctx) (.var index)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  exact .base (.exact
    (_root_.MiniKernel.DependentPi.insertedEarlierVariable_typed hcut hbefore hvariable))

/-- A variable after an inserted declaration shifts by one. -/
theorem HasTypeSum.insertedLaterVariable_typed
    {ctx : List CoreTerm} {cutoff index : Nat} {fresh ty : CoreTerm}
    (hctx : ContextOKSum ctx) (hcut : cutoff ≤ ctx.length)
    (hafter : cutoff ≤ index)
    (hvariable : HasType ctx (.var index) ty) :
    HasTypeSum (insertContextAt cutoff fresh ctx) (.var (index + 1))
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  exact .base (.exact
    (_root_.MiniKernel.DependentPi.insertedLaterVariable_typed
      (ContextOKSum.scoped hctx) hcut hafter hvariable))

/-- Base-fragment derivations can be weakened through the established
conversion-closed context API when the inserted context remains in that
fragment. This does not cover contexts containing Sum-typed declarations. -/
theorem HasTypeSum.weaken_base_convContext
    {ctx : List CoreTerm} {term ty fresh : CoreTerm} {cutoff : Nat}
    (hctx : ContextOKConv ctx) (hcut : cutoff ≤ ctx.length)
    (htarget : ContextOKConv (insertContextAt cutoff fresh ctx))
    (h : HasTypeConv ctx term ty) :
    HasTypeSum (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  exact .base (h.weaken_insert_convContext hctx hcut htarget)

theorem HasTypeConv.weaken_insert_sumContext {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    {cutoff : Nat} (hctx : ContextOKSum ctx) (hcut : cutoff ≤ ctx.length)
    (htarget : ContextOKSum (insertContextAt cutoff fresh ctx))
    (h : HasTypeConv ctx term ty) :
    HasTypeConv (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  induction h generalizing cutoff fresh with
  | exact h => exact .exact (_root_.MiniKernel.DependentPi.weaken_insert_scoped
      (ContextOKSum.scoped hctx) hcut (ContextOKSum.scoped htarget) h)
  | @convert sourceCtx sourceTerm sourceType targetType hbase hconv ih =>
      have hbase' := ih hctx hcut htarget
      exact .convert hbase' (by
        simpa [length_insertContextAt sourceCtx cutoff fresh hcut] using
          hconv.liftBy (amount := 1) (cutoff := cutoff) hcut)
  | @pi sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKSum (domain :: sourceCtx) := .extend hctx (.base hdomain)
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextOKSum (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget (.base hdomain')
      have hcodomain' := ihcodomain hbodyCtx hbodyCut hbodyTarget
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.pi hdomain' hcodomain'
  | @sigma sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKSum (domain :: sourceCtx) := .extend hctx (.base hdomain)
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextOKSum (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget (.base hdomain')
      have hcodomain' := ihcodomain hbodyCtx hbodyCut hbodyTarget
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.sigma hdomain' hcodomain'
  | @lam sourceCtx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKSum (domain :: sourceCtx) := .extend hctx (.base hdomain)
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextOKSum (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget (.base hdomain')
      have hbody' := ihbody hbodyCtx hbodyCut hbodyTarget
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.lam hdomain' hbody'
  | @app sourceCtx domain codomain fn arg hfn harg ihfn iharg =>
      have hfnTarget := ihfn hctx hcut htarget
      have hargTarget := iharg hctx hcut htarget
      have hfnTarget' : HasTypeConv (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff fn)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        simpa [_root_.MiniKernel.liftBy] using hfnTarget
      have happTarget := HasTypeConv.app hfnTarget' hargTarget
      change HasTypeConv (insertContextAt cutoff fresh sourceCtx)
        (_root_.MiniKernel.liftBy 1 cutoff (.app fn arg))
        (_root_.MiniKernel.liftBy 1 cutoff (_root_.MiniKernel.substTop arg codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact happTarget
  | @pair sourceCtx domain codomain first second i j hd hc hf hs ihd ihc ihf ihs =>
      have hd' := ihd hctx hcut htarget
      have hbodyCtx : ContextOKSum (domain :: sourceCtx) := .extend hctx (.base hd)
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextOKSum (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget (.base hd')
      have hc' := ihc hbodyCtx hbodyCut hbodyTarget
      have hf' := ihf hctx hcut htarget
      have hs' := ihs hctx hcut htarget
      have hs'' : HasTypeConv (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.substTop (_root_.MiniKernel.liftBy 1 cutoff first)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        change HasTypeConv (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.liftBy 1 cutoff (_root_.MiniKernel.substTop first codomain)) at hs'
        rw [_root_.MiniKernel.liftBy_substTop] at hs'
        exact hs'
      exact HasTypeConv.pair hd' hc' hf' hs''
  | @fst sourceCtx pair domain codomain hp ihp =>
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.fst (ihp hctx hcut htarget)
  | @snd sourceCtx pair domain codomain hp ihp =>
      have hp' := ihp hctx hcut htarget
      have hsnd := HasTypeConv.snd hp'
      change HasTypeConv (insertContextAt cutoff fresh sourceCtx)
        (_root_.MiniKernel.liftBy 1 cutoff (.snd pair))
        (_root_.MiniKernel.liftBy 1 cutoff (_root_.MiniKernel.substTop (.fst pair) codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact hsnd
  | @succ sourceCtx number hn ih =>
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.succ (ih hctx hcut htarget)
  | @natRec sourceCtx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm hctx hcut htarget
      have hz' := ihz hctx hcut htarget
      have hs' := ihs hctx hcut htarget
      have hn' := ihn hctx hcut htarget
      have hs'' : HasTypeConv (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasTypeConv (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi .natTy
              (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
                (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) at hs'''
        simp only [_root_.MiniKernel.liftBy] at hs'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff motive (Nat.zero_le _)] at hs'''
        rw [← _root_.MiniKernel.liftBy_commute 2 1 0 cutoff motive (Nat.zero_le _)] at hs'''
        exact hs'''
      exact HasTypeConv.natRec hm' hz' hs'' hn'
  | empty _ => exact .empty _
  | emptyRec hm hp ihm ihp => exact .emptyRec (ihm hctx hcut htarget) (ihp hctx hcut htarget)
  | unit _ => exact .unit _
  | star _ => exact .star _
  | @unitRec ctx motive proof target level hm hp hu ihm ihp ihu =>
      have hm' := ihm hctx hcut htarget
      have hp' := ihp hctx hcut htarget
      have hu' := ihu hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.unitRec hm' hp' hu'

  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.liftBy] using
        HasTypeConv.eq (ihtype hctx hcut htarget) (ihleft hctx hcut htarget)
          (ihright hctx hcut htarget)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.liftBy] using
        HasTypeConv.refl (ihtype hctx hcut htarget) (ihvalue hctx hcut htarget)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype hctx hcut htarget
      have hleft' := ihleft hctx hcut htarget
      have hmotive' := ihmotive hctx hcut htarget
      have hproof' := ihproof hctx hcut htarget
      have hvalue' := ihvalue hctx hcut htarget
      have hequation' := ihequation hctx hcut htarget
      have hmotive'' : HasTypeConv (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff type))
              (_root_.MiniKernel.liftBy 1 0 (_root_.MiniKernel.liftBy 1 cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasTypeConv (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
              (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hmotive'''
        simp only [_root_.MiniKernel.liftBy] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff type (Nat.zero_le _)] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff left (Nat.zero_le _)] at hmotive'''
        exact hmotive'''
      simpa [_root_.MiniKernel.liftBy] using
        HasTypeConv.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'




theorem HasTypeSum.weaken_insert {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    {cutoff : Nat} (hctx : ContextOKSum ctx) (hcut : cutoff ≤ ctx.length)
    (htarget : ContextOKSum (insertContextAt cutoff fresh ctx))
    (h : HasTypeSum ctx term ty) :
    HasTypeSum (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  induction h generalizing cutoff fresh with
  | base hb => exact .base (hb.weaken_insert_sumContext hctx hcut htarget)
  | @convert _ _ _ _ hs hc ih =>
      exact .convert (ih hctx hcut htarget) (by
        simpa [length_insertContextAt _ cutoff fresh hcut] using
          hc.liftBy (amount := 1) (cutoff := cutoff) hcut)
  | @pi sourceCtx domain codomain i j hd hb ihd ihb =>
      have hd' := ihd hctx hcut htarget
      have hctx' : ContextOKSum (domain :: sourceCtx) := .extend hctx hd
      have hcut' : cutoff + 1 ≤ (domain :: sourceCtx).length := by simp; omega
      have ht' : ContextOKSum (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hd'
      simpa [_root_.MiniKernel.liftBy] using HasTypeSum.pi hd' (ihb hctx' hcut' ht')
  | @sigma sourceCtx domain codomain i j hd hb ihd ihb =>
      have hd' := ihd hctx hcut htarget
      have hctx' : ContextOKSum (domain :: sourceCtx) := .extend hctx hd
      have hcut' : cutoff + 1 ≤ (domain :: sourceCtx).length := by simp; omega
      have ht' : ContextOKSum (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hd'
      simpa [_root_.MiniKernel.liftBy] using HasTypeSum.sigma hd' (ihb hctx' hcut' ht')
  | @pair sourceCtx domain codomain first second i j hd hc hf hs ihd ihc ihf ihs =>
      have hd' := ihd hctx hcut htarget
      have hbodyCtx : ContextOKSum (domain :: sourceCtx) := .extend hctx hd
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextOKSum (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hd'
      have hc' := ihc hbodyCtx hbodyCut hbodyTarget
      have hf' := ihf hctx hcut htarget
      have hs' := ihs hctx hcut htarget
      have hs'' : HasTypeSum (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.substTop (_root_.MiniKernel.liftBy 1 cutoff first)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        change HasTypeSum (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.liftBy 1 cutoff (_root_.MiniKernel.substTop first codomain)) at hs'
        rw [_root_.MiniKernel.liftBy_substTop] at hs'
        exact hs'
      exact HasTypeSum.pair hd' hc' hf' hs''
  | @fst sourceCtx pair domain codomain hp ihp =>
      simpa [_root_.MiniKernel.liftBy] using HasTypeSum.fst (ihp hctx hcut htarget)
  | @snd sourceCtx pair domain codomain hp ihp =>
      have hp' := ihp hctx hcut htarget
      have hsnd := HasTypeSum.snd hp'
      change HasTypeSum (insertContextAt cutoff fresh sourceCtx)
        (_root_.MiniKernel.liftBy 1 cutoff (.snd pair))
        (_root_.MiniKernel.liftBy 1 cutoff (_root_.MiniKernel.substTop (.fst pair) codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact hsnd
  | succ hn ihn =>
      simpa [_root_.MiniKernel.liftBy] using HasTypeSum.succ (ihn hctx hcut htarget)
  | @natRec sourceCtx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm hctx hcut htarget
      have hz' := ihz hctx hcut htarget
      have hs' := ihs hctx hcut htarget
      have hn' := ihn hctx hcut htarget
      have hs'' : HasTypeSum (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasTypeSum (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi .natTy
              (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
                (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) at hs'''
        simp only [_root_.MiniKernel.liftBy] at hs'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff motive (Nat.zero_le _)] at hs'''
        rw [← _root_.MiniKernel.liftBy_commute 2 1 0 cutoff motive (Nat.zero_le _)] at hs'''
        exact hs'''
      exact HasTypeSum.natRec hm' hz' hs'' hn'
  | empty _ => exact .empty _
  | emptyRec hm hp ihm ihp =>
      exact .emptyRec (ihm hctx hcut htarget) (ihp hctx hcut htarget)
  | unit _ => exact .unit _
  | star _ => exact .star _
  | unitRec hm hp ht ihm ihp iht =>
      exact .unitRec (ihm hctx hcut htarget) (ihp hctx hcut htarget)
        (iht hctx hcut htarget)
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.liftBy] using
        HasTypeSum.eq (ihtype hctx hcut htarget) (ihleft hctx hcut htarget)
          (ihright hctx hcut htarget)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.liftBy] using
        HasTypeSum.refl (ihtype hctx hcut htarget) (ihvalue hctx hcut htarget)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype hctx hcut htarget
      have hleft' := ihleft hctx hcut htarget
      have hmotive' := ihmotive hctx hcut htarget
      have hproof' := ihproof hctx hcut htarget
      have hvalue' := ihvalue hctx hcut htarget
      have hequation' := ihequation hctx hcut htarget
      have hmotive'' : HasTypeSum (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff type))
              (_root_.MiniKernel.liftBy 1 0 (_root_.MiniKernel.liftBy 1 cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasTypeSum (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
              (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hmotive'''
        simp only [_root_.MiniKernel.liftBy] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff type (Nat.zero_le _)] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff left (Nat.zero_le _)] at hmotive'''
        exact hmotive'''
      simpa [_root_.MiniKernel.liftBy] using
        HasTypeSum.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'
  | @lam sourceCtx domain body codomain i hd hb ihd ihb =>
      have hd' := ihd hctx hcut htarget
      have hctx' : ContextOKSum (domain :: sourceCtx) := .extend hctx hd
      have hcut' : cutoff + 1 ≤ (domain :: sourceCtx).length := by simp; omega
      have ht' : ContextOKSum (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hd'
      simpa [_root_.MiniKernel.liftBy] using HasTypeSum.lam hd' (ihb hctx' hcut' ht')
  | @app sourceCtx domain codomain fn arg hf ha ihf iha =>
      have hf' := ihf hctx hcut htarget
      have ha' := iha hctx hcut htarget
      have hf'' : HasTypeSum (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff fn)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        simpa [_root_.MiniKernel.liftBy] using hf'
      have happ := HasTypeSum.app hf'' ha'
      change HasTypeSum (insertContextAt cutoff fresh sourceCtx) _ (_root_.MiniKernel.liftBy 1 cutoff
        (_root_.MiniKernel.substTop arg codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact happ
  | @sum sourceCtx left right i j hl hr ihl ihr =>
      simpa [_root_.MiniKernel.liftBy] using HasTypeSum.sum
        (ihl hctx hcut htarget) (ihr hctx hcut htarget)
  | @inl sourceCtx left right value i j hl hr hv ihl ihr ihv =>
      simpa [_root_.MiniKernel.liftBy] using HasTypeSum.inl
        (ihl hctx hcut htarget) (ihr hctx hcut htarget) (ihv hctx hcut htarget)
  | @inr sourceCtx left right value i j hl hr hv ihl ihr ihv =>
      simpa [_root_.MiniKernel.liftBy] using HasTypeSum.inr
        (ihl hctx hcut htarget) (ihr hctx hcut htarget) (ihv hctx hcut htarget)
  | @sumRec sourceCtx left right motive lc rc target li ri mi hl hr hm hlc hrc ht
      ihl ihr ihm ihlc ihrc iht =>
      have hl' := ihl hctx hcut htarget
      have hr' := ihr hctx hcut htarget
      have hm' := ihm hctx hcut htarget
      have ht' := iht hctx hcut htarget
      have hlc' : HasTypeSum (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff lc)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff left)
            (.app (_root_.MiniKernel.liftBy 1 0
              (_root_.MiniKernel.liftBy 1 cutoff motive))
              (.inl (_root_.MiniKernel.liftBy 1 0
                (.sum (_root_.MiniKernel.liftBy 1 cutoff left)
                  (_root_.MiniKernel.liftBy 1 cutoff right))) (.var 0)))) := by
        have hx := ihlc hctx hcut htarget
        change HasTypeSum (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff lc)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
              (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0))))) at hx
        simpa [_root_.MiniKernel.liftBy, _root_.MiniKernel.liftBy_commute] using hx
      have hrc' : HasTypeSum (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff rc)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff right)
            (.app (_root_.MiniKernel.liftBy 1 0
              (_root_.MiniKernel.liftBy 1 cutoff motive))
              (.inr (_root_.MiniKernel.liftBy 1 0
                (.sum (_root_.MiniKernel.liftBy 1 cutoff left)
                  (_root_.MiniKernel.liftBy 1 cutoff right))) (.var 0)))) := by
        have hx := ihrc hctx hcut htarget
        change HasTypeSum (insertContextAt cutoff fresh sourceCtx)
          (_root_.MiniKernel.liftBy 1 cutoff rc)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
              (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0))))) at hx
        simpa [_root_.MiniKernel.liftBy, _root_.MiniKernel.liftBy_commute] using hx
      simpa [_root_.MiniKernel.liftBy] using
        HasTypeSum.sumRec hl' hr' hm' hlc' hrc' ht'

/-- Substitution for an exact variable occurrence remains valid when the target
context contains Sum declarations. The general derivation theorem is the next
substitution gate. -/
theorem ContextSubstitution.substAt_variable_preserves_typing_sum
    {replacement fresh : CoreTerm} {cutoff index : Nat}
    {source target : List CoreTerm} {ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKSum target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasType target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hvariable : HasType source (.var index) ty) :
    HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff (.var index))
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  exact .base (.exact (h.substAt_variable_preserves_typing
    (ContextOKSum.scoped htarget) hfresh hreplacement hvariable))

/-- A variable occurrence can be replaced by any term typed in the Sum
judgment, even when the remaining target context contains Sum declarations. -/
theorem ContextSubstitution.substAt_variable_preserves_typing_sumReplacement
    {replacement fresh : CoreTerm} {cutoff index : Nat}
    {source target : List CoreTerm} {ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKSum target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeSum target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hvariable : HasType source (.var index) ty) :
    HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff (.var index))
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  cases hvariable with
  | var hlookup =>
      by_cases hbefore : index < cutoff
      · have hmap := h.lookupType_before hbefore
        rw [hlookup] at hmap
        simp at hmap
        exact .base (.exact (by
          simpa [_root_.MiniKernel.substAt, hbefore] using (HasType.var hmap.symm)))
      · by_cases hat : index = cutoff
        · have hmap := h.lookupType_at hfresh
          rw [hat] at hlookup
          rw [hlookup] at hmap
          simp at hmap
          simpa [_root_.MiniKernel.substAt, hat, hmap] using hreplacement
        · have hafter : cutoff < index := by omega
          cases index with
          | zero => omega
          | succ prior =>
              have hcutPrior : cutoff ≤ prior := by omega
              cases hhome : lookupHome source (prior + 1) with
              | none => simp [lookupType, hhome] at hlookup
              | some home =>
                  simp [lookupType, hhome] at hlookup
                  subst ty
                  have hmap := h.lookupType_after (ContextOKSum.scoped htarget)
                    hcutPrior hhome
                  rw [lookupType, hhome] at hmap
                  simp only [Option.map_some] at hmap
                  have hnot : ¬ prior + 1 < cutoff := by omega
                  have hne : prior + 1 ≠ cutoff := by omega
                  exact .base (.exact (by
                    simpa [_root_.MiniKernel.substAt, hnot, hne] using
                      (HasType.var hmap.symm)))

/-- Substitution into the exact core typing rules accepts replacements typed
by the Sum judgment. This is the exact-derivation replay layer for the next
conversion-closed substitution theorem. -/
theorem ContextSubstitution.subst_preserves_typing_exact_sumReplacement
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKSum target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeSum target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasType source term ty) :
    HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | sort _ level => exact .base (.exact (.sort target level))
  | @var _ index ty hlookup =>
      exact h.substAt_variable_preserves_typing_sumReplacement
        htarget hfresh hreplacement (.var hlookup)
  | @pi sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.pi hdomain' hcodomain'
  | @sigma sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.sigma hdomain' hcodomain'
  | @lam sourceCtx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.lam hdomain' hbody'
  | @app sourceCtx domain codomain fn arg hfn harg ihfn iharg =>
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasTypeSum.app hfn' harg'
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substTop arg codomain) =
          _root_.MiniKernel.substTop (_root_.MiniKernel.substAt replacement cutoff arg)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa [_root_.MiniKernel.substTop] using hfusion
      change HasTypeSum target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff (_root_.MiniKernel.substTop arg codomain))
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | @pair sourceCtx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      have hfirst' := ihfirst h htarget hfresh hreplacement
      have hsecond' := ihsecond h htarget hfresh hreplacement
      have hsecond'' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substAt replacement cutoff (_root_.MiniKernel.substTop first codomain))
          at hsecond'
        have hfusion := _root_.MiniKernel.substAt_substAt_fusion
          replacement first cutoff 0 codomain
        have hfusion' : _root_.MiniKernel.substAt replacement cutoff
              (_root_.MiniKernel.substTop first codomain) =
            _root_.MiniKernel.substTop (_root_.MiniKernel.substAt replacement cutoff first)
              (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
          simpa [_root_.MiniKernel.substTop] using hfusion
        rw [hfusion'] at hsecond'
        exact hsecond'
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst _ _ _ _ hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.fst (ihpair h htarget hfresh hreplacement)
  | @snd _ pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasTypeSum.snd hpair'
      change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substTop (.fst pair) codomain))
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement (.fst pair) cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substTop (.fst pair) codomain) =
          _root_.MiniKernel.substTop
            (.fst (_root_.MiniKernel.substAt replacement cutoff pair))
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using hfusion
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using hsnd'
  | natTy _ => exact .base (.exact (.natTy target))
  | zero _ => exact .base (.exact (.zero target))
  | natLit _ value => exact .base (.exact (.natLit target value))
  | @succ _ number hnumber ihnumber =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.succ (ihnumber h htarget hfresh hreplacement)
  | @natRec sourceCtx motive base step targetTerm level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy (.pi (.app (_root_.MiniKernel.liftBy 1 0
            (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
            (.app (_root_.MiniKernel.liftBy 2 0
              (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff step)
          (_root_.MiniKernel.substAt replacement cutoff
            (.pi .natTy (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) at hs'''
        simp only [_root_.MiniKernel.substAt] at hs'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 motive
          (Nat.zero_le _)] at hs'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 2 cutoff 0 motive
          (Nat.zero_le _)] at hs'''
        exact hs'''
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.natRec hm' hz' hs'' hn'
  | empty _ => exact .base (.exact (.empty target))
  | @emptyRec _ motive proof level hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.emptyRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
  | unit _ => exact .base (.exact (.unit target))
  | star _ => exact .base (.exact (.star target))
  | @unitRec _ motive proof targetTerm level hm hp hu ihm ihp ihu =>
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.unitRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
        (ihu h htarget hfresh hreplacement)
  | @eq _ type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.eq
        (ihtype h htarget hfresh hreplacement) (ihleft h htarget hfresh hreplacement)
        (ihright h htarget hfresh hreplacement)
  | @refl _ type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.refl
        (ihtype h htarget hfresh hreplacement) (ihvalue h htarget hfresh hreplacement)
  | @eqRec sourceCtx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff
            (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
              (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hmotive'''
        simp only [_root_.MiniKernel.substAt] at hmotive'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 type
          (Nat.zero_le _)] at hmotive'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 left
          (Nat.zero_le _)] at hmotive'''
        exact hmotive'''
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'

/-- Substitution through the conversion-closed core judgment with replacements
typed in the Sum judgment. This replays exact rules and preserves conversions. -/
theorem ContextSubstitution.subst_preserves_typing_conv_sumReplacement
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKSum target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeSum target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasTypeConv source term ty) :
    HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | exact hexact =>
      exact h.subst_preserves_typing_exact_sumReplacement
        htarget hfresh hreplacement hexact
  | @convert sourceCtx sourceTerm sourceType targetType hsource hconv ih =>
      have hresult := ih h htarget hfresh hreplacement
      have hcut := h.cutoff_le_target
      have hreplacementScoped : _root_.MiniKernel.Scoped (target.length - cutoff) replacement := by
        have htypedScoped := (HasTypeSum.scoped hreplacement (ContextOKSum.scoped htarget)).1
        have htypedScoped' : _root_.MiniKernel.Scoped
            ((target.length - cutoff) + cutoff) (_root_.MiniKernel.liftBy cutoff 0 replacement) := by
          simpa [Nat.sub_add_cancel hcut] using htypedScoped
        exact (_root_.MiniKernel.scoped_liftBy_iff cutoff 0 (target.length - cutoff)
          replacement (Nat.zero_le _)).1 htypedScoped'
      have hdepth : (target.length - cutoff) + cutoff + 1 = sourceCtx.length := by
        have hlen := h.length
        omega
      rw [← hdepth] at hconv
      have hconvSub := hconv.substAt hreplacementScoped
      apply HasTypeSum.convert hresult
      simpa [Nat.sub_add_cancel hcut] using hconvSub
  | @pi sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.pi hdomain' hcodomain'
  | @sigma sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.sigma hdomain' hcodomain'
  | @lam sourceCtx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.lam hdomain' hbody'
  | @app sourceCtx domain codomain fn arg hfn harg ihfn iharg =>
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasTypeSum.app hfn' harg'
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substTop arg codomain) =
          _root_.MiniKernel.substTop (_root_.MiniKernel.substAt replacement cutoff arg)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa [_root_.MiniKernel.substTop] using hfusion
      change HasTypeSum target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff (_root_.MiniKernel.substTop arg codomain))
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | @pair sourceCtx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      have hfirst' := ihfirst h htarget hfresh hreplacement
      have hsecond' := ihsecond h htarget hfresh hreplacement
      have hsecond'' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substAt replacement cutoff (_root_.MiniKernel.substTop first codomain))
          at hsecond'
        have hfusion := _root_.MiniKernel.substAt_substAt_fusion
          replacement first cutoff 0 codomain
        have hfusion' : _root_.MiniKernel.substAt replacement cutoff
              (_root_.MiniKernel.substTop first codomain) =
            _root_.MiniKernel.substTop (_root_.MiniKernel.substAt replacement cutoff first)
              (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
          simpa [_root_.MiniKernel.substTop] using hfusion
        rw [hfusion'] at hsecond'
        exact hsecond'
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst _ _ _ _ hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.fst (ihpair h htarget hfresh hreplacement)
  | @snd _ pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasTypeSum.snd hpair'
      change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substTop (.fst pair) codomain))
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement (.fst pair) cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substTop (.fst pair) codomain) =
          _root_.MiniKernel.substTop
            (.fst (_root_.MiniKernel.substAt replacement cutoff pair))
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using hfusion
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using hsnd'
  | @succ _ number hnumber ihnumber =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.succ (ihnumber h htarget hfresh hreplacement)
  | @natRec sourceCtx motive base step targetTerm level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy (.pi (.app (_root_.MiniKernel.liftBy 1 0
            (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
            (.app (_root_.MiniKernel.liftBy 2 0
              (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff step)
          (_root_.MiniKernel.substAt replacement cutoff
            (.pi .natTy (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) at hs'''
        simp only [_root_.MiniKernel.substAt] at hs'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 motive
          (Nat.zero_le _)] at hs'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 2 cutoff 0 motive
          (Nat.zero_le _)] at hs'''
        exact hs'''
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.natRec hm' hz' hs'' hn'
  | empty _ => exact .empty target
  | @emptyRec _ motive proof level hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.emptyRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
  | unit _ => exact .unit target
  | star _ => exact .star target
  | @unitRec _ motive proof targetTerm level hm hp hu ihm ihp ihu =>
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.unitRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
        (ihu h htarget hfresh hreplacement)
  | @eq _ type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.eq
        (ihtype h htarget hfresh hreplacement) (ihleft h htarget hfresh hreplacement)
        (ihright h htarget hfresh hreplacement)
  | @refl _ type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.refl
        (ihtype h htarget hfresh hreplacement) (ihvalue h htarget hfresh hreplacement)
  | @eqRec sourceCtx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff
            (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
              (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hmotive'''
        simp only [_root_.MiniKernel.substAt] at hmotive'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 type
          (Nat.zero_le _)] at hmotive'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 left
          (Nat.zero_le _)] at hmotive'''
        exact hmotive'''
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'


theorem ContextSubstitution.subst_preserves_typing_sum
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKSum target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeSum target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasTypeSum source term ty) :
    HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | base hbase =>
      exact h.subst_preserves_typing_conv_sumReplacement
        htarget hfresh hreplacement hbase
  | @convert sourceCtx _ sourceType targetType hsource hconv ih =>
      have hresult := ih h htarget hfresh hreplacement
      have hcut := h.cutoff_le_target
      have hreplacementScoped : _root_.MiniKernel.Scoped (target.length - cutoff) replacement := by
        have htypedScoped := (HasTypeSum.scoped hreplacement (ContextOKSum.scoped htarget)).1
        have htypedScoped' : _root_.MiniKernel.Scoped
            ((target.length - cutoff) + cutoff) (_root_.MiniKernel.liftBy cutoff 0 replacement) := by
          simpa [Nat.sub_add_cancel hcut] using htypedScoped
        exact (_root_.MiniKernel.scoped_liftBy_iff cutoff 0 (target.length - cutoff)
          replacement (Nat.zero_le _)).1 htypedScoped'
      have hdepth : (target.length - cutoff) + cutoff + 1 = sourceCtx.length := by
        have hlen := h.length
        omega
      rw [← hdepth] at hconv
      have hconvSub := hconv.substAt hreplacementScoped
      apply HasTypeSum.convert hresult
      simpa [Nat.sub_add_cancel hcut] using hconvSub
  | @pi sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.pi hdomain' hcodomain'
  | @sigma sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.sigma hdomain' hcodomain'
  | @pair sourceCtx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' := ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      have hfirst' := ihfirst h htarget hfresh hreplacement
      have hsecond' := ihsecond h htarget hfresh hreplacement
      have hsecond'' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substTop first codomain)) at hsecond'
        have hfusion := _root_.MiniKernel.substAt_substAt_fusion
          replacement first cutoff 0 codomain
        have hfusion' : _root_.MiniKernel.substAt replacement cutoff
              (_root_.MiniKernel.substTop first codomain) =
            _root_.MiniKernel.substTop (_root_.MiniKernel.substAt replacement cutoff first)
              (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
          simpa [_root_.MiniKernel.substTop] using hfusion
        rw [hfusion'] at hsecond'
        exact hsecond'
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst sourceCtx pair domain codomain hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.fst (ihpair h htarget hfresh hreplacement)
  | @snd sourceCtx pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasTypeSum.snd hpair'
      change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substTop (.fst pair) codomain))
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement (.fst pair) cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substTop (.fst pair) codomain) =
          _root_.MiniKernel.substTop (.fst (_root_.MiniKernel.substAt replacement cutoff pair))
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using hfusion
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt] using hsnd'
  | succ hnumber ihn =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.succ (ihn h htarget hfresh hreplacement)
  | @natRec sourceCtx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff step)
          (_root_.MiniKernel.substAt replacement cutoff
            (.pi .natTy
              (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
                (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) at hs'''
        simp only [_root_.MiniKernel.substAt] at hs'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 motive
          (Nat.zero_le _)] at hs'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 2 cutoff 0 motive
          (Nat.zero_le _)] at hs'''
        exact hs'''
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.natRec hm' hz' hs'' hn'
  | empty _ => exact .empty target
  | emptyRec hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.emptyRec (ihm h htarget hfresh hreplacement)
          (ihp h htarget hfresh hreplacement)
  | unit _ => exact .unit target
  | star _ => exact .star target
  | unitRec hm hp ht ihm ihp iht =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.unitRec (ihm h htarget hfresh hreplacement)
          (ihp h htarget hfresh hreplacement) (iht h htarget hfresh hreplacement)
  | @eq sourceCtx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.eq (ihtype h htarget hfresh hreplacement)
          (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement)
  | @refl sourceCtx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.refl (ihtype h htarget hfresh hreplacement)
          (ihvalue h htarget hfresh hreplacement)
  | @eqRec sourceCtx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof
      ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff
            (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
              (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hmotive'''
        simp only [_root_.MiniKernel.substAt] at hmotive'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 type
          (Nat.zero_le _)] at hmotive'''
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 left
          (Nat.zero_le _)] at hmotive'''
        exact hmotive'''
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'
  | @lam sourceCtx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := hreplacement.weaken_insert (cutoff := 0)
        htarget (Nat.zero_le _) hbodyCtx
      have hbodyReplacement : HasTypeSum
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeSum.lam hdomain' hbody'
  | @app sourceCtx domain codomain fn arg hfn harg ihfn iharg =>
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasTypeSum.app hfn' harg'
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 codomain) =
          _root_.MiniKernel.substAt (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa using hfusion
      change HasTypeSum target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 codomain))
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | @sum sourceCtx left right i j hleft hright ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.sum (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement)
  | @inl sourceCtx left right value i j hleft hright hvalue ihleft ihright ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.inl (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement) (ihvalue h htarget hfresh hreplacement)
  | @inr sourceCtx left right value i j hleft hright hvalue ihleft ihright ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.inr (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement) (ihvalue h htarget hfresh hreplacement)
  | @sumRec sourceCtx left right motive leftCase rightCase target li ri mi
      hleft hright hmotive hleftCase hrightCase htargetTyping ihleft ihright ihmotive
      ihleftCase ihrightCase ihtarget =>
      have hleft' := ihleft h htarget hfresh hreplacement
      have hright' := ihright h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have htarget' := ihtarget h htarget hfresh hreplacement
      have hleftCase' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff leftCase)
          (.pi (_root_.MiniKernel.substAt replacement cutoff left)
            (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive))
              (.inl (_root_.MiniKernel.liftBy 1 0
                  (.sum (_root_.MiniKernel.substAt replacement cutoff left)
                    (_root_.MiniKernel.substAt replacement cutoff right))) (.var 0)))) := by
        have hx := ihleftCase h htarget hfresh hreplacement
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff leftCase)
          (_root_.MiniKernel.substAt replacement cutoff
            (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
              (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0))))) at hx
        simp only [_root_.MiniKernel.substAt] at hx
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 motive
          (Nat.zero_le _)] at hx
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0
          (.sum left right) (Nat.zero_le _)] at hx
        exact hx
      have hrightCase' : HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff rightCase)
          (.pi (_root_.MiniKernel.substAt replacement cutoff right)
            (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive))
              (.inr (_root_.MiniKernel.liftBy 1 0
                  (.sum (_root_.MiniKernel.substAt replacement cutoff left)
                    (_root_.MiniKernel.substAt replacement cutoff right))) (.var 0)))) := by
        have hx := ihrightCase h htarget hfresh hreplacement
        change HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff rightCase)
          (_root_.MiniKernel.substAt replacement cutoff
            (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
              (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0))))) at hx
        simp only [_root_.MiniKernel.substAt] at hx
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 motive
          (Nat.zero_le _)] at hx
        rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0
          (.sum left right) (Nat.zero_le _)] at hx
        exact hx
      simpa [_root_.MiniKernel.substAt] using
        HasTypeSum.sumRec hleft' hright' hmotive' hleftCase' hrightCase' htarget'


/-- Beta reduction at an application whose function is a lambda preserves
typing for arbitrary Sum-typed bodies and conversion-wrapped derivations. -/
theorem HasTypeSum.betaApplication_step_preserves
    {ctx : List CoreTerm} {domain body arg ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.app (.lam domain body) arg) ty) :
    CompatibleStep (.app (.lam domain body) arg)
        (_root_.MiniKernel.substTop arg body) ∧
      HasTypeSum ctx (_root_.MiniKernel.substTop arg body) ty := by
  obtain ⟨functionDomain, functionCodomain, hfunction, hargument, hresult⟩ :=
    htyping.invert_application_general rfl
  obtain ⟨_, bodyCodomain, hdomain, hbody, hfunctionPi⟩ :=
    hfunction.invert_lambda_general rfl
  obtain ⟨hdomainConv, hcodomainConv⟩ := Conv.pi_components hfunctionPi
  have hdomainScope : _root_.MiniKernel.Scoped ctx.length domain :=
    (HasTypeSum.scoped hdomain hctx.scoped).1
  have hfunctionDomainScope : _root_.MiniKernel.Scoped ctx.length functionDomain :=
    (HasTypeSum.scoped hargument hctx.scoped).2
  have hargumentAtLambdaDomain : HasTypeSum ctx arg domain :=
    .convert hargument ⟨Conv.symm hdomainConv,
      hfunctionDomainScope, hdomainScope⟩
  have hreplacement : HasTypeSum ctx
      (_root_.MiniKernel.liftBy 0 0 arg)
      (_root_.MiniKernel.liftBy 0 0 domain) := by
    simpa only [_root_.MiniKernel.liftBy_zero] using hargumentAtLambdaDomain
  have hbodyScope := (HasTypeSum.scoped hdomain hctx.scoped).1
  have hbodyContext : ContextOKSum (domain :: ctx) :=
    .extend hctx hdomain
  have hbodySubstitution := ContextSubstitution.subst_preserves_typing_sum
    (ContextSubstitution.remove ctx) hctx hbodyScope hreplacement hbody
  have hbodySubstitution' : HasTypeSum ctx
      (_root_.MiniKernel.substTop arg body)
      (_root_.MiniKernel.substTop arg bodyCodomain) := by
    simpa only [_root_.MiniKernel.substTop] using hbodySubstitution
  have hcodomainAfterSubstitution : Conv
      (_root_.MiniKernel.substTop arg bodyCodomain)
      (_root_.MiniKernel.substTop arg functionCodomain) := by
    simpa only [_root_.MiniKernel.substTop] using hcodomainConv.substAt arg 0
  have hresultType : Conv
      (_root_.MiniKernel.substTop arg bodyCodomain) ty :=
    hcodomainAfterSubstitution.trans hresult
  have hsourceScope := (HasTypeSum.scoped hbodySubstitution' hctx.scoped).2
  have htargetScope := (HasTypeSum.scoped htyping hctx.scoped).2
  exact ⟨.head (.beta domain body arg), .convert hbodySubstitution'
    ⟨hresultType, hsourceScope, htargetScope⟩⟩

/-- Assemble preservation for every compatible application step, including beta
contraction when the function is a lambda. -/
theorem HasTypeSum.app_compatibleStep_preserves
    {ctx : List CoreTerm} {fn arg target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.app fn arg) ty)
    (hstep : CompatibleStep (.app fn arg) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨domain, codomain, hfn, harg, _⟩ := htyping.invert_application_general rfl
  by_cases hlam : ∃ lambdaDomain body, fn = .lam lambdaDomain body
  · obtain ⟨lambdaDomain, body, rfl⟩ := hlam
    rcases CompatibleStep.app_lambda_components hstep with
      ⟨domain', htarget, hdomainStep⟩ |
      ⟨body', htarget, hbodyStep⟩ |
      ⟨arg', htarget, hargStep⟩ |
      hbetaTarget
    · cases htarget
      exact (HasTypeSum.appFunction_step_preserves hctx htyping
        (.lamDomain hdomainStep)
        (fun hfn => hpreserves hctx hfn (.lamDomain hdomainStep))).2
    · cases htarget
      exact (HasTypeSum.appFunction_step_preserves hctx htyping
        (.lamBody hbodyStep)
        (fun hfn => hpreserves hctx hfn (.lamBody hbodyStep))).2
    · cases htarget
      exact (HasTypeSum.appArgument_step_preserves hctx htyping hargStep
        (fun harg => hpreserves hctx harg hargStep)).2
    · cases hbetaTarget
      exact (HasTypeSum.betaApplication_step_preserves hctx htyping).2
  · rcases CompatibleStep.app_components_of_no_lambda
        (fun lambdaDomain body heq => hlam ⟨lambdaDomain, body, heq⟩) hstep with
      ⟨fn', htarget, hfnStep⟩ | ⟨arg', htarget, hargStep⟩
    · cases htarget
      exact (HasTypeSum.appFunction_step_preserves hctx htyping hfnStep
        (fun hfn => hpreserves hctx hfn hfnStep)).2
    · cases htarget
      exact (HasTypeSum.appArgument_step_preserves hctx htyping hargStep
        (fun harg => hpreserves hctx harg hargStep)).2


/-- A variable subject remains substitutable through any number of core type
conversions, with a replacement typed only in the Sum judgment. -/
theorem ContextSubstitution.substAt_converted_variable_preserves_typing_sumReplacement
    {replacement fresh term ty : CoreTerm} {cutoff index : Nat}
    {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKSum target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeSum target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hvariable : HasTypeConv source term ty) (hsubject : term = .var index) :
    HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff (.var index))
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  revert hsubject
  revert hvariable
  revert term
  intro term
  intro hvariable
  intro hsubject
  induction hvariable generalizing replacement fresh cutoff target with
  | exact hexact =>
      have hexact' := by simpa [hsubject] using hexact
      exact h.substAt_variable_preserves_typing_sumReplacement
        htarget hfresh hreplacement hexact'
  | @convert sourceCtx sourceTerm sourceType targetType hsource hconv ih =>
      have hresult := ih h htarget hfresh hreplacement hsubject
      have hcut := h.cutoff_le_target
      have hreplacementScoped : _root_.MiniKernel.Scoped (target.length - cutoff) replacement := by
        have htypedScoped := (HasTypeSum.scoped hreplacement (ContextOKSum.scoped htarget)).1
        have htypedScoped' : _root_.MiniKernel.Scoped
            ((target.length - cutoff) + cutoff) (_root_.MiniKernel.liftBy cutoff 0 replacement) := by
          simpa [Nat.sub_add_cancel hcut] using htypedScoped
        exact (_root_.MiniKernel.scoped_liftBy_iff cutoff 0 (target.length - cutoff)
          replacement (Nat.zero_le _)).1 htypedScoped'
      have hdepth : (target.length - cutoff) + cutoff + 1 = sourceCtx.length := by
        have hlen := h.length
        omega
      rw [← hdepth] at hconv
      have hconvSub := hconv.substAt hreplacementScoped
      apply HasTypeSum.convert hresult
      simpa [Nat.sub_add_cancel hcut] using hconvSub
  | _ => cases hsubject

/-- The full Sum judgment's variable-subject derivations admit substitution
with arbitrary Sum-typed replacements, including embedded core conversions. -/
theorem ContextSubstitution.subst_sum_variableSubject
    {replacement fresh term ty : CoreTerm} {cutoff index : Nat}
    {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKSum target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeSum target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasTypeSum source term ty) (hsubject : term = .var index) :
    HasTypeSum target (_root_.MiniKernel.substAt replacement cutoff (.var index))
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  revert hsubject
  revert hterm
  revert term
  intro term
  intro hterm
  intro hsubject
  induction hterm generalizing replacement fresh cutoff target with
  | base hbase =>
      exact h.substAt_converted_variable_preserves_typing_sumReplacement
        htarget hfresh hreplacement hbase hsubject
  | @convert sourceCtx sourceTerm sourceType targetType hsource hconv ih =>
      have hresult := ih h htarget hfresh hreplacement hsubject
      have hcut := h.cutoff_le_target
      have hreplacementScoped : _root_.MiniKernel.Scoped (target.length - cutoff) replacement := by
        have htypedScoped := (HasTypeSum.scoped hreplacement (ContextOKSum.scoped htarget)).1
        have htypedScoped' : _root_.MiniKernel.Scoped
            ((target.length - cutoff) + cutoff) (_root_.MiniKernel.liftBy cutoff 0 replacement) := by
          simpa [Nat.sub_add_cancel hcut] using htypedScoped
        exact (_root_.MiniKernel.scoped_liftBy_iff cutoff 0 (target.length - cutoff)
          replacement (Nat.zero_le _)).1 htypedScoped'
      have hdepth : (target.length - cutoff) + cutoff + 1 = sourceCtx.length := by
        have hlen := h.length
        omega
      rw [← hdepth] at hconv
      have hconvSub := hconv.substAt hreplacementScoped
      apply HasTypeSum.convert hresult
      simpa [Nat.sub_add_cancel hcut] using hconvSub
  | _ => cases hsubject

def unitNatSum : CoreTerm := .sum .unit .natTy

theorem unit_has_left_injection :
    HasTypeSum [] (.inl unitNatSum .star) unitNatSum := by
  unfold unitNatSum
  exact .inl (.base (.unit [])) (.base (.exact (.natTy []))) (.base (.star []))

theorem nat_has_right_injection :
    HasTypeSum [] (.inr unitNatSum .zero) unitNatSum := by
  unfold unitNatSum
  exact .inr (.base (.unit [])) (.base (.exact (.natTy []))) (.base (.exact (.zero [])))

def unitNatMotive : CoreTerm := .lam unitNatSum .natTy
def unitNatLeftCase : CoreTerm := .lam .unit .zero
def unitNatRightCase : CoreTerm := .lam .natTy .zero

theorem unitNatSum_wellformed : HasTypeSum [] unitNatSum (.sort 1) := by
  unfold unitNatSum
  simpa [piLevel] using
    (HasTypeSum.sum (.base (.unit [])) (.base (.exact (.natTy []))))

theorem unitNatSum_injection_substitution :
    HasTypeSum [] (.inl unitNatSum .star) unitNatSum := by
  have hsum : HasTypeSum [.unit] unitNatSum (.sort 1) := by
    unfold unitNatSum
    simpa [piLevel] using
      (HasTypeSum.sum (.base (.unit [.unit])) (.base (.exact (.natTy [.unit]))))
  have hterm : HasTypeSum [.unit] (.inl unitNatSum (.var 0)) unitNatSum := by
    exact .inl (.base (.unit [.unit])) (.base (.exact (.natTy [.unit])))
      (.base (.exact (.var (by rfl))))
  have hsub : ContextSubstitution .star .unit 0 [.unit] [] := .remove []
  have htarget : ContextOKSum [] := .base .nil
  have hfresh : _root_.MiniKernel.Scoped (0 - 0) .unit := by simp [_root_.MiniKernel.Scoped]
  have hreplacement : HasTypeSum []
      (_root_.MiniKernel.liftBy 0 0 .star) (_root_.MiniKernel.liftBy 0 0 .unit) :=
    .star []
  simpa [unitNatSum, _root_.MiniKernel.substAt, _root_.MiniKernel.liftBy] using
    hsub.subst_preserves_typing_sum htarget hfresh hreplacement hterm

theorem unitNatSum_variable_substitution :
    HasTypeSum [unitNatSum] .star .unit := by
  have htarget : ContextOKSum [unitNatSum] :=
    .extend (.base .nil) unitNatSum_wellformed
  have hsub : ContextSubstitution .star .unit 0
      [.unit, unitNatSum] [unitNatSum] := .remove [unitNatSum]
  have hfresh : _root_.MiniKernel.Scoped (1 - 0) .unit := by simp [_root_.MiniKernel.Scoped]
  have hreplacement : HasType [unitNatSum] .star .unit := .star _
  have hvariable : HasType [.unit, unitNatSum] (.var 0) .unit := by
    apply HasType.var
    rfl
  simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.liftBy] using
    hsub.substAt_variable_preserves_typing_sum htarget hfresh hreplacement hvariable

theorem unitNatSum_injection_variable_substitution :
    HasTypeSum [unitNatSum] (.inl unitNatSum .star) unitNatSum := by
  have htarget : ContextOKSum [unitNatSum] :=
    .extend (.base .nil) unitNatSum_wellformed
  have hsub : ContextSubstitution (.inl unitNatSum .star) unitNatSum 0
      [unitNatSum, unitNatSum] [unitNatSum] := .remove [unitNatSum]
  have hfresh : _root_.MiniKernel.Scoped (1 - 0) unitNatSum := by
    simp [unitNatSum, _root_.MiniKernel.Scoped]
  have hreplacement : HasTypeSum [unitNatSum]
      (_root_.MiniKernel.liftBy 0 0 (.inl unitNatSum .star))
      (_root_.MiniKernel.liftBy 0 0 unitNatSum) := by
    simpa [unitNatSum, _root_.MiniKernel.liftBy] using
      (HasTypeSum.inl (.base (.unit [unitNatSum]))
        (.base (.exact (.natTy [unitNatSum]))) (.base (.star [unitNatSum])))
  have hvariable : HasType [unitNatSum, unitNatSum] (.var 0) unitNatSum := by
    apply HasType.var
    rfl
  simpa [unitNatSum, _root_.MiniKernel.substAt, _root_.MiniKernel.liftBy] using
    hsub.substAt_variable_preserves_typing_sumReplacement
      htarget hfresh hreplacement hvariable

theorem unitNatSum_injection_converted_variable_substitution :
    HasTypeSum [unitNatSum] (.inl unitNatSum .star) unitNatSum := by
  have htarget : ContextOKSum [unitNatSum] :=
    .extend (.base .nil) unitNatSum_wellformed
  have hsub : ContextSubstitution (.inl unitNatSum .star) unitNatSum 0
      [unitNatSum, unitNatSum] [unitNatSum] := .remove [unitNatSum]
  have hfresh : _root_.MiniKernel.Scoped (1 - 0) unitNatSum := by
    simp [unitNatSum, _root_.MiniKernel.Scoped]
  have hreplacement : HasTypeSum [unitNatSum]
      (_root_.MiniKernel.liftBy 0 0 (.inl unitNatSum .star))
      (_root_.MiniKernel.liftBy 0 0 unitNatSum) := by
    simpa [unitNatSum, _root_.MiniKernel.liftBy] using
      (HasTypeSum.inl (.base (.unit [unitNatSum]))
        (.base (.exact (.natTy [unitNatSum]))) (.base (.star [unitNatSum])))
  have hvariable : HasTypeConv [unitNatSum, unitNatSum] (.var 0) unitNatSum := by
    have hconv : ScopedConv 2 (_root_.MiniKernel.liftBy 1 0 unitNatSum) unitNatSum := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [unitNatSum, _root_.MiniKernel.liftBy] using Conv.refl unitNatSum
      · exact _root_.MiniKernel.liftBy_preserves_scoped 1 1 0 unitNatSum
          (by simpa using hfresh)
      · simp [unitNatSum, _root_.MiniKernel.Scoped]
    exact .convert (.exact (.var (by rfl))) hconv
  simpa [unitNatSum, _root_.MiniKernel.substAt, _root_.MiniKernel.liftBy] using
    hsub.subst_sum_variableSubject htarget hfresh hreplacement
      (.base hvariable) rfl

theorem unitNatSum_injection_variable_substitution_under_binder :
    HasTypeSum [.unit, unitNatSum]
      (.inl unitNatSum .star) unitNatSum := by
  let target : List CoreTerm := [.unit, unitNatSum]
  have htarget : ContextOKSum target := by
    apply ContextOKSum.extend
      (ContextOKSum.extend (.base .nil) unitNatSum_wellformed)
    exact .base (.unit [unitNatSum])
  have hsub : ContextSubstitution (.inl unitNatSum .star) unitNatSum 1
      [.unit, unitNatSum, unitNatSum] target := by
    exact .extend (.remove [unitNatSum])
  have hfresh : _root_.MiniKernel.Scoped (target.length - 1) unitNatSum := by
    simp [target, unitNatSum, _root_.MiniKernel.Scoped]
  have hreplacement : HasTypeSum target
      (_root_.MiniKernel.liftBy 1 0 (.inl unitNatSum .star))
      (_root_.MiniKernel.liftBy 1 0 unitNatSum) := by
    have hvalue : HasTypeSum target (.inl unitNatSum .star) unitNatSum := by
      exact .inl (.base (.unit target)) (.base (.exact (.natTy target)))
        (.base (.star target))
    simpa [target, unitNatSum, _root_.MiniKernel.liftBy] using hvalue
  have hvariable : HasType [.unit, unitNatSum, unitNatSum]
      (.var 1) unitNatSum := by
    apply HasType.var
    rfl
  have hresult := hsub.substAt_variable_preserves_typing_sumReplacement
    htarget hfresh hreplacement hvariable
  simpa [target, unitNatSum, _root_.MiniKernel.substAt, _root_.MiniKernel.liftBy] using hresult

theorem unitNatMotive_typed :
    HasTypeSum [] unitNatMotive (.pi unitNatSum (.sort 1)) := by
  unfold unitNatMotive
  exact .lam unitNatSum_wellformed (.base (.exact (.natTy [unitNatSum])))

theorem unitNatLeftCase_typed :
    HasTypeSum [] unitNatLeftCase
      (.pi .unit (.app (_root_.MiniKernel.liftBy 1 0 unitNatMotive)
        (.inl (_root_.MiniKernel.liftBy 1 0 unitNatSum) (.var 0)))) := by
  have hzero : HasTypeSum [.unit] .zero .natTy :=
    .base (.exact (.zero [.unit]))
  have hconv : Conv .natTy
      (.app (_root_.MiniKernel.liftBy 1 0 unitNatMotive)
        (.inl (_root_.MiniKernel.liftBy 1 0 unitNatSum) (.var 0))) := by
    simpa [unitNatMotive, unitNatSum, _root_.MiniKernel.liftBy,
      _root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using
      (Conv.symm (.step (.beta (.sum .unit .natTy) .natTy
        (.inl (.sum .unit .natTy) (.var 0)))))
  have htargetScoped : _root_.MiniKernel.Scoped 1
      (.app (_root_.MiniKernel.liftBy 1 0 unitNatMotive)
        (.inl (_root_.MiniKernel.liftBy 1 0 unitNatSum) (.var 0))) := by
    simpa [unitNatMotive, unitNatSum, _root_.MiniKernel.liftBy,
      _root_.MiniKernel.Scoped]
  have hbody := HasTypeSum.convert hzero
    ⟨hconv, by simp [_root_.MiniKernel.Scoped], htargetScoped⟩
  unfold unitNatLeftCase
  exact .lam (.base (.unit [])) hbody

theorem unitNatRightCase_typed :
    HasTypeSum [] unitNatRightCase
      (.pi .natTy (.app (_root_.MiniKernel.liftBy 1 0 unitNatMotive)
        (.inr (_root_.MiniKernel.liftBy 1 0 unitNatSum) (.var 0)))) := by
  have hzero : HasTypeSum [.natTy] .zero .natTy :=
    .base (.exact (.zero [.natTy]))
  have hconv : Conv .natTy
      (.app (_root_.MiniKernel.liftBy 1 0 unitNatMotive)
        (.inr (_root_.MiniKernel.liftBy 1 0 unitNatSum) (.var 0))) := by
    simpa [unitNatMotive, unitNatSum, _root_.MiniKernel.liftBy,
      _root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using
      (Conv.symm (.step (.beta (.sum .unit .natTy) .natTy
        (.inr (.sum .unit .natTy) (.var 0)))))
  have htargetScoped : _root_.MiniKernel.Scoped 1
      (.app (_root_.MiniKernel.liftBy 1 0 unitNatMotive)
        (.inr (_root_.MiniKernel.liftBy 1 0 unitNatSum) (.var 0))) := by
    simpa [unitNatMotive, unitNatSum, _root_.MiniKernel.liftBy,
      _root_.MiniKernel.Scoped]
  have hbody := HasTypeSum.convert hzero
    ⟨hconv, by simp [_root_.MiniKernel.Scoped], htargetScoped⟩
  unfold unitNatRightCase
  exact .lam (.base (.exact (.natTy []))) hbody

theorem HasTypeSum.sumRecInl_root_preserves
    {ctx : List CoreTerm} {left right motive leftCase annotation payload ty : CoreTerm}
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hpayload : HasTypeSum ctx payload left)
    (hannotation : annotation = .sum left right)
    (hresult : ScopedConv ctx.length (.app motive (.inl annotation payload)) ty) :
    HasTypeSum ctx (.app leftCase payload) ty := by
  have happ := HasTypeSum.app hleftCase hpayload
  have happ' : HasTypeSum ctx (.app leftCase payload)
      (.app motive (.inl annotation payload)) := by
    simpa [hannotation, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero, _root_.MiniKernel.substTop,
      _root_.MiniKernel.substAt_liftBy_one_cancel,
      _root_.MiniKernel.substTop_liftBy_succ] using happ
  exact .convert happ' hresult

theorem HasTypeSum.sumRecInl_convertedAnnotation_root_step_preserves
    {ctx : List CoreTerm} {left right motive leftCase rightCase annotation payload ty : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hmotive : HasTypeSum ctx motive (.pi (.sum left right) (.sort k)))
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (htarget : HasTypeSum ctx (.inl annotation payload) (.sum left right))
    (hresult : ScopedConv ctx.length (.app motive (.inl annotation payload)) ty) :
    CompatibleStep
        (.sumRec motive leftCase rightCase (.inl annotation payload))
        (.app leftCase payload) ∧
      HasTypeSum ctx (.app leftCase payload) ty := by
  obtain ⟨annotatedLeft, annotatedRight, hann, hpayload, hleftConv, hrightConv⟩ :=
    htarget.invert_inl_sum rfl
  subst annotation
  have hleftConvScoped : ScopedConv ctx.length annotatedLeft left := by
    exact ⟨hleftConv, (HasTypeSum.scoped hpayload hctx.scoped).2,
      (HasTypeSum.scoped hleft hctx.scoped).1⟩
  have hpayload' := HasTypeSum.convert hpayload hleftConvScoped
  have hinjection := HasTypeSum.inl hleft hright hpayload'
  have happCanonical := HasTypeSum.app hmotive hinjection
  have hcanonicalResult : ScopedConv ctx.length
      (.app motive (.inl (.sum left right) payload)) ty := by
    refine ⟨(Conv.app (.refl motive)
        (Conv.inl (Conv.sum hleftConv.symm hrightConv.symm) (.refl payload))).trans
        hresult.1,
      (HasTypeSum.scoped happCanonical hctx.scoped).1, hresult.2.2⟩
  exact ⟨.head (.sumRecInl motive leftCase rightCase
      (.sum annotatedLeft annotatedRight) payload),
    HasTypeSum.sumRecInl_root_preserves hleftCase hpayload' rfl hcanonicalResult⟩

theorem HasTypeSum.sumRecInr_root_preserves
    {ctx : List CoreTerm} {left right motive rightCase annotation payload ty : CoreTerm}
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hpayload : HasTypeSum ctx payload right)
    (hannotation : annotation = .sum left right)
    (hresult : ScopedConv ctx.length (.app motive (.inr annotation payload)) ty) :
    HasTypeSum ctx (.app rightCase payload) ty := by
  have happ := HasTypeSum.app hrightCase hpayload
  have happ' : HasTypeSum ctx (.app rightCase payload)
      (.app motive (.inr annotation payload)) := by
    simpa [hannotation, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero, _root_.MiniKernel.substTop,
      _root_.MiniKernel.substAt_liftBy_one_cancel,
      _root_.MiniKernel.substTop_liftBy_succ] using happ
  exact .convert happ' hresult

theorem HasTypeSum.sumRecInr_convertedAnnotation_root_step_preserves
    {ctx : List CoreTerm} {left right motive leftCase rightCase annotation payload ty : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hmotive : HasTypeSum ctx motive (.pi (.sum left right) (.sort k)))
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (htarget : HasTypeSum ctx (.inr annotation payload) (.sum left right))
    (hresult : ScopedConv ctx.length (.app motive (.inr annotation payload)) ty) :
    CompatibleStep
        (.sumRec motive leftCase rightCase (.inr annotation payload))
        (.app rightCase payload) ∧
      HasTypeSum ctx (.app rightCase payload) ty := by
  obtain ⟨annotatedLeft, annotatedRight, hann, hpayload, hleftConv, hrightConv⟩ :=
    htarget.invert_inr_sum rfl
  subst annotation
  have hrightConvScoped : ScopedConv ctx.length annotatedRight right := by
    exact ⟨hrightConv, (HasTypeSum.scoped hpayload hctx.scoped).2,
      (HasTypeSum.scoped hright hctx.scoped).1⟩
  have hpayload' := HasTypeSum.convert hpayload hrightConvScoped
  have hinjection := HasTypeSum.inr hleft hright hpayload'
  have happCanonical := HasTypeSum.app hmotive hinjection
  have hcanonicalResult : ScopedConv ctx.length
      (.app motive (.inr (.sum left right) payload)) ty := by
    refine ⟨(Conv.app (.refl motive)
        (Conv.inr (Conv.sum hleftConv.symm hrightConv.symm) (.refl payload))).trans
        hresult.1,
      (HasTypeSum.scoped happCanonical hctx.scoped).1, hresult.2.2⟩
  exact ⟨.head (.sumRecInr motive leftCase rightCase
      (.sum annotatedLeft annotatedRight) payload),
    HasTypeSum.sumRecInr_root_preserves hrightCase hpayload' rfl hcanonicalResult⟩

/-- The primitive left SumRec computation preserves the type assigned by the
dependent eliminator rule itself. This is a root-step case; congruence and
converted typing derivations are handled by the remaining preservation gate. -/
theorem HasTypeSum.sumRecInl_root_step_preserves
    {ctx : List CoreTerm} {left right motive leftCase rightCase payload : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hmotive : HasTypeSum ctx motive (.pi (.sum left right) (.sort k)))
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hpayload : HasTypeSum ctx payload left) :
    CompatibleStep
        (.sumRec motive leftCase rightCase (.inl (.sum left right) payload))
        (.app leftCase payload) ∧
      HasTypeSum ctx (.app leftCase payload)
        (.app motive (.inl (.sum left right) payload)) := by
  have hinjection : HasTypeSum ctx (.inl (.sum left right) payload) (.sum left right) :=
    .inl hleft hright hpayload
  have htyping := HasTypeSum.sumRec hleft hright hmotive hleftCase hrightCase hinjection
  have hresultScoped := (HasTypeSum.scoped htyping hctx.scoped).2
  exact ⟨.head (.sumRecInl motive leftCase rightCase (.sum left right) payload),
    HasTypeSum.sumRecInl_root_preserves hleftCase hpayload rfl
      ⟨Conv.refl _, hresultScoped, hresultScoped⟩⟩

/-- The primitive right SumRec computation preserves the type assigned by the
dependent eliminator rule itself. -/
theorem HasTypeSum.sumRecInr_root_step_preserves
    {ctx : List CoreTerm} {left right motive leftCase rightCase payload : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hmotive : HasTypeSum ctx motive (.pi (.sum left right) (.sort k)))
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hpayload : HasTypeSum ctx payload right) :
    CompatibleStep
        (.sumRec motive leftCase rightCase (.inr (.sum left right) payload))
        (.app rightCase payload) ∧
      HasTypeSum ctx (.app rightCase payload)
        (.app motive (.inr (.sum left right) payload)) := by
  have hinjection : HasTypeSum ctx (.inr (.sum left right) payload) (.sum left right) :=
    .inr hleft hright hpayload
  have htyping := HasTypeSum.sumRec hleft hright hmotive hleftCase hrightCase hinjection
  have hresultScoped := (HasTypeSum.scoped htyping hctx.scoped).2
  exact ⟨.head (.sumRecInr motive leftCase rightCase (.sum left right) payload),
    HasTypeSum.sumRecInr_root_preserves hrightCase hpayload rfl
      ⟨Conv.refl _, hresultScoped, hresultScoped⟩⟩

theorem HasTypeSum.sumRecLeftCase_motive_convert
    {ctx : List CoreTerm} {left right motive motive' leftCase : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hmotive' : HasTypeSum ctx motive' (.pi (.sum left right) (.sort k)))
    (hstep : CompatibleStep motive motive') :
    HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive')
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) := by
  have hbodyCtx : ContextOKSum (left :: ctx) := .extend hctx hleft
  have hmotiveWeak0 := hmotive'.weaken_insert (cutoff := 0)
    hctx (Nat.zero_le _) hbodyCtx
  have hmotiveWeak : HasTypeSum (left :: ctx)
      (_root_.MiniKernel.liftBy 1 0 motive')
      (.pi (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.sort k)) := by
    simpa [insertContextAt, _root_.MiniKernel.liftBy] using hmotiveWeak0
  have hleftWeak0 := hleft.weaken_insert (cutoff := 0) hctx (Nat.zero_le _) hbodyCtx
  have hleftWeak : HasTypeSum (left :: ctx) (_root_.MiniKernel.liftBy 1 0 left)
      (.sort i) := by simpa [insertContextAt, _root_.MiniKernel.liftBy] using hleftWeak0
  have hrightWeak0 := hright.weaken_insert (cutoff := 0) hctx (Nat.zero_le _) hbodyCtx
  have hrightWeak : HasTypeSum (left :: ctx) (_root_.MiniKernel.liftBy 1 0 right)
      (.sort j) := by simpa [insertContextAt, _root_.MiniKernel.liftBy] using hrightWeak0
  have hvar : HasTypeSum (left :: ctx) (.var 0) (_root_.MiniKernel.liftBy 1 0 left) :=
    .base (.exact (.var (by simp [lookupType, lookupHome])))
  have hinjection := HasTypeSum.inl hleftWeak hrightWeak hvar
  have happ := HasTypeSum.app hmotiveWeak hinjection
  have hsourceScope := (HasTypeSum.scoped hleftCase hctx.scoped).2
  have htargetScope : _root_.MiniKernel.Scoped ctx.length
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive')
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) := by
    exact ⟨(HasTypeSum.scoped hleft hctx.scoped).1,
      (HasTypeSum.scoped happ hbodyCtx.scoped).1⟩
  have hconversion : ScopedConv ctx.length
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0))))
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive')
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) := by
    refine ⟨Conv.pi (.refl left)
      (Conv.app (hstep.toConv.liftBy 1 0) (.refl _)), hsourceScope, htargetScope⟩
  exact .convert hleftCase hconversion

theorem HasTypeSum.sumRecRightCase_motive_convert
    {ctx : List CoreTerm} {left right motive motive' rightCase : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hmotive' : HasTypeSum ctx motive' (.pi (.sum left right) (.sort k)))
    (hstep : CompatibleStep motive motive') :
    HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive')
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) := by
  have hbodyCtx : ContextOKSum (right :: ctx) := .extend hctx hright
  have hmotiveWeak0 := hmotive'.weaken_insert (cutoff := 0)
    hctx (Nat.zero_le _) hbodyCtx
  have hmotiveWeak : HasTypeSum (right :: ctx)
      (_root_.MiniKernel.liftBy 1 0 motive')
      (.pi (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.sort k)) := by
    simpa [insertContextAt, _root_.MiniKernel.liftBy] using hmotiveWeak0
  have hleftWeak0 := hleft.weaken_insert (cutoff := 0) hctx (Nat.zero_le _) hbodyCtx
  have hleftWeak : HasTypeSum (right :: ctx) (_root_.MiniKernel.liftBy 1 0 left)
      (.sort i) := by simpa [insertContextAt, _root_.MiniKernel.liftBy] using hleftWeak0
  have hrightWeak0 := hright.weaken_insert (cutoff := 0) hctx (Nat.zero_le _) hbodyCtx
  have hrightWeak : HasTypeSum (right :: ctx) (_root_.MiniKernel.liftBy 1 0 right)
      (.sort j) := by simpa [insertContextAt, _root_.MiniKernel.liftBy] using hrightWeak0
  have hvar : HasTypeSum (right :: ctx) (.var 0) (_root_.MiniKernel.liftBy 1 0 right) :=
    .base (.exact (.var (by simp [lookupType, lookupHome])))
  have hinjection := HasTypeSum.inr hleftWeak hrightWeak hvar
  have happ := HasTypeSum.app hmotiveWeak hinjection
  have hsourceScope := (HasTypeSum.scoped hrightCase hctx.scoped).2
  have htargetScope : _root_.MiniKernel.Scoped ctx.length
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive')
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) := by
    exact ⟨(HasTypeSum.scoped hright hctx.scoped).1,
      (HasTypeSum.scoped happ hbodyCtx.scoped).1⟩
  have hconversion : ScopedConv ctx.length
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0))))
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive')
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))) := by
    refine ⟨Conv.pi (.refl right)
      (Conv.app (hstep.toConv.liftBy 1 0) (.refl _)), hsourceScope, htargetScope⟩
  exact .convert hrightCase hconversion

theorem HasTypeSum.sumRecMotive_step_preserves
    {ctx : List CoreTerm} {left right motive motive' leftCase rightCase target ty : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hmotive : HasTypeSum ctx motive (.pi (.sum left right) (.sort k)))
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (htarget : HasTypeSum ctx target (.sum left right))
    (hresult : ScopedConv ctx.length (.app motive target) ty)
    (hmotive' : HasTypeSum ctx motive' (.pi (.sum left right) (.sort k)))
    (hstep : CompatibleStep motive motive') :
    CompatibleStep (.sumRec motive leftCase rightCase target)
        (.sumRec motive' leftCase rightCase target) ∧
      HasTypeSum ctx (.sumRec motive' leftCase rightCase target) ty := by
  have hleftCase' := HasTypeSum.sumRecLeftCase_motive_convert
    hctx hleft hright hleftCase hmotive' hstep
  have hrightCase' := HasTypeSum.sumRecRightCase_motive_convert
    hctx hleft hright hrightCase hmotive' hstep
  have hrec' := HasTypeSum.sumRec hleft hright hmotive' hleftCase' hrightCase' htarget
  have happ' := HasTypeSum.app hmotive' htarget
  have hresultConv : ScopedConv ctx.length (.app motive' target) ty := by
    exact ⟨(Conv.app hstep.toConv.symm (.refl target)).trans hresult.1,
      (HasTypeSum.scoped happ' hctx.scoped).1,
      hresult.2.2⟩
  exact ⟨.sumRecMotive hstep, .convert hrec' hresultConv⟩

theorem HasTypeSum.sumRecLeft_step_preserves
    {ctx : List CoreTerm} {left right motive leftCase leftCase' rightCase target ty : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hmotive : HasTypeSum ctx motive (.pi (.sum left right) (.sort k)))
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (htarget : HasTypeSum ctx target (.sum left right))
    (hresult : ScopedConv ctx.length (.app motive target) ty)
    (hleftCase' : HasTypeSum ctx leftCase'
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hstep : CompatibleStep leftCase leftCase') :
    CompatibleStep (.sumRec motive leftCase rightCase target)
        (.sumRec motive leftCase' rightCase target) ∧
      HasTypeSum ctx (.sumRec motive leftCase' rightCase target) ty := by
  have hrec' := HasTypeSum.sumRec hleft hright hmotive hleftCase' hrightCase htarget
  exact ⟨.sumRecLeft hstep, .convert hrec' hresult⟩

theorem HasTypeSum.sumRecRight_step_preserves
    {ctx : List CoreTerm} {left right motive leftCase rightCase rightCase' target ty : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hmotive : HasTypeSum ctx motive (.pi (.sum left right) (.sort k)))
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (htarget : HasTypeSum ctx target (.sum left right))
    (hresult : ScopedConv ctx.length (.app motive target) ty)
    (hrightCase' : HasTypeSum ctx rightCase'
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hstep : CompatibleStep rightCase rightCase') :
    CompatibleStep (.sumRec motive leftCase rightCase target)
        (.sumRec motive leftCase rightCase' target) ∧
      HasTypeSum ctx (.sumRec motive leftCase rightCase' target) ty := by
  have hrec' := HasTypeSum.sumRec hleft hright hmotive hleftCase hrightCase' htarget
  exact ⟨.sumRecRight hstep, .convert hrec' hresult⟩

theorem HasTypeSum.sumRecTarget_step_preserves
    {ctx : List CoreTerm} {left right motive leftCase rightCase target target' ty : CoreTerm}
    {i j k : Nat} (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hmotive : HasTypeSum ctx motive (.pi (.sum left right) (.sort k)))
    (hleftCase : HasTypeSum ctx leftCase
      (.pi left (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inl (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (hrightCase : HasTypeSum ctx rightCase
      (.pi right (.app (_root_.MiniKernel.liftBy 1 0 motive)
        (.inr (_root_.MiniKernel.liftBy 1 0 (.sum left right)) (.var 0)))))
    (htarget : HasTypeSum ctx target (.sum left right))
    (hresult : ScopedConv ctx.length (.app motive target) ty)
    (htarget' : HasTypeSum ctx target' (.sum left right))
    (hstep : CompatibleStep target target') :
    CompatibleStep (.sumRec motive leftCase rightCase target)
        (.sumRec motive leftCase rightCase target') ∧
      HasTypeSum ctx (.sumRec motive leftCase rightCase target') ty := by
  have hrec' := HasTypeSum.sumRec hleft hright hmotive hleftCase hrightCase htarget'
  have happ' := HasTypeSum.app hmotive htarget'
  have hresultConv : ScopedConv ctx.length (.app motive target') ty := by
    exact ⟨(Conv.app (.refl motive) hstep.toConv.symm).trans hresult.1,
      (HasTypeSum.scoped happ' hctx.scoped).1,
      hresult.2.2⟩
  exact ⟨.sumRecTarget hstep, .convert hrec' hresultConv⟩

/-- Assemble preservation for every compatible step from a `sumRec`: field
steps use recursive preservation, while its two root computations use the
typed injection cases. -/
theorem HasTypeSum.sumRec_compatibleStep_preserves
    {ctx : List CoreTerm} {motive leftCase rightCase target result ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.sumRec motive leftCase rightCase target) ty)
    (hstep : CompatibleStep (.sumRec motive leftCase rightCase target) result)
    (hpreserves : ∀ {source target ty}, HasTypeSum ctx source ty →
      CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx result ty := by
  obtain ⟨left, right, i, j, k, hleft, hright, hmotive, hleftCase,
    hrightCase, htarget, hresult⟩ := htyping.invert_sumRec rfl
  have happ : HasTypeSum ctx (.app motive target) (.sort k) :=
    HasTypeSum.app hmotive htarget
  have hresultScoped : ScopedConv ctx.length (.app motive target) ty := by
    exact ⟨hresult, (HasTypeSum.scoped happ hctx.scoped).1,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  cases hstep with
  | head hhead =>
      cases hhead with
      | sumRecTarget htargetStep =>
          exact (HasTypeSum.sumRecTarget_step_preserves hctx hleft hright hmotive
            hleftCase hrightCase htarget hresultScoped
            (hpreserves htarget (.head htargetStep)) (.head htargetStep)).2
      | sumRecInl _ _ _ annotation payload =>
          exact (HasTypeSum.sumRecInl_convertedAnnotation_root_step_preserves
            hctx hleft hright hmotive hleftCase hrightCase htarget hresultScoped).2
      | sumRecInr _ _ _ annotation payload =>
          exact (HasTypeSum.sumRecInr_convertedAnnotation_root_step_preserves
            hctx hleft hright hmotive hleftCase hrightCase htarget hresultScoped).2
      | _ => cases htyping
  | sumRecMotive hnext =>
      exact (HasTypeSum.sumRecMotive_step_preserves hctx hleft hright hmotive
        hleftCase hrightCase htarget hresultScoped (hpreserves hmotive hnext) hnext).2
  | sumRecLeft hnext =>
      exact (HasTypeSum.sumRecLeft_step_preserves hctx hleft hright hmotive
        hleftCase hrightCase htarget hresultScoped
        (hpreserves hleftCase hnext) hnext).2
  | sumRecRight hnext =>
      exact (HasTypeSum.sumRecRight_step_preserves hctx hleft hright hmotive
        hleftCase hrightCase htarget hresultScoped
        (hpreserves hrightCase hnext) hnext).2
  | sumRecTarget hnext =>
      exact (HasTypeSum.sumRecTarget_step_preserves hctx hleft hright hmotive
        hleftCase hrightCase htarget hresultScoped
        (hpreserves htarget hnext) hnext).2

/-- Formation of a Sum remains typed when its left component reduces. -/
theorem HasTypeSum.sumLeft_step_preserves
    {ctx : List CoreTerm} {left left' right : CoreTerm} {i j : Nat}
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hstep : CompatibleStep left left')
    (hleft' : HasTypeSum ctx left' (.sort i)) :
    CompatibleStep (.sum left right) (.sum left' right) ∧
      HasTypeSum ctx (.sum left' right) (.sort (max i j)) := by
  exact ⟨.sumLeft hstep, .sum hleft' hright⟩

/-- Formation of a Sum remains typed when its right component reduces. -/
theorem HasTypeSum.sumRight_step_preserves
    {ctx : List CoreTerm} {left right right' : CoreTerm} {i j : Nat}
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hstep : CompatibleStep right right')
    (hright' : HasTypeSum ctx right' (.sort j)) :
    CompatibleStep (.sum left right) (.sum left right') ∧
      HasTypeSum ctx (.sum left right') (.sort (max i j)) := by
  exact ⟨.sumRight hstep, .sum hleft hright'⟩

/-- Assemble Sum formation preservation from the recursive preservation cases
for the component steps. This is the structural Sum case for the eventual
all-constructor compatible-step theorem. -/
theorem HasTypeSum.sum_compatibleStep_preserves
    {ctx : List CoreTerm} {left right target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.sum left right) ty)
    (hstep : CompatibleStep (.sum left right) target)
    (hpreserves : ∀ {source target level},
      HasTypeSum ctx source (.sort level) → CompatibleStep source target →
      HasTypeSum ctx target (.sort level)) :
    HasTypeSum ctx target ty := by
  obtain ⟨i, j, hleft, hright, hresult⟩ := htyping.invert_sum_general rfl
  have hresultScope : _root_.MiniKernel.Scoped ctx.length ty :=
    (HasTypeSum.scoped htyping hctx.scoped).2
  rcases CompatibleStep.sum_components hstep with
    ⟨left', rfl, hleftStep⟩ | ⟨right', rfl, hrightStep⟩
  · have hleft' := hpreserves hleft hleftStep
    have hsum' := HasTypeSum.sum hleft' hright
    have hconv : ScopedConv ctx.length (.sort (max i j)) ty := by
      exact ⟨hresult, (HasTypeSum.scoped hsum' hctx.scoped).2, hresultScope⟩
    exact HasTypeSum.convert hsum' hconv
  · have hright' := hpreserves hright hrightStep
    have hsum' := HasTypeSum.sum hleft hright'
    have hconv : ScopedConv ctx.length (.sort (max i j)) ty := by
      exact ⟨hresult, (HasTypeSum.scoped hsum' hctx.scoped).2, hresultScope⟩
    exact HasTypeSum.convert hsum' hconv

/-- Field-indexed variant of Sum formation preservation. Keeping the reduced
field in each hypothesis lets structural inductions pass their exact
component proof without a callback quantified over unrelated source terms. -/
theorem HasTypeSum.sum_compatibleStep_preserves_fields
    {ctx : List CoreTerm} {left right target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.sum left right) ty)
    (hstep : CompatibleStep (.sum left right) target)
    (hleftNext : ∀ {left' level}, CompatibleStep left left' →
      HasTypeSum ctx left (.sort level) → HasTypeSum ctx left' (.sort level))
    (hrightNext : ∀ {right' level}, CompatibleStep right right' →
      HasTypeSum ctx right (.sort level) → HasTypeSum ctx right' (.sort level)) :
    HasTypeSum ctx target ty := by
  obtain ⟨i, j, hleft, hright, hresult⟩ := htyping.invert_sum_general rfl
  have hresultScope : _root_.MiniKernel.Scoped ctx.length ty :=
    (HasTypeSum.scoped htyping hctx.scoped).2
  rcases CompatibleStep.sum_components hstep with
    ⟨left', rfl, hleftStep⟩ | ⟨right', rfl, hrightStep⟩
  · have hleft' := hleftNext hleftStep hleft
    have hsum' := HasTypeSum.sum hleft' hright
    have hconv : ScopedConv ctx.length (.sort (max i j)) ty := by
      exact ⟨hresult, (HasTypeSum.scoped hsum' hctx.scoped).2, hresultScope⟩
    exact HasTypeSum.convert hsum' hconv
  · have hright' := hrightNext hrightStep hright
    have hsum' := HasTypeSum.sum hleft hright'
    have hconv : ScopedConv ctx.length (.sort (max i j)) ty := by
      exact ⟨hresult, (HasTypeSum.scoped hsum' hctx.scoped).2, hresultScope⟩
    exact HasTypeSum.convert hsum' hconv

/-- An inl payload can reduce while preserving its declared Sum type. -/
theorem HasTypeSum.inlValue_step_preserves
    {ctx : List CoreTerm} {left right value value' : CoreTerm} {i j : Nat}
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hvalue : HasTypeSum ctx value left)
    (hstep : CompatibleStep value value')
    (hvalue' : HasTypeSum ctx value' left) :
    CompatibleStep (.inl (.sum left right) value)
        (.inl (.sum left right) value') ∧
      HasTypeSum ctx (.inl (.sum left right) value') (.sum left right) := by
  exact ⟨.inlValue hstep, .inl hleft hright hvalue'⟩

/-- An inr payload can reduce while preserving its declared Sum type. -/
theorem HasTypeSum.inrValue_step_preserves
    {ctx : List CoreTerm} {left right value value' : CoreTerm} {i j : Nat}
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hvalue : HasTypeSum ctx value right)
    (hstep : CompatibleStep value value')
    (hvalue' : HasTypeSum ctx value' right) :
    CompatibleStep (.inr (.sum left right) value)
        (.inr (.sum left right) value') ∧
      HasTypeSum ctx (.inr (.sum left right) value') (.sum left right) := by
  exact ⟨.inrValue hstep, .inr hleft hright hvalue'⟩

/-- Reducing the left summand in an inl annotation transports the payload
typing and then converts the resulting injection back to its original type. -/
theorem HasTypeSum.inlType_left_step_preserves
    {ctx : List CoreTerm} {left left' right value : CoreTerm} {i j : Nat}
    (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hvalue : HasTypeSum ctx value left)
    (hstep : CompatibleStep left left')
    (hleft' : HasTypeSum ctx left' (.sort i)) :
    CompatibleStep (.inl (.sum left right) value)
        (.inl (.sum left' right) value) ∧
      HasTypeSum ctx (.inl (.sum left' right) value) (.sum left right) := by
  have hleftScoped := (HasTypeSum.scoped hleft hctx.scoped).1
  have hleft'Scoped := (HasTypeSum.scoped hleft' hctx.scoped).1
  have hvalue' : HasTypeSum ctx value left' :=
    .convert hvalue ⟨hstep.toConv, hleftScoped, hleft'Scoped⟩
  have hinl' := HasTypeSum.inl hleft' hright hvalue'
  have hinlOld := HasTypeSum.inl hleft hright hvalue
  have htypeConv : Conv (.sum left' right) (.sum left right) :=
    Conv.sum hstep.toConv.symm (.refl right)
  have htypeScoped : ScopedConv ctx.length (.sum left' right) (.sum left right) :=
    ⟨htypeConv, (HasTypeSum.scoped hinl' hctx.scoped).2,
      (HasTypeSum.scoped hinlOld hctx.scoped).2⟩
  exact ⟨.inlType (.sumLeft hstep), .convert hinl' htypeScoped⟩

/-- Reducing the right summand in an inl annotation preserves the payload
typing and converts the injection result back to its original Sum type. -/
theorem HasTypeSum.inlType_right_step_preserves
    {ctx : List CoreTerm} {left right right' value : CoreTerm} {i j : Nat}
    (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hvalue : HasTypeSum ctx value left)
    (hstep : CompatibleStep right right')
    (hright' : HasTypeSum ctx right' (.sort j)) :
    CompatibleStep (.inl (.sum left right) value)
        (.inl (.sum left right') value) ∧
      HasTypeSum ctx (.inl (.sum left right') value) (.sum left right) := by
  have hinl' := HasTypeSum.inl hleft hright' hvalue
  have hinlOld := HasTypeSum.inl hleft hright hvalue
  have htypeConv : Conv (.sum left right') (.sum left right) :=
    Conv.sum (.refl left) hstep.toConv.symm
  have htypeScoped : ScopedConv ctx.length (.sum left right') (.sum left right) :=
    ⟨htypeConv, (HasTypeSum.scoped hinl' hctx.scoped).2,
      (HasTypeSum.scoped hinlOld hctx.scoped).2⟩
  exact ⟨.inlType (.sumRight hstep), .convert hinl' htypeScoped⟩

/-- Reducing the left summand in an inr annotation preserves the payload
typing and converts the injection result back to its original Sum type. -/
theorem HasTypeSum.inrType_left_step_preserves
    {ctx : List CoreTerm} {left left' right value : CoreTerm} {i j : Nat}
    (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hvalue : HasTypeSum ctx value right)
    (hstep : CompatibleStep left left')
    (hleft' : HasTypeSum ctx left' (.sort i)) :
    CompatibleStep (.inr (.sum left right) value)
        (.inr (.sum left' right) value) ∧
      HasTypeSum ctx (.inr (.sum left' right) value) (.sum left right) := by
  have hinr' := HasTypeSum.inr hleft' hright hvalue
  have hinrOld := HasTypeSum.inr hleft hright hvalue
  have htypeConv : Conv (.sum left' right) (.sum left right) :=
    Conv.sum hstep.toConv.symm (.refl right)
  have htypeScoped : ScopedConv ctx.length (.sum left' right) (.sum left right) :=
    ⟨htypeConv, (HasTypeSum.scoped hinr' hctx.scoped).2,
      (HasTypeSum.scoped hinrOld hctx.scoped).2⟩
  exact ⟨.inrType (.sumLeft hstep), .convert hinr' htypeScoped⟩

/-- Reducing the right summand in an inr annotation transports the payload
typing and converts the injection result back to its original Sum type. -/
theorem HasTypeSum.inrType_right_step_preserves
    {ctx : List CoreTerm} {left right right' value : CoreTerm} {i j : Nat}
    (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (hvalue : HasTypeSum ctx value right)
    (hstep : CompatibleStep right right')
    (hright' : HasTypeSum ctx right' (.sort j)) :
    CompatibleStep (.inr (.sum left right) value)
        (.inr (.sum left right') value) ∧
      HasTypeSum ctx (.inr (.sum left right') value) (.sum left right) := by
  have hrightScoped := (HasTypeSum.scoped hright hctx.scoped).1
  have hright'Scoped := (HasTypeSum.scoped hright' hctx.scoped).1
  have hvalue' : HasTypeSum ctx value right' :=
    .convert hvalue ⟨hstep.toConv, hrightScoped, hright'Scoped⟩
  have hinr' := HasTypeSum.inr hleft hright' hvalue'
  have hinrOld := HasTypeSum.inr hleft hright hvalue
  have htypeConv : Conv (.sum left right') (.sum left right) :=
    Conv.sum (.refl left) hstep.toConv.symm
  have htypeScoped : ScopedConv ctx.length (.sum left right') (.sum left right) :=
    ⟨htypeConv, (HasTypeSum.scoped hinr' hctx.scoped).2,
      (HasTypeSum.scoped hinrOld hctx.scoped).2⟩
  exact ⟨.inrType (.sumRight hstep), .convert hinr' htypeScoped⟩

/-- Assemble preservation for any compatible step in an inl, using recursive
preservation of the chosen payload or annotation component. -/
theorem HasTypeSum.inl_compatibleStep_preserves
    {ctx : List CoreTerm} {left right value target ty : CoreTerm} {i j : Nat}
    (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (htyping : HasTypeSum ctx (.inl (.sum left right) value) ty)
    (hstep : CompatibleStep (.inl (.sum left right) value) target)
    (hpreserves : ∀ {source target ty}, HasTypeSum ctx source ty →
      CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨annotatedLeft, annotatedRight, hannotation, hvalue, hresult⟩ :=
    htyping.invert_inl rfl
  cases hannotation
  have hsourceScope := (HasTypeSum.scoped htyping hctx.scoped).2
  have finish (hnew : HasTypeSum ctx target (.sum left right)) :
      HasTypeSum ctx target ty := by
    exact .convert hnew ⟨hresult, (HasTypeSum.scoped hnew hctx.scoped).2, hsourceScope⟩
  rcases CompatibleStep.inl_components hstep with
    ⟨annotation', htarget, hannotationStep⟩ | ⟨value', htarget, hvalueStep⟩
  · rcases CompatibleStep.sum_components hannotationStep with
      ⟨left', hannotationTarget, hleftStep⟩ | ⟨right', hannotationTarget, hrightStep⟩
    · cases htarget
      cases hannotationTarget
      exact finish (HasTypeSum.inlType_left_step_preserves hctx hleft hright hvalue
        hleftStep (hpreserves hleft hleftStep)).2
    · cases htarget
      cases hannotationTarget
      exact finish (HasTypeSum.inlType_right_step_preserves hctx hleft hright hvalue
        hrightStep (hpreserves hright hrightStep)).2
  · cases htarget
    exact finish (HasTypeSum.inlValue_step_preserves hleft hright hvalue
      hvalueStep (hpreserves hvalue hvalueStep)).2

/-- Assemble preservation for any compatible step in an inr, using recursive
preservation of the chosen payload or annotation component. -/
theorem HasTypeSum.inr_compatibleStep_preserves
    {ctx : List CoreTerm} {left right value target ty : CoreTerm} {i j : Nat}
    (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (htyping : HasTypeSum ctx (.inr (.sum left right) value) ty)
    (hstep : CompatibleStep (.inr (.sum left right) value) target)
    (hpreserves : ∀ {source target ty}, HasTypeSum ctx source ty →
      CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨annotatedLeft, annotatedRight, hannotation, hvalue, hresult⟩ :=
    htyping.invert_inr rfl
  cases hannotation
  have hsourceScope := (HasTypeSum.scoped htyping hctx.scoped).2
  have finish (hnew : HasTypeSum ctx target (.sum left right)) :
      HasTypeSum ctx target ty := by
    exact .convert hnew ⟨hresult, (HasTypeSum.scoped hnew hctx.scoped).2, hsourceScope⟩
  rcases CompatibleStep.inr_components hstep with
    ⟨annotation', htarget, hannotationStep⟩ | ⟨value', htarget, hvalueStep⟩
  · rcases CompatibleStep.sum_components hannotationStep with
      ⟨left', hannotationTarget, hleftStep⟩ | ⟨right', hannotationTarget, hrightStep⟩
    · cases htarget
      cases hannotationTarget
      exact finish (HasTypeSum.inrType_left_step_preserves hctx hleft hright hvalue
        hleftStep (hpreserves hleft hleftStep)).2
    · cases htarget
      cases hannotationTarget
      exact finish (HasTypeSum.inrType_right_step_preserves hctx hleft hright hvalue
        hrightStep (hpreserves hright hrightStep)).2
  · cases htarget
    exact finish (HasTypeSum.inrValue_step_preserves hleft hright hvalue
      hvalueStep (hpreserves hvalue hvalueStep)).2


/-- Assemble preservation for any compatible step in an inl, using recursive
preservation of the chosen payload or annotation component. -/
theorem HasTypeSum.inl_compatibleStep_preserves_fields
    {ctx : List CoreTerm} {left right value target ty : CoreTerm} {i j : Nat}
    (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (htyping : HasTypeSum ctx (.inl (.sum left right) value) ty)
    (hstep : CompatibleStep (.inl (.sum left right) value) target)
    (hleftNext : ∀ {left'}, CompatibleStep left left' →
      HasTypeSum ctx left (.sort i) → HasTypeSum ctx left' (.sort i))
    (hrightNext : ∀ {right'}, CompatibleStep right right' →
      HasTypeSum ctx right (.sort j) → HasTypeSum ctx right' (.sort j))
    (hvalueNext : ∀ {value'}, CompatibleStep value value' →
      HasTypeSum ctx value left → HasTypeSum ctx value' left) :
    HasTypeSum ctx target ty := by
  obtain ⟨annotatedLeft, annotatedRight, hannotation, hvalue, hresult⟩ :=
    htyping.invert_inl rfl
  cases hannotation
  have hsourceScope := (HasTypeSum.scoped htyping hctx.scoped).2
  have finish (hnew : HasTypeSum ctx target (.sum left right)) :
      HasTypeSum ctx target ty := by
    exact .convert hnew ⟨hresult, (HasTypeSum.scoped hnew hctx.scoped).2, hsourceScope⟩
  rcases CompatibleStep.inl_components hstep with
    ⟨annotation', htarget, hannotationStep⟩ | ⟨value', htarget, hvalueStep⟩
  · rcases CompatibleStep.sum_components hannotationStep with
      ⟨left', hannotationTarget, hleftStep⟩ | ⟨right', hannotationTarget, hrightStep⟩
    · cases htarget
      cases hannotationTarget
      exact finish (HasTypeSum.inlType_left_step_preserves hctx hleft hright hvalue
        hleftStep (hleftNext hleftStep hleft)).2
    · cases htarget
      cases hannotationTarget
      exact finish (HasTypeSum.inlType_right_step_preserves hctx hleft hright hvalue
        hrightStep (hrightNext hrightStep hright)).2
  · cases htarget
    exact finish (HasTypeSum.inlValue_step_preserves hleft hright hvalue
      hvalueStep (hvalueNext hvalueStep hvalue)).2



/-- Assemble preservation for any compatible step in an inr, using recursive
preservation of the chosen payload or annotation component. -/
theorem HasTypeSum.inr_compatibleStep_preserves_fields
    {ctx : List CoreTerm} {left right value target ty : CoreTerm} {i j : Nat}
    (hctx : ContextOKSum ctx)
    (hleft : HasTypeSum ctx left (.sort i))
    (hright : HasTypeSum ctx right (.sort j))
    (htyping : HasTypeSum ctx (.inr (.sum left right) value) ty)
    (hstep : CompatibleStep (.inr (.sum left right) value) target)
    (hleftNext : ∀ {left'}, CompatibleStep left left' →
      HasTypeSum ctx left (.sort i) → HasTypeSum ctx left' (.sort i))
    (hrightNext : ∀ {right'}, CompatibleStep right right' →
      HasTypeSum ctx right (.sort j) → HasTypeSum ctx right' (.sort j))
    (hvalueNext : ∀ {value'}, CompatibleStep value value' →
      HasTypeSum ctx value right → HasTypeSum ctx value' right) :
    HasTypeSum ctx target ty := by
  obtain ⟨annotatedLeft, annotatedRight, hannotation, hvalue, hresult⟩ :=
    htyping.invert_inr rfl
  cases hannotation
  have hsourceScope := (HasTypeSum.scoped htyping hctx.scoped).2
  have finish (hnew : HasTypeSum ctx target (.sum left right)) :
      HasTypeSum ctx target ty := by
    exact .convert hnew ⟨hresult, (HasTypeSum.scoped hnew hctx.scoped).2, hsourceScope⟩
  rcases CompatibleStep.inr_components hstep with
    ⟨annotation', htarget, hannotationStep⟩ | ⟨value', htarget, hvalueStep⟩
  · rcases CompatibleStep.sum_components hannotationStep with
      ⟨left', hannotationTarget, hleftStep⟩ | ⟨right', hannotationTarget, hrightStep⟩
    · cases htarget
      cases hannotationTarget
      exact finish (HasTypeSum.inrType_left_step_preserves hctx hleft hright hvalue
        hleftStep (hleftNext hleftStep hleft)).2
    · cases htarget
      cases hannotationTarget
      exact finish (HasTypeSum.inrType_right_step_preserves hctx hleft hright hvalue
        hrightStep (hrightNext hrightStep hright)).2
  · cases htarget
    exact finish (HasTypeSum.inrValue_step_preserves hleft hright hvalue
      hvalueStep (hvalueNext hvalueStep hvalue)).2

/-- A reduction in the left endpoint of an identity type preserves its
formation judgment. -/
theorem HasTypeSum.eqLeft_step_preserves
    {ctx : List CoreTerm} {type left left' right ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.eq type left right) ty)
    (hstep : CompatibleStep left left')
    (hleft' : HasTypeSum ctx left' type) :
    CompatibleStep (.eq type left right) (.eq type left' right) ∧
      HasTypeSum ctx (.eq type left' right) ty := by
  obtain ⟨level, htype, _, hright, hresult⟩ := htyping.invert_eq_general rfl
  have heq' := HasTypeSum.eq htype hleft' hright
  have hresultScoped : ScopedConv ctx.length (.sort level) ty := by
    exact ⟨hresult, (HasTypeSum.scoped heq' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.eqLeft hstep, .convert heq' hresultScoped⟩

/-- A reduction in the right endpoint of an identity type preserves its
formation judgment. -/
theorem HasTypeSum.eqRight_step_preserves
    {ctx : List CoreTerm} {type left right right' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.eq type left right) ty)
    (hstep : CompatibleStep right right')
    (hright' : HasTypeSum ctx right' type) :
    CompatibleStep (.eq type left right) (.eq type left right') ∧
      HasTypeSum ctx (.eq type left right') ty := by
  obtain ⟨level, htype, hleft, _, hresult⟩ := htyping.invert_eq_general rfl
  have heq' := HasTypeSum.eq htype hleft hright'
  have hresultScoped : ScopedConv ctx.length (.sort level) ty := by
    exact ⟨hresult, (HasTypeSum.scoped heq' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.eqRight hstep, .convert heq' hresultScoped⟩

/-- A reduction in the carrier of an identity type transports both endpoints
to the new carrier while preserving formation. -/
theorem HasTypeSum.eqType_step_preserves
    {ctx : List CoreTerm} {type type' left right ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.eq type left right) ty)
    (hstep : CompatibleStep type type')
    (htypeNext : ∀ {level}, HasTypeSum ctx type (.sort level) →
      HasTypeSum ctx type' (.sort level)) :
    CompatibleStep (.eq type left right) (.eq type' left right) ∧
      HasTypeSum ctx (.eq type' left right) ty := by
  obtain ⟨level, htype, hleft, hright, hresult⟩ := htyping.invert_eq_general rfl
  have htype' := htypeNext htype
  have hcarrierScoped : ScopedConv ctx.length type type' := by
    exact ⟨hstep.toConv, (HasTypeSum.scoped htype hctx.scoped).1,
      (HasTypeSum.scoped htype' hctx.scoped).1⟩
  have hleft' := HasTypeSum.convert hleft hcarrierScoped
  have hright' := HasTypeSum.convert hright hcarrierScoped
  have heq' := HasTypeSum.eq htype' hleft' hright'
  have hresultScoped : ScopedConv ctx.length (.sort level) ty := by
    exact ⟨hresult, (HasTypeSum.scoped heq' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.eqType hstep, .convert heq' hresultScoped⟩

/-- A reduction in a `refl` value transports both equality endpoints back to
the original result type. -/
theorem HasTypeSum.reflValue_step_preserves
    {ctx : List CoreTerm} {type value value' ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.refl type value) ty)
    (hstep : CompatibleStep value value')
    (hvalue' : HasTypeSum ctx value' type) :
    CompatibleStep (.refl type value) (.refl type value') ∧
      HasTypeSum ctx (.refl type value') ty := by
  obtain ⟨_, htype, _, hresult⟩ := htyping.invert_refl_general rfl
  have hrefl' := HasTypeSum.refl htype hvalue'
  have hresultConv : Conv (.eq type value' value') ty :=
    (Conv.eq (.refl type) hstep.toConv.symm hstep.toConv.symm).trans hresult
  have hresultScoped : ScopedConv ctx.length (.eq type value' value') ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrefl' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.reflValue hstep, .convert hrefl' hresultScoped⟩

/-- A reduction in the carrier of `refl` transports its value typing and
converts the generated equality type back to the original result type. -/
theorem HasTypeSum.reflType_step_preserves
    {ctx : List CoreTerm} {type type' value ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.refl type value) ty)
    (hstep : CompatibleStep type type')
    (htypeNext : ∀ {level}, HasTypeSum ctx type (.sort level) →
      HasTypeSum ctx type' (.sort level)) :
    CompatibleStep (.refl type value) (.refl type' value) ∧
      HasTypeSum ctx (.refl type' value) ty := by
  obtain ⟨level, htype, hvalue, hresult⟩ := htyping.invert_refl_general rfl
  have htype' := htypeNext htype
  have hcarrierScoped : ScopedConv ctx.length type type' := by
    exact ⟨hstep.toConv, (HasTypeSum.scoped htype hctx.scoped).1,
      (HasTypeSum.scoped htype' hctx.scoped).1⟩
  have hvalue' := HasTypeSum.convert hvalue hcarrierScoped
  have hrefl' := HasTypeSum.refl htype' hvalue'
  have hresultConv : Conv (.eq type' value value) ty :=
    (Conv.eq hstep.toConv.symm (.refl value) (.refl value)).trans hresult
  have hresultScoped : ScopedConv ctx.length (.eq type' value value) ty := by
    exact ⟨hresultConv, (HasTypeSum.scoped hrefl' hctx.scoped).2,
      (HasTypeSum.scoped htyping hctx.scoped).2⟩
  exact ⟨.reflType hstep, .convert hrefl' hresultScoped⟩

/-- Assemble preservation for arbitrary compatible changes to an identity
type's carrier or endpoints. -/
theorem HasTypeSum.eq_compatibleStep_preserves
    {ctx : List CoreTerm} {type left right target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.eq type left right) ty)
    (hstep : CompatibleStep (.eq type left right) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨level, htype, hleft, hright, hresult⟩ := htyping.invert_eq_general rfl
  rcases CompatibleStep.eq_components hstep with
    ⟨type', htarget, htypeStep⟩ |
    ⟨left', htarget, hleftStep⟩ |
    ⟨right', htarget, hrightStep⟩
  · cases htarget
    exact (HasTypeSum.eqType_step_preserves hctx htyping htypeStep
      (fun htype => hpreserves hctx htype htypeStep)).2
  · cases htarget
    exact (HasTypeSum.eqLeft_step_preserves hctx htyping hleftStep
      (hpreserves hctx hleft hleftStep)).2
  · cases htarget
    exact (HasTypeSum.eqRight_step_preserves hctx htyping hrightStep
      (hpreserves hctx hright hrightStep)).2

/-- Assemble preservation for arbitrary compatible changes to a reflexivity
term's carrier or value. -/
theorem HasTypeSum.refl_compatibleStep_preserves
    {ctx : List CoreTerm} {type value target ty : CoreTerm}
    (hctx : ContextOKSum ctx)
    (htyping : HasTypeSum ctx (.refl type value) ty)
    (hstep : CompatibleStep (.refl type value) target)
    (hpreserves : ∀ {ctx : List CoreTerm}, ContextOKSum ctx →
      ∀ {source target ty}, HasTypeSum ctx source ty →
        CompatibleStep source target → HasTypeSum ctx target ty) :
    HasTypeSum ctx target ty := by
  obtain ⟨level, htype, hvalue, _⟩ := htyping.invert_refl_general rfl
  rcases CompatibleStep.refl_components hstep with
    ⟨type', htarget, htypeStep⟩ | ⟨value', htarget, hvalueStep⟩
  · cases htarget
    exact (HasTypeSum.reflType_step_preserves hctx htyping htypeStep
      (fun htype => hpreserves hctx htype htypeStep)).2
  · cases htarget
    exact (HasTypeSum.reflValue_step_preserves hctx htyping hvalueStep
      (hpreserves hctx hvalue hvalueStep)).2

theorem unitNatSum_left_iota_preserves_type :
    HasTypeSum [] (.app unitNatLeftCase .star)
      (.app unitNatMotive (.inl unitNatSum .star)) := by
  apply HasTypeSum.sumRecInl_root_preserves unitNatLeftCase_typed
    (.base (.star [])) rfl
  refine ⟨Conv.refl _, ?_, ?_⟩ <;>
    simp [unitNatMotive, unitNatSum, _root_.MiniKernel.liftBy,
      _root_.MiniKernel.Scoped]

theorem unitNatSum_right_iota_preserves_type :
    HasTypeSum [] (.app unitNatRightCase .zero)
      (.app unitNatMotive (.inr unitNatSum .zero)) := by
  apply HasTypeSum.sumRecInr_root_preserves unitNatRightCase_typed
    (.base (.exact (.zero []))) rfl
  refine ⟨Conv.refl _, ?_, ?_⟩ <;>
    simp [unitNatMotive, unitNatSum, _root_.MiniKernel.liftBy,
      _root_.MiniKernel.Scoped]

theorem unitNatSum_left_root_step_preserves :
    CompatibleStep
        (.sumRec unitNatMotive unitNatLeftCase unitNatRightCase
          (.inl unitNatSum .star))
        (.app unitNatLeftCase .star) ∧
      HasTypeSum [] (.app unitNatLeftCase .star)
        (.app unitNatMotive (.inl unitNatSum .star)) := by
  exact HasTypeSum.sumRecInl_root_step_preserves (.base .nil)
    (.base (.unit [])) (.base (.exact (.natTy []))) unitNatMotive_typed
    unitNatLeftCase_typed unitNatRightCase_typed (.base (.star []))

theorem unitNatSum_right_root_step_preserves :
    CompatibleStep
        (.sumRec unitNatMotive unitNatLeftCase unitNatRightCase
          (.inr unitNatSum .zero))
        (.app unitNatRightCase .zero) ∧
      HasTypeSum [] (.app unitNatRightCase .zero)
        (.app unitNatMotive (.inr unitNatSum .zero)) := by
  exact HasTypeSum.sumRecInr_root_step_preserves (.base .nil)
    (.base (.unit [])) (.base (.exact (.natTy []))) unitNatMotive_typed
    unitNatLeftCase_typed unitNatRightCase_typed (.base (.exact (.zero [])))

theorem unitNatSum_dependent_elimination_typed :
    HasTypeSum [] (.sumRec unitNatMotive unitNatLeftCase unitNatRightCase
      (.inl unitNatSum .star))
      (.app unitNatMotive (.inl unitNatSum .star)) := by
  exact .sumRec (.base (.unit [])) (.base (.exact (.natTy [])))
    unitNatMotive_typed unitNatLeftCase_typed unitNatRightCase_typed
    unit_has_left_injection

/-- Head computations preserve exact core typings even when the surrounding
context contains Sum declarations. This Sum-valued result is what lets the
extended judgment avoid assuming a `ContextOKConv` context. -/
theorem HasType.headStep_preserves_typing_sum
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKSum ctx) (htyping : HasType ctx source ty)
    (hstep : HeadStep source target) : HasTypeSum ctx target ty := by
  induction htyping generalizing target with
  | sort _ _ => cases hstep
  | var _ => cases hstep
  | pi _ _ => cases hstep
  | sigma _ _ => cases hstep
  | lam _ _ => cases hstep
  | app hfn harg ihfn _ =>
      cases hstep with
      | appFunction hfunction => exact .app (ihfn hctx hfunction) (.base (.exact harg))
      | beta _ _ _ =>
          exact (HasTypeSum.betaApplication_step_preserves hctx
            (.base (.exact (.app hfn harg)))).2
  | pair _ _ _ _ => cases hstep
  | fst hpair ihpair =>
      cases hstep with
      | fstTarget hpairStep => exact .fst (ihpair hctx hpairStep)
      | fstPair _ first second =>
          exact (HasTypeSum.fstPair_root_preserves hctx
            (.base (.exact (.fst hpair)))).2
  | @snd ctx pair domain codomain hpair ihpair =>
      cases hstep with
      | @sndTarget pair pair' hpairStep =>
          have hpair' := ihpair hctx hpairStep
          have hsnd' := HasTypeSum.snd hpair'
          have htype : Conv
              (_root_.MiniKernel.substTop (.fst pair') codomain)
              (_root_.MiniKernel.substTop (.fst pair) codomain) := by
            simpa only [_root_.MiniKernel.substTop] using
              (Conv.fst (Conv.symm (.step hpairStep))).substAt_replacement
                (term := codomain) 0
          exact .convert hsnd' ⟨htype, (HasTypeSum.scoped hsnd' hctx.scoped).2,
            (HasTypeSum.scoped (.snd (.base (.exact hpair))) hctx.scoped).2⟩
      | sndPair _ _ _ =>
          exact (HasTypeSum.sndPair_root_preserves hctx
            (.base (.exact (.snd hpair)))).2
  | natTy _ => cases hstep
  | zero _ => cases hstep
  | natLit _ _ => cases hstep
  | succ hnumber ihnumber =>
      cases hstep with
      | succ hnumberStep => exact .succ (ihnumber hctx hnumberStep)
  | natRec hmotive hbase hstep htarget _ _ _ ihtarget =>
      cases hstep with
      | natRecTarget htargetStep =>
          have htarget' := ihtarget hctx htargetStep
          have hrec' := HasTypeSum.natRec (.base (.exact hmotive))
            (.base (.exact hbase)) (.base (.exact hstep)) htarget'
          have hsourceScope := (HasTypeSum.scoped
            (.base (.exact (.natRec hmotive hbase hstep htarget))) hctx.scoped).2
          exact .convert hrec' ⟨Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            (HasTypeSum.scoped hrec' hctx.scoped).2, hsourceScope⟩
      | natRecZero _ _ _ =>
          exact (HasTypeSum.natRecZero_root_preserves hctx
            (.base (.exact (.natRec hmotive hbase hstep htarget)))).2
      | natRecSucc _ _ _ _ =>
          exact (HasTypeSum.natRecSucc_root_preserves hctx
            (.base (.exact (.natRec hmotive hbase hstep htarget)))).2
      | natRecNumeralZero _ _ _ =>
          exact (HasTypeSum.natRecNumeralZero_root_preserves hctx
            (.base (.exact (.natRec hmotive hbase hstep htarget)))).2
      | natRecNumeralSucc _ _ _ _ =>
          exact (HasTypeSum.natRecNumeralSucc_root_preserves hctx
            (.base (.exact (.natRec hmotive hbase hstep htarget)))).2
  | empty _ => cases hstep
  | emptyRec hmotive hproof _ ihproof =>
      cases hstep with
      | emptyRecProof hproofStep =>
          exact .emptyRec (.base (.exact hmotive)) (ihproof hctx hproofStep)
  | unit _ => cases hstep
  | star _ => cases hstep
  | unitRec hmotive hproof htarget _ _ ihtarget =>
      cases hstep with
      | unitRecTarget htargetStep =>
          have htarget' := ihtarget hctx htargetStep
          have hrec' := HasTypeSum.unitRec (.base (.exact hmotive))
            (.base (.exact hproof)) htarget'
          have hsourceScope := (HasTypeSum.scoped
            (.base (.exact (.unitRec hmotive hproof htarget))) hctx.scoped).2
          exact .convert hrec' ⟨Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            (HasTypeSum.scoped hrec' hctx.scoped).2, hsourceScope⟩
      | unitRecStar _ _ => exact .base (.exact hproof)
  | eq _ _ _ => cases hstep
  | refl _ _ => cases hstep
  | @eqRec ctx type left motive proof value equation _ _
      htype hleft hmotive hproof hvalue hequation _ _ _ _ _ ihequation =>
      cases hstep with
      | @eqRecTarget _ _ _ _ _ _ equation' hequationStep =>
          have hequation' := ihequation hctx hequationStep
          have hrec' := HasTypeSum.eqRec (.base (.exact htype))
            (.base (.exact hleft)) (.base (.exact hmotive)) (.base (.exact hproof))
            (.base (.exact hvalue)) hequation'
          have hsourceScope := (HasTypeSum.scoped
            (.base (.exact (.eqRec htype hleft hmotive hproof hvalue hequation)))
            hctx.scoped).2
          have hresultConv : Conv
              (.app (.app motive value) equation')
              (.app (.app motive value) equation) :=
            Conv.app (.app (.refl motive) (.refl value))
              (.symm (.step hequationStep))
          exact .convert hrec' ⟨hresultConv,
            (HasTypeSum.scoped hrec' hctx.scoped).2, hsourceScope⟩
      | eqRecRefl _ _ _ _ _ _ _ =>
          exact (HasTypeSum.eqRecRefl_root_preserves hctx
            (.base (.exact (.eqRec htype hleft hmotive hproof hvalue hequation)))).2

/-- Head-step preservation for the conversion-closed core fragment, with a
Sum-valued conclusion and only a scoped context assumption. -/
theorem HasTypeConv.headStep_preserves_typing_sum
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKSum ctx) (htyping : HasTypeConv ctx source ty)
    (hstep : HeadStep source target) : HasTypeSum ctx target ty := by
  induction htyping generalizing target with
  | exact hexact => exact HasType.headStep_preserves_typing_sum hctx hexact hstep
  | convert hbase hconv ih => exact .convert (ih hctx hstep) hconv
  | pi _ _ => cases hstep
  | sigma _ _ => cases hstep
  | lam _ _ => cases hstep
  | app hfn harg ihfn _ =>
      cases hstep with
      | appFunction hfunction => exact .app (ihfn hctx hfunction) (.base harg)
      | beta _ _ _ =>
          exact (HasTypeSum.betaApplication_step_preserves hctx
            (.base (HasTypeConv.app hfn harg))).2
  | pair _ _ _ _ => cases hstep
  | @fst ctx pair domain codomain hpair ihpair =>
      cases hstep with
      | @fstTarget _ pair' hpairStep => exact .fst (ihpair hctx hpairStep)
      | fstPair _ _ _ =>
          exact (HasTypeSum.fstPair_root_preserves hctx
            (.base (HasTypeConv.fst hpair))).2
  | @snd ctx pair domain codomain hpair ihpair =>
      cases hstep with
      | @sndTarget _ pair' hpairStep =>
          have hpair' := ihpair hctx hpairStep
          have hsnd' := HasTypeSum.snd hpair'
          have htype : Conv
              (_root_.MiniKernel.substTop (.fst pair') codomain)
              (_root_.MiniKernel.substTop (.fst pair) codomain) := by
            simpa only [_root_.MiniKernel.substTop] using
              (Conv.fst (Conv.symm (.step hpairStep))).substAt_replacement
                (term := codomain) 0
          exact .convert hsnd' ⟨htype, (HasTypeSum.scoped hsnd' hctx.scoped).2,
            (HasTypeSum.scoped (.base (HasTypeConv.snd hpair)) hctx.scoped).2⟩
      | sndPair _ _ _ =>
          exact (HasTypeSum.sndPair_root_preserves hctx
            (.base (HasTypeConv.snd hpair))).2
  | succ hnumber ihnumber =>
      cases hstep with
      | succ hnumberStep => exact .succ (ihnumber hctx hnumberStep)
  | natRec hmotive hbase hstep htarget _ _ _ ihtarget =>
      cases hstep with
      | natRecTarget htargetStep =>
          have htarget' := ihtarget hctx htargetStep
          have hrec' := HasTypeSum.natRec (.base hmotive) (.base hbase)
            (.base hstep) htarget'
          have hsourceScope := (HasTypeSum.scoped
            (.base (HasTypeConv.natRec hmotive hbase hstep htarget)) hctx.scoped).2
          exact .convert hrec' ⟨Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            (HasTypeSum.scoped hrec' hctx.scoped).2, hsourceScope⟩
      | natRecZero _ _ _ =>
          exact (HasTypeSum.natRecZero_root_preserves hctx
            (.base (HasTypeConv.natRec hmotive hbase hstep htarget))).2
      | natRecSucc _ _ _ _ =>
          exact (HasTypeSum.natRecSucc_root_preserves hctx
            (.base (HasTypeConv.natRec hmotive hbase hstep htarget))).2
      | natRecNumeralZero _ _ _ =>
          exact (HasTypeSum.natRecNumeralZero_root_preserves hctx
            (.base (HasTypeConv.natRec hmotive hbase hstep htarget))).2
      | natRecNumeralSucc _ _ _ _ =>
          exact (HasTypeSum.natRecNumeralSucc_root_preserves hctx
            (.base (HasTypeConv.natRec hmotive hbase hstep htarget))).2
  | empty _ => cases hstep
  | emptyRec hm hp _ ihp =>
      cases hstep with
      | emptyRecProof hproof => exact .emptyRec (.base hm) (ihp hctx hproof)
  | unit _ => cases hstep
  | star _ => cases hstep
  | unitRec hm hp hu _ _ ihu =>
      cases hstep with
      | unitRecTarget htargetStep =>
          have htarget' := ihu hctx htargetStep
          have hresult := HasTypeSum.unitRec (.base hm) (.base hp) htarget'
          exact .convert hresult ⟨Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            (HasTypeSum.scoped hresult hctx.scoped).2,
            (HasTypeSum.scoped (.base (HasTypeConv.unitRec hm hp hu)) hctx.scoped).2⟩
      | unitRecStar _ _ => exact .base hp
  | eq _ _ _ => cases hstep
  | refl _ _ => cases hstep
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation _ _ _ _ _ ihequation =>
      cases hstep with
      | @eqRecTarget _ _ _ _ _ _ equation' hequationStep =>
          have hequation' := ihequation hctx hequationStep
          have hresult := HasTypeSum.eqRec (.base htype) (.base hleft)
            (.base hmotive) (.base hproof) (.base hvalue) hequation'
          have hresultType : Conv (.app (.app motive value) equation')
              (.app (.app motive value) equation) := by
            exact Conv.app (Conv.app (.refl motive) (.refl value))
              (Conv.symm (.step hequationStep))
          exact .convert hresult ⟨hresultType,
            (HasTypeSum.scoped hresult hctx.scoped).2,
            (HasTypeSum.scoped (.base (HasTypeConv.eqRec htype hleft hmotive hproof
              hvalue hequation)) hctx.scoped).2⟩
      | @eqRecRefl _ _ _ _ _ reflType reflValue =>
          exact (HasTypeSum.eqRecRefl_root_preserves hctx
            (.base (HasTypeConv.eqRec htype hleft hmotive hproof hvalue hequation))).2

/-- Every modeled head computation preserves the full Sum typing judgment. -/
theorem HasTypeSum.headStep_preserves_typing
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKSum ctx) (htyping : HasTypeSum ctx source ty)
    (hstep : HeadStep source target) : HasTypeSum ctx target ty := by
  induction htyping generalizing target with
  | base hbase => exact HasTypeConv.headStep_preserves_typing_sum hctx hbase hstep
  | convert hbase hconv ih => exact .convert (ih hctx hstep) hconv
  | pi _ _ => cases hstep
  | sigma _ _ => cases hstep
  | pair _ _ _ _ => cases hstep
  | @fst ctx pair domain codomain hpair ihpair =>
      cases hstep with
      | @fstTarget _ pair' hpairStep => exact .fst (ihpair hctx hpairStep)
      | fstPair _ _ _ =>
          exact (HasTypeSum.fstPair_root_preserves hctx (.fst hpair)).2
  | @snd ctx pair domain codomain hpair ihpair =>
      cases hstep with
      | @sndTarget _ pair' hpairStep =>
          have hpair' := ihpair hctx hpairStep
          have hsnd' := HasTypeSum.snd hpair'
          have htype : Conv
              (_root_.MiniKernel.substTop (.fst pair') codomain)
              (_root_.MiniKernel.substTop (.fst pair) codomain) := by
            simpa only [_root_.MiniKernel.substTop] using
              (Conv.fst (Conv.symm (.step hpairStep))).substAt_replacement
                (term := codomain) 0
          exact .convert hsnd' ⟨htype, (HasTypeSum.scoped hsnd' hctx.scoped).2,
            (HasTypeSum.scoped (.snd hpair) hctx.scoped).2⟩
      | sndPair _ _ _ =>
          exact (HasTypeSum.sndPair_root_preserves hctx (.snd hpair)).2
  | succ hnumber ihnumber =>
      cases hstep with
      | succ hnumberStep => exact .succ (ihnumber hctx hnumberStep)
  | @natRec ctx motive base step target level hmotive hbase hstep htarget
      ihmotive ihbase ihstep ihtarget =>
      cases hstep with
      | natRecTarget htargetStep =>
          have htarget' := ihtarget hctx htargetStep
          have hrec' := HasTypeSum.natRec hmotive hbase hstep htarget'
          have hsource := HasTypeSum.natRec hmotive hbase hstep htarget
          exact .convert hrec' ⟨Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            (HasTypeSum.scoped hrec' hctx.scoped).2,
            (HasTypeSum.scoped hsource hctx.scoped).2⟩
      | natRecZero _ _ _ =>
          exact (HasTypeSum.natRecZero_root_preserves hctx
            (HasTypeSum.natRec hmotive hbase hstep htarget)).2
      | natRecSucc _ _ _ _ =>
          exact (HasTypeSum.natRecSucc_root_preserves hctx
            (HasTypeSum.natRec hmotive hbase hstep htarget)).2
      | natRecNumeralZero _ _ _ =>
          exact (HasTypeSum.natRecNumeralZero_root_preserves hctx
            (HasTypeSum.natRec hmotive hbase hstep htarget)).2
      | natRecNumeralSucc _ _ _ _ =>
          exact (HasTypeSum.natRecNumeralSucc_root_preserves hctx
            (HasTypeSum.natRec hmotive hbase hstep htarget)).2
  | empty _ => cases hstep
  | emptyRec hmotive hproof ihM ihproof =>
      cases hstep with
      | emptyRecProof hproofStep =>
          exact .emptyRec hmotive (ihproof hctx hproofStep)
  | unit _ => cases hstep
  | star _ => cases hstep
  | @unitRec ctx motive proof target level hmotive hproof htarget
      ihmotive ihproof ihtarget =>
      cases hstep with
      | unitRecTarget htargetStep =>
          have htarget' := ihtarget hctx htargetStep
          have hrec' := HasTypeSum.unitRec hmotive hproof htarget'
          have hsource := HasTypeSum.unitRec hmotive hproof htarget
          exact .convert hrec' ⟨Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            (HasTypeSum.scoped hrec' hctx.scoped).2,
            (HasTypeSum.scoped hsource hctx.scoped).2⟩
      | unitRecStar _ _ => exact hproof
  | eq _ _ _ => cases hstep
  | refl _ _ => cases hstep
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      cases hstep with
      | @eqRecTarget _ _ _ _ _ _ equation' hequationStep =>
          have hequation' := ihequation hctx hequationStep
          have hresult := HasTypeSum.eqRec htype hleft hmotive hproof hvalue hequation'
          have hresultType : Conv (.app (.app motive value) equation')
              (.app (.app motive value) equation) :=
            Conv.app (Conv.app (.refl motive) (.refl value))
              (Conv.symm (.step hequationStep))
          have hsource := HasTypeSum.eqRec htype hleft hmotive hproof hvalue hequation
          exact .convert hresult ⟨hresultType,
            (HasTypeSum.scoped hresult hctx.scoped).2,
            (HasTypeSum.scoped hsource hctx.scoped).2⟩
      | @eqRecRefl _ _ _ _ _ reflType reflValue =>
          exact (HasTypeSum.eqRecRefl_root_preserves hctx
            (HasTypeSum.eqRec htype hleft hmotive hproof hvalue hequation)).2
  | lam _ _ => cases hstep
  | app hfn harg ihfn _ =>
      cases hstep with
      | appFunction hfunction => exact .app (ihfn hctx hfunction) harg
      | beta _ _ _ =>
          exact (HasTypeSum.betaApplication_step_preserves hctx (.app hfn harg)).2
  | sum _ _ => cases hstep
  | inl _ _ _ => cases hstep
  | inr _ _ _ => cases hstep
  | @sumRec ctx left right motive leftCase rightCase target leftLevel rightLevel
      motiveLevel hleft hright hmotive hleftCase hrightCase htarget
      _ _ _ _ _ ihtarget =>
      cases hstep with
      | sumRecTarget htargetStep =>
          have htarget' := ihtarget hctx htargetStep
          have hrec' := HasTypeSum.sumRec hleft hright hmotive
            hleftCase hrightCase htarget'
          have hsource := HasTypeSum.sumRec hleft hright hmotive
            hleftCase hrightCase htarget
          exact .convert hrec' ⟨Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            (HasTypeSum.scoped hrec' hctx.scoped).2,
            (HasTypeSum.scoped hsource hctx.scoped).2⟩
      | sumRecInl _ _ _ annotation payload =>
          have happ := HasTypeSum.app hmotive htarget
          have hresultScoped : ScopedConv ctx.length
              (.app motive (.inl annotation payload))
              (.app motive (.inl annotation payload)) := by
            exact ⟨Conv.refl _, (HasTypeSum.scoped happ hctx.scoped).1,
              (HasTypeSum.scoped happ hctx.scoped).1⟩
          exact (HasTypeSum.sumRecInl_convertedAnnotation_root_step_preserves
            hctx hleft hright hmotive hleftCase hrightCase htarget hresultScoped).2
      | sumRecInr _ _ _ annotation payload =>
          have happ := HasTypeSum.app hmotive htarget
          have hresultScoped : ScopedConv ctx.length
              (.app motive (.inr annotation payload))
              (.app motive (.inr annotation payload)) := by
            exact ⟨Conv.refl _, (HasTypeSum.scoped happ hctx.scoped).1,
              (HasTypeSum.scoped happ hctx.scoped).1⟩
          exact (HasTypeSum.sumRecInr_convertedAnnotation_root_step_preserves
            hctx hleft hright hmotive hleftCase hrightCase htarget hresultScoped).2

private theorem HasTypeSum.no_let
    {ctx : List CoreTerm} {term ty type value body : CoreTerm}
    (htyping : HasTypeSum ctx term ty)
    (hterm : term = .letE type value body) : False := by
  induction htyping generalizing type value body with
  | base hbase =>
      cases hterm
      have hsubject := hbase.subject_in_typing_fragment
      cases hsubject
  | convert _ _ ih => exact ih hterm
  | _ => cases hterm

theorem HasTypeSum.no_const
    {ctx : List CoreTerm} {term ty : CoreTerm} {name : String}
    (htyping : HasTypeSum ctx term ty) (hterm : term = .const name) : False := by
  induction htyping generalizing name with
  | base hbase =>
      cases hterm
      have hsubject := hbase.subject_in_typing_fragment
      cases hsubject
  | convert _ _ ih => exact ih hterm
  | _ => cases hterm

theorem HasTypeSum.invert_natLit_type
    {ctx : List CoreTerm} {term ty : CoreTerm} {number : Nat}
    (htyping : HasTypeSum ctx term ty) (hterm : term = .natLit number) :
    Conv .natTy ty := by
  induction htyping generalizing number with
  | base hbase => exact hbase.invert_natLit_type hterm
  | convert _ hconv ih => exact (ih hterm).trans hconv.1
  | _ => cases hterm

/-- Compatible-step preservation for embedded core typings under Sum-valid
contexts. -/
theorem HasTypeConv.compatibleStep_preserves_typing_sum
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKSum ctx) (htyping : HasTypeConv ctx source ty)
    (hstep : CompatibleStep source target) : HasTypeSum ctx target ty := by
  induction hstep generalizing ctx ty hctx with
  | head hhead => exact HasTypeConv.headStep_preserves_typing_sum hctx htyping hhead
  | sigmaRecSigmaTy _ _ =>
      have hsubject := htyping.subject_in_typing_fragment
      cases hsubject
  | sigmaRecMotive _ _ =>
      have hsubject := htyping.subject_in_typing_fragment
      cases hsubject
  | sigmaRecBranch _ _ =>
      have hsubject := htyping.subject_in_typing_fragment
      cases hsubject
  | sigmaRecTarget _ _ =>
      have hsubject := htyping.subject_in_typing_fragment
      cases hsubject
  | @appFunction fn fn' arg hfield ih =>
      exact HasTypeConv.appFunction_step_preserves_typing_sum hctx htyping hfield
        (fun hfn => ih hctx hfn)
  | @appArgument fn arg arg' hfield ih =>
      exact HasTypeConv.appArgument_step_preserves_typing_sum hctx htyping hfield
        (fun harg => ih hctx harg)
  | lamDomain hfield ih =>
      exact HasTypeConv.lamDomain_step_preserves_typing_sum hctx htyping hfield
        (fun hdomain => ih hctx hdomain)
  | lamBody hfield ih =>
      obtain ⟨_, _, hdomain, _, _⟩ := htyping.invert_lambda_general rfl
      exact HasTypeConv.lamBody_step_preserves_typing_sum hctx htyping hfield
        (fun hbody => ih (.extend hctx (.base hdomain)) hbody)
  | piDomain hfield ih =>
      exact HasTypeConv.piDomain_step_preserves_typing_sum hctx htyping hfield
        (fun hdomain => ih hctx hdomain)
  | piCodomain hfield ih =>
      obtain ⟨_, _, hdomain, _, _⟩ := htyping.invert_pi_general rfl
      exact HasTypeConv.piCodomain_step_preserves_typing_sum hctx htyping hfield
        (fun hcodomain => ih (.extend hctx (.base hdomain)) hcodomain)
  | letType => exact False.elim (HasTypeSum.no_let (.base htyping) rfl)
  | letValue => exact False.elim (HasTypeSum.no_let (.base htyping) rfl)
  | letBody => exact False.elim (HasTypeSum.no_let (.base htyping) rfl)
  | sigmaDomain hfield ih =>
      exact HasTypeConv.sigmaDomain_step_preserves_typing_sum hctx htyping hfield
        (fun hdomain => ih hctx hdomain)
  | sigmaCodomain hfield ih =>
      obtain ⟨_, _, hdomain, _, _⟩ := htyping.invert_sigma_general rfl
      exact HasTypeConv.sigmaCodomain_step_preserves_typing_sum hctx htyping hfield
        (fun hcodomain => ih (.extend hctx (.base hdomain)) hcodomain)
  | succ hfield ih =>
      exact HasTypeConv.succ_step_preserves_typing_sum hctx htyping hfield
        (fun hnumber => ih hctx hnumber)
  | natRecMotive hfield ih =>
      exact HasTypeConv.natRecMotive_step_preserves_typing_sum hctx htyping hfield
        (fun hmotive => ih hctx hmotive)
  | natRecBase hfield ih =>
      exact HasTypeConv.natRecBase_step_preserves_typing_sum hctx htyping hfield
        (fun hbase => ih hctx hbase)
  | natRecStep hfield ih =>
      exact HasTypeConv.natRecStep_step_preserves_typing_sum hctx htyping hfield
        (fun hstepType => ih hctx hstepType)
  | natRecTarget hfield ih =>
      exact HasTypeConv.natRecTarget_step_preserves_typing_sum hctx htyping hfield
        (fun htarget => ih hctx htarget)
  | eqType hfield ih =>
      exact HasTypeConv.eqType_step_preserves_typing_sum hctx htyping hfield
        (fun htype => ih hctx htype)
  | eqLeft hfield ih =>
      exact HasTypeConv.eqLeft_step_preserves_typing_sum hctx htyping hfield
        (fun hleft => ih hctx hleft)
  | eqRight hfield ih =>
      exact HasTypeConv.eqRight_step_preserves_typing_sum hctx htyping hfield
        (fun hright => ih hctx hright)
  | reflType hfield ih =>
      exact HasTypeConv.reflType_step_preserves_typing_sum hctx htyping hfield
        (fun htype => ih hctx htype)
  | reflValue hfield ih =>
      exact HasTypeConv.reflValue_step_preserves_typing_sum hctx htyping hfield
        (fun hvalue => ih hctx hvalue)
  | eqRecType hfield ih =>
      exact HasTypeConv.eqRecType_step_preserves_typing_sum hctx htyping hfield
        (fun htype => ih hctx htype)
  | eqRecLeft hfield ih =>
      exact HasTypeConv.eqRecLeft_step_preserves_typing_sum hctx htyping hfield
        (fun hleft => ih hctx hleft)
  | eqRecMotive hfield ih =>
      exact HasTypeConv.eqRecMotive_step_preserves_typing_sum hctx htyping hfield
        (fun hmotive => ih hctx hmotive)
  | eqRecProof hfield ih =>
      exact HasTypeConv.eqRecProof_step_preserves_typing_sum hctx htyping hfield
        (fun hproof => ih hctx hproof)
  | eqRecValue hfield ih =>
      exact HasTypeConv.eqRecValue_step_preserves_typing_sum hctx htyping hfield
        (fun hvalue => ih hctx hvalue)
  | eqRecEquation hfield ih =>
      exact HasTypeConv.eqRecEquation_step_preserves_typing_sum hctx htyping hfield
        (fun hequation => ih hctx hequation)
  | emptyRecMotive hfield ih =>
      exact HasTypeConv.emptyRecMotive_step_preserves_typing_sum hctx htyping hfield
        (fun hmotive => ih hctx hmotive)
  | emptyRecProof hfield ih =>
      exact HasTypeConv.emptyRecProof_step_preserves_typing_sum hctx htyping hfield
        (fun hproof => ih hctx hproof)
  | unitRecMotive hfield ih =>
      exact HasTypeConv.unitRecMotive_step_preserves_typing_sum hctx htyping hfield
        (fun hmotive => ih hctx hmotive)
  | unitRecProof hfield ih =>
      exact HasTypeConv.unitRecProof_step_preserves_typing_sum hctx htyping hfield
        (fun hproof => ih hctx hproof)
  | unitRecValue hfield ih =>
      exact HasTypeConv.unitRecTarget_step_preserves_typing_sum hctx htyping hfield
        (fun htarget => ih hctx htarget)
  | @pairType type type' first second hfield ih =>
      obtain ⟨_, _, domain, codomain, hannotation, hdomain, hcodomain,
        hfirst, hsecond, hresult⟩ :=
        htyping.invert_pair_general rfl
      cases hannotation
      rcases CompatibleStep.sigma_components hfield with
        ⟨domain', htarget, hdomainStep⟩ | ⟨codomain', htarget, hcodomainStep⟩
      · cases htarget
        have hsigmaNext := ih hctx (.sigma hdomain hcodomain)
        obtain ⟨_, _, hdomainNext, hcodomainNext, _⟩ :=
          hsigmaNext.invert_sigma_general rfl
        have hdomainConv : ScopedConv ctx.length domain domain' := by
          exact ⟨hdomainStep.toConv, (HasTypeConv.scoped hdomain hctx.scoped).1,
            (HasTypeSum.scoped hdomainNext hctx.scoped).1⟩
        have hfirstNext := HasTypeSum.convert (.base hfirst) hdomainConv
        have hpairNext := HasTypeSum.pair hdomainNext hcodomainNext hfirstNext
          (.base hsecond)
        have hresultScoped : ScopedConv ctx.length (.sigma domain' codomain) ty := by
          exact ⟨(Conv.sigma hdomainStep.toConv.symm (.refl codomain)).trans hresult,
            (HasTypeSum.scoped hpairNext hctx.scoped).2,
            (HasTypeConv.scoped htyping hctx.scoped).2⟩
        exact .convert hpairNext hresultScoped
      · cases htarget
        have hsigmaNext := ih hctx (.sigma hdomain hcodomain)
        obtain ⟨_, _, hdomainNext, hcodomainNext, _⟩ :=
          hsigmaNext.invert_sigma_general rfl
        have hfirstScope := (HasTypeConv.scoped hfirst hctx.scoped).1
        have hbodyScope : ContextScoped (domain :: ctx) := by
          exact .cons hctx.scoped ((HasTypeConv.scoped hdomain hctx.scoped).1)
        have hcodomainNextScope :=
          (HasTypeSum.scoped hcodomainNext hbodyScope).1
        have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
            (_root_.MiniKernel.substTop first codomain') :=
          _root_.MiniKernel.substTop_preserves_scoped ctx.length first codomain'
            hfirstScope hcodomainNextScope
        have hsecondConv : ScopedConv ctx.length
            (_root_.MiniKernel.substTop first codomain)
            (_root_.MiniKernel.substTop first codomain') := by
          refine ⟨hcodomainStep.toConv.substAt first 0,
            (HasTypeConv.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
        have hsecondNext := HasTypeSum.convert (.base hsecond) hsecondConv
        have hpairNext := HasTypeSum.pair hdomainNext hcodomainNext
          (.base hfirst) hsecondNext
        have hresultScoped : ScopedConv ctx.length (.sigma domain codomain') ty := by
          exact ⟨(Conv.sigma (.refl domain) hcodomainStep.toConv.symm).trans hresult,
            (HasTypeSum.scoped hpairNext hctx.scoped).2,
            (HasTypeConv.scoped htyping hctx.scoped).2⟩
        exact .convert hpairNext hresultScoped
  | pairFirst hfield ih =>
      obtain ⟨_, _, _, _, hannotation, _, _, _, _, _⟩ :=
        htyping.invert_pair_general rfl
      cases hannotation
      exact HasTypeConv.pairFirst_step_preserves_typing_sum hctx htyping hfield
        (fun hfirst => ih hctx hfirst)
  | pairSecond hfield ih =>
      obtain ⟨_, _, _, _, hannotation, _, _, _, _, _⟩ :=
        htyping.invert_pair_general rfl
      cases hannotation
      exact HasTypeConv.pairSecond_step_preserves_typing_sum hctx htyping hfield
        (fun hsecond => ih hctx hsecond)
  | fst hfield ih =>
      exact HasTypeConv.fst_step_preserves_typing_sum hctx htyping hfield
        (fun hpair => ih hctx hpair)
  | snd hfield ih =>
      exact HasTypeConv.snd_step_preserves_typing_sum hctx htyping hfield
        (fun hpair => ih hctx hpair)
  | sumLeft => cases htyping.subject_in_typing_fragment
  | sumRight => cases htyping.subject_in_typing_fragment
  | inlType => cases htyping.subject_in_typing_fragment
  | inlValue => cases htyping.subject_in_typing_fragment
  | inrType => cases htyping.subject_in_typing_fragment
  | inrValue => cases htyping.subject_in_typing_fragment
  | sumRecMotive => cases htyping.subject_in_typing_fragment
  | sumRecLeft => cases htyping.subject_in_typing_fragment
  | sumRecRight => cases htyping.subject_in_typing_fragment
  | sumRecTarget => cases htyping.subject_in_typing_fragment
  | natLitZero =>
      have htype := htyping.invert_natLit_type rfl
      have hzero : HasTypeSum ctx .zero .natTy := .base (.exact (.zero ctx))
      exact .convert hzero ⟨htype, (HasTypeSum.scoped hzero hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | natLitSucc number =>
      have htype := htyping.invert_natLit_type rfl
      have hsucc : HasTypeSum ctx (.succ (.natLit number)) .natTy :=
        .succ (.base (.exact (.natLit ctx number)))
      exact .convert hsucc ⟨htype, (HasTypeSum.scoped hsucc hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩

/-- The inherited sum language has no typing constructor for `SigmaRec`. -/
theorem HasTypeSum.noSigmaRec
    {ctx : List CoreTerm} {term ty sigmaTy motive branch target : CoreTerm}
    (htyping : HasTypeSum ctx term ty)
    (hterm : term = .sigmaRec sigmaTy motive branch target) : False := by
  induction htyping generalizing sigmaTy motive branch target with
  | base hbase =>
      have hsubject := hbase.subject_in_typing_fragment
      cases hterm
      cases hsubject
  | convert _ _ ih => exact ih hterm
  | _ => cases hterm

/-- Compatible-step preservation for the complete extended typing judgment. -/
theorem HasTypeSum.compatibleStep_preserves_typing
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKSum ctx) (htyping : HasTypeSum ctx source ty)
    (hstep : CompatibleStep source target) : HasTypeSum ctx target ty := by
  induction hstep generalizing ctx ty hctx with
  | head hhead => exact HasTypeSum.headStep_preserves_typing hctx htyping hhead
  | sigmaRecSigmaTy _ _ =>
      exact False.elim (htyping.noSigmaRec rfl)
  | sigmaRecMotive _ _ =>
      exact False.elim (htyping.noSigmaRec rfl)
  | sigmaRecBranch _ _ =>
      exact False.elim (htyping.noSigmaRec rfl)
  | sigmaRecTarget _ _ =>
      exact False.elim (htyping.noSigmaRec rfl)
  | @appFunction fn fn' arg hfield ih =>
      exact (HasTypeSum.appFunction_step_preserves hctx htyping hfield
        (fun hfn => ih hctx hfn)).2
  | @appArgument fn arg arg' hfield ih =>
      exact (HasTypeSum.appArgument_step_preserves hctx htyping hfield
        (fun harg => ih hctx harg)).2
  | lamDomain hfield ih =>
      exact (HasTypeSum.lamDomain_step_preserves hctx htyping hfield
        (fun hdomain => ih hctx hdomain)).2
  | lamBody hfield ih =>
      obtain ⟨_, _, hdomain, _, _⟩ := htyping.invert_lambda_general rfl
      exact (HasTypeSum.lamBody_step_preserves hctx htyping hfield
        (fun hbody => ih (.extend hctx hdomain) hbody)).2
  | piDomain hfield ih =>
      exact (HasTypeSum.piDomain_step_preserves hctx htyping hfield
        (fun hdomain => ih hctx hdomain)).2
  | piCodomain hfield ih =>
      obtain ⟨_, _, hdomain, _, _⟩ := htyping.invert_pi_general rfl
      exact (HasTypeSum.piCodomain_step_preserves hctx htyping hfield
        (fun hcodomain => ih (.extend hctx hdomain) hcodomain)).2
  | letType => exact False.elim (HasTypeSum.no_let htyping rfl)
  | letValue => exact False.elim (HasTypeSum.no_let htyping rfl)
  | letBody => exact False.elim (HasTypeSum.no_let htyping rfl)
  | sigmaDomain hfield ih =>
      exact (HasTypeSum.sigmaDomain_step_preserves hctx htyping hfield
        (fun hdomain => ih hctx hdomain)).2
  | sigmaCodomain hfield ih =>
      obtain ⟨_, _, hdomain, _, _⟩ := htyping.invert_sigma_general rfl
      exact (HasTypeSum.sigmaCodomain_step_preserves hctx htyping hfield
        (fun hcodomain => ih (.extend hctx hdomain) hcodomain)).2
  | succ hfield ih =>
      obtain ⟨hnumber, _⟩ := htyping.invert_succ_general rfl
      exact (HasTypeSum.succ_step_preserves hctx htyping hfield
        (ih hctx hnumber)).2
  | natRecMotive hfield ih =>
      obtain ⟨_, hmotive, _, _, _, _⟩ := htyping.invert_natRec_general rfl
      exact (HasTypeSum.natRecMotive_field_step_preserves hctx htyping hfield
        (ih hctx hmotive)).2
  | natRecBase hfield ih =>
      obtain ⟨_, _, hbase, _, _, _⟩ := htyping.invert_natRec_general rfl
      exact (HasTypeSum.natRecBase_step_preserves hctx htyping hfield
        (ih hctx hbase)).2
  | natRecStep hfield ih =>
      obtain ⟨_, _, _, hstepType, _, _⟩ := htyping.invert_natRec_general rfl
      exact (HasTypeSum.natRecStep_step_preserves hctx htyping hfield
        (ih hctx hstepType)).2
  | natRecTarget hfield ih =>
      obtain ⟨_, _, _, _, htarget, _⟩ := htyping.invert_natRec_general rfl
      exact (HasTypeSum.natRecTarget_step_preserves hctx htyping hfield
        (ih hctx htarget)).2
  | eqType hfield ih =>
      exact (HasTypeSum.eqType_step_preserves hctx htyping hfield
        (fun htype => ih hctx htype)).2
  | eqLeft hfield ih =>
      obtain ⟨_, _, hleft, _, _⟩ := htyping.invert_eq_general rfl
      exact (HasTypeSum.eqLeft_step_preserves hctx htyping hfield
        (ih hctx hleft)).2
  | eqRight hfield ih =>
      obtain ⟨_, _, _, hright, _⟩ := htyping.invert_eq_general rfl
      exact (HasTypeSum.eqRight_step_preserves hctx htyping hfield
        (ih hctx hright)).2
  | reflType hfield ih =>
      exact (HasTypeSum.reflType_step_preserves hctx htyping hfield
        (fun htype => ih hctx htype)).2
  | reflValue hfield ih =>
      obtain ⟨_, _, hvalue, _⟩ := htyping.invert_refl_general rfl
      exact (HasTypeSum.reflValue_step_preserves hctx htyping hfield
        (ih hctx hvalue)).2
  | eqRecType hfield ih =>
      exact (HasTypeSum.eqRecType_step_preserves hctx htyping hfield
        (fun htype => ih hctx htype)).2
  | eqRecLeft hfield ih =>
      obtain ⟨_, motiveLevel, _, hleft, _, _, _, _, _⟩ := htyping.invert_eqRec_general rfl
      exact (HasTypeSum.eqRecLeft_step_preserves hctx htyping hfield
        (motiveLevel := motiveLevel) (ih hctx hleft)).2
  | eqRecMotive hfield ih =>
      obtain ⟨_, _, _, _, hmotive, _, _, _, _⟩ := htyping.invert_eqRec_general rfl
      exact (HasTypeSum.eqRecMotive_step_preserves hctx htyping hfield
        (ih hctx hmotive)).2
  | eqRecProof hfield ih =>
      obtain ⟨_, _, _, _, _, hproof, _, _, _⟩ := htyping.invert_eqRec_general rfl
      exact (HasTypeSum.eqRecProof_step_preserves hctx htyping hfield
        (ih hctx hproof)).2
  | eqRecValue hfield ih =>
      obtain ⟨_, _, _, _, _, _, hvalue, _, _⟩ := htyping.invert_eqRec_general rfl
      exact (HasTypeSum.eqRecValue_step_preserves hctx htyping hfield
        (ih hctx hvalue)).2
  | eqRecEquation hfield ih =>
      obtain ⟨_, _, _, _, _, _, _, hequation, _⟩ := htyping.invert_eqRec_general rfl
      exact (HasTypeSum.eqRecEquation_step_preserves hctx htyping hfield
        (ih hctx hequation)).2
  | emptyRecMotive hfield ih =>
      exact (HasTypeSum.emptyRecMotive_step_preserves hctx htyping hfield
        (fun hmotive => ih hctx hmotive)).2
  | emptyRecProof hfield ih =>
      obtain ⟨_, _, hproof, _⟩ := htyping.invert_emptyRec_general rfl
      exact (HasTypeSum.emptyRecProof_step_preserves hctx htyping hfield
        (ih hctx hproof)).2
  | unitRecMotive hfield ih =>
      obtain ⟨_, hmotive, _, _, _⟩ := htyping.invert_unitRec_general rfl
      exact (HasTypeSum.unitRecMotive_step_preserves hctx htyping hfield
        (fun hm => ih hctx hm)).2
  | unitRecProof hfield ih =>
      obtain ⟨_, _, hproof, _, _⟩ := htyping.invert_unitRec_general rfl
      exact (HasTypeSum.unitRecProof_step_preserves hctx htyping hfield
        (ih hctx hproof)).2
  | unitRecValue hfield ih =>
      obtain ⟨_, _, _, htarget, _⟩ := htyping.invert_unitRec_general rfl
      exact (HasTypeSum.unitRecTarget_step_preserves hctx htyping hfield
        (ih hctx htarget)).2
  | @pairType type type' first second hfield ih =>
      obtain ⟨_, _, domain, codomain, hannotation, hdomain, hcodomain,
        hfirst, hsecond, hresult⟩ := htyping.invert_pair_general rfl
      cases hannotation
      rcases CompatibleStep.sigma_components hfield with
        ⟨domain', htarget, hdomainStep⟩ | ⟨codomain', htarget, hcodomainStep⟩
      · cases htarget
        have hsigmaNext := ih hctx (.sigma hdomain hcodomain)
        obtain ⟨_, _, hdomainNext, hcodomainNext, _⟩ :=
          hsigmaNext.invert_sigma_general rfl
        have hdomainConv : ScopedConv ctx.length domain domain' := by
          exact ⟨hdomainStep.toConv, (HasTypeSum.scoped hdomain hctx.scoped).1,
            (HasTypeSum.scoped hdomainNext hctx.scoped).1⟩
        have hfirstNext := HasTypeSum.convert hfirst hdomainConv
        have hpairNext := HasTypeSum.pair hdomainNext hcodomainNext hfirstNext hsecond
        have hresultScoped : ScopedConv ctx.length (.sigma domain' codomain) ty := by
          exact ⟨(Conv.sigma hdomainStep.toConv.symm (.refl codomain)).trans hresult,
            (HasTypeSum.scoped hpairNext hctx.scoped).2,
            (HasTypeSum.scoped htyping hctx.scoped).2⟩
        exact .convert hpairNext hresultScoped
      · cases htarget
        have hsigmaNext := ih hctx (.sigma hdomain hcodomain)
        obtain ⟨_, _, hdomainNext, hcodomainNext, _⟩ :=
          hsigmaNext.invert_sigma_general rfl
        have hfirstScope := (HasTypeSum.scoped hfirst hctx.scoped).1
        have hbodyScope : ContextScoped (domain :: ctx) :=
          .cons hctx.scoped ((HasTypeSum.scoped hdomain hctx.scoped).1)
        have hcodomainNextScope := (HasTypeSum.scoped hcodomainNext hbodyScope).1
        have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
            (_root_.MiniKernel.substTop first codomain') :=
          _root_.MiniKernel.substTop_preserves_scoped ctx.length first codomain'
            hfirstScope hcodomainNextScope
        have hsecondConv : ScopedConv ctx.length
            (_root_.MiniKernel.substTop first codomain)
            (_root_.MiniKernel.substTop first codomain') := by
          refine ⟨hcodomainStep.toConv.substAt first 0,
            (HasTypeSum.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
        have hsecondNext := HasTypeSum.convert hsecond hsecondConv
        have hpairNext := HasTypeSum.pair hdomainNext hcodomainNext hfirst hsecondNext
        have hresultScoped : ScopedConv ctx.length (.sigma domain codomain') ty := by
          exact ⟨(Conv.sigma (.refl domain) hcodomainStep.toConv.symm).trans hresult,
            (HasTypeSum.scoped hpairNext hctx.scoped).2,
            (HasTypeSum.scoped htyping hctx.scoped).2⟩
        exact .convert hpairNext hresultScoped
  | @pairFirst type first first' second hfield ih =>
      obtain ⟨_, _, domain, codomain, hannotation, hdomain, hcodomain, hfirst,
        hsecond, _⟩ :=
        htyping.invert_pair_general rfl
      cases hannotation
      have hfirst' := ih hctx hfirst
      have hdomainScope := (HasTypeSum.scoped hdomain hctx.scoped).1
      have hbodyCtx : ContextScoped (domain :: ctx) := .cons hctx.scoped hdomainScope
      have hcodomainScope := (HasTypeSum.scoped hcodomain hbodyCtx).1
      have hfirstScope := (HasTypeSum.scoped hfirst' hctx.scoped).1
      have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
          (_root_.MiniKernel.substTop first' codomain) :=
        _root_.MiniKernel.substTop_preserves_scoped ctx.length first' codomain
          hfirstScope hcodomainScope
      have hsecondConv : ScopedConv ctx.length
          (_root_.MiniKernel.substTop first codomain)
          (_root_.MiniKernel.substTop first' codomain) := by
        refine ⟨?_, (HasTypeSum.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
        simpa only [_root_.MiniKernel.substTop] using
          hfield.toConv.substAt_replacement (term := codomain) 0
      exact (HasTypeSum.pairFirst_step_preserves hctx htyping hfield
        hfirst' (HasTypeSum.convert hsecond hsecondConv)).2
  | pairSecond hfield ih =>
      obtain ⟨_, _, _, _, hannotation, _, _, _, hsecond, _⟩ :=
        htyping.invert_pair_general rfl
      cases hannotation
      exact (HasTypeSum.pairSecond_step_preserves hctx htyping hfield
        (ih hctx hsecond)).2
  | fst hfield ih =>
      exact (HasTypeSum.fst_step_preserves hctx htyping hfield
        (fun hpair => ih hctx hpair)).2
  | snd hfield ih =>
      exact (HasTypeSum.snd_step_preserves hctx htyping hfield
        (fun hpair => ih hctx hpair)).2
  | sumLeft hfield ih =>
      obtain ⟨i, j, hleft, hright, hresult⟩ := htyping.invert_sum_general rfl
      have hsum' := (HasTypeSum.sumLeft_step_preserves hleft hright hfield
        (ih hctx hleft)).2
      exact .convert hsum' ⟨hresult, (HasTypeSum.scoped hsum' hctx.scoped).2,
        (HasTypeSum.scoped htyping hctx.scoped).2⟩
  | sumRight hfield ih =>
      obtain ⟨i, j, hleft, hright, hresult⟩ := htyping.invert_sum_general rfl
      have hsum' := (HasTypeSum.sumRight_step_preserves hleft hright hfield
        (ih hctx hright)).2
      exact .convert hsum' ⟨hresult, (HasTypeSum.scoped hsum' hctx.scoped).2,
        (HasTypeSum.scoped htyping hctx.scoped).2⟩
  | @inlType type type' value hfield ih =>
      obtain ⟨left, right, i, j, hannotation, hleft, hright, hvalue, hresult⟩ :=
        htyping.invert_inl_full rfl
      cases hannotation
      rcases CompatibleStep.sum_components hfield with
        ⟨left', htarget, hleftStep⟩ | ⟨right', htarget, hrightStep⟩
      · cases htarget
        have hsumNext := ih (ty := .sort (max i j)) hctx (.sum hleft hright)
        obtain ⟨_, _, hleftNext, hrightNext, _⟩ := hsumNext.invert_sum_general rfl
        have hvalueConv : ScopedConv ctx.length left left' := by
          exact ⟨hleftStep.toConv, (HasTypeSum.scoped hleft hctx.scoped).1,
            (HasTypeSum.scoped hleftNext hctx.scoped).1⟩
        have hinl := HasTypeSum.inl hleftNext hrightNext
          (HasTypeSum.convert hvalue hvalueConv)
        exact .convert hinl ⟨(Conv.sum hleftStep.toConv.symm (.refl right)).trans hresult,
          (HasTypeSum.scoped hinl hctx.scoped).2, (HasTypeSum.scoped htyping hctx.scoped).2⟩
      · cases htarget
        have hsumNext := ih (ty := .sort (max i j)) hctx (.sum hleft hright)
        obtain ⟨_, _, hleftNext, hrightNext, _⟩ := hsumNext.invert_sum_general rfl
        have hinl := HasTypeSum.inl hleftNext hrightNext hvalue
        exact .convert hinl ⟨(Conv.sum (.refl left) hrightStep.toConv.symm).trans hresult,
          (HasTypeSum.scoped hinl hctx.scoped).2, (HasTypeSum.scoped htyping hctx.scoped).2⟩
  | @inlValue type value value' hfield ih =>
      obtain ⟨left, right, i, j, hannotation, hleft, hright, hvalue, hresult⟩ :=
        htyping.invert_inl_full rfl
      cases hannotation
      have hinl' := (HasTypeSum.inlValue_step_preserves hleft hright hvalue hfield
        (ih hctx hvalue)).2
      exact .convert hinl' ⟨hresult, (HasTypeSum.scoped hinl' hctx.scoped).2,
        (HasTypeSum.scoped htyping hctx.scoped).2⟩
  | @inrType type type' value hfield ih =>
      obtain ⟨left, right, i, j, hannotation, hleft, hright, hvalue, hresult⟩ :=
        htyping.invert_inr_full rfl
      cases hannotation
      rcases CompatibleStep.sum_components hfield with
        ⟨left', htarget, hleftStep⟩ | ⟨right', htarget, hrightStep⟩
      · cases htarget
        have hsumNext := ih (ty := .sort (max i j)) hctx (.sum hleft hright)
        obtain ⟨_, _, hleftNext, hrightNext, _⟩ := hsumNext.invert_sum_general rfl
        have hinr := HasTypeSum.inr hleftNext hrightNext hvalue
        exact .convert hinr ⟨(Conv.sum hleftStep.toConv.symm (.refl right)).trans hresult,
          (HasTypeSum.scoped hinr hctx.scoped).2, (HasTypeSum.scoped htyping hctx.scoped).2⟩
      · cases htarget
        have hsumNext := ih (ty := .sort (max i j)) hctx (.sum hleft hright)
        obtain ⟨_, _, hleftNext, hrightNext, _⟩ := hsumNext.invert_sum_general rfl
        have hvalueConv : ScopedConv ctx.length right right' := by
          exact ⟨hrightStep.toConv, (HasTypeSum.scoped hright hctx.scoped).1,
            (HasTypeSum.scoped hrightNext hctx.scoped).1⟩
        have hinr := HasTypeSum.inr hleftNext hrightNext
          (HasTypeSum.convert hvalue hvalueConv)
        exact .convert hinr ⟨(Conv.sum (.refl left) hrightStep.toConv.symm).trans hresult,
          (HasTypeSum.scoped hinr hctx.scoped).2, (HasTypeSum.scoped htyping hctx.scoped).2⟩
  | @inrValue type value value' hfield ih =>
      obtain ⟨left, right, i, j, hannotation, hleft, hright, hvalue, hresult⟩ :=
        htyping.invert_inr_full rfl
      cases hannotation
      have hinr' := (HasTypeSum.inrValue_step_preserves hleft hright hvalue hfield
        (ih hctx hvalue)).2
      exact .convert hinr' ⟨hresult, (HasTypeSum.scoped hinr' hctx.scoped).2,
        (HasTypeSum.scoped htyping hctx.scoped).2⟩
  | sumRecMotive hfield ih =>
      obtain ⟨left, right, i, j, k, hleft, hright, hmotive, hleftCase,
        hrightCase, htarget, hresult⟩ := htyping.invert_sumRec rfl
      exact (HasTypeSum.sumRecMotive_step_preserves hctx hleft hright hmotive
        hleftCase hrightCase htarget
        ⟨hresult, (HasTypeSum.scoped (HasTypeSum.app hmotive htarget) hctx.scoped).1,
          (HasTypeSum.scoped htyping hctx.scoped).2⟩
        (ih hctx hmotive) hfield).2
  | sumRecLeft hfield ih =>
      obtain ⟨left, right, i, j, k, hleft, hright, hmotive, hleftCase,
        hrightCase, htarget, hresult⟩ := htyping.invert_sumRec rfl
      exact (HasTypeSum.sumRecLeft_step_preserves hctx hleft hright hmotive
        hleftCase hrightCase htarget
        ⟨hresult, (HasTypeSum.scoped (HasTypeSum.app hmotive htarget) hctx.scoped).1,
          (HasTypeSum.scoped htyping hctx.scoped).2⟩
        (ih hctx hleftCase) hfield).2
  | sumRecRight hfield ih =>
      obtain ⟨left, right, i, j, k, hleft, hright, hmotive, hleftCase,
        hrightCase, htarget, hresult⟩ := htyping.invert_sumRec rfl
      exact (HasTypeSum.sumRecRight_step_preserves hctx hleft hright hmotive
        hleftCase hrightCase htarget
        ⟨hresult, (HasTypeSum.scoped (HasTypeSum.app hmotive htarget) hctx.scoped).1,
          (HasTypeSum.scoped htyping hctx.scoped).2⟩
        (ih hctx hrightCase) hfield).2
  | sumRecTarget hfield ih =>
      obtain ⟨left, right, i, j, k, hleft, hright, hmotive, hleftCase,
        hrightCase, htarget, hresult⟩ := htyping.invert_sumRec rfl
      exact (HasTypeSum.sumRecTarget_step_preserves hctx hleft hright hmotive
        hleftCase hrightCase htarget
        ⟨hresult, (HasTypeSum.scoped (HasTypeSum.app hmotive htarget) hctx.scoped).1,
          (HasTypeSum.scoped htyping hctx.scoped).2⟩
        (ih hctx htarget) hfield).2
  | natLitZero =>
      have htype := htyping.invert_natLit_type rfl
      have hzero : HasTypeSum ctx .zero .natTy := .base (.exact (.zero ctx))
      exact .convert hzero ⟨htype, (HasTypeSum.scoped hzero hctx.scoped).2,
        (HasTypeSum.scoped htyping hctx.scoped).2⟩
  | natLitSucc number =>
      have htype := htyping.invert_natLit_type rfl
      have hsucc : HasTypeSum ctx (.succ (.natLit number)) .natTy :=
        .succ (.base (.exact (.natLit ctx number)))
      exact .convert hsucc ⟨htype, (HasTypeSum.scoped hsucc hctx.scoped).2,
        (HasTypeSum.scoped htyping hctx.scoped).2⟩


end MiniKernel.DependentPi
