import MiniKernel.Scope

/-!
Declarative typing rules for the dependent function core (`Sort`, `Pi`,
`Lam`, `App`) over the shared de Bruijn syntax. This is a deliberately small
typing model: it has exact syntactic application and no global constants,
conversion, or inductive eliminators yet.
-/

namespace MiniKernel.DependentPi

abbrev CoreTerm := _root_.MiniKernel.Term

def lookupHome : List CoreTerm → Nat → Option CoreTerm
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: ctx, i + 1 => lookupHome ctx i

def lookupType (ctx : List CoreTerm) (i : Nat) : Option CoreTerm :=
  (lookupHome ctx i).map (_root_.MiniKernel.liftBy (i + 1) 0)

/- Insert a variable at de Bruijn position `cutoff`. Context entries before
   that position are binder types whose ambient scope gains the new variable,
   so their free indices must be lifted as well. Entries after the insertion
   point were declared in older prefixes and remain unchanged. -/
def insertContextAt : Nat → CoreTerm → List CoreTerm → List CoreTerm
  | 0, fresh, ctx => fresh :: ctx
  | _ + 1, fresh, [] => [fresh]
  | cutoff + 1, fresh, a :: ctx =>
      _root_.MiniKernel.liftBy 1 cutoff a :: insertContextAt cutoff fresh ctx

/- Apply the same variable substitution to a context. Crossing a declaration
   reduces both the insertion depth and the substitution depth. -/
def substContextAt (replacement : CoreTerm) : Nat → List CoreTerm → List CoreTerm
  | 0, [] => []
  | 0, _ :: ctx => ctx
  | _ + 1, [] => []
  | cutoff + 1, domain :: ctx =>
      _root_.MiniKernel.substAt replacement cutoff domain ::
        substContextAt replacement cutoff ctx

/- A structural view of context substitution. Its `extend` case is the
   context transformation that appears when typing proceeds under a binder. -/
inductive ContextSubstitution (replacement fresh : CoreTerm) :
    Nat → List CoreTerm → List CoreTerm → Prop where
  | remove (tail : List CoreTerm) :
      ContextSubstitution replacement fresh 0 (fresh :: tail) tail
  | extend {cutoff : Nat} {source target : List CoreTerm} {domain : CoreTerm} :
      ContextSubstitution replacement fresh cutoff source target →
      ContextSubstitution replacement fresh (cutoff + 1) (domain :: source)
        (_root_.MiniKernel.substAt replacement cutoff domain :: target)

theorem insertContextAt_under_binder (ctx : List CoreTerm) (cutoff : Nat)
    (fresh domain : CoreTerm) :
    insertContextAt (cutoff + 1) fresh (domain :: ctx) =
      _root_.MiniKernel.liftBy 1 cutoff domain :: insertContextAt cutoff fresh ctx := by
  rfl

theorem substContextAt_insertContextAt (ctx : List CoreTerm) (cutoff : Nat)
    (fresh replacement : CoreTerm) (hcut : cutoff ≤ ctx.length) :
    substContextAt replacement cutoff (insertContextAt cutoff fresh ctx) = ctx := by
  induction cutoff generalizing ctx with
  | zero => rfl
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons domain ctx =>
          simp only [List.length_cons] at hcut
          simp only [substContextAt, insertContextAt]
          rw [_root_.MiniKernel.substAt_liftBy_one_cancel replacement cutoff domain]
          rw [ih ctx (by omega)]

theorem ContextSubstitution.to_function {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target) :
    substContextAt replacement cutoff source = target := by
  induction h with
  | remove tail => rfl
  | @extend cutoff source target domain h ih =>
      simp [substContextAt, ih]

theorem ContextSubstitution.length {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target) :
    source.length = target.length + 1 := by
  induction h with
  | remove tail => simp
  | @extend cutoff source target domain h ih =>
      simp only [List.length_cons]
      omega

theorem ContextSubstitution.cutoff_le_target {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target) :
    cutoff ≤ target.length := by
  induction h with
  | remove tail => simp
  | @extend cutoff source target domain h ih =>
      simp only [List.length_cons]
      omega

theorem ContextSubstitution.of_insert (ctx : List CoreTerm) (cutoff : Nat)
    (fresh replacement : CoreTerm) (hcut : cutoff ≤ ctx.length) :
    ContextSubstitution replacement fresh cutoff (insertContextAt cutoff fresh ctx) ctx := by
  induction cutoff generalizing ctx with
  | zero => exact .remove ctx
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons domain ctx =>
          simp only [List.length_cons] at hcut
          change ContextSubstitution replacement fresh (cutoff + 1)
            (_root_.MiniKernel.liftBy 1 cutoff domain ::
              insertContextAt cutoff fresh ctx) (domain :: ctx)
          have hcancel :=
            _root_.MiniKernel.substAt_liftBy_one_cancel replacement cutoff domain
          have hrel : ContextSubstitution replacement fresh (cutoff + 1)
              (_root_.MiniKernel.liftBy 1 cutoff domain ::
                insertContextAt cutoff fresh ctx)
              (_root_.MiniKernel.substAt replacement cutoff
                (_root_.MiniKernel.liftBy 1 cutoff domain) :: ctx) :=
            .extend (ih ctx (by omega))
          simpa [hcancel] using hrel

theorem ContextSubstitution.lookupHome_at {replacement fresh : CoreTerm}
    {cutoff : Nat} {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target) :
    lookupHome source cutoff = some fresh := by
  induction h with
  | remove tail => rfl
  | extend _ ih => simpa [lookupHome] using ih

theorem ContextSubstitution.lookupHome_before {replacement fresh : CoreTerm}
    {cutoff index : Nat} {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (hi : index < cutoff) :
    lookupHome target index =
      (lookupHome source index).map
        (_root_.MiniKernel.substAt replacement (cutoff - (index + 1))) := by
  induction h generalizing index with
  | remove tail => omega
  | @extend cutoff source target domain hrel ih =>
      cases index with
      | zero => simp [lookupHome]
      | succ index =>
          simp only [lookupHome]
          rw [ih (by omega)]
          congr 1
          simp only [Nat.add_sub_add_right]

theorem ContextSubstitution.lookupHome_after {replacement fresh : CoreTerm}
    {cutoff index : Nat} {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (hcut : cutoff ≤ index) :
    lookupHome source (index + 1) = lookupHome target index := by
  induction h generalizing index with
  | remove tail => rfl
  | @extend cutoff source target domain hrel ih =>
      cases index with
      | zero => omega
      | succ index =>
          simp only [lookupHome]
          exact ih (by omega)

theorem lookupHome_insertContextAt (ctx : List CoreTerm) (cutoff : Nat)
    (fresh : CoreTerm) (hcut : cutoff ≤ ctx.length) :
    lookupHome (insertContextAt cutoff fresh ctx) cutoff = some fresh := by
  induction cutoff generalizing ctx with
  | zero => rfl
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons a ctx =>
          simp only [List.length_cons] at hcut
          simp [insertContextAt, lookupHome, ih ctx (by omega)]

theorem lookupHome_insert_before (ctx : List CoreTerm) (cutoff i : Nat)
    (fresh : CoreTerm) (hcut : cutoff ≤ ctx.length) (hi : i < cutoff) :
    lookupHome (insertContextAt cutoff fresh ctx) i =
      (lookupHome ctx i).map
        (_root_.MiniKernel.liftBy 1 (cutoff - (i + 1))) := by
  induction cutoff generalizing ctx i with
  | zero => omega
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons a ctx =>
          simp only [List.length_cons] at hcut
          cases i with
          | zero => simp [insertContextAt, lookupHome]
          | succ i =>
              simp only [insertContextAt, lookupHome]
              rw [ih ctx i (by omega) (by omega)]
              congr 1
              simp only [Nat.add_sub_add_right]

theorem lookupHome_insert_after (ctx : List CoreTerm) (cutoff i : Nat)
    (fresh : CoreTerm) (hcut : cutoff ≤ ctx.length) (hcuti : cutoff ≤ i) :
    lookupHome (insertContextAt cutoff fresh ctx) (i + 1) =
      lookupHome ctx i := by
  induction cutoff generalizing ctx i with
  | zero =>
      cases i with
      | zero => rfl
      | succ i => rfl
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons a ctx =>
          simp only [List.length_cons] at hcut
          cases i with
          | zero => omega
          | succ i =>
              simp only [insertContextAt, lookupHome]
              exact ih ctx i (by omega) (by omega)

theorem lookupHome_append_of_lt (ctx extra : List CoreTerm) (index : Nat)
    (hi : index < ctx.length) :
    lookupHome (ctx ++ extra) index = lookupHome ctx index := by
  induction ctx generalizing index with
  | nil => simp at hi
  | cons head tail ih =>
      cases index with
      | zero => rfl
      | succ index =>
          simp only [List.length_cons] at hi
          simp only [List.cons_append, lookupHome]
          exact ih index (by omega)

theorem lookupType_insert_before (ctx : List CoreTerm) (cutoff i : Nat)
    (fresh home : CoreTerm) (hcut : cutoff ≤ ctx.length) (hi : i < cutoff)
    (hhome : lookupHome ctx i = some home) :
    lookupType (insertContextAt cutoff fresh ctx) i =
      some (_root_.MiniKernel.liftBy (i + 1) 0
        (_root_.MiniKernel.liftBy 1 (cutoff - (i + 1)) home)) := by
  simp [lookupType, lookupHome_insert_before ctx cutoff i fresh hcut hi, hhome]

theorem lookupType_insert_before_eq_lift (ctx : List CoreTerm) (cutoff i : Nat)
    (fresh home : CoreTerm) (hcut : cutoff ≤ ctx.length) (hi : i < cutoff)
    (hhome : lookupHome ctx i = some home) :
    lookupType (insertContextAt cutoff fresh ctx) i =
      some (_root_.MiniKernel.liftBy 1 cutoff
        (_root_.MiniKernel.liftBy (i + 1) 0 home)) := by
  rw [lookupType_insert_before ctx cutoff i fresh home hcut hi hhome]
  apply congrArg some
  have hpos : i + 1 ≤ cutoff := by omega
  have hcomm := _root_.MiniKernel.liftBy_commute (i + 1) 1 0
    (cutoff - (i + 1)) home (Nat.zero_le _)
  rw [hcomm]
  rw [Nat.sub_add_cancel hpos]

theorem lookupType_insert_after (ctx : List CoreTerm) (cutoff i : Nat)
    (fresh : CoreTerm) (hcut : cutoff ≤ ctx.length) (hcuti : cutoff ≤ i) :
    lookupType (insertContextAt cutoff fresh ctx) (i + 1) =
      (lookupHome ctx i).map (_root_.MiniKernel.liftBy (i + 2) 0) := by
  simp [lookupType, lookupHome_insert_after ctx cutoff i fresh hcut hcuti]


theorem lookupType_insertContextAt (ctx : List CoreTerm) (cutoff : Nat)
    (fresh : CoreTerm) (hcut : cutoff ≤ ctx.length) :
    lookupType (insertContextAt cutoff fresh ctx) cutoff =
      some (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
  simp [lookupType, lookupHome_insertContextAt ctx cutoff fresh hcut]

theorem length_insertContextAt (ctx : List CoreTerm) (cutoff : Nat)
    (fresh : CoreTerm) (hcut : cutoff ≤ ctx.length) :
    (insertContextAt cutoff fresh ctx).length = ctx.length + 1 := by
  induction cutoff generalizing ctx with
  | zero => simp [insertContextAt]
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons a ctx =>
          simp only [List.length_cons] at hcut
          simp [insertContextAt, ih ctx (by omega)]

theorem insertContextAt_lifts_crossedBinder :
    insertContextAt 1 (.sort 0) [.var 0, .sort 1] =
      [.var 1, .sort 0, .sort 1] := by
  rfl

def piLevel (domainLevel codomainLevel : Nat) : Nat :=
  if codomainLevel = 0 then 0 else max domainLevel codomainLevel

/-- Sigma remains predicative even when its codomain is a proposition. -/
def sigmaLevel (domainLevel codomainLevel : Nat) : Nat :=
  max domainLevel codomainLevel

/-- Regression guard: Pi is impredicative over Prop, while Sigma is not. -/
theorem pi_sigma_prop_level_regression (level : Nat) :
    piLevel level 0 = 0 ∧ sigmaLevel level 0 = level := by
  simp [piLevel, sigmaLevel]

inductive HasType : List CoreTerm → CoreTerm → CoreTerm → Prop where
  | sort (ctx : List CoreTerm) (level : Nat) :
      HasType ctx (.sort level) (.sort (level + 1))
  | var {ctx : List CoreTerm} {index : Nat} {ty : CoreTerm} :
      lookupType ctx index = some ty → HasType ctx (.var index) ty
  | pi {ctx : List CoreTerm} {domain codomain : CoreTerm} {i j : Nat} :
      HasType ctx domain (.sort i) →
      HasType (domain :: ctx) codomain (.sort j) →
      HasType ctx (.pi domain codomain) (.sort (piLevel i j))
  | sigma {ctx : List CoreTerm} {domain codomain : CoreTerm} {i j : Nat} :
      HasType ctx domain (.sort i) →
      HasType (domain :: ctx) codomain (.sort j) →
      HasType ctx (.sigma domain codomain) (.sort (sigmaLevel i j))
  | lam {ctx : List CoreTerm} {domain body codomain : CoreTerm} {i : Nat} :
      HasType ctx domain (.sort i) →
      HasType (domain :: ctx) body codomain →
      HasType ctx (.lam domain body) (.pi domain codomain)
  | app {ctx : List CoreTerm} {domain codomain fn arg : CoreTerm} :
      HasType ctx fn (.pi domain codomain) →
      HasType ctx arg domain →
      HasType ctx (.app fn arg) (_root_.MiniKernel.substTop arg codomain)
  | pair {ctx : List CoreTerm} {domain codomain first second : CoreTerm}
      {i j : Nat} :
      HasType ctx domain (.sort i) →
      HasType (domain :: ctx) codomain (.sort j) →
      HasType ctx first domain →
      HasType ctx second (_root_.MiniKernel.substTop first codomain) →
      HasType ctx (.pair (.sigma domain codomain) first second)
        (.sigma domain codomain)
  | fst {ctx : List CoreTerm} {pair domain codomain : CoreTerm} :
      HasType ctx pair (.sigma domain codomain) →
      HasType ctx (.fst pair) domain
  | snd {ctx : List CoreTerm} {pair domain codomain : CoreTerm} :
      HasType ctx pair (.sigma domain codomain) →
      HasType ctx (.snd pair)
        (_root_.MiniKernel.substTop (.fst pair) codomain)
  | natTy (ctx : List CoreTerm) :
      HasType ctx .natTy (.sort 1)
  | zero (ctx : List CoreTerm) :
      HasType ctx .zero .natTy
  | natLit (ctx : List CoreTerm) (value : Nat) :
      HasType ctx (.natLit value) .natTy
  | succ {ctx : List CoreTerm} {number : CoreTerm} :
      HasType ctx number .natTy → HasType ctx (.succ number) .natTy
  | natRec {ctx : List CoreTerm} {motive base step target : CoreTerm} {level : Nat} :
      HasType ctx motive (.pi .natTy (.sort level)) →
      HasType ctx base (.app motive .zero) →
      HasType ctx step (.pi .natTy
        (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
          (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1))))) →
      HasType ctx target .natTy →
      HasType ctx (.natRec motive base step target) (.app motive target)
  | empty (ctx : List CoreTerm) : HasType ctx .empty (.sort 0)
  | emptyRec {ctx : List CoreTerm} {motive proof : CoreTerm} {level : Nat} :
      HasType ctx motive (.sort level) → HasType ctx proof .empty →
      HasType ctx (.emptyRec motive proof) motive
  | unit (ctx : List CoreTerm) : HasType ctx .unit (.sort 1)
  | star (ctx : List CoreTerm) : HasType ctx .star .unit
  | unitRec {ctx : List CoreTerm} {motive proof target : CoreTerm} {level : Nat} :
      HasType ctx motive (.pi .unit (.sort level)) →
      HasType ctx proof (.app motive .star) →
      HasType ctx target .unit →
      HasType ctx (.unitRec motive proof target) (.app motive target)
  | eq {ctx : List CoreTerm} {type left right : CoreTerm} {level : Nat} :
      HasType ctx type (.sort level) →
      HasType ctx left type →
      HasType ctx right type →
      HasType ctx (.eq type left right) (.sort level)
  | refl {ctx : List CoreTerm} {type value : CoreTerm} {level : Nat} :
      HasType ctx type (.sort level) →
      HasType ctx value type →
      HasType ctx (.refl type value) (.eq type value value)
  | eqRec {ctx : List CoreTerm} {type left motive proof value equation : CoreTerm}
      {level motiveLevel : Nat} :
      HasType ctx type (.sort level) →
      HasType ctx left type →
      HasType ctx motive (.pi type
        (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel))) →
      HasType ctx proof (.app (.app motive left) (.refl type left)) →
      HasType ctx value type →
      HasType ctx equation (.eq type left value) →
      HasType ctx (.eqRec type left motive proof value equation)
        (.app (.app motive value) equation)

theorem insertedEarlierVariable_typed {ctx : List CoreTerm} {cutoff i : Nat}
    {fresh ty : CoreTerm} (hcut : cutoff ≤ ctx.length) (hi : i < cutoff)
    (hvariable : HasType ctx (.var i) ty) :
    HasType (insertContextAt cutoff fresh ctx) (.var i)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  cases hvariable with
  | var hlookup =>
      cases hhome : lookupHome ctx i with
      | none => simp [lookupType, hhome] at hlookup
      | some home =>
          simp [lookupType, hhome] at hlookup
          subst ty
          apply HasType.var
          exact lookupType_insert_before_eq_lift ctx cutoff i fresh home hcut hi hhome

theorem insertedOlderVariable_typed {ctx : List CoreTerm} {fresh ty : CoreTerm}
    {index : Nat} (hvariable : HasType ctx (.var index) ty) :
    HasType (fresh :: ctx) (.var (index + 1))
      (_root_.MiniKernel.liftBy 1 0 ty) := by
  cases hvariable with
  | var hlookup =>
      cases hhome : lookupHome ctx index with
      | none => simp [lookupType, hhome] at hlookup
      | some home =>
          simp [lookupType, hhome] at hlookup
          subst ty
          apply HasType.var
          have hcompose := _root_.MiniKernel.liftBy_comp 1 (index + 1) 0 home
          simpa [lookupType, lookupHome, hhome, Nat.add_assoc] using hcompose.symm

/- Context entries are checked in the older prefix where each was declared. -/
inductive ContextOK : List CoreTerm → Prop where
  | nil : ContextOK []
  | extend {ctx : List CoreTerm} {domain : CoreTerm} {level : Nat} :
      ContextOK ctx →
      HasType ctx domain (.sort level) →
      ContextOK (domain :: ctx)

/- Every stored context type is scoped in the older prefix where it lives. -/
inductive ContextScoped : List CoreTerm → Prop where
  | nil : ContextScoped []
  | cons {ctx : List CoreTerm} {domain : CoreTerm} :
      ContextScoped ctx →
      _root_.MiniKernel.Scoped ctx.length domain →
      ContextScoped (domain :: ctx)

theorem lookupHome_lt_length {ctx : List CoreTerm} {index : Nat} {home : CoreTerm}
    (h : lookupHome ctx index = some home) : index < ctx.length := by
  induction ctx generalizing index with
  | nil => cases index <;> simp [lookupHome] at h
  | cons a ctx ih =>
      cases index with
      | zero => simp [List.length]
      | succ index =>
          simp only [lookupHome] at h
          have hi := ih h
          simp [List.length]
          omega

theorem lookupHome_scoped {ctx : List CoreTerm} {index : Nat} {home : CoreTerm}
    (hctx : ContextScoped ctx) (hlookup : lookupHome ctx index = some home) :
    _root_.MiniKernel.Scoped (ctx.length - (index + 1)) home := by
  induction hctx generalizing index with
  | nil => cases index <;> simp [lookupHome] at hlookup
  | @cons tail domain htail hdomain ih =>
      cases index with
      | zero =>
          simp only [lookupHome] at hlookup
          injection hlookup with heq
          subst home
          simpa using hdomain
      | succ index =>
          simp only [lookupHome] at hlookup
          have hscope := ih hlookup
          simpa [List.length_cons] using hscope

theorem ContextSubstitution.lookupType_before {replacement fresh : CoreTerm}
    {cutoff index : Nat} {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (hi : index < cutoff) :
    Option.map (_root_.MiniKernel.substAt replacement cutoff)
      (lookupType source index) = lookupType target index := by
  cases hhome : lookupHome source index with
  | none =>
      have hhomeTarget := h.lookupHome_before hi
      rw [hhome] at hhomeTarget
      simp [lookupType, hhome, hhomeTarget]
  | some home =>
      have hhomeTarget := h.lookupHome_before hi
      rw [hhome] at hhomeTarget
      simp only [Option.map_some] at hhomeTarget
      have hamount : index + 1 ≤ cutoff := by omega
      let localDepth := cutoff - (index + 1)
      have hdepth : localDepth + (index + 1) = cutoff := by
        dsimp [localDepth]
        omega
      have hcomm := _root_.MiniKernel.substAt_liftBy_commute replacement
        (index + 1) localDepth 0 home (Nat.zero_le _)
      have hterm :
          _root_.MiniKernel.substAt replacement cutoff
              (_root_.MiniKernel.liftBy (index + 1) 0 home) =
            _root_.MiniKernel.liftBy (index + 1) 0
              (_root_.MiniKernel.substAt replacement localDepth home) := by
        simpa [hdepth] using hcomm
      simp [lookupType, hhome, hhomeTarget, localDepth, hterm]

theorem ContextSubstitution.lookupType_at {replacement fresh : CoreTerm}
    {cutoff : Nat} {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh) :
    Option.map (_root_.MiniKernel.substAt replacement cutoff)
      (lookupType source cutoff) =
        some (_root_.MiniKernel.liftBy cutoff 0 fresh) := by
  have hhome := h.lookupHome_at
  have hlift := _root_.MiniKernel.liftBy_one_after_lift_scoped
    cutoff cutoff (target.length - cutoff) 0 fresh (by omega) hfresh
  rw [lookupType, hhome]
  simp only [Option.map_some]
  rw [← hlift]
  exact congrArg some (_root_.MiniKernel.substAt_liftBy_one_cancel replacement cutoff
    (_root_.MiniKernel.liftBy cutoff 0 fresh))

theorem ContextSubstitution.lookupType_after {replacement fresh : CoreTerm}
    {cutoff index : Nat} {source target : List CoreTerm} {home : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextScoped target) (hcut : cutoff ≤ index)
    (hhome : lookupHome source (index + 1) = some home) :
    Option.map (_root_.MiniKernel.substAt replacement cutoff)
      (lookupType source (index + 1)) = lookupType target index := by
  have hhomeTarget := h.lookupHome_after hcut
  rw [hhome] at hhomeTarget
  have hscope := lookupHome_scoped htarget hhomeTarget.symm
  have hcut' : cutoff ≤ index + 1 := by omega
  have hlift := _root_.MiniKernel.liftBy_one_after_lift_scoped
    (index + 1) cutoff (target.length - (index + 1)) 0 home hcut' hscope
  rw [lookupType, hhome, lookupType, hhomeTarget.symm]
  simp only [Option.map_some]
  rw [← hlift]
  exact congrArg some (_root_.MiniKernel.substAt_liftBy_one_cancel replacement cutoff
    (_root_.MiniKernel.liftBy (index + 1) 0 home))

theorem ContextSubstitution.substAt_variable_preserves_typing
    {replacement fresh : CoreTerm} {cutoff index : Nat}
    {source target : List CoreTerm} {ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextScoped target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasType target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hvariable : HasType source (.var index) ty) :
    HasType target (_root_.MiniKernel.substAt replacement cutoff (.var index))
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  cases hvariable with
  | var hlookup =>
      by_cases hbefore : index < cutoff
      · have hmap := h.lookupType_before hbefore
        rw [hlookup] at hmap
        simp at hmap
        simpa [_root_.MiniKernel.substAt, hbefore] using
          (HasType.var hmap.symm)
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
                  have hmap := h.lookupType_after htarget hcutPrior hhome
                  rw [lookupType, hhome] at hmap
                  simp only [Option.map_some] at hmap
                  have hnot : ¬ prior + 1 < cutoff := by omega
                  have hne : prior + 1 ≠ cutoff := by omega
                  simpa [_root_.MiniKernel.substAt, hnot, hne] using
                    (HasType.var hmap.symm)

theorem lookupType_insert_after_eq_lift (ctx : List CoreTerm) (cutoff i : Nat)
    (fresh home : CoreTerm) (hctx : ContextScoped ctx)
    (hcut : cutoff ≤ ctx.length) (hcuti : cutoff ≤ i)
    (hhome : lookupHome ctx i = some home) :
    lookupType (insertContextAt cutoff fresh ctx) (i + 1) =
      some (_root_.MiniKernel.liftBy 1 cutoff
        (_root_.MiniKernel.liftBy (i + 1) 0 home)) := by
  rw [lookupType_insert_after ctx cutoff i fresh hcut hcuti]
  simp [hhome]
  have hscope := lookupHome_scoped hctx hhome
  have hcut' : cutoff ≤ i + 1 := by omega
  have hterm := _root_.MiniKernel.liftBy_one_after_lift_scoped
    (i + 1) cutoff (ctx.length - (i + 1)) 0 home hcut' hscope
  simpa [Nat.add_assoc] using hterm.symm

theorem lookupType_subst_insert_before (ctx : List CoreTerm) (cutoff i : Nat)
    (fresh replacement : CoreTerm) (hcut : cutoff ≤ ctx.length) (hi : i < cutoff) :
    Option.map (_root_.MiniKernel.substAt replacement cutoff)
      (lookupType (insertContextAt cutoff fresh ctx) i) = lookupType ctx i := by
  cases hhome : lookupHome ctx i with
  | none =>
      simp [lookupType, lookupHome_insert_before ctx cutoff i fresh hcut hi, hhome]
  | some home =>
      rw [lookupType_insert_before_eq_lift ctx cutoff i fresh home hcut hi hhome]
      simp [lookupType, hhome, _root_.MiniKernel.substAt_liftBy_one_cancel]

theorem lookupType_subst_insert_at (ctx : List CoreTerm) (cutoff : Nat)
    (fresh replacement : CoreTerm)
    (hcut : cutoff ≤ ctx.length)
    (hfresh : _root_.MiniKernel.Scoped (ctx.length - cutoff) fresh) :
    Option.map (_root_.MiniKernel.substAt replacement cutoff)
      (lookupType (insertContextAt cutoff fresh ctx) cutoff) =
        some (_root_.MiniKernel.liftBy cutoff 0 fresh) := by
  have hlift := _root_.MiniKernel.liftBy_one_after_lift_scoped
    cutoff cutoff (ctx.length - cutoff) 0 fresh (by omega) hfresh
  rw [lookupType_insertContextAt ctx cutoff fresh hcut]
  simp [← hlift, _root_.MiniKernel.substAt_liftBy_one_cancel]

theorem lookupType_subst_insert_after (ctx : List CoreTerm) (cutoff i : Nat)
    (fresh replacement : CoreTerm) (hctx : ContextScoped ctx)
    (hcut : cutoff ≤ ctx.length) (hcuti : cutoff ≤ i) :
    Option.map (_root_.MiniKernel.substAt replacement cutoff)
      (lookupType (insertContextAt cutoff fresh ctx) (i + 1)) = lookupType ctx i := by
  cases hhome : lookupHome ctx i with
  | none =>
      simp [lookupType, lookupHome_insert_after ctx cutoff i fresh hcut hcuti, hhome]
  | some home =>
      rw [lookupType_insert_after_eq_lift ctx cutoff i fresh home hctx hcut hcuti hhome]
      simp [lookupType, hhome, _root_.MiniKernel.substAt_liftBy_one_cancel]

theorem substAt_variable_preserves_typing_insert {ctx : List CoreTerm}
    {cutoff index : Nat} {fresh replacement ty : CoreTerm}
    (hctx : ContextScoped ctx) (hcut : cutoff ≤ ctx.length)
    (hfresh : _root_.MiniKernel.Scoped (ctx.length - cutoff) fresh)
    (hreplacement : HasType ctx (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hvariable : HasType (insertContextAt cutoff fresh ctx) (.var index) ty) :
    HasType ctx (_root_.MiniKernel.substAt replacement cutoff (.var index))
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  cases hvariable with
  | var hlookup =>
      by_cases hbefore : index < cutoff
      · have hmap := lookupType_subst_insert_before ctx cutoff index fresh replacement hcut hbefore
        rw [hlookup] at hmap
        simp at hmap
        simpa [_root_.MiniKernel.substAt, hbefore] using (HasType.var hmap.symm)
      · by_cases hat : index = cutoff
        · have hmap := lookupType_subst_insert_at ctx cutoff fresh replacement hcut hfresh
          rw [hat] at hlookup
          rw [hlookup] at hmap
          simp at hmap
          simpa [_root_.MiniKernel.substAt, hat, hmap] using hreplacement
        · have hafter : cutoff < index := by omega
          cases index with
          | zero => omega
          | succ prior =>
              have hcutPrior : cutoff ≤ prior := by omega
              have hmap := lookupType_subst_insert_after ctx cutoff prior fresh replacement
                hctx hcut hcutPrior
              rw [hlookup] at hmap
              simp at hmap
              have hnot : ¬ prior + 1 < cutoff := by omega
              have hne : prior + 1 ≠ cutoff := by omega
              simpa [_root_.MiniKernel.substAt, hnot, hne] using
                (HasType.var hmap.symm)

theorem insertedLaterVariable_typed {ctx : List CoreTerm} {cutoff index : Nat}
    {fresh ty : CoreTerm} (hctx : ContextScoped ctx)
    (hcut : cutoff ≤ ctx.length) (hcuti : cutoff ≤ index)
    (hvariable : HasType ctx (.var index) ty) :
    HasType (insertContextAt cutoff fresh ctx) (.var (index + 1))
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  cases hvariable with
  | var hlookup =>
      cases hhome : lookupHome ctx index with
      | none => simp [lookupType, hhome] at hlookup
      | some home =>
          simp [lookupType, hhome] at hlookup
          subst ty
          apply HasType.var
          exact lookupType_insert_after_eq_lift ctx cutoff index fresh home
            hctx hcut hcuti hhome

theorem lookupType_scoped {ctx : List CoreTerm} {index : Nat} {ty : CoreTerm}
    (hctx : ContextScoped ctx) (hlookup : lookupType ctx index = some ty) :
    _root_.MiniKernel.Scoped ctx.length ty := by
  unfold lookupType at hlookup
  cases hhome : lookupHome ctx index with
  | none => simp [hhome] at hlookup
  | some home =>
      simp [hhome] at hlookup
      subst ty
      have hhomeScope := lookupHome_scoped hctx hhome
      have hindex := lookupHome_lt_length hhome
      have hlift := _root_.MiniKernel.liftBy_preserves_scoped (index + 1)
        (ctx.length - (index + 1)) 0 home (by simpa using hhomeScope)
      have hlen : ctx.length - (index + 1) + (index + 1) = ctx.length := by omega
      simpa [hlen] using hlift

theorem HasType.scoped {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasType ctx term ty) (hctx : ContextScoped ctx) :
    _root_.MiniKernel.Scoped ctx.length term ∧
      _root_.MiniKernel.Scoped ctx.length ty := by
  induction h with
  | sort ctx level => simp [_root_.MiniKernel.Scoped]
  | @var ctx index ty hlookup =>
      have hscopeTy := lookupType_scoped hctx hlookup
      cases hhome : lookupHome ctx index with
      | none => simp [lookupType, hhome] at hlookup
      | some home =>
          have hindex := lookupHome_lt_length hhome
          exact ⟨by simpa [_root_.MiniKernel.Scoped] using hindex, hscopeTy⟩
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hd := ihdomain hctx
      have hctx' : ContextScoped (domain :: ctx) := .cons hctx hd.1
      have hc := ihcodomain hctx'
      constructor
      · simpa [_root_.MiniKernel.Scoped, List.length] using ⟨hd.1, hc.1⟩
      · simp [_root_.MiniKernel.Scoped]
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      constructor
      · simpa [_root_.MiniKernel.Scoped, List.length] using ⟨hd.1, hc.1⟩
      · simp [_root_.MiniKernel.Scoped]
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hd := ihdomain hctx
      have hctx' : ContextScoped (domain :: ctx) := .cons hctx hd.1
      have hb := ihbody hctx'
      constructor
      · simpa [_root_.MiniKernel.Scoped, List.length] using ⟨hd.1, hb.1⟩
      · simpa [_root_.MiniKernel.Scoped, List.length] using ⟨hd.1, hb.2⟩
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hf := ihfn hctx
      have ha := iharg hctx
      have hdomain : _root_.MiniKernel.Scoped ctx.length domain := by
        simpa [_root_.MiniKernel.Scoped] using hf.2.1
      have hcodomain : _root_.MiniKernel.Scoped (ctx.length + 1) codomain := by
        simpa [_root_.MiniKernel.Scoped] using hf.2.2
      have hresult := _root_.MiniKernel.substTop_preserves_scoped
        ctx.length arg codomain ha.1 (by simpa using hcodomain)
      constructor
      · exact ⟨hf.1, ha.1⟩
      · simpa [_root_.MiniKernel.substTop] using hresult
  | @pair ctx domain codomain first second i j hdomain hcodomain hfirst hsecond
      ihdomain ihcodomain ihfirst ihsecond =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      have hf := ihfirst hctx
      have hs := ihsecond hctx
      have hcodomainScope : _root_.MiniKernel.Scoped (ctx.length + 1) codomain := by
        simpa [List.length] using hc.1
      constructor
      · simp [_root_.MiniKernel.Scoped, hd.1, hcodomainScope, hf.1, hs.1]
      · simpa [_root_.MiniKernel.Scoped, List.length] using ⟨hd.1, hc.1⟩
  | @fst ctx pair domain codomain hpair ihpair =>
      have hp := ihpair hctx
      exact ⟨by simpa [_root_.MiniKernel.Scoped] using hp.1,
        by simpa [_root_.MiniKernel.Scoped] using hp.2.1⟩
  | @snd ctx pair domain codomain hpair ihpair =>
      have hp := ihpair hctx
      refine ⟨by simpa [_root_.MiniKernel.Scoped] using hp.1, ?_⟩
      exact _root_.MiniKernel.substTop_preserves_scoped ctx.length
        (.fst pair) codomain hp.1 hp.2.2
  | natTy ctx => simp [_root_.MiniKernel.Scoped]
  | zero ctx => simp [_root_.MiniKernel.Scoped]
  | natLit ctx value => simp [_root_.MiniKernel.Scoped]
  | succ h ih => simpa [_root_.MiniKernel.Scoped] using (ih hctx).1
  | natRec hm hz hs hn ihm ihz ihs ihn =>
      have hM := (ihm hctx).1
      have hZ := (ihz hctx).1
      have hS := (ihs hctx).1
      have hN := (ihn hctx).1
      simpa [_root_.MiniKernel.Scoped] using
        And.intro (And.intro hM (And.intro hZ (And.intro hS hN))) (And.intro hM hN)
  | empty _ => simp [_root_.MiniKernel.Scoped]
  | emptyRec hm hp ihm ihp => simp_all [_root_.MiniKernel.Scoped]
  | unit _ => simp [_root_.MiniKernel.Scoped]
  | star _ => simp [_root_.MiniKernel.Scoped]
  | unitRec hm hp hu ihm ihp ihu => simp_all [_root_.MiniKernel.Scoped]
  | eq htype hleft hright ihtype ihleft ihright =>
      simp_all [_root_.MiniKernel.Scoped]
  | refl htype hvalue ihtype ihvalue => simp_all [_root_.MiniKernel.Scoped]
  | eqRec htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      simp_all [_root_.MiniKernel.Scoped]

theorem ContextOK.scoped {ctx : List CoreTerm} (h : ContextOK ctx) :
    ContextScoped ctx := by
  induction h with
  | nil => exact ContextScoped.nil
  | @extend ctx domain level hctx hdomain ih =>
      exact ContextScoped.cons ih (HasType.scoped hdomain ih).1

theorem weaken_insert {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    {cutoff : Nat} (hctx : ContextOK ctx) (hcut : cutoff ≤ ctx.length)
    (htarget : ContextOK (insertContextAt cutoff fresh ctx))
    (h : HasType ctx term ty) :
    HasType (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  induction h generalizing cutoff fresh with
  | sort ctx level => exact HasType.sort _ level
  | @var ctx index ty hlookup =>
      by_cases hbefore : index < cutoff
      · have hweak := insertedEarlierVariable_typed (fresh := fresh) hcut hbefore (.var hlookup)
        simpa [_root_.MiniKernel.liftBy, hbefore] using hweak
      · have hafter : cutoff ≤ index := by omega
        have hweak := insertedLaterVariable_typed (fresh := fresh) hctx.scoped hcut hafter (.var hlookup)
        simpa [_root_.MiniKernel.liftBy, hbefore] using hweak
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOK (domain :: ctx) := .extend hctx hdomain
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextOK (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hdomainTarget
      have hcodomainTarget := ihcodomain hbodyCtx hbodyCut hbodyTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain))
        (.sort (piLevel i j))
      exact HasType.pi hdomainTarget hcodomainTarget
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOK (domain :: ctx) := .extend hctx hdomain
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextOK (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hdomainTarget
      have hcodomainTarget := ihcodomain hbodyCtx hbodyCut hbodyTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.sigma (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain))
        (.sort (sigmaLevel i j))
      exact HasType.sigma hdomainTarget hcodomainTarget
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOK (domain :: ctx) := .extend hctx hdomain
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextOK (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hdomainTarget
      have hbodyTargetTyping := ihbody hbodyCtx hbodyCut hbodyTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.lam (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) body))
        (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain))
      exact HasType.lam hdomainTarget hbodyTargetTyping
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hfnTarget := ihfn hctx hcut htarget
      have hargTarget := iharg hctx hcut htarget
      have hfnTarget' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff fn)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        simpa [_root_.MiniKernel.liftBy] using hfnTarget
      have happTarget := HasType.app hfnTarget' hargTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.app (_root_.MiniKernel.liftBy 1 cutoff fn)
          (_root_.MiniKernel.liftBy 1 cutoff arg))
        (_root_.MiniKernel.liftBy 1 cutoff (_root_.MiniKernel.substTop arg codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact happTarget
  | @pair ctx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOK (domain :: ctx) := .extend hctx hdomain
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextOK (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hdomainTarget
      have hcodomainTarget := ihcodomain hbodyCtx hbodyCut hbodyTarget
      have hfirstTarget := ihfirst hctx hcut htarget
      have hsecondTarget := ihsecond hctx hcut htarget
      have hsecondTarget' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.liftBy 1 cutoff first)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        change HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.liftBy 1 cutoff
            (_root_.MiniKernel.substTop first codomain)) at hsecondTarget
        rw [_root_.MiniKernel.liftBy_substTop] at hsecondTarget
        exact hsecondTarget
      exact HasType.pair hdomainTarget hcodomainTarget hfirstTarget hsecondTarget'
  | @fst ctx pair domain codomain hpair ihpair =>
      have hpairTarget := ihpair hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasType.fst hpairTarget
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpairTarget := ihpair hctx hcut htarget
      have hsnd := HasType.snd hpairTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (_root_.MiniKernel.liftBy 1 cutoff (.snd pair))
        (_root_.MiniKernel.liftBy 1 cutoff
          (_root_.MiniKernel.substTop (.fst pair) codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact hsnd
  | natTy ctx => exact HasType.natTy _
  | zero ctx => exact HasType.zero _
  | natLit ctx value => exact HasType.natLit _ value
  | succ h ih =>
      have hweak := ih hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasType.succ hweak
  | @natRec ctx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm hctx hcut htarget
      have hz' := ihz hctx hcut htarget
      have hs' := ihs hctx hcut htarget
      have hn' := ihn hctx hcut htarget
      have hs'' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.succ (.var 1))))) := by
        have hs'' := hs'
        change HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi .natTy
              (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
                (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) at hs''
        simp only [_root_.MiniKernel.liftBy] at hs''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff motive (Nat.zero_le _)] at hs''
        rw [← _root_.MiniKernel.liftBy_commute 2 1 0 cutoff motive (Nat.zero_le _)] at hs''
        exact hs''
      exact HasType.natRec hm' hz' hs'' hn'
  | empty _ => exact .empty _
  | emptyRec hm hp ihm ihp => exact .emptyRec (ihm hctx hcut htarget) (ihp hctx hcut htarget)
  | unit _ => exact .unit _
  | star _ => exact .star _
  | @unitRec ctx motive proof target level hm hp hu ihm ihp ihu =>
      have hm' := ihm hctx hcut htarget
      have hp' := ihp hctx hcut htarget
      have hu' := ihu hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasType.unitRec hm' hp' hu'
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.liftBy] using
        HasType.eq (ihtype hctx hcut htarget) (ihleft hctx hcut htarget)
          (ihright hctx hcut htarget)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.liftBy] using
        HasType.refl (ihtype hctx hcut htarget) (ihvalue hctx hcut htarget)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype hctx hcut htarget
      have hleft' := ihleft hctx hcut htarget
      have hmotive' := ihmotive hctx hcut htarget
      have hproof' := ihproof hctx hcut htarget
      have hvalue' := ihvalue hctx hcut htarget
      have hequation' := ihequation hctx hcut htarget
      have hmotive'' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff type))
              (_root_.MiniKernel.liftBy 1 0 (_root_.MiniKernel.liftBy 1 cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
              (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hmotive'''
        simp only [_root_.MiniKernel.liftBy] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff type (Nat.zero_le _)] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff left (Nat.zero_le _)] at hmotive'''
        exact hmotive'''
      simpa [_root_.MiniKernel.liftBy] using
        HasType.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'


theorem weaken_insert_scoped {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    {cutoff : Nat} (hctx : ContextScoped ctx) (hcut : cutoff ≤ ctx.length)
    (htarget : ContextScoped (insertContextAt cutoff fresh ctx))
    (h : HasType ctx term ty) :
    HasType (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  induction h generalizing cutoff fresh with
  | sort ctx level => exact HasType.sort _ level
  | @var ctx index ty hlookup =>
      by_cases hbefore : index < cutoff
      · have hweak := insertedEarlierVariable_typed (fresh := fresh) hcut hbefore (.var hlookup)
        simpa [_root_.MiniKernel.liftBy, hbefore] using hweak
      · have hafter : cutoff ≤ index := by omega
        have hweak := insertedLaterVariable_typed (fresh := fresh) hctx hcut hafter (.var hlookup)
        simpa [_root_.MiniKernel.liftBy, hbefore] using hweak
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextScoped (domain :: ctx) :=
        .cons hctx (HasType.scoped hdomain hctx).1
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextScoped (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .cons htarget (HasType.scoped hdomainTarget htarget).1
      have hcodomainTarget := ihcodomain hbodyCtx hbodyCut hbodyTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain))
        (.sort (piLevel i j))
      exact HasType.pi hdomainTarget hcodomainTarget
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextScoped (domain :: ctx) :=
        .cons hctx (HasType.scoped hdomain hctx).1
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextScoped (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .cons htarget (HasType.scoped hdomainTarget htarget).1
      have hcodomainTarget := ihcodomain hbodyCtx hbodyCut hbodyTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.sigma (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain))
        (.sort (sigmaLevel i j))
      exact HasType.sigma hdomainTarget hcodomainTarget
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextScoped (domain :: ctx) :=
        .cons hctx (HasType.scoped hdomain hctx).1
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextScoped (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .cons htarget (HasType.scoped hdomainTarget htarget).1
      have hbodyTargetTyping := ihbody hbodyCtx hbodyCut hbodyTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.lam (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) body))
        (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain))
      exact HasType.lam hdomainTarget hbodyTargetTyping
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hfnTarget := ihfn hctx hcut htarget
      have hargTarget := iharg hctx hcut htarget
      have hfnTarget' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff fn)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        simpa [_root_.MiniKernel.liftBy] using hfnTarget
      have happTarget := HasType.app hfnTarget' hargTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.app (_root_.MiniKernel.liftBy 1 cutoff fn)
          (_root_.MiniKernel.liftBy 1 cutoff arg))
        (_root_.MiniKernel.liftBy 1 cutoff (_root_.MiniKernel.substTop arg codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact happTarget
  | @pair ctx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextScoped (domain :: ctx) :=
        .cons hctx (HasType.scoped hdomain hctx).1
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextScoped (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .cons htarget (HasType.scoped hdomainTarget htarget).1
      have hcodomainTarget := ihcodomain hbodyCtx hbodyCut hbodyTarget
      have hfirstTarget := ihfirst hctx hcut htarget
      have hsecondTarget := ihsecond hctx hcut htarget
      have hsecondTarget' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.liftBy 1 cutoff first)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        change HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.liftBy 1 cutoff
            (_root_.MiniKernel.substTop first codomain)) at hsecondTarget
        rw [_root_.MiniKernel.liftBy_substTop] at hsecondTarget
        exact hsecondTarget
      exact HasType.pair hdomainTarget hcodomainTarget hfirstTarget hsecondTarget'
  | @fst ctx pair domain codomain hpair ihpair =>
      have hpairTarget := ihpair hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasType.fst hpairTarget
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpairTarget := ihpair hctx hcut htarget
      have hsnd := HasType.snd hpairTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (_root_.MiniKernel.liftBy 1 cutoff (.snd pair))
        (_root_.MiniKernel.liftBy 1 cutoff
          (_root_.MiniKernel.substTop (.fst pair) codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact hsnd
  | natTy ctx => exact HasType.natTy _
  | zero ctx => exact HasType.zero _
  | natLit ctx value => exact HasType.natLit _ value
  | succ h ih =>
      have hweak := ih hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasType.succ hweak
  | @natRec ctx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm hctx hcut htarget
      have hz' := ihz hctx hcut htarget
      have hs' := ihs hctx hcut htarget
      have hn' := ihn hctx hcut htarget
      have hs'' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.succ (.var 1))))) := by
        have hs'' := hs'
        change HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi .natTy
              (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
                (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) at hs''
        simp only [_root_.MiniKernel.liftBy] at hs''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff motive (Nat.zero_le _)] at hs''
        rw [← _root_.MiniKernel.liftBy_commute 2 1 0 cutoff motive (Nat.zero_le _)] at hs''
        exact hs''
      exact HasType.natRec hm' hz' hs'' hn'
  | empty _ => exact .empty _
  | emptyRec hm hp ihm ihp => exact .emptyRec (ihm hctx hcut htarget) (ihp hctx hcut htarget)
  | unit _ => exact .unit _
  | star _ => exact .star _
  | @unitRec ctx motive proof target level hm hp hu ihm ihp ihu =>
      have hm' := ihm hctx hcut htarget
      have hp' := ihp hctx hcut htarget
      have hu' := ihu hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasType.unitRec hm' hp' hu'
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.liftBy] using
        HasType.eq (ihtype hctx hcut htarget) (ihleft hctx hcut htarget)
          (ihright hctx hcut htarget)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.liftBy] using
        HasType.refl (ihtype hctx hcut htarget) (ihvalue hctx hcut htarget)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype hctx hcut htarget
      have hleft' := ihleft hctx hcut htarget
      have hmotive' := ihmotive hctx hcut htarget
      have hproof' := ihproof hctx hcut htarget
      have hvalue' := ihvalue hctx hcut htarget
      have hequation' := ihequation hctx hcut htarget
      have hmotive'' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff type))
              (_root_.MiniKernel.liftBy 1 0 (_root_.MiniKernel.liftBy 1 cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
              (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hmotive'''
        simp only [_root_.MiniKernel.liftBy] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff type (Nat.zero_le _)] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff left (Nat.zero_le _)] at hmotive'''
        exact hmotive'''
      simpa [_root_.MiniKernel.liftBy] using
        HasType.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'

theorem ContextOK.insert {ctx : List CoreTerm} {cutoff : Nat}
    {fresh : CoreTerm} {level : Nat} (hctx : ContextOK ctx)
    (hcut : cutoff ≤ ctx.length)
    (hfresh : HasType (ctx.drop cutoff) fresh (.sort level)) :
    ContextOK (insertContextAt cutoff fresh ctx) := by
  induction cutoff generalizing ctx fresh level hctx with
  | zero =>
      simpa [insertContextAt] using (ContextOK.extend hctx hfresh)
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons domain tail =>
          cases hctx with
          | extend htail hdomain =>
              have htailCut : cutoff ≤ tail.length := by
                simp only [List.length_cons] at hcut
                omega
              have hfreshTail :
                  HasType (tail.drop cutoff) fresh (.sort level) := by
                simpa using hfresh
              have htargetTail := ih htail htailCut hfreshTail
              have hdomainTarget := weaken_insert htail htailCut htargetTail hdomain
              simpa [insertContextAt] using
                (ContextOK.extend htargetTail hdomainTarget)

theorem weaken_insert_of_fresh_type {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    {cutoff level : Nat} (hctx : ContextOK ctx) (hcut : cutoff ≤ ctx.length)
    (hfresh : HasType (ctx.drop cutoff) fresh (.sort level))
    (h : HasType ctx term ty) :
    HasType (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  apply weaken_insert hctx hcut (ContextOK.insert hctx hcut hfresh) h

theorem ContextSubstitution.subst_preserves_typing
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOK target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasType target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasType source term ty) :
    HasType target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | sort ctx level => exact HasType.sort target level
  | @var ctx index ty hlookup =>
      exact h.substAt_variable_preserves_typing htarget.scoped hfresh
        hreplacement (.var hlookup)
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOK
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := weaken_insert (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasType.pi hdomain' hcodomain'
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOK
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := weaken_insert (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasType.sigma hdomain' hcodomain'
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOK
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := weaken_insert (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasType.lam hdomain' hbody'
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasType.app hfn' harg'
      change HasType target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 codomain))
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 codomain) =
          _root_.MiniKernel.substAt (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa using hfusion
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | @pair ctx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOK
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := weaken_insert (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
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
      have hsecond'' : HasType target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasType target (_root_.MiniKernel.substAt replacement cutoff second)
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
        HasType.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst ctx pair domain codomain hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasType.fst (ihpair h htarget hfresh hreplacement)
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasType.snd hpair'
      change HasType target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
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
  | natTy ctx => exact HasType.natTy target
  | zero ctx => exact HasType.zero target
  | natLit ctx value => exact HasType.natLit target value
  | succ h ih =>
      have hnumber := ih h htarget hfresh hreplacement
      simpa [_root_.MiniKernel.substAt] using HasType.succ hnumber
  | @natRec ctx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasType target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasType target (_root_.MiniKernel.substAt replacement cutoff step)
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
      simpa [_root_.MiniKernel.substAt] using HasType.natRec hm' hz' hs'' hn'
  | empty _ => exact .empty _
  | emptyRec hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using HasType.emptyRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
  | unit _ => exact .unit _
  | star _ => exact .star _
  | @unitRec ctx motive proof target level hm hp hu ihm ihp ihu =>
      have hm' := ihm h htarget hfresh hreplacement
      have hp' := ihp h htarget hfresh hreplacement
      have hu' := ihu h htarget hfresh hreplacement
      simpa [_root_.MiniKernel.substAt] using HasType.unitRec hm' hp' hu'
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        HasType.eq (ihtype h htarget hfresh hreplacement)
          (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasType.refl (ihtype h htarget hfresh hreplacement)
          (ihvalue h htarget hfresh hreplacement)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasType target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasType target (_root_.MiniKernel.substAt replacement cutoff motive)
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
        HasType.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'



theorem insertContextAt_outermost_eq_append {ctx : List CoreTerm}
    (fresh : CoreTerm) (hctx : ContextScoped ctx) :
    insertContextAt ctx.length fresh ctx = ctx ++ [fresh] := by
  induction hctx with
  | nil => rfl
  | @cons ctx domain htail hdomain ih =>
      simp only [List.length_cons, insertContextAt]
      rw [_root_.MiniKernel.liftBy_one_above_scoped ctx.length ctx.length domain
        (by omega) hdomain]
      rw [ih]
      rfl

theorem insertedOutermostVariable_typed {ctx : List CoreTerm}
    {fresh ty : CoreTerm} {index : Nat} (hctx : ContextScoped ctx)
    (hvariable : HasType ctx (.var index) ty) :
    HasType (insertContextAt ctx.length fresh ctx) (.var index) ty := by
  cases hvariable with
  | var hlookup =>
      cases hhome : lookupHome ctx index with
      | none => simp [lookupType, hhome] at hlookup
      | some home =>
          simp [lookupType, hhome] at hlookup
          subst ty
          have hindex := lookupHome_lt_length hhome
          rw [insertContextAt_outermost_eq_append fresh hctx]
          apply HasType.var
          simp [lookupType,
            lookupHome_append_of_lt ctx [fresh] index hindex, hhome]

theorem weaken_outermost {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    (h : HasType ctx term ty) (hctx : ContextOK ctx)
    (htarget : ContextOK (insertContextAt ctx.length fresh ctx)) :
    HasType (insertContextAt ctx.length fresh ctx) term ty := by
  have hweakened := weaken_insert hctx (Nat.le_refl _) htarget h
  have hscope := HasType.scoped h hctx.scoped
  have hterm : _root_.MiniKernel.liftBy 1 ctx.length term = term :=
    _root_.MiniKernel.liftBy_one_above_scoped ctx.length ctx.length term
      (Nat.le_refl _) hscope.1
  have htype : _root_.MiniKernel.liftBy 1 ctx.length ty = ty :=
    _root_.MiniKernel.liftBy_one_above_scoped ctx.length ctx.length ty
      (Nat.le_refl _) hscope.2
  simpa [hterm, htype] using hweakened

theorem ContextOK.append_closed_type {ctx : List CoreTerm}
    {fresh : CoreTerm} {level : Nat} (hctx : ContextOK ctx)
    (hfresh : HasType [] fresh (.sort level)) :
    ContextOK (ctx ++ [fresh]) := by
  induction hctx with
  | nil =>
      simpa using (ContextOK.extend ContextOK.nil hfresh)
  | @extend ctx domain domainLevel htail hdomain ih =>
      have htarget := ih
      have htarget' : ContextOK (insertContextAt ctx.length fresh ctx) := by
        rw [insertContextAt_outermost_eq_append fresh htail.scoped]
        exact htarget
      have hdomainTarget := weaken_outermost hdomain htail htarget'
      have hdomainTarget' : HasType (ctx ++ [fresh]) domain (.sort domainLevel) := by
        simpa [insertContextAt_outermost_eq_append fresh htail.scoped] using hdomainTarget
      simpa [List.cons_append] using
        (ContextOK.extend htarget hdomainTarget')

theorem weaken_outermost_closed_type {ctx : List CoreTerm}
    {term ty fresh : CoreTerm} {level : Nat}
    (h : HasType ctx term ty) (hctx : ContextOK ctx)
    (hfresh : HasType [] fresh (.sort level)) :
    HasType (ctx ++ [fresh]) term ty := by
  have htarget := ContextOK.append_closed_type hctx hfresh
  have htarget' : ContextOK (insertContextAt ctx.length fresh ctx) := by
    rw [insertContextAt_outermost_eq_append fresh hctx.scoped]
    exact htarget
  have hweak := weaken_outermost h hctx htarget'
  simpa [insertContextAt_outermost_eq_append fresh hctx.scoped] using hweak

inductive Value : CoreTerm → Prop where
  | sort (level : Nat) : Value (.sort level)
  | pi (domain codomain : CoreTerm) : Value (.pi domain codomain)
  | sigma (domain codomain : CoreTerm) : Value (.sigma domain codomain)
  | lam (domain body : CoreTerm) : Value (.lam domain body)
  | natTy : Value .natTy
  | empty : Value .empty
  | zero : Value .zero
  | natLit (value : Nat) : Value (.natLit value)
  | succ {number : CoreTerm} : Value number → Value (.succ number)
  | unit : Value .unit
  | star : Value .star
  | eqType (type left right : CoreTerm) : Value (.eq type left right)
  | reflTerm (type value : CoreTerm) : Value (.refl type value)
  | pair (type first second : CoreTerm) : Value (.pair type first second)

inductive HeadStep : CoreTerm → CoreTerm → Prop where
  | appFunction {fn fn' arg : CoreTerm} :
      HeadStep fn fn' → HeadStep (.app fn arg) (.app fn' arg)
  | succ {number number' : CoreTerm} :
      HeadStep number number' → HeadStep (.succ number) (.succ number')
  | natRecTarget {motive base step target target' : CoreTerm} :
      HeadStep target target' →
      HeadStep (.natRec motive base step target) (.natRec motive base step target')
  | beta (domain body arg : CoreTerm) :
      HeadStep (.app (.lam domain body) arg) (_root_.MiniKernel.substTop arg body)
  | letE (type value body : CoreTerm) :
      HeadStep (.letE type value body) (_root_.MiniKernel.substTop value body)
  | emptyRecProof {motive proof proof' : CoreTerm} :
      HeadStep proof proof' →
      HeadStep (.emptyRec motive proof) (.emptyRec motive proof')
  | eqRecTarget {type left motive proof value equation equation' : CoreTerm} :
      HeadStep equation equation' →
      HeadStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | eqRecRefl (type left motive proof value reflType reflValue : CoreTerm) :
      HeadStep (.eqRec type left motive proof value (.refl reflType reflValue)) proof
  | fstTarget {pair pair' : CoreTerm} :
      HeadStep pair pair' → HeadStep (.fst pair) (.fst pair')
  | fstPair (type first second : CoreTerm) :
      HeadStep (.fst (.pair type first second)) first
  | sndTarget {pair pair' : CoreTerm} :
      HeadStep pair pair' → HeadStep (.snd pair) (.snd pair')
  | sndPair (type first second : CoreTerm) :
      HeadStep (.snd (.pair type first second)) second
  | sigmaRecTarget {sigmaTy motive branch target target' : CoreTerm} :
      HeadStep target target' →
      HeadStep (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch target')
  | sigmaRecPair (sigmaTy pairTy motive branch first second : CoreTerm) :
      HeadStep (.sigmaRec sigmaTy motive branch (.pair pairTy first second))
        (.app (.app branch first) second)
  | sumRecTarget {motive left right target target' : CoreTerm} :
      HeadStep target target' →
      HeadStep (.sumRec motive left right target) (.sumRec motive left right target')
  | sumRecInl (motive left right type value : CoreTerm) :
      HeadStep (.sumRec motive left right (.inl type value)) (.app left value)
  | sumRecInr (motive left right type value : CoreTerm) :
      HeadStep (.sumRec motive left right (.inr type value)) (.app right value)
  | unitRecTarget {motive proof target target' : CoreTerm} :
      HeadStep target target' →
      HeadStep (.unitRec motive proof target) (.unitRec motive proof target')
  | unitRecStar (motive proof : CoreTerm) :
      HeadStep (.unitRec motive proof .star) proof
  | natRecZero (motive base step : CoreTerm) :
      HeadStep (.natRec motive base step .zero) base
  | natRecSucc (motive base step number : CoreTerm) :
      HeadStep (.natRec motive base step (.succ number))
        (.app (.app step number) (.natRec motive base step number))
  | natRecNumeralZero (motive base step : CoreTerm) :
      HeadStep (.natRec motive base step (.natLit 0)) base
  | natRecNumeralSucc (motive base step : CoreTerm) (number : Nat) :
      HeadStep (.natRec motive base step (.natLit (number + 1)))
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number)))

/-- Root contractions used by WHNF. Unlike `HeadStep`, this relation never
descends into a value payload such as the predecessor of `succ`. Recursive
evaluation positions belong to the evaluator's context relation. -/
inductive WhnfRootStep : CoreTerm → CoreTerm → Prop where
  | beta (domain body arg : CoreTerm) :
      WhnfRootStep (.app (.lam domain body) arg) (_root_.MiniKernel.substTop arg body)
  | letE (type value body : CoreTerm) :
      WhnfRootStep (.letE type value body) (_root_.MiniKernel.substTop value body)
  | eqRecRefl (type left motive proof value reflType reflValue : CoreTerm) :
      WhnfRootStep (.eqRec type left motive proof value (.refl reflType reflValue)) proof
  | fstPair (type first second : CoreTerm) :
      WhnfRootStep (.fst (.pair type first second)) first
  | sndPair (type first second : CoreTerm) :
      WhnfRootStep (.snd (.pair type first second)) second
  | sigmaRecPair (sigmaTy pairTy motive branch first second : CoreTerm) :
      WhnfRootStep (.sigmaRec sigmaTy motive branch (.pair pairTy first second))
        (.app (.app branch first) second)
  | sumRecInl (motive left right type value : CoreTerm) :
      WhnfRootStep (.sumRec motive left right (.inl type value)) (.app left value)
  | sumRecInr (motive left right type value : CoreTerm) :
      WhnfRootStep (.sumRec motive left right (.inr type value)) (.app right value)
  | unitRecStar (motive proof : CoreTerm) :
      WhnfRootStep (.unitRec motive proof .star) proof
  | natRecZero (motive base step : CoreTerm) :
      WhnfRootStep (.natRec motive base step .zero) base
  | natRecSucc (motive base step number : CoreTerm) :
      WhnfRootStep (.natRec motive base step (.succ number))
        (.app (.app step number) (.natRec motive base step number))
  | natRecNumeralZero (motive base step : CoreTerm) :
      WhnfRootStep (.natRec motive base step (.natLit 0)) base
  | natRecNumeralSucc (motive base step : CoreTerm) (number : Nat) :
      WhnfRootStep (.natRec motive base step (.natLit (number + 1)))
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number)))

/-- Every WHNF root contraction is also a core head step. -/
theorem WhnfRootStep.toHeadStep {source target : CoreTerm}
    (h : WhnfRootStep source target) : HeadStep source target := by
  cases h with
  | beta domain body arg => exact .beta domain body arg
  | letE type value body => exact .letE type value body
  | eqRecRefl _ _ _ _ _ _ _ => exact .eqRecRefl _ _ _ _ _ _ _
  | fstPair _ _ _ => exact .fstPair _ _ _
  | sndPair _ _ _ => exact .sndPair _ _ _
  | sumRecInl _ _ _ _ _ => exact .sumRecInl _ _ _ _ _
  | sumRecInr _ _ _ _ _ => exact .sumRecInr _ _ _ _ _
  | sigmaRecPair _ _ _ _ _ _ => exact .sigmaRecPair _ _ _ _ _ _
  | unitRecStar _ _ => exact .unitRecStar _ _
  | natRecZero _ _ _ => exact .natRecZero _ _ _
  | natRecSucc _ _ _ _ => exact .natRecSucc _ _ _ _
  | natRecNumeralZero _ _ _ => exact .natRecNumeralZero _ _ _
  | natRecNumeralSucc _ _ _ _ => exact .natRecNumeralSucc _ _ _ _

/-- Runtime-shaped successors are terminal for root contraction, including
when their payload is not a value. -/
theorem WhnfRootStep.no_step_from_succ {number target : CoreTerm} :
    ¬ WhnfRootStep (.succ number) target := by
  intro h
  cases h

/-- Core values are terminal for root contraction. -/
theorem WhnfRootStep.no_step_from_value {term target : CoreTerm}
    (hvalue : Value term) : ¬ WhnfRootStep term target := by
  intro hstep
  cases hvalue <;> cases hstep

/-- Root contractions commute with capture-avoiding substitution. -/
theorem WhnfRootStep.substAt {source target : CoreTerm}
    (h : WhnfRootStep source target) (replacement : CoreTerm) (cutoff : Nat) :
    WhnfRootStep (_root_.MiniKernel.substAt replacement cutoff source)
      (_root_.MiniKernel.substAt replacement cutoff target) := by
  cases h with
  | beta domain body arg =>
      simp only [_root_.MiniKernel.substAt]
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement arg cutoff 0 body
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 body) =
          _root_.MiniKernel.substAt
            (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) body) := by
        simpa using hfusion
      change WhnfRootStep _
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 body))
      rw [hfusion']
      exact .beta (_root_.MiniKernel.substAt replacement cutoff domain)
        (_root_.MiniKernel.substAt replacement (cutoff + 1) body)
        (_root_.MiniKernel.substAt replacement cutoff arg)
  | letE type value body =>
      simp only [_root_.MiniKernel.substAt]
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement value cutoff 0 body
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt value 0 body) =
          _root_.MiniKernel.substAt
            (_root_.MiniKernel.substAt replacement cutoff value) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) body) := by
        simpa using hfusion
      change WhnfRootStep _
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt value 0 body))
      rw [hfusion']
      exact .letE (_root_.MiniKernel.substAt replacement cutoff type)
        (_root_.MiniKernel.substAt replacement cutoff value)
        (_root_.MiniKernel.substAt replacement (cutoff + 1) body)
  | eqRecRefl _ _ _ _ _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using
        (WhnfRootStep.eqRecRefl _ _ _ _ _ _ _)
  | fstPair _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using (WhnfRootStep.fstPair _ _ _)
  | sndPair _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using (WhnfRootStep.sndPair _ _ _)
  | sumRecInl _ _ _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using (WhnfRootStep.sumRecInl _ _ _ _ _)
  | sumRecInr _ _ _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using (WhnfRootStep.sumRecInr _ _ _ _ _)
  | sigmaRecPair _ _ _ _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using (WhnfRootStep.sigmaRecPair _ _ _ _ _ _)
  | unitRecStar _ _ =>
      simpa only [_root_.MiniKernel.substAt] using (WhnfRootStep.unitRecStar _ _)
  | natRecZero _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using (WhnfRootStep.natRecZero _ _ _)
  | natRecSucc _ _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using (WhnfRootStep.natRecSucc _ _ _ _)
  | natRecNumeralZero _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using (WhnfRootStep.natRecNumeralZero _ _ _)
  | natRecNumeralSucc _ _ _ _ =>
      simpa only [_root_.MiniKernel.substAt] using
        (WhnfRootStep.natRecNumeralSucc _ _ _ _)

/-- Root contraction has at most one result for a given source. -/
theorem WhnfRootStep.deterministic {source target₁ target₂ : CoreTerm}
    (h₁ : WhnfRootStep source target₁) (h₂ : WhnfRootStep source target₂) :
    target₁ = target₂ := by
  cases h₁ <;> cases h₂ <;> simp_all [_root_.MiniKernel.substTop]

inductive CompatibleStep : CoreTerm → CoreTerm → Prop where
  | head {source target : CoreTerm} : HeadStep source target → CompatibleStep source target
  | appFunction {fn fn' arg : CoreTerm} : CompatibleStep fn fn' →
      CompatibleStep (.app fn arg) (.app fn' arg)
  | appArgument {fn arg arg' : CoreTerm} : CompatibleStep arg arg' →
      CompatibleStep (.app fn arg) (.app fn arg')
  | lamDomain {domain domain' body : CoreTerm} : CompatibleStep domain domain' →
      CompatibleStep (.lam domain body) (.lam domain' body)
  | lamBody {domain body body' : CoreTerm} : CompatibleStep body body' →
      CompatibleStep (.lam domain body) (.lam domain body')
  | piDomain {domain domain' codomain : CoreTerm} : CompatibleStep domain domain' →
      CompatibleStep (.pi domain codomain) (.pi domain' codomain)
  | piCodomain {domain codomain codomain' : CoreTerm} : CompatibleStep codomain codomain' →
      CompatibleStep (.pi domain codomain) (.pi domain codomain')
  | letType {type type' value body : CoreTerm} : CompatibleStep type type' →
      CompatibleStep (.letE type value body) (.letE type' value body)
  | letValue {type value value' body : CoreTerm} : CompatibleStep value value' →
      CompatibleStep (.letE type value body) (.letE type value' body)
  | letBody {type value body body' : CoreTerm} : CompatibleStep body body' →
      CompatibleStep (.letE type value body) (.letE type value body')
  | sigmaDomain {domain domain' codomain : CoreTerm} : CompatibleStep domain domain' →
      CompatibleStep (.sigma domain codomain) (.sigma domain' codomain)
  | sigmaCodomain {domain codomain codomain' : CoreTerm} : CompatibleStep codomain codomain' →
      CompatibleStep (.sigma domain codomain) (.sigma domain codomain')
  | succ {number number' : CoreTerm} : CompatibleStep number number' →
      CompatibleStep (.succ number) (.succ number')
  | natRecMotive {motive motive' base step target : CoreTerm} : CompatibleStep motive motive' →
      CompatibleStep (.natRec motive base step target) (.natRec motive' base step target)
  | natRecBase {motive base base' step target : CoreTerm} : CompatibleStep base base' →
      CompatibleStep (.natRec motive base step target) (.natRec motive base' step target)
  | natRecStep {motive base step step' target : CoreTerm} : CompatibleStep step step' →
      CompatibleStep (.natRec motive base step target) (.natRec motive base step' target)
  | natRecTarget {motive base step target target' : CoreTerm} : CompatibleStep target target' →
      CompatibleStep (.natRec motive base step target) (.natRec motive base step target')
  | eqType {type type' left right : CoreTerm} : CompatibleStep type type' →
      CompatibleStep (.eq type left right) (.eq type' left right)
  | eqLeft {type left left' right : CoreTerm} : CompatibleStep left left' →
      CompatibleStep (.eq type left right) (.eq type left' right)
  | eqRight {type left right right' : CoreTerm} : CompatibleStep right right' →
      CompatibleStep (.eq type left right) (.eq type left right')
  | reflType {type type' value : CoreTerm} : CompatibleStep type type' →
      CompatibleStep (.refl type value) (.refl type' value)
  | reflValue {type value value' : CoreTerm} : CompatibleStep value value' →
      CompatibleStep (.refl type value) (.refl type value')
  | eqRecType {type type' left motive proof value equation : CoreTerm} : CompatibleStep type type' →
      CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type' left motive proof value equation)
  | eqRecLeft {type left left' motive proof value equation : CoreTerm} : CompatibleStep left left' →
      CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left' motive proof value equation)
  | eqRecMotive {type left motive motive' proof value equation : CoreTerm} : CompatibleStep motive motive' →
      CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive' proof value equation)
  | eqRecProof {type left motive proof proof' value equation : CoreTerm} : CompatibleStep proof proof' →
      CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof' value equation)
  | eqRecValue {type left motive proof value value' equation : CoreTerm} : CompatibleStep value value' →
      CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value' equation)
  | eqRecEquation {type left motive proof value equation equation' : CoreTerm} : CompatibleStep equation equation' →
      CompatibleStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | emptyRecMotive {motive motive' proof : CoreTerm} : CompatibleStep motive motive' →
      CompatibleStep (.emptyRec motive proof) (.emptyRec motive' proof)
  | emptyRecProof {motive proof proof' : CoreTerm} : CompatibleStep proof proof' →
      CompatibleStep (.emptyRec motive proof) (.emptyRec motive proof')
  | unitRecMotive {motive motive' proof value : CoreTerm} : CompatibleStep motive motive' →
      CompatibleStep (.unitRec motive proof value) (.unitRec motive' proof value)
  | unitRecProof {motive proof proof' value : CoreTerm} : CompatibleStep proof proof' →
      CompatibleStep (.unitRec motive proof value) (.unitRec motive proof' value)
  | unitRecValue {motive proof value value' : CoreTerm} : CompatibleStep value value' →
      CompatibleStep (.unitRec motive proof value) (.unitRec motive proof value')
  | pairType {type type' first second : CoreTerm} : CompatibleStep type type' →
      CompatibleStep (.pair type first second) (.pair type' first second)
  | pairFirst {type first first' second : CoreTerm} : CompatibleStep first first' →
      CompatibleStep (.pair type first second) (.pair type first' second)
  | pairSecond {type first second second' : CoreTerm} : CompatibleStep second second' →
      CompatibleStep (.pair type first second) (.pair type first second')
  | fst {pair pair' : CoreTerm} : CompatibleStep pair pair' →
      CompatibleStep (.fst pair) (.fst pair')
  | snd {pair pair' : CoreTerm} : CompatibleStep pair pair' →
      CompatibleStep (.snd pair) (.snd pair')
  | sigmaRecSigmaTy {sigmaTy sigmaTy' motive branch target : CoreTerm} :
      CompatibleStep sigmaTy sigmaTy' →
      CompatibleStep (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy' motive branch target)
  | sigmaRecMotive {sigmaTy motive motive' branch target : CoreTerm} :
      CompatibleStep motive motive' →
      CompatibleStep (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive' branch target)
  | sigmaRecBranch {sigmaTy motive branch branch' target : CoreTerm} :
      CompatibleStep branch branch' →
      CompatibleStep (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch' target)
  | sigmaRecTarget {sigmaTy motive branch target target' : CoreTerm} :
      CompatibleStep target target' →
      CompatibleStep (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch target')
  | sumLeft {left left' right : CoreTerm} : CompatibleStep left left' →
      CompatibleStep (.sum left right) (.sum left' right)
  | sumRight {left right right' : CoreTerm} : CompatibleStep right right' →
      CompatibleStep (.sum left right) (.sum left right')
  | inlType {type type' value : CoreTerm} : CompatibleStep type type' →
      CompatibleStep (.inl type value) (.inl type' value)
  | inlValue {type value value' : CoreTerm} : CompatibleStep value value' →
      CompatibleStep (.inl type value) (.inl type value')
  | inrType {type type' value : CoreTerm} : CompatibleStep type type' →
      CompatibleStep (.inr type value) (.inr type' value)
  | inrValue {type value value' : CoreTerm} : CompatibleStep value value' →
      CompatibleStep (.inr type value) (.inr type value')
  | sumRecMotive {motive motive' left right target : CoreTerm} : CompatibleStep motive motive' →
      CompatibleStep (.sumRec motive left right target) (.sumRec motive' left right target)
  | sumRecLeft {motive left left' right target : CoreTerm} : CompatibleStep left left' →
      CompatibleStep (.sumRec motive left right target) (.sumRec motive left' right target)
  | sumRecRight {motive left right right' target : CoreTerm} : CompatibleStep right right' →
      CompatibleStep (.sumRec motive left right target) (.sumRec motive left right' target)
  | sumRecTarget {motive left right target target' : CoreTerm} : CompatibleStep target target' →
      CompatibleStep (.sumRec motive left right target) (.sumRec motive left right target')
  | natLitZero : CompatibleStep (.natLit 0) .zero
  | natLitSucc (number : Nat) :
      CompatibleStep (.natLit (number + 1)) (.succ (.natLit number))

/- Untyped compatible reduction is not strongly normalizing: the usual
   self-application beta redex contracts back to itself. Therefore local
   joinability cannot be upgraded to global confluence with Newman's lemma
   unless a typed strong-normalization theorem is first established. -/
def omegaSelf : CoreTerm := .lam .natTy (.app (.var 0) (.var 0))

theorem CompatibleStep.beta_omega_loop :
    CompatibleStep (.app omegaSelf omegaSelf) (.app omegaSelf omegaSelf) := by
  let body : CoreTerm := .app (.var 0) (.var 0)
  have hsubst : _root_.MiniKernel.substTop omegaSelf body =
      .app omegaSelf omegaSelf := rfl
  have hbeta : HeadStep (.app omegaSelf omegaSelf)
      (_root_.MiniKernel.substTop omegaSelf body) :=
    .beta .natTy body omegaSelf
  rw [hsubst] at hbeta
  exact .head hbeta

/- Parallel reduction over the full core syntax. Every constructor has a
   congruence case; computation may contract after parallel reduction of its
   relevant fields. -/
inductive BetaParallel : CoreTerm → CoreTerm → Prop where
  | refl (term : CoreTerm) : BetaParallel term term
  | natLitZero : BetaParallel (.natLit 0) .zero
  | natLitSucc (number : Nat) {number' : CoreTerm} :
      BetaParallel (.natLit number) number' →
      BetaParallel (.natLit (number + 1)) (.succ number')
  | app {fn fn' arg arg' : CoreTerm} :
      BetaParallel fn fn' → BetaParallel arg arg' →
      BetaParallel (.app fn arg) (.app fn' arg')
  | lam {domain domain' body body' : CoreTerm} :
      BetaParallel domain domain' → BetaParallel body body' →
      BetaParallel (.lam domain body) (.lam domain' body')
  | beta {domain body body' arg arg' : CoreTerm} :
      BetaParallel body body' → BetaParallel arg arg' →
      BetaParallel (.app (.lam domain body) arg)
        (_root_.MiniKernel.substTop arg' body')
  | eq {type type' left left' right right' : CoreTerm} :
      BetaParallel type type' → BetaParallel left left' →
      BetaParallel right right' →
      BetaParallel (.eq type left right) (.eq type' left' right')
  | sigma {domain domain' codomain codomain' : CoreTerm} :
      BetaParallel domain domain' → BetaParallel codomain codomain' →
      BetaParallel (.sigma domain codomain) (.sigma domain' codomain')
  | pair {type type' first first' second second' : CoreTerm} :
      BetaParallel type type' → BetaParallel first first' →
      BetaParallel second second' →
      BetaParallel (.pair type first second) (.pair type' first' second')
  | sum {left left' right right' : CoreTerm} :
      BetaParallel left left' → BetaParallel right right' →
      BetaParallel (.sum left right) (.sum left' right')
  | pi {domain domain' codomain codomain' : CoreTerm} :
      BetaParallel domain domain' → BetaParallel codomain codomain' →
      BetaParallel (.pi domain codomain) (.pi domain' codomain')
  | letE {type type' value value' body body' : CoreTerm} :
      BetaParallel type type' → BetaParallel value value' →
      BetaParallel body body' →
      BetaParallel (.letE type value body) (.letE type' value' body')
  | zeta {type type' value value' body body' : CoreTerm} :
      BetaParallel type type' → BetaParallel value value' →
      BetaParallel body body' →
      BetaParallel (.letE type value body)
        (_root_.MiniKernel.substTop value' body')
  | natRecZero {motive motive' base base' step step' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel base base' → BetaParallel step step' →
      BetaParallel (.natRec motive base step .zero) base'
  | natRecSucc {motive motive' base base' step step' number number' recursive' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel base base' → BetaParallel step step' →
      BetaParallel number number' →
      BetaParallel (.natRec motive base step number) recursive' →
      BetaParallel (.natRec motive base step (.succ number))
        (.app (.app step' number') recursive')
  | natRecNumeralZero {motive motive' base base' step step' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel base base' → BetaParallel step step' →
      BetaParallel (.natRec motive base step (.natLit 0)) base'
  | natRecNumeralSucc {motive motive' base base' step step' : CoreTerm}
      (number : Nat) {number' recursive' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel base base' →
      BetaParallel step step' → BetaParallel (.natLit number) number' →
      BetaParallel (.natRec motive base step (.natLit number)) recursive' →
      BetaParallel (.natRec motive base step (.natLit (number + 1)))
        (.app (.app step' number') recursive')
  | natRec {motive motive' base base' step step' target target' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel base base' →
      BetaParallel step step' → BetaParallel target target' →
      BetaParallel (.natRec motive base step target)
        (.natRec motive' base' step' target')
  | succ {number number' : CoreTerm} : BetaParallel number number' →
      BetaParallel (.succ number) (.succ number')
  | reflTerm {type type' value value' : CoreTerm} :
      BetaParallel type type' → BetaParallel value value' →
      BetaParallel (.refl type value) (.refl type' value')
  | eqRec {type type' left left' motive motive' proof proof' value value'
      equation equation' : CoreTerm} :
      BetaParallel type type' → BetaParallel left left' →
      BetaParallel motive motive' → BetaParallel proof proof' →
      BetaParallel value value' → BetaParallel equation equation' →
      BetaParallel (.eqRec type left motive proof value equation)
        (.eqRec type' left' motive' proof' value' equation')
  | eqRecRefl {type type' left left' motive motive' proof proof' value value'
      equationType equationType' equationValue equationValue' : CoreTerm} :
      BetaParallel type type' → BetaParallel left left' →
      BetaParallel motive motive' → BetaParallel proof proof' →
      BetaParallel value value' → BetaParallel equationType equationType' →
      BetaParallel equationValue equationValue' →
      BetaParallel (.eqRec type left motive proof value
        (.refl equationType equationValue)) proof'
  | emptyRec {motive motive' proof proof' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel proof proof' →
      BetaParallel (.emptyRec motive proof) (.emptyRec motive' proof')
  | unitRec {motive motive' proof proof' value value' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel proof proof' →
      BetaParallel value value' →
      BetaParallel (.unitRec motive proof value)
        (.unitRec motive' proof' value')
  | unitRecStar {motive motive' proof proof' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel proof proof' →
      BetaParallel (.unitRec motive proof .star) proof'
  | fstPair {type type' first first' second second' : CoreTerm} :
      BetaParallel type type' → BetaParallel first first' → BetaParallel second second' →
      BetaParallel (.fst (.pair type first second)) first'
  | fst {pair pair' : CoreTerm} : BetaParallel pair pair' →
      BetaParallel (.fst pair) (.fst pair')
  | sndPair {type type' first first' second second' : CoreTerm} :
      BetaParallel type type' → BetaParallel first first' → BetaParallel second second' →
      BetaParallel (.snd (.pair type first second)) second'
  | snd {pair pair' : CoreTerm} : BetaParallel pair pair' →
      BetaParallel (.snd pair) (.snd pair')
  | inl {type type' value value' : CoreTerm} :
      BetaParallel type type' → BetaParallel value value' →
      BetaParallel (.inl type value) (.inl type' value')
  | inr {type type' value value' : CoreTerm} :
      BetaParallel type type' → BetaParallel value value' →
      BetaParallel (.inr type value) (.inr type' value')
  | sumRec {motive motive' left left' right right' target target' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel left left' →
      BetaParallel right right' → BetaParallel target target' →
      BetaParallel (.sumRec motive left right target)
        (.sumRec motive' left' right' target')
  | sumRecInl {motive motive' left left' right right' type type' value value' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel left left' →
      BetaParallel right right' → BetaParallel type type' → BetaParallel value value' →
      BetaParallel (.sumRec motive left right (.inl type value)) (.app left' value')
  | sumRecInr {motive motive' left left' right right' type type' value value' : CoreTerm} :
      BetaParallel motive motive' → BetaParallel left left' →
      BetaParallel right right' → BetaParallel type type' → BetaParallel value value' →
      BetaParallel (.sumRec motive left right (.inr type value)) (.app right' value')
  | sigmaRec {sigmaTy sigmaTy' motive motive' branch branch' target target' : CoreTerm} :
      BetaParallel sigmaTy sigmaTy' → BetaParallel motive motive' →
      BetaParallel branch branch' → BetaParallel target target' →
      BetaParallel (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy' motive' branch' target')
  | sigmaRecPair {sigmaTy sigmaTy' motive motive' branch branch' pairTy pairTy'
      first first' second second' : CoreTerm} :
      BetaParallel sigmaTy sigmaTy' → BetaParallel motive motive' →
      BetaParallel branch branch' → BetaParallel pairTy pairTy' → BetaParallel first first' →
      BetaParallel second second' →
      BetaParallel (.sigmaRec sigmaTy motive branch (.pair pairTy first second))
        (.app (.app branch' first') second')

def BetaParallel.development : CoreTerm → CoreTerm
  | .sort level => .sort level
  | .var index => .var index
  | .const name => .const name
  | .app (.lam _ body) arg =>
      _root_.MiniKernel.substTop (development arg) (development body)
  | .app fn arg => .app (development fn) (development arg)
  | .lam domain body => .lam (development domain) (development body)
  | .pi domain codomain => .pi (development domain) (development codomain)
  | .letE _ value body =>
      _root_.MiniKernel.substTop (development value) (development body)
  | .sigma domain codomain => .sigma (development domain) (development codomain)
  | .sigmaRec sigmaTy motive branch (.pair _ first second) =>
      .app (.app (development branch) (development first)) (development second)
  | .sigmaRec sigmaTy motive branch target =>
      .sigmaRec (development sigmaTy) (development motive) (development branch)
        (development target)
  | .natTy => .natTy
  | .zero => .zero
  | .natLit 0 => .zero
  | .natLit (value + 1) => .succ (development (.natLit value))
  | .succ number => .succ (development number)
  | .natRec _ base _ .zero => development base
  | .natRec motive base step (.succ number) =>
      .app (.app (development step) (development number))
        (development (.natRec motive base step number))
  | .natRec _ base _ (.natLit 0) => development base
  | .natRec motive base step (.natLit (number + 1)) =>
      .app (.app (development step) (development (.natLit number)))
        (development (.natRec motive base step (.natLit number)))
  | .natRec motive base step target =>
      .natRec (development motive) (development base)
        (development step) (development target)
  | .eq type left right => .eq (development type) (development left) (development right)
  | .refl type value => .refl (development type) (development value)
  | .eqRec _ _ _ proof _ (.refl _ _) => development proof
  | .eqRec type left motive proof value equation =>
      .eqRec (development type) (development left) (development motive)
        (development proof) (development value) (development equation)
  | .empty => .empty
  | .emptyRec motive proof => .emptyRec (development motive) (development proof)
  | .unit => .unit
  | .star => .star
  | .unitRec _ proof .star => development proof
  | .unitRec motive proof value =>
      .unitRec (development motive) (development proof) (development value)
  | .pair type first second =>
      .pair (development type) (development first) (development second)
  | .fst (.pair _ first _) => development first
  | .fst p => .fst (development p)
  | .snd (.pair _ _ second) => development second
  | .snd p => .snd (development p)
  | .sum left right => .sum (development left) (development right)
  | .inl type value => .inl (development type) (development value)
  | .inr type value => .inr (development type) (development value)
  | .sumRec _ left _ (.inl _ value) =>
      .app (development left) (development value)
  | .sumRec _ _ right (.inr _ value) =>
      .app (development right) (development value)
  | .sumRec motive left right target =>
      .sumRec (development motive) (development left)
        (development right) (development target)
termination_by term => sizeOf term
decreasing_by all_goals simp_wf <;> omega

theorem BetaParallel.development_app_nonLam {fn arg : CoreTerm}
    (hnot : ¬ ∃ domain body, fn = .lam domain body)
    (hfn : BetaParallel fn (development fn))
    (harg : BetaParallel arg (development arg)) :
    BetaParallel (.app fn arg) (.app (development fn) (development arg)) := by
  cases fn <;> simp_all [development] <;> exact .app hfn harg

theorem BetaParallel.development_reachable (term : CoreTerm) :
    BetaParallel term (development term) := by
  suffices h : ∀ n : Nat, ∀ term : CoreTerm, sizeOf term = n →
      BetaParallel term (development term) from h (sizeOf term) term rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro term hsize
      cases term with
      | sort level => simp [development]; exact .refl _
      | var index => simp [development]; exact .refl _
      | const name => simp [development]; exact .refl _
      | app fn arg =>
          have harg : BetaParallel arg (development arg) :=
            ih (sizeOf arg) (by rw [← hsize]; simp_wf <;> omega) arg rfl
          by_cases hlam : ∃ domain body, fn = .lam domain body
          · obtain ⟨domain, body, rfl⟩ := hlam
            simp only [development]
            exact .beta
              (ih (sizeOf body) (by rw [← hsize]; simp_wf <;> omega) body rfl) harg
          · have hfn : BetaParallel fn (development fn) :=
              ih (sizeOf fn) (by rw [← hsize]; simp_wf <;> omega) fn rfl
            have hdev : development (.app fn arg) =
                .app (development fn) (development arg) := by
              cases fn <;> simp_all [development]
            rw [hdev]
            exact development_app_nonLam hlam hfn harg
      | lam domain body =>
          simp only [development]
          exact .lam (ih (sizeOf domain) (by rw [← hsize]; simp_wf <;> omega) domain rfl)
            (ih (sizeOf body) (by rw [← hsize]; simp_wf <;> omega) body rfl)
      | pi domain codomain =>
          simp only [development]
          exact .pi (ih (sizeOf domain) (by rw [← hsize]; simp_wf <;> omega) domain rfl)
            (ih (sizeOf codomain) (by rw [← hsize]; simp_wf <;> omega) codomain rfl)
      | letE type value body =>
          simp only [development]
          exact .zeta (ih (sizeOf type) (by rw [← hsize]; simp_wf <;> omega) type rfl)
            (ih (sizeOf value) (by rw [← hsize]; simp_wf <;> omega) value rfl)
            (ih (sizeOf body) (by rw [← hsize]; simp_wf <;> omega) body rfl)
      | sigma domain codomain =>
          simp only [development]
          exact .sigma (ih (sizeOf domain) (by rw [← hsize]; simp_wf <;> omega) domain rfl)
            (ih (sizeOf codomain) (by rw [← hsize]; simp_wf <;> omega) codomain rfl)
      | sigmaRec sigmaTy motive branch target =>
          have hsigma := ih (sizeOf sigmaTy) (by rw [← hsize]; simp_wf <;> omega) sigmaTy rfl
          have hmotive := ih (sizeOf motive) (by rw [← hsize]; simp_wf <;> omega) motive rfl
          have hbranch := ih (sizeOf branch) (by rw [← hsize]; simp_wf <;> omega) branch rfl
          by_cases hpair : ∃ pairTy first second, target = .pair pairTy first second
          · obtain ⟨pairTy, first, second, rfl⟩ := hpair
            have hfirst := ih (sizeOf first) (by rw [← hsize]; simp_wf <;> omega) first rfl
            have hsecond := ih (sizeOf second) (by rw [← hsize]; simp_wf <;> omega) second rfl
            simp only [development]
            exact .sigmaRecPair hsigma hmotive hbranch (.refl pairTy) hfirst hsecond
          · have htarget := ih (sizeOf target) (by rw [← hsize]; simp_wf <;> omega) target rfl
            have hdev : development (.sigmaRec sigmaTy motive branch target) =
                .sigmaRec (development sigmaTy) (development motive)
                  (development branch) (development target) := by
              cases target <;> simp_all [development]
            rw [hdev]
            exact .sigmaRec hsigma hmotive hbranch htarget
      | natTy => simp [development]; exact .refl _
      | zero => simp [development]; exact .refl _
      | natLit value =>
          cases value with
          | zero => simp only [development]; exact .natLitZero
          | succ number =>
              let numberTerm : CoreTerm := .natLit number
              have hnumber := ih (sizeOf numberTerm)
                (by rw [← hsize]; simp_wf <;> omega) numberTerm rfl
              simp only [development]
              exact .natLitSucc number hnumber
      | succ number =>
          simp only [development]
          exact .succ (ih (sizeOf number) (by rw [← hsize]; simp_wf <;> omega) number rfl)
      | natRec motive base step target =>
          have hm := ih (sizeOf motive) (by rw [← hsize]; simp_wf <;> omega) motive rfl
          have hb := ih (sizeOf base) (by rw [← hsize]; simp_wf <;> omega) base rfl
          have hs := ih (sizeOf step) (by rw [← hsize]; simp_wf <;> omega) step rfl
          by_cases hzero : target = .zero
          · subst target
            simp only [development]
            exact .natRecZero hm hb hs
          · by_cases hsucc : ∃ number, target = .succ number
            · obtain ⟨number, rfl⟩ := hsucc
              have hn := ih (sizeOf number) (by rw [← hsize]; simp_wf <;> omega) number rfl
              let recTerm : CoreTerm := .natRec motive base step number
              have hrec : BetaParallel recTerm (development recTerm) :=
                ih (sizeOf recTerm)
                  (by rw [← hsize]; simp_wf <;> omega)
                  recTerm rfl
              simp only [development]
              exact .natRecSucc hm hb hs hn hrec
            · by_cases hnumZero : target = .natLit 0
              · subst target
                simp only [development]
                exact .natRecNumeralZero hm hb hs
              · by_cases hnumSucc : ∃ number, target = .natLit (number + 1)
                · obtain ⟨number, rfl⟩ := hnumSucc
                  let recTerm : CoreTerm := .natRec motive base step (.natLit number)
                  have hnumber : BetaParallel (.natLit number)
                      (development (.natLit number)) :=
                    ih (sizeOf (_root_.MiniKernel.Term.natLit number))
                      (by rw [← hsize]; simp_wf <;> omega)
                      (.natLit number) rfl
                  have hrec : BetaParallel recTerm (development recTerm) :=
                    ih (sizeOf recTerm)
                      (by rw [← hsize]; simp_wf <;> omega)
                      recTerm rfl
                  simp only [development]
                  exact .natRecNumeralSucc number hm hb hs hnumber hrec
                · have hdev : development (.natRec motive base step target) =
                      .natRec (development motive) (development base)
                        (development step) (development target) := by
                    cases target <;> simp_all [development]
                  rw [hdev]
                  exact .natRec hm hb hs
                    (ih (sizeOf target) (by rw [← hsize]; simp_wf <;> omega) target rfl)
      | eq type left right =>
          simp only [development]
          exact .eq (ih (sizeOf type) (by rw [← hsize]; simp_wf <;> omega) type rfl)
            (ih (sizeOf left) (by rw [← hsize]; simp_wf <;> omega) left rfl)
            (ih (sizeOf right) (by rw [← hsize]; simp_wf <;> omega) right rfl)
      | refl type value =>
          simp only [development]
          exact .reflTerm (ih (sizeOf type) (by rw [← hsize]; simp_wf <;> omega) type rfl)
            (ih (sizeOf value) (by rw [← hsize]; simp_wf <;> omega) value rfl)
      | eqRec type left motive proof value equation =>
          have ht := ih (sizeOf type) (by rw [← hsize]; simp_wf <;> omega) type rfl
          have hl := ih (sizeOf left) (by rw [← hsize]; simp_wf <;> omega) left rfl
          have hm := ih (sizeOf motive) (by rw [← hsize]; simp_wf <;> omega) motive rfl
          have hp := ih (sizeOf proof) (by rw [← hsize]; simp_wf <;> omega) proof rfl
          have hv := ih (sizeOf value) (by rw [← hsize]; simp_wf <;> omega) value rfl
          by_cases hrefl : ∃ type value, equation = .refl type value
          · obtain ⟨equationType, equationValue, rfl⟩ := hrefl
            simp only [development]
            exact .eqRecRefl ht hl hm hp hv
              (ih (sizeOf equationType) (by rw [← hsize]; simp_wf <;> omega)
                equationType rfl)
              (ih (sizeOf equationValue) (by rw [← hsize]; simp_wf <;> omega)
                equationValue rfl)
          · have hdev : development (.eqRec type left motive proof value equation) =
                .eqRec (development type) (development left) (development motive)
                  (development proof) (development value) (development equation) := by
              cases equation <;> simp_all [development]
            rw [hdev]
            exact .eqRec ht hl hm hp hv
              (ih (sizeOf equation) (by rw [← hsize]; simp_wf <;> omega)
                equation rfl)
      | empty => simp [development]; exact .refl _
      | emptyRec motive proof =>
          simp only [development]
          exact .emptyRec (ih (sizeOf motive) (by rw [← hsize]; simp_wf <;> omega) motive rfl)
            (ih (sizeOf proof) (by rw [← hsize]; simp_wf <;> omega) proof rfl)
      | unit => simp [development]; exact .refl _
      | star => simp [development]; exact .refl _
      | unitRec motive proof value =>
          by_cases hvalue : value = .star
          · subst value
            simp only [development]
            exact .unitRecStar
              (ih (sizeOf motive) (by rw [← hsize]; simp_wf <;> omega) motive rfl)
              (ih (sizeOf proof) (by rw [← hsize]; simp_wf <;> omega) proof rfl)
          · simp only [development, hvalue]
            exact .unitRec (ih (sizeOf motive) (by rw [← hsize]; simp_wf <;> omega) motive rfl)
              (ih (sizeOf proof) (by rw [← hsize]; simp_wf <;> omega) proof rfl)
              (ih (sizeOf value) (by rw [← hsize]; simp_wf <;> omega) value rfl)
      | pair type first second =>
          simp only [development]
          exact .pair (ih (sizeOf type) (by rw [← hsize]; simp_wf <;> omega) type rfl)
            (ih (sizeOf first) (by rw [← hsize]; simp_wf <;> omega) first rfl)
            (ih (sizeOf second) (by rw [← hsize]; simp_wf <;> omega) second rfl)
      | fst p =>
          by_cases hpair : ∃ type first second, p = .pair type first second
          · obtain ⟨type, first, second, rfl⟩ := hpair
            simp only [development]
            exact .fstPair (.refl type)
              (ih (sizeOf first) (by rw [← hsize]; simp_wf <;> omega) first rfl)
              (ih (sizeOf second) (by rw [← hsize]; simp_wf <;> omega) second rfl)
          · have hdev : development (.fst p) = .fst (development p) := by
              cases p <;> simp_all [development]
            rw [hdev]
            exact .fst (ih (sizeOf p) (by rw [← hsize]; simp_wf <;> omega) p rfl)
      | snd p =>
          by_cases hpair : ∃ type first second, p = .pair type first second
          · obtain ⟨type, first, second, rfl⟩ := hpair
            simp only [development]
            exact .sndPair (.refl type)
              (ih (sizeOf first) (by rw [← hsize]; simp_wf <;> omega) first rfl)
              (ih (sizeOf second) (by rw [← hsize]; simp_wf <;> omega) second rfl)
          · have hdev : development (.snd p) = .snd (development p) := by
              cases p <;> simp_all [development]
            rw [hdev]
            exact .snd (ih (sizeOf p) (by rw [← hsize]; simp_wf <;> omega) p rfl)
      | sum left right =>
          simp only [development]
          exact .sum (ih (sizeOf left) (by rw [← hsize]; simp_wf <;> omega) left rfl)
            (ih (sizeOf right) (by rw [← hsize]; simp_wf <;> omega) right rfl)
      | inl type value =>
          simp only [development]
          exact .inl (ih (sizeOf type) (by rw [← hsize]; simp_wf <;> omega) type rfl)
            (ih (sizeOf value) (by rw [← hsize]; simp_wf <;> omega) value rfl)
      | inr type value =>
          simp only [development]
          exact .inr (ih (sizeOf type) (by rw [← hsize]; simp_wf <;> omega) type rfl)
            (ih (sizeOf value) (by rw [← hsize]; simp_wf <;> omega) value rfl)
      | sumRec motive left right target =>
          have hm := ih (sizeOf motive) (by rw [← hsize]; simp_wf <;> omega) motive rfl
          have hl := ih (sizeOf left) (by rw [← hsize]; simp_wf <;> omega) left rfl
          have hr := ih (sizeOf right) (by rw [← hsize]; simp_wf <;> omega) right rfl
          by_cases hinl : ∃ type value, target = .inl type value
          · obtain ⟨type, value, rfl⟩ := hinl
            simp only [development]
            exact .sumRecInl hm hl hr
              (ih (sizeOf type) (by rw [← hsize]; simp_wf <;> omega) type rfl)
              (ih (sizeOf value) (by rw [← hsize]; simp_wf <;> omega) value rfl)
          · by_cases hinr : ∃ type value, target = .inr type value
            · obtain ⟨type, value, rfl⟩ := hinr
              simp only [development]
              exact .sumRecInr hm hl hr
                (ih (sizeOf type) (by rw [← hsize]; simp_wf <;> omega) type rfl)
                (ih (sizeOf value) (by rw [← hsize]; simp_wf <;> omega) value rfl)
            · have hdev : development (.sumRec motive left right target) =
                  .sumRec (development motive) (development left)
                    (development right) (development target) := by
                cases target <;> simp_all [development]
              rw [hdev]
              exact .sumRec hm hl hr
                (ih (sizeOf target) (by rw [← hsize]; simp_wf <;> omega) target rfl)

theorem BetaParallel.refl_all (term : CoreTerm) : BetaParallel term term :=
  .refl term

theorem HeadStep.beta_parallel (domain body arg : CoreTerm) :
    BetaParallel (.app (.lam domain body) arg)
      (_root_.MiniKernel.substTop arg body) := by
  exact .beta (.refl body) (.refl arg)

theorem HeadStep.letE_parallel (type value body : CoreTerm) :
    BetaParallel (.letE type value body)
      (_root_.MiniKernel.substTop value body) := by
  exact .zeta (.refl type) (.refl value) (.refl body)

theorem HeadStep.natRecZero_parallel (motive base step : CoreTerm) :
    BetaParallel (.natRec motive base step .zero) base := by
  exact .natRecZero (.refl motive) (.refl base) (.refl step)

theorem HeadStep.natRecSucc_parallel (motive base step number : CoreTerm) :
    BetaParallel (.natRec motive base step (.succ number))
      (.app (.app step number) (.natRec motive base step number)) := by
  exact .natRecSucc (.refl motive) (.refl base) (.refl step) (.refl number)
    (.refl (.natRec motive base step number))

theorem HeadStep.natRecNumeralZero_parallel (motive base step : CoreTerm) :
    BetaParallel (.natRec motive base step (.natLit 0)) base := by
  exact .natRecNumeralZero (.refl motive) (.refl base) (.refl step)

theorem HeadStep.natRecNumeralSucc_parallel
    (motive base step : CoreTerm) (number : Nat) :
    BetaParallel (.natRec motive base step (.natLit (number + 1)))
      (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number))) := by
  exact .natRecNumeralSucc number (.refl motive) (.refl base) (.refl step)
    (.refl (.natLit number))
    (.refl (.natRec motive base step (.natLit number)))

theorem HeadStep.eqRecRefl_parallel
    (type left motive proof value equationType equationValue : CoreTerm) :
    BetaParallel
      (.eqRec type left motive proof value (.refl equationType equationValue)) proof := by
  exact .eqRecRefl (.refl type) (.refl left) (.refl motive) (.refl proof)
    (.refl value) (.refl equationType) (.refl equationValue)

theorem HeadStep.toBetaParallel {source target : CoreTerm}
    (h : HeadStep source target) : BetaParallel source target := by
  induction h with
  | appFunction _ ih => exact .app ih (.refl _)
  | succ _ ih => exact .succ ih
  | natRecTarget _ ih => exact .natRec (.refl _) (.refl _) (.refl _) ih
  | beta domain body arg => exact beta_parallel domain body arg
  | letE type value body => exact letE_parallel type value body
  | emptyRecProof _ ih => exact .emptyRec (.refl _) ih
  | eqRecTarget _ ih => exact .eqRec (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) ih
  | eqRecRefl type left motive proof value equationType equationValue =>
      exact eqRecRefl_parallel type left motive proof value equationType equationValue
  | fstTarget _ ih => exact .fst ih
  | fstPair type first second =>
      exact .fstPair (.refl type) (.refl first) (.refl second)
  | sndTarget _ ih => exact .snd ih
  | sndPair type first second =>
      exact .sndPair (.refl type) (.refl first) (.refl second)
  | sigmaRecTarget _ ih =>
      exact .sigmaRec (.refl _) (.refl _) (.refl _) ih
  | sigmaRecPair sigmaTy pairTy motive branch first second =>
      exact .sigmaRecPair (.refl sigmaTy) (.refl motive) (.refl branch)
        (.refl pairTy) (.refl first) (.refl second)
  | sumRecTarget _ ih => exact .sumRec (.refl _) (.refl _) (.refl _) ih
  | sumRecInl motive left right type value =>
      exact .sumRecInl (.refl motive) (.refl left) (.refl right)
        (.refl type) (.refl value)
  | sumRecInr motive left right type value =>
      exact .sumRecInr (.refl motive) (.refl left) (.refl right)
        (.refl type) (.refl value)
  | unitRecTarget _ ih => exact .unitRec (.refl _) (.refl _) ih
  | unitRecStar motive proof => exact .unitRecStar (.refl motive) (.refl proof)
  | natRecZero motive base step => exact natRecZero_parallel motive base step
  | natRecSucc motive base step number => exact natRecSucc_parallel motive base step number
  | natRecNumeralZero motive base step => exact natRecNumeralZero_parallel motive base step
  | natRecNumeralSucc motive base step number =>
      exact natRecNumeralSucc_parallel motive base step number

theorem CompatibleStep.toBetaParallel {source target : CoreTerm}
    (h : CompatibleStep source target) : BetaParallel source target := by
  induction h with
  | head hstep => exact hstep.toBetaParallel
  | appFunction _ ih => exact .app ih (.refl _)
  | appArgument _ ih => exact .app (.refl _) ih
  | lamDomain _ ih => exact .lam ih (.refl _)
  | lamBody _ ih => exact .lam (.refl _) ih
  | piDomain _ ih => exact .pi ih (.refl _)
  | piCodomain _ ih => exact .pi (.refl _) ih
  | letType _ ih => exact .letE ih (.refl _) (.refl _)
  | letValue _ ih => exact .letE (.refl _) ih (.refl _)
  | letBody _ ih => exact .letE (.refl _) (.refl _) ih
  | sigmaDomain _ ih => exact .sigma ih (.refl _)
  | sigmaCodomain _ ih => exact .sigma (.refl _) ih
  | sigmaRecSigmaTy _ ih => exact .sigmaRec ih (.refl _) (.refl _) (.refl _)
  | sigmaRecMotive _ ih => exact .sigmaRec (.refl _) ih (.refl _) (.refl _)
  | sigmaRecBranch _ ih => exact .sigmaRec (.refl _) (.refl _) ih (.refl _)
  | sigmaRecTarget _ ih => exact .sigmaRec (.refl _) (.refl _) (.refl _) ih
  | succ _ ih => exact .succ ih
  | natRecMotive _ ih => exact .natRec ih (.refl _) (.refl _) (.refl _)
  | natRecBase _ ih => exact .natRec (.refl _) ih (.refl _) (.refl _)
  | natRecStep _ ih => exact .natRec (.refl _) (.refl _) ih (.refl _)
  | natRecTarget _ ih => exact .natRec (.refl _) (.refl _) (.refl _) ih
  | eqType _ ih => exact .eq ih (.refl _) (.refl _)
  | eqLeft _ ih => exact .eq (.refl _) ih (.refl _)
  | eqRight _ ih => exact .eq (.refl _) (.refl _) ih
  | reflType _ ih => exact .reflTerm ih (.refl _)
  | reflValue _ ih => exact .reflTerm (.refl _) ih
  | eqRecType _ ih => exact .eqRec ih (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
  | eqRecLeft _ ih => exact .eqRec (.refl _) ih (.refl _) (.refl _) (.refl _) (.refl _)
  | eqRecMotive _ ih => exact .eqRec (.refl _) (.refl _) ih (.refl _) (.refl _) (.refl _)
  | eqRecProof _ ih => exact .eqRec (.refl _) (.refl _) (.refl _) ih (.refl _) (.refl _)
  | eqRecValue _ ih => exact .eqRec (.refl _) (.refl _) (.refl _) (.refl _) ih (.refl _)
  | eqRecEquation _ ih => exact .eqRec (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) ih
  | emptyRecMotive _ ih => exact .emptyRec ih (.refl _)
  | emptyRecProof _ ih => exact .emptyRec (.refl _) ih
  | unitRecMotive _ ih => exact .unitRec ih (.refl _) (.refl _)
  | unitRecProof _ ih => exact .unitRec (.refl _) ih (.refl _)
  | unitRecValue _ ih => exact .unitRec (.refl _) (.refl _) ih
  | pairType _ ih => exact .pair ih (.refl _) (.refl _)
  | pairFirst _ ih => exact .pair (.refl _) ih (.refl _)
  | pairSecond _ ih => exact .pair (.refl _) (.refl _) ih
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | sumLeft _ ih => exact .sum ih (.refl _)
  | sumRight _ ih => exact .sum (.refl _) ih
  | inlType _ ih => exact .inl ih (.refl _)
  | inlValue _ ih => exact .inl (.refl _) ih
  | inrType _ ih => exact .inr ih (.refl _)
  | inrValue _ ih => exact .inr (.refl _) ih
  | sumRecMotive _ ih => exact .sumRec ih (.refl _) (.refl _) (.refl _)
  | sumRecLeft _ ih => exact .sumRec (.refl _) ih (.refl _) (.refl _)
  | sumRecRight _ ih => exact .sumRec (.refl _) (.refl _) ih (.refl _)
  | sumRecTarget _ ih => exact .sumRec (.refl _) (.refl _) (.refl _) ih
  | natLitZero => exact .natLitZero
  | natLitSucc number => exact .natLitSucc number (.refl (.natLit number))

theorem HeadStep.unitRecStar_parallel (motive proof : CoreTerm) :
    BetaParallel (.unitRec motive proof .star) proof := by
  exact .unitRecStar (.refl motive) (.refl proof)

theorem HeadStep.fstPair_parallel (type first second : CoreTerm) :
    BetaParallel (.fst (.pair type first second)) first := by
  exact .fstPair (.refl type) (.refl first) (.refl second)

theorem HeadStep.sndPair_parallel (type first second : CoreTerm) :
    BetaParallel (.snd (.pair type first second)) second := by
  exact .sndPair (.refl type) (.refl first) (.refl second)

theorem HeadStep.sumRecInl_parallel
    (motive left right type value : CoreTerm) :
    BetaParallel (.sumRec motive left right (.inl type value)) (.app left value) := by
  exact .sumRecInl (.refl motive) (.refl left) (.refl right)
    (.refl type) (.refl value)

theorem HeadStep.sumRecInr_parallel
    (motive left right type value : CoreTerm) :
    BetaParallel (.sumRec motive left right (.inr type value)) (.app right value) := by
  exact .sumRecInr (.refl motive) (.refl left) (.refl right)
    (.refl type) (.refl value)

theorem BetaParallel.pair_components {type first second target : CoreTerm}
    (h : BetaParallel (.pair type first second) target) :
    ∃ type' first' second', target = .pair type' first' second' ∧
      BetaParallel type type' ∧ BetaParallel first first' ∧ BetaParallel second second' := by
  cases h with
  | refl => exact ⟨type, first, second, rfl, .refl type, .refl first, .refl second⟩
  | pair htype hfirst hsecond => exact ⟨_, _, _, rfl, htype, hfirst, hsecond⟩

theorem BetaParallel.inl_components {type value target : CoreTerm}
    (h : BetaParallel (.inl type value) target) :
    ∃ type' value', target = .inl type' value' ∧
      BetaParallel type type' ∧ BetaParallel value value' := by
  cases h with
  | refl => exact ⟨type, value, rfl, .refl type, .refl value⟩
  | inl htype hvalue => exact ⟨_, _, rfl, htype, hvalue⟩

theorem BetaParallel.inr_components {type value target : CoreTerm}
    (h : BetaParallel (.inr type value) target) :
    ∃ type' value', target = .inr type' value' ∧
      BetaParallel type type' ∧ BetaParallel value value' := by
  cases h with
  | refl => exact ⟨type, value, rfl, .refl type, .refl value⟩
  | inr htype hvalue => exact ⟨_, _, rfl, htype, hvalue⟩

theorem BetaParallel.succ_components {number target : CoreTerm}
    (h : BetaParallel (.succ number) target) :
    ∃ number', target = .succ number' ∧ BetaParallel number number' := by
  cases h with
  | refl => exact ⟨number, rfl, .refl number⟩
  | succ hnumber => exact ⟨_, rfl, hnumber⟩

theorem BetaParallel.refl_components {type value target : CoreTerm}
    (h : BetaParallel (.refl type value) target) :
    ∃ type' value', target = .refl type' value' ∧
      BetaParallel type type' ∧ BetaParallel value value' := by
  cases h with
  | refl => exact ⟨type, value, rfl, .refl type, .refl value⟩
  | reflTerm htype hvalue => exact ⟨_, _, rfl, htype, hvalue⟩

theorem BetaParallel.liftBy {source target : CoreTerm}
    (h : BetaParallel source target) (amount cutoff : Nat) :
    BetaParallel (_root_.MiniKernel.liftBy amount cutoff source)
      (_root_.MiniKernel.liftBy amount cutoff target) := by
  induction h generalizing amount cutoff with
  | refl term => exact .refl (_root_.MiniKernel.liftBy amount cutoff term)
  | natLitZero => simpa [_root_.MiniKernel.liftBy] using BetaParallel.natLitZero
  | natLitSucc number hnumber ih =>
      simpa [_root_.MiniKernel.liftBy] using
        BetaParallel.natLitSucc number (ih amount cutoff)
  | app hfn harg ihfn iharg =>
      simpa [_root_.MiniKernel.liftBy] using
        (BetaParallel.app (ihfn amount cutoff) (iharg amount cutoff))
  | lam hdomain hbody ihdomain ihbody =>
      simpa [_root_.MiniKernel.liftBy] using
        (BetaParallel.lam (ihdomain amount cutoff) (ihbody amount (cutoff + 1)))
  | beta hbody harg ihbody iharg =>
      simpa [_root_.MiniKernel.liftBy,
        _root_.MiniKernel.liftBy_substTop] using
        (BetaParallel.beta (ihbody amount (cutoff + 1))
          (iharg amount cutoff))
  | eq htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.liftBy] using
        (BetaParallel.eq (ihtype amount cutoff) (ihleft amount cutoff)
          (ihright amount cutoff))
  | sigma hdomain hcodomain ihdomain ihcodomain =>
      simpa [_root_.MiniKernel.liftBy] using
        (BetaParallel.sigma (ihdomain amount cutoff)
          (ihcodomain amount (cutoff + 1)))
  | pair htype hfirst hsecond ihtype ihfirst ihsecond =>
      simpa [_root_.MiniKernel.liftBy] using
        (BetaParallel.pair (ihtype amount cutoff) (ihfirst amount cutoff)
          (ihsecond amount cutoff))
  | sum hleft hright ihleft ihright =>
      simpa [_root_.MiniKernel.liftBy] using
        (BetaParallel.sum (ihleft amount cutoff) (ihright amount cutoff))
  | pi hdomain hcodomain ihdomain ihcodomain =>
      simpa [_root_.MiniKernel.liftBy] using
        (BetaParallel.pi (ihdomain amount cutoff)
          (ihcodomain amount (cutoff + 1)))
  | letE htype hvalue hbody ihtype ihvalue ihbody =>
      simpa [_root_.MiniKernel.liftBy] using
        (BetaParallel.letE (ihtype amount cutoff) (ihvalue amount cutoff)
          (ihbody amount (cutoff + 1)))
  | zeta htype hvalue hbody ihtype ihvalue ihbody =>
      simpa [_root_.MiniKernel.liftBy, _root_.MiniKernel.liftBy_substTop] using
        (BetaParallel.zeta (ihtype amount cutoff) (ihvalue amount cutoff)
          (ihbody amount (cutoff + 1)))
  | natRecZero hm hb hs ihm ihb ihs =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.natRecZero
        (ihm amount cutoff) (ihb amount cutoff) (ihs amount cutoff)
  | natRecSucc hm hb hs hn hr ihm ihb ihs ihn ihr =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.natRecSucc
        (ihm amount cutoff) (ihb amount cutoff) (ihs amount cutoff)
        (ihn amount cutoff) (ihr amount cutoff)
  | natRecNumeralZero hm hb hs ihm ihb ihs =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.natRecNumeralZero
        (ihm amount cutoff) (ihb amount cutoff) (ihs amount cutoff)
  | natRecNumeralSucc number hm hb hs hnumber hrecursive
      ihm ihb ihs ihnumber irecursive =>
      simpa [_root_.MiniKernel.liftBy] using
        BetaParallel.natRecNumeralSucc number (ihm amount cutoff)
          (ihb amount cutoff) (ihs amount cutoff) (ihnumber amount cutoff)
          (irecursive amount cutoff)
  | @natRec motive motive' base base' step step' target target'
      hm hb hs ht ihm ihb ihs iht =>
      simpa [_root_.MiniKernel.liftBy] using
        (BetaParallel.natRec (ihm amount cutoff) (ihb amount cutoff)
          (ihs amount cutoff) (iht amount cutoff))
  | succ hn ihn => simpa [_root_.MiniKernel.liftBy] using BetaParallel.succ (ihn amount cutoff)
  | reflTerm ht hv iht ihv =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.reflTerm
        (iht amount cutoff) (ihv amount cutoff)
  | eqRecRefl ht hl hm hp hv het hev iht ihl ihm ihp ihv ihet ihev =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.eqRecRefl
        (iht amount cutoff) (ihl amount cutoff) (ihm amount cutoff)
        (ihp amount cutoff) (ihv amount cutoff) (ihet amount cutoff)
        (ihev amount cutoff)
  | eqRec ht hl hm hp hv he iht ihl ihm ihp ihv ihe =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.eqRec
        (iht amount cutoff) (ihl amount cutoff) (ihm amount cutoff)
        (ihp amount cutoff) (ihv amount cutoff) (ihe amount cutoff)
  | emptyRec hm hp ihm ihp =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.emptyRec
        (ihm amount cutoff) (ihp amount cutoff)
  | unitRec hm hp hv ihm ihp ihv =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.unitRec
        (ihm amount cutoff) (ihp amount cutoff) (ihv amount cutoff)
  | unitRecStar hm hp ihm ihp =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.unitRecStar
        (ihm amount cutoff) (ihp amount cutoff)
  | fstPair ht hf hs iht ihf ihs =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.fstPair
        (iht amount cutoff) (ihf amount cutoff) (ihs amount cutoff)
  | fst hp ihp => simpa [_root_.MiniKernel.liftBy] using BetaParallel.fst (ihp amount cutoff)
  | sndPair ht hf hs iht ihf ihs =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.sndPair
        (iht amount cutoff) (ihf amount cutoff) (ihs amount cutoff)
  | snd hp ihp => simpa [_root_.MiniKernel.liftBy] using BetaParallel.snd (ihp amount cutoff)
  | inl ht hv iht ihv =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.inl
        (iht amount cutoff) (ihv amount cutoff)
  | inr ht hv iht ihv =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.inr
        (iht amount cutoff) (ihv amount cutoff)
  | sumRec hm hl hr ht ihm ihl ihr iht =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.sumRec
        (ihm amount cutoff) (ihl amount cutoff) (ihr amount cutoff)
        (iht amount cutoff)
  | sigmaRec hs hm hb ht ihs ihm ihb iht =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.sigmaRec
        (ihs amount cutoff) (ihm amount cutoff) (ihb amount cutoff) (iht amount cutoff)
  | sigmaRecPair hs hm hb hp ha hx ihs ihm ihb ihp iha ihx =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.sigmaRecPair
        (ihs amount cutoff) (ihm amount cutoff) (ihb amount cutoff)
        (ihp amount cutoff) (iha amount cutoff) (ihx amount cutoff)
  | sumRecInl hm hl hr ht hv ihm ihl ihr iht ihv =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.sumRecInl
        (ihm amount cutoff) (ihl amount cutoff) (ihr amount cutoff)
        (iht amount cutoff) (ihv amount cutoff)
  | sumRecInr hm hl hr ht hv ihm ihl ihr iht ihv =>
      simpa [_root_.MiniKernel.liftBy] using BetaParallel.sumRecInr
        (ihm amount cutoff) (ihl amount cutoff) (ihr amount cutoff)
        (iht amount cutoff) (ihv amount cutoff)

theorem BetaParallel.substAt_same {source target replacement : CoreTerm}
    (h : BetaParallel source target) (depth : Nat) :
    BetaParallel (_root_.MiniKernel.substAt replacement depth source)
      (_root_.MiniKernel.substAt replacement depth target) := by
  induction h generalizing replacement depth with
  | refl term => exact .refl (_root_.MiniKernel.substAt replacement depth term)
  | natLitZero => simpa [_root_.MiniKernel.substAt] using BetaParallel.natLitZero
  | natLitSucc number hnumber ih =>
      simpa [_root_.MiniKernel.substAt] using
        BetaParallel.natLitSucc number (ih (replacement := replacement) depth)
  | @app fn fn' arg arg' hfn harg ihfn iharg =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.app (ihfn (replacement := replacement) depth)
          (iharg (replacement := replacement) depth))
  | @lam domain domain' body body' hdomain hbody ihdomain ihbody =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.lam (ihdomain (replacement := replacement) depth)
          (ihbody (replacement := replacement) (depth + 1)))
  | @beta domain body body' arg arg' hbody harg ihbody iharg =>
      simp only [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop]
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement arg' depth 0 body'
      rw [Nat.add_zero] at hfusion
      rw [hfusion]
      exact .beta (ihbody (replacement := replacement) (depth + 1))
        (iharg (replacement := replacement) depth)
  | @eq type type' left left' right right' htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.eq (ihtype (replacement := replacement) depth)
          (ihleft (replacement := replacement) depth)
          (ihright (replacement := replacement) depth))
  | @sigma domain domain' codomain codomain' hdomain hcodomain ihdomain ihcodomain =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.sigma (ihdomain (replacement := replacement) depth)
          (ihcodomain (replacement := replacement) (depth + 1)))
  | @pair type type' first first' second second' htype hfirst hsecond
      ihtype ihfirst ihsecond =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.pair (ihtype (replacement := replacement) depth)
          (ihfirst (replacement := replacement) depth)
          (ihsecond (replacement := replacement) depth))
  | @sum left left' right right' hleft hright ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.sum (ihleft (replacement := replacement) depth)
          (ihright (replacement := replacement) depth))
  | @pi domain domain' codomain codomain' hdomain hcodomain ihdomain ihcodomain =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.pi (ihdomain (replacement := replacement) depth)
          (ihcodomain (replacement := replacement) (depth + 1)))
  | @letE type type' value value' body body' htype hvalue hbody
      ihtype ihvalue ihbody =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.letE (ihtype (replacement := replacement) depth)
          (ihvalue (replacement := replacement) depth)
          (ihbody (replacement := replacement) (depth + 1)))
  | @zeta type type' value value' body body' htype hvalue hbody
      ihtype ihvalue ihbody =>
      simp only [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop]
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement value' depth 0 body'
      rw [Nat.add_zero] at hfusion
      rw [hfusion]
      exact .zeta (ihtype (replacement := replacement) depth)
        (ihvalue (replacement := replacement) depth)
        (ihbody (replacement := replacement) (depth + 1))
  | natRecZero hm hb hs ihm ihb ihs =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.natRecZero
        (ihm (replacement := replacement) depth)
        (ihb (replacement := replacement) depth)
        (ihs (replacement := replacement) depth)
  | natRecSucc hm hb hs hn hr ihm ihb ihs ihn ihr =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.natRecSucc
        (ihm (replacement := replacement) depth)
        (ihb (replacement := replacement) depth)
        (ihs (replacement := replacement) depth)
        (ihn (replacement := replacement) depth)
        (ihr (replacement := replacement) depth)
  | natRecNumeralZero hm hb hs ihm ihb ihs =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.natRecNumeralZero
        (ihm (replacement := replacement) depth)
        (ihb (replacement := replacement) depth)
        (ihs (replacement := replacement) depth)
  | natRecNumeralSucc number hm hb hs hnumber hrecursive
      ihm ihb ihs ihnumber irecursive =>
      simpa [_root_.MiniKernel.substAt] using
        BetaParallel.natRecNumeralSucc number
          (ihm (replacement := replacement) depth)
          (ihb (replacement := replacement) depth)
          (ihs (replacement := replacement) depth)
          (ihnumber (replacement := replacement) depth)
          (irecursive (replacement := replacement) depth)
  | @natRec motive motive' base base' step step' target target'
      hm hb hs ht ihm ihb ihs iht =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.natRec (ihm (replacement := replacement) depth)
          (ihb (replacement := replacement) depth)
          (ihs (replacement := replacement) depth)
          (iht (replacement := replacement) depth))
  | succ hn ihn =>
      simpa [_root_.MiniKernel.substAt] using
        BetaParallel.succ (ihn (replacement := replacement) depth)
  | @reflTerm type type' value value' ht hv iht ihv =>
      simpa [_root_.MiniKernel.substAt] using
        BetaParallel.reflTerm (iht (replacement := replacement) depth)
          (ihv (replacement := replacement) depth)
  | eqRecRefl ht hl hm hp hv het hev iht ihl ihm ihp ihv ihet ihev =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.eqRecRefl
        (iht (replacement := replacement) depth) (ihl (replacement := replacement) depth)
        (ihm (replacement := replacement) depth) (ihp (replacement := replacement) depth)
        (ihv (replacement := replacement) depth) (ihet (replacement := replacement) depth)
        (ihev (replacement := replacement) depth)
  | @eqRec type type' left left' motive motive' proof proof' value value'
      equation equation' ht hl hm hp hv he iht ihl ihm ihp ihv ihe =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.eqRec
        (iht (replacement := replacement) depth) (ihl (replacement := replacement) depth)
        (ihm (replacement := replacement) depth) (ihp (replacement := replacement) depth)
        (ihv (replacement := replacement) depth) (ihe (replacement := replacement) depth)
  | @emptyRec motive motive' proof proof' hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.emptyRec
        (ihm (replacement := replacement) depth) (ihp (replacement := replacement) depth)
  | unitRec hm hp hv ihm ihp ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.unitRec
        (ihm (replacement := replacement) depth) (ihp (replacement := replacement) depth)
        (ihv (replacement := replacement) depth)
  | unitRecStar hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.unitRecStar
        (ihm (replacement := replacement) depth) (ihp (replacement := replacement) depth)
  | fstPair ht hf hs iht ihf ihs =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.fstPair
        (iht (replacement := replacement) depth)
        (ihf (replacement := replacement) depth)
        (ihs (replacement := replacement) depth)
  | fst hp ihp => simpa [_root_.MiniKernel.substAt] using BetaParallel.fst (ihp (replacement := replacement) depth)
  | sndPair ht hf hs iht ihf ihs =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sndPair
        (iht (replacement := replacement) depth)
        (ihf (replacement := replacement) depth)
        (ihs (replacement := replacement) depth)
  | snd hp ihp => simpa [_root_.MiniKernel.substAt] using BetaParallel.snd (ihp (replacement := replacement) depth)
  | inl ht hv iht ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.inl (iht (replacement := replacement) depth) (ihv (replacement := replacement) depth)
  | inr ht hv iht ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.inr (iht (replacement := replacement) depth) (ihv (replacement := replacement) depth)
  | sumRec hm hl hr ht ihm ihl ihr iht =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sumRec (ihm (replacement := replacement) depth)
        (ihl (replacement := replacement) depth) (ihr (replacement := replacement) depth) (iht (replacement := replacement) depth)
  | sigmaRec hs hm hb ht ihs ihm ihb iht =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sigmaRec
        (ihs (replacement := replacement) depth) (ihm (replacement := replacement) depth)
        (ihb (replacement := replacement) depth) (iht (replacement := replacement) depth)
  | sigmaRecPair hs hm hb hp ha hx ihs ihm ihb ihp iha ihx =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sigmaRecPair
        (ihs (replacement := replacement) depth) (ihm (replacement := replacement) depth)
        (ihb (replacement := replacement) depth) (ihp (replacement := replacement) depth)
        (iha (replacement := replacement) depth) (ihx (replacement := replacement) depth)
  | sumRecInl hm hl hr ht hv ihm ihl ihr iht ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sumRecInl
        (ihm (replacement := replacement) depth) (ihl (replacement := replacement) depth)
        (ihr (replacement := replacement) depth) (iht (replacement := replacement) depth)
        (ihv (replacement := replacement) depth)
  | sumRecInr hm hl hr ht hv ihm ihl ihr iht ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sumRecInr
        (ihm (replacement := replacement) depth) (ihl (replacement := replacement) depth)
        (ihr (replacement := replacement) depth) (iht (replacement := replacement) depth)
        (ihv (replacement := replacement) depth)

theorem BetaParallel.substAt_related {source target replacement replacement' : CoreTerm}
    (h : BetaParallel source target) (hreplacement : BetaParallel replacement replacement') (depth : Nat) :
    BetaParallel (_root_.MiniKernel.substAt replacement depth source)
      (_root_.MiniKernel.substAt replacement' depth target) := by
  induction h generalizing replacement replacement' depth with
  | refl term =>
      induction term generalizing depth with
      | sort _ | const _ | natTy | zero | natLit _ | empty | unit | star =>
          exact .refl _
      | var index =>
          by_cases hlt : index < depth
          · simp [_root_.MiniKernel.substAt, hlt]
            exact .refl _
          · by_cases heq : index = depth
            · subst index
              simp [_root_.MiniKernel.substAt, hlt]
              exact BetaParallel.liftBy hreplacement depth 0
            · have hgt : depth < index := by omega
              simp [_root_.MiniKernel.substAt, hlt, heq, hgt]
              exact .refl _
      | app f a ihf iha =>
          exact .app (ihf depth) (iha depth)
      | lam a b iha ihb => exact .lam (iha depth) (ihb (depth + 1))
      | pi a b iha ihb => exact .pi (iha depth) (ihb (depth + 1))
      | letE a v b iha ihv ihb => exact .letE (iha depth) (ihv depth) (ihb (depth + 1))
      | sigma a b iha ihb => exact .sigma (iha depth) (ihb (depth + 1))
      | sigmaRec s m c p ihs ihm ihc ihp =>
          exact .sigmaRec (ihs depth) (ihm depth) (ihc depth) (ihp depth)
      | succ n ih => exact .succ (ih depth)
      | natRec m z st n ihm ihz ihst ihn => exact .natRec (ihm depth) (ihz depth) (ihst depth) (ihn depth)
      | eq a x y iha ihx ihy => exact .eq (iha depth) (ihx depth) (ihy depth)
      | refl a x iha ihx => exact .reflTerm (iha depth) (ihx depth)
      | eqRec a l m h x e iha ihl ihm ihh ihx ihe => exact .eqRec (iha depth) (ihl depth) (ihm depth) (ihh depth) (ihx depth) (ihe depth)
      | emptyRec m h ihm ihh => exact .emptyRec (ihm depth) (ihh depth)
      | unitRec m h u ihm ihh ihu => exact .unitRec (ihm depth) (ihh depth) (ihu depth)
      | pair ty x y ity ix iy => exact .pair (ity depth) (ix depth) (iy depth)
      | fst x ih => exact .fst (ih depth)
      | snd x ih => exact .snd (ih depth)
      | sum x y ix iy => exact .sum (ix depth) (iy depth)
      | inl ty x ity ix => exact .inl (ity depth) (ix depth)
      | inr ty x ity ix => exact .inr (ity depth) (ix depth)
      | sumRec m l r x im il ir ix => exact .sumRec (im depth) (il depth) (ir depth) (ix depth)
  | natLitZero => simpa [_root_.MiniKernel.substAt] using BetaParallel.natLitZero
  | natLitSucc number hnumber ih =>
      simpa [_root_.MiniKernel.substAt] using
        BetaParallel.natLitSucc number (ih hreplacement depth)
  | @app fn fn' arg arg' hfn harg ihfn iharg =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.app (ihfn (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (iharg (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth))
  | @lam domain domain' body body' hdomain hbody ihdomain ihbody =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.lam (ihdomain (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihbody hreplacement (depth + 1)))
  | @beta domain body body' arg arg' hbody harg ihbody iharg =>
      change BetaParallel
        (.app (.lam (_root_.MiniKernel.substAt replacement depth domain)
          (_root_.MiniKernel.substAt replacement (depth + 1) body))
          (_root_.MiniKernel.substAt replacement depth arg))
        (_root_.MiniKernel.substAt replacement' depth
          (_root_.MiniKernel.substTop arg' body'))
      have hcontract : _root_.MiniKernel.substAt replacement' depth
          (_root_.MiniKernel.substTop arg' body') =
          _root_.MiniKernel.substTop (_root_.MiniKernel.substAt replacement' depth arg')
            (_root_.MiniKernel.substAt replacement' (depth + 1) body') := by
        simpa [_root_.MiniKernel.substTop, Nat.add_assoc] using
          (_root_.MiniKernel.substAt_substAt_fusion replacement' arg' depth 0 body')
      rw [hcontract]
      exact .beta (ihbody hreplacement (depth + 1)) (iharg hreplacement depth)
  | @eq type type' left left' right right' htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.eq (ihtype (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihleft (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihright (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth))
  | @sigma domain domain' codomain codomain' hdomain hcodomain ihdomain ihcodomain =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.sigma (ihdomain (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihcodomain hreplacement (depth + 1)))
  | @pair type type' first first' second second' htype hfirst hsecond
      ihtype ihfirst ihsecond =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.pair (ihtype (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihfirst (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihsecond (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth))
  | @sum left left' right right' hleft hright ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.sum (ihleft (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihright (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth))
  | @pi domain domain' codomain codomain' hdomain hcodomain ihdomain ihcodomain =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.pi (ihdomain (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihcodomain hreplacement (depth + 1)))
  | @letE type type' value value' body body' htype hvalue hbody
      ihtype ihvalue ihbody =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.letE (ihtype (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihvalue (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihbody hreplacement (depth + 1)))
  | @zeta type type' value value' body body' htype hvalue hbody
      ihtype ihvalue ihbody =>
      change BetaParallel
        (.letE (_root_.MiniKernel.substAt replacement depth type)
          (_root_.MiniKernel.substAt replacement depth value)
          (_root_.MiniKernel.substAt replacement (depth + 1) body))
        (_root_.MiniKernel.substAt replacement' depth
          (_root_.MiniKernel.substTop value' body'))
      have hcontract : _root_.MiniKernel.substAt replacement' depth
          (_root_.MiniKernel.substTop value' body') =
          _root_.MiniKernel.substTop (_root_.MiniKernel.substAt replacement' depth value')
            (_root_.MiniKernel.substAt replacement' (depth + 1) body') := by
        simpa [_root_.MiniKernel.substTop, Nat.add_assoc] using
          (_root_.MiniKernel.substAt_substAt_fusion replacement' value' depth 0 body')
      rw [hcontract]
      exact .zeta (ihtype hreplacement depth) (ihvalue hreplacement depth)
        (ihbody hreplacement (depth + 1))
  | natRecZero hm hb hs ihm ihb ihs =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.natRecZero
        (ihm hreplacement depth) (ihb hreplacement depth) (ihs hreplacement depth)
  | natRecSucc hm hb hs hn hr ihm ihb ihs ihn ihr =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.natRecSucc
        (ihm hreplacement depth) (ihb hreplacement depth) (ihs hreplacement depth)
        (ihn hreplacement depth) (ihr hreplacement depth)
  | natRecNumeralZero hm hb hs ihm ihb ihs =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.natRecNumeralZero
        (ihm hreplacement depth) (ihb hreplacement depth) (ihs hreplacement depth)
  | natRecNumeralSucc number hm hb hs hnumber hrecursive
      ihm ihb ihs ihnumber irecursive =>
      simpa [_root_.MiniKernel.substAt] using
        BetaParallel.natRecNumeralSucc number
          (ihm hreplacement depth) (ihb hreplacement depth)
          (ihs hreplacement depth) (ihnumber hreplacement depth)
          (irecursive hreplacement depth)
  | @natRec motive motive' base base' step step' target target'
      hm hb hs ht ihm ihb ihs iht =>
      simpa [_root_.MiniKernel.substAt] using
        (BetaParallel.natRec (ihm (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihb (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihs (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (iht (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth))
  | succ hn ihn =>
      simpa [_root_.MiniKernel.substAt] using
        BetaParallel.succ (ihn (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
  | @reflTerm type type' value value' ht hv iht ihv =>
      simpa [_root_.MiniKernel.substAt] using
        BetaParallel.reflTerm (iht (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
          (ihv (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
  | eqRecRefl ht hl hm hp hv het hev iht ihl ihm ihp ihv ihet ihev =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.eqRecRefl
        (iht hreplacement depth) (ihl hreplacement depth) (ihm hreplacement depth)
        (ihp hreplacement depth) (ihv hreplacement depth)
        (ihet hreplacement depth) (ihev hreplacement depth)
  | @eqRec type type' left left' motive motive' proof proof' value value'
      equation equation' ht hl hm hp hv he iht ihl ihm ihp ihv ihe =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.eqRec
        (iht (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (ihl (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
        (ihm (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (ihp (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
        (ihv (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (ihe (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
  | @emptyRec motive motive' proof proof' hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.emptyRec
        (ihm (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (ihp (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
  | unitRec hm hp hv ihm ihp ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.unitRec
        (ihm (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (ihp (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
        (ihv (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
  | unitRecStar hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.unitRecStar
        (ihm (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (ihp (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
  | fstPair ht hf hs iht ihf ihs =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.fstPair
        (iht hreplacement depth) (ihf hreplacement depth) (ihs hreplacement depth)
  | fst hp ihp =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.fst (ihp hreplacement depth)
  | sndPair ht hf hs iht ihf ihs =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sndPair
        (iht hreplacement depth) (ihf hreplacement depth) (ihs hreplacement depth)
  | snd hp ihp =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.snd (ihp hreplacement depth)
  | inl ht hv iht ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.inl (iht (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (ihv (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
  | inr ht hv iht ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.inr (iht (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (ihv (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
  | sumRec hm hl hr ht ihm ihl ihr iht =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sumRec (ihm (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
        (ihl (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (ihr (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth) (iht (replacement := replacement) (replacement' := replacement') (hreplacement := hreplacement) depth)
  | sigmaRec hs hm hb ht ihs ihm ihb iht =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sigmaRec
        (ihs hreplacement depth) (ihm hreplacement depth)
        (ihb hreplacement depth) (iht hreplacement depth)
  | sigmaRecPair hs hm hb hp ha hx ihs ihm ihb ihp iha ihx =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sigmaRecPair
        (ihs hreplacement depth) (ihm hreplacement depth) (ihb hreplacement depth)
        (ihp hreplacement depth) (iha hreplacement depth) (ihx hreplacement depth)
  | sumRecInl hm hl hr ht hv ihm ihl ihr iht ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sumRecInl
        (ihm hreplacement depth) (ihl hreplacement depth) (ihr hreplacement depth)
        (iht hreplacement depth) (ihv hreplacement depth)
  | sumRecInr hm hl hr ht hv ihm ihl ihr iht ihv =>
      simpa [_root_.MiniKernel.substAt] using BetaParallel.sumRecInr
        (ihm hreplacement depth) (ihl hreplacement depth) (ihr hreplacement depth)
        (iht hreplacement depth) (ihv hreplacement depth)
theorem BetaParallel.lam_components {domain body target : CoreTerm}
    (h : BetaParallel (.lam domain body) target) :
    ∃ domain' body', target = .lam domain' body' ∧ BetaParallel body body' := by
  cases h with
  | refl => exact ⟨domain, body, rfl, .refl body⟩
  | lam hdomain hbody => exact ⟨_, _, rfl, hbody⟩

theorem BetaParallel.lam_body_step {domain body domain' body' : CoreTerm}
    (h : BetaParallel (.lam domain body) (.lam domain' body')) :
    BetaParallel body body' := by
  cases h with
  | refl => exact .refl body
  | lam _ hbody => exact hbody

theorem BetaParallel.triangle_app_lambda {domain body arg targetFn targetArg : CoreTerm}
    (hfn : BetaParallel (.lam domain body) targetFn)
    (ihfn : BetaParallel targetFn (.lam (development domain) (development body)))
    (iharg : BetaParallel targetArg (development arg)) :
    BetaParallel (.app targetFn targetArg)
      (_root_.MiniKernel.substTop (development arg) (development body)) := by
  obtain ⟨domain', body', rfl, _⟩ := lam_components hfn
  exact .beta (lam_body_step ihfn) iharg

theorem BetaParallel.triangle_app_nonLam {fn fn' arg arg' : CoreTerm}
    (hnot : ¬ ∃ domain body, fn = .lam domain body)
    (ihfn : BetaParallel fn' (development fn))
    (iharg : BetaParallel arg' (development arg)) :
    BetaParallel (.app fn' arg') (development (.app fn arg)) := by
  have hdev : development (.app fn arg) =
      .app (development fn) (development arg) := by
    cases fn <;> simp_all [development]
  rw [hdev]
  exact .app ihfn iharg

theorem BetaParallel.triangle_natRecNumeral
    {motive motive' base base' step step' : CoreTerm} (number : Nat)
    (target' : CoreTerm)
    (hm : BetaParallel motive motive') (hb : BetaParallel base base')
    (hs : BetaParallel step step') (ht : BetaParallel (.natLit number) target')
    (ihm : BetaParallel motive' (development motive))
    (ihb : BetaParallel base' (development base))
    (ihs : BetaParallel step' (development step))
    (iht : BetaParallel target' (development (.natLit number))) :
    BetaParallel (.natRec motive' base' step' target')
      (development (.natRec motive base step (.natLit number))) := by
  induction number generalizing target' with
  | zero =>
      cases ht with
      | refl _ =>
          simp only [development]
          exact .natRecNumeralZero (.refl motive') ihb (.refl step')
      | natLitZero =>
          simp only [development]
          exact .natRecZero (.refl motive') ihb (.refl step')
  | succ number ih =>
      cases ht with
      | refl _ =>
          let targetNum : CoreTerm := .natLit number
          have htargetDev : BetaParallel targetNum (development targetNum) :=
            development_reachable targetNum
          have irecursive := ih targetNum (.refl targetNum) htargetDev
          simp only [development]
          exact .natRecNumeralSucc number (.refl motive') (.refl base') ihs
            htargetDev irecursive
      | natLitSucc _ hnumber =>
          obtain ⟨number', hnumberDevEq, hnumberDev⟩ :=
            BetaParallel.succ_components iht
          simp only [development] at hnumberDevEq
          injection hnumberDevEq with hnumberDevEq'
          subst number'
          have irecursive := ih _ hnumber hnumberDev
          simp only [development]
          exact .natRecSucc (.refl motive') (.refl base') ihs hnumberDev irecursive

set_option linter.defProp false in
def BetaParallel.triangle_natRec
    {motive motive' base base' step step' target' : CoreTerm} (target : CoreTerm)
    (hm : BetaParallel motive motive') (hb : BetaParallel base base')
    (hs : BetaParallel step step') (ht : BetaParallel target target')
    (ihm : BetaParallel motive' (development motive))
    (ihb : BetaParallel base' (development base))
    (ihs : BetaParallel step' (development step))
    (iht : BetaParallel target' (development target)) :
    BetaParallel (.natRec motive' base' step' target')
      (development (.natRec motive base step target)) :=
  match target with
  | .zero => by
      cases ht with
      | refl _ =>
          simp only [development]
          exact .natRecZero (.refl motive') ihb (.refl step')
  | .succ number => by
      obtain ⟨number', htarget, hnumber⟩ := BetaParallel.succ_components ht
      cases htarget
      obtain ⟨number'', hnumberDevEq, hnumberDev⟩ :=
        BetaParallel.succ_components iht
      simp only [development] at hnumberDevEq
      injection hnumberDevEq with hnumberDevEq'
      subst number''
      have irecursive := triangle_natRec number hm hb hs hnumber
        ihm ihb ihs hnumberDev
      simp only [development]
      exact .natRecSucc (.refl motive') (.refl base') ihs hnumberDev irecursive
  | .natLit number => by
      exact triangle_natRecNumeral number target' hm hb hs ht ihm ihb ihs iht
  | .sort _ | .var _ | .const _ | .app _ _ | .lam _ _ | .pi _ _ |
      .letE _ _ _ | .sigma _ _ | .natTy | .natRec _ _ _ _ |
      .eq _ _ _ | .refl _ _ | .eqRec _ _ _ _ _ _ | .empty |
      .emptyRec _ _ | .unit | .star | .unitRec _ _ _ | .pair _ _ _ |
      .sigmaRec _ _ _ _ | .fst _ | .snd _ | .sum _ _ | .inl _ _ |
      .inr _ _ | .sumRec _ _ _ _ => by
      simp only [development] at iht ⊢
      exact .natRec ihm ihb ihs iht

theorem BetaParallel.triangle {source target : CoreTerm}
    (h : BetaParallel source target) :
    BetaParallel target (development source) := by
  induction h with
  | refl term => exact development_reachable term
  | natLitZero => simp only [development]; exact .refl .zero
  | natLitSucc number hnumber ihnumber =>
      simp only [development]
      exact .succ ihnumber
  | @app fn fn' arg arg' hfn harg ihfn iharg =>
      by_cases hlam : ∃ domain body, fn = .lam domain body
      · obtain ⟨domain, body, rfl⟩ := hlam
        simp only [development] at ihfn
        simp only [development]
        exact triangle_app_lambda hfn ihfn iharg
      · exact triangle_app_nonLam hlam ihfn iharg
  | lam hdomain hbody ihdomain ihbody =>
      simpa only [development] using .lam ihdomain ihbody
  | beta hbody harg ihbody iharg =>
      simp only [development]
      exact BetaParallel.substAt_related ihbody iharg 0
  | eq ht hl hr iht ihl ihr =>
      simpa only [development] using .eq iht ihl ihr
  | sigma hd hc ihd ihc =>
      simpa only [development] using .sigma ihd ihc
  | pair ht hf hs iht ihf ihs =>
      simpa only [development] using .pair iht ihf ihs
  | sum hl hr ihl ihr => simpa only [development] using .sum ihl ihr
  | pi hd hc ihd ihc => simpa only [development] using .pi ihd ihc
  | letE ht hv hb iht ihv ihb =>
      simpa only [development] using .zeta iht ihv ihb
  | zeta ht hv hb iht ihv ihb =>
      simp only [development]
      exact BetaParallel.substAt_related ihb ihv 0
  | natRecZero hm hb hs ihm ihb ihs =>
      simp only [development]
      exact ihb
  | natRecSucc hm hb hs hn hr ihm ihb ihs ihn ihr =>
      simp only [development]
      exact .app (.app ihs ihn) ihr
  | natRecNumeralZero hm hb hs ihm ihb ihs =>
      simp only [development]
      exact ihb
  | natRecNumeralSucc number hm hb hs hnumber hrecursive
      ihm ihb ihs ihnumber irecursive =>
      simp only [development]
      exact .app (.app ihs ihnumber) irecursive
  | @natRec motive motive' base base' step step' target target'
      hm hb hs ht ihm ihb ihs iht =>
      exact triangle_natRec target hm hb hs ht ihm ihb ihs iht
  | succ hn ihn => simpa only [development] using .succ ihn
  | reflTerm ht hv iht ihv => simpa only [development] using .reflTerm iht ihv
  | eqRecRefl ht hl hm hp hv het hev iht ihl ihm ihp ihv ihet ihev =>
      simp only [development]
      exact ihp
  | @eqRec type type' left left' motive motive' proof proof' value value'
      equation equation' ht hl hm hp hv he iht ihl ihm ihp ihv ihe =>
      by_cases hrefl : ∃ equationType equationValue,
          equation = .refl equationType equationValue
      · obtain ⟨equationType, equationValue, rfl⟩ := hrefl
        obtain ⟨equationType', equationValue', rfl, _, _⟩ :=
          BetaParallel.refl_components he
        obtain ⟨equationType'', equationValue'', hdev, hetype, hevalue⟩ :=
          BetaParallel.refl_components ihe
        simp only [development] at hdev
        cases hdev
        simp only [development]
        exact .eqRecRefl iht ihl ihm ihp ihv hetype hevalue
      · have hdev : development (.eqRec type left motive proof value equation) =
            .eqRec (development type) (development left) (development motive)
              (development proof) (development value) (development equation) := by
          cases equation <;> simp_all [development]
        rw [hdev]
        exact .eqRec iht ihl ihm ihp ihv ihe
  | emptyRec hm hp ihm ihp =>
      simpa only [development] using .emptyRec ihm ihp
  | @unitRec motive motive' proof proof' value value' hm hp hv ihm ihp ihv =>
      by_cases hvalue : value = .star
      · subst value
        cases hv with
        | refl =>
            simp only [development]
            exact .unitRecStar ihm ihp
      · simp [development, hvalue] at ihv ⊢
        exact .unitRec ihm ihp ihv
  | unitRecStar hm hp ihm ihp =>
      simp only [development]
      exact ihp
  | fstPair ht hf hs iht ihf ihs =>
      simpa only [development] using ihf
  | @fst pair pair' hp ihp =>
      by_cases hpair : ∃ type first second, pair = .pair type first second
      · obtain ⟨type, first, second, rfl⟩ := hpair
        obtain ⟨type', first', second', rfl, _, _, _⟩ :=
          BetaParallel.pair_components hp
        obtain ⟨type'', first'', second'', hdev, htype, hfirst, hsecond⟩ :=
          BetaParallel.pair_components ihp
        simp only [development] at hdev
        cases hdev
        simp only [development]
        exact .fstPair htype hfirst hsecond
      · have hdev : development (.fst pair) = .fst (development pair) := by
          cases pair <;> simp_all [development]
        rw [hdev]
        exact .fst ihp
  | sndPair ht hf hs iht ihf ihs =>
      simpa only [development] using ihs
  | @snd pair pair' hp ihp =>
      by_cases hpair : ∃ type first second, pair = .pair type first second
      · obtain ⟨type, first, second, rfl⟩ := hpair
        obtain ⟨type', first', second', rfl, _, _, _⟩ :=
          BetaParallel.pair_components hp
        obtain ⟨type'', first'', second'', hdev, htype, hfirst, hsecond⟩ :=
          BetaParallel.pair_components ihp
        simp only [development] at hdev
        cases hdev
        simp only [development]
        exact .sndPair htype hfirst hsecond
      · have hdev : development (.snd pair) = .snd (development pair) := by
          cases pair <;> simp_all [development]
        rw [hdev]
        exact .snd ihp
  | inl ht hv iht ihv => simpa only [development] using .inl iht ihv
  | inr ht hv iht ihv => simpa only [development] using .inr iht ihv
  | sumRecInl hm hl hr ht hv ihm ihl ihr iht ihv =>
      simp only [development]
      exact .app ihl ihv
  | sumRecInr hm hl hr ht hv ihm ihl ihr iht ihv =>
      simp only [development]
      exact .app ihr ihv
  | @sumRec motive motive' left left' right right' target target'
      hm hl hr ht ihm ihl ihr iht =>
      by_cases hinl : ∃ type value, target = .inl type value
      · obtain ⟨type, value, rfl⟩ := hinl
        obtain ⟨type', value', rfl, _, _⟩ := BetaParallel.inl_components ht
        obtain ⟨type'', value'', hdev, htype, hvalue⟩ :=
          BetaParallel.inl_components iht
        simp only [development] at hdev
        cases hdev
        simp only [development]
        exact .sumRecInl ihm ihl ihr htype hvalue
      · by_cases hinr : ∃ type value, target = .inr type value
        · obtain ⟨type, value, rfl⟩ := hinr
          obtain ⟨type', value', rfl, _, _⟩ := BetaParallel.inr_components ht
          obtain ⟨type'', value'', hdev, htype, hvalue⟩ :=
            BetaParallel.inr_components iht
          simp only [development] at hdev
          cases hdev
          simp only [development]
          exact .sumRecInr ihm ihl ihr htype hvalue
        · have hdev : development (.sumRec motive left right target) =
              .sumRec (development motive) (development left)
                (development right) (development target) := by
            cases target <;> simp_all [development]
          rw [hdev]
          exact .sumRec ihm ihl ihr iht
  | @sigmaRec sigmaTy sigmaTy' motive motive' branch branch' target target'
      hs hm hb ht ihs ihm ihb iht =>
      by_cases hpair : ∃ pairTy first second, target = .pair pairTy first second
      · obtain ⟨pairTy, first, second, rfl⟩ := hpair
        obtain ⟨pairTy', first', second', rfl, hpairTy, hfirst, hsecond⟩ :=
          BetaParallel.pair_components ht
        obtain ⟨pairTy'', first'', second'', hdev, hpairTyDev, hfirstDev, hsecondDev⟩ :=
          BetaParallel.pair_components iht
        simp only [development] at hdev
        cases hdev
        simp only [development]
        exact .sigmaRecPair ihs ihm ihb hpairTyDev hfirstDev hsecondDev
      · have hdev : development (.sigmaRec sigmaTy motive branch target) =
            .sigmaRec (development sigmaTy) (development motive)
              (development branch) (development target) := by
          cases target <;> simp_all [development]
        rw [hdev]
        exact .sigmaRec ihs ihm ihb iht
  | sigmaRecPair hs hm hb hp ha hx ihs ihm ihb ihp iha ihx =>
      simp only [development]
      exact .app (.app ihb iha) ihx


theorem BetaParallel.diamond {source left right : CoreTerm}
    (hleft : BetaParallel source left) (hright : BetaParallel source right) :
    ∃ common, BetaParallel left common ∧ BetaParallel right common := by
  exact ⟨development source, triangle hleft, triangle hright⟩

/- One compatible reduction from a Pi term must reduce one of its two
   components. Root computation cannot erase a Pi constructor. -/
theorem CompatibleStep.pi_components {domain codomain target : CoreTerm}
    (h : CompatibleStep (.pi domain codomain) target) :
    (∃ domain', target = .pi domain' codomain ∧ CompatibleStep domain domain') ∨
      (∃ codomain', target = .pi domain codomain' ∧ CompatibleStep codomain codomain') := by
  cases h with
  | head hstep => cases hstep
  | piDomain hdomain => exact Or.inl ⟨_, rfl, hdomain⟩
  | piCodomain hcodomain => exact Or.inr ⟨_, rfl, hcodomain⟩

theorem CompatibleStep.lam_components {domain body target : CoreTerm}
    (h : CompatibleStep (.lam domain body) target) :
    (∃ domain', target = .lam domain' body ∧ CompatibleStep domain domain') ∨
      (∃ body', target = .lam domain body' ∧ CompatibleStep body body') := by
  cases h with
  | head hstep => cases hstep
  | lamDomain hdomain => exact Or.inl ⟨_, rfl, hdomain⟩
  | lamBody hbody => exact Or.inr ⟨_, rfl, hbody⟩

theorem CompatibleStep.sigma_components {domain codomain target : CoreTerm}
    (h : CompatibleStep (.sigma domain codomain) target) :
    (∃ domain', target = .sigma domain' codomain ∧ CompatibleStep domain domain') ∨
      (∃ codomain', target = .sigma domain codomain' ∧ CompatibleStep codomain codomain') := by
  cases h with
  | head hstep => cases hstep
  | sigmaDomain hdomain => exact Or.inl ⟨_, rfl, hdomain⟩
  | sigmaCodomain hcodomain => exact Or.inr ⟨_, rfl, hcodomain⟩

theorem CompatibleStep.sum_components {left right target : CoreTerm}
    (h : CompatibleStep (.sum left right) target) :
    (∃ left', target = .sum left' right ∧ CompatibleStep left left') ∨
      (∃ right', target = .sum left right' ∧ CompatibleStep right right') := by
  cases h with
  | head hstep => cases hstep
  | sumLeft hleft => exact Or.inl ⟨_, rfl, hleft⟩
  | sumRight hright => exact Or.inr ⟨_, rfl, hright⟩

theorem CompatibleStep.eq_components {type left right target : CoreTerm}
    (h : CompatibleStep (.eq type left right) target) :
    (∃ type', target = .eq type' left right ∧ CompatibleStep type type') ∨
      (∃ left', target = .eq type left' right ∧ CompatibleStep left left') ∨
      (∃ right', target = .eq type left right' ∧ CompatibleStep right right') := by
  cases h with
  | head hstep => cases hstep
  | eqType htype => exact Or.inl ⟨_, rfl, htype⟩
  | eqLeft hleft => exact Or.inr (Or.inl ⟨_, rfl, hleft⟩)
  | eqRight hright => exact Or.inr (Or.inr ⟨_, rfl, hright⟩)

theorem CompatibleStep.pair_components {type first second target : CoreTerm}
    (h : CompatibleStep (.pair type first second) target) :
    (∃ type', target = .pair type' first second ∧ CompatibleStep type type') ∨
      (∃ first', target = .pair type first' second ∧ CompatibleStep first first') ∨
      (∃ second', target = .pair type first second' ∧ CompatibleStep second second') := by
  cases h with
  | head hstep => cases hstep
  | pairType htype => exact Or.inl ⟨_, rfl, htype⟩
  | pairFirst hfirst => exact Or.inr (Or.inl ⟨_, rfl, hfirst⟩)
  | pairSecond hsecond => exact Or.inr (Or.inr ⟨_, rfl, hsecond⟩)

theorem CompatibleStep.refl_components {type value target : CoreTerm}
    (h : CompatibleStep (.refl type value) target) :
    (∃ type', target = .refl type' value ∧ CompatibleStep type type') ∨
      (∃ value', target = .refl type value' ∧ CompatibleStep value value') := by
  cases h with
  | head hstep => cases hstep
  | reflType htype => exact Or.inl ⟨_, rfl, htype⟩
  | reflValue hvalue => exact Or.inr ⟨_, rfl, hvalue⟩

theorem CompatibleStep.inl_components {type value target : CoreTerm}
    (h : CompatibleStep (.inl type value) target) :
    (∃ type', target = .inl type' value ∧ CompatibleStep type type') ∨
      (∃ value', target = .inl type value' ∧ CompatibleStep value value') := by
  cases h with
  | head hstep => cases hstep
  | inlType htype => exact Or.inl ⟨_, rfl, htype⟩
  | inlValue hvalue => exact Or.inr ⟨_, rfl, hvalue⟩

theorem CompatibleStep.inr_components {type value target : CoreTerm}
    (h : CompatibleStep (.inr type value) target) :
    (∃ type', target = .inr type' value ∧ CompatibleStep type type') ∨
      (∃ value', target = .inr type value' ∧ CompatibleStep value value') := by
  cases h with
  | head hstep => cases hstep
  | inrType htype => exact Or.inl ⟨_, rfl, htype⟩
  | inrValue hvalue => exact Or.inr ⟨_, rfl, hvalue⟩

theorem CompatibleStep.emptyRec_components {motive proof target : CoreTerm}
    (h : CompatibleStep (.emptyRec motive proof) target) :
    (∃ motive', target = .emptyRec motive' proof ∧ CompatibleStep motive motive') ∨
      (∃ proof', target = .emptyRec motive proof' ∧ CompatibleStep proof proof') := by
  cases h with
  | head hstep =>
      cases hstep with
      | emptyRecProof hproof => exact Or.inr ⟨_, rfl, .head hproof⟩
  | emptyRecMotive hmotive => exact Or.inl ⟨_, rfl, hmotive⟩
  | emptyRecProof hproof => exact Or.inr ⟨_, rfl, hproof⟩

theorem CompatibleStep.unitRec_components_of_ne_star
    {motive proof value target : CoreTerm} (hvalue : value ≠ .star)
    (h : CompatibleStep (.unitRec motive proof value) target) :
    (∃ motive', target = .unitRec motive' proof value ∧ CompatibleStep motive motive') ∨
      (∃ proof', target = .unitRec motive proof' value ∧ CompatibleStep proof proof') ∨
      (∃ value', target = .unitRec motive proof value' ∧ CompatibleStep value value') := by
  cases h with
  | head hstep =>
      cases hstep with
      | unitRecTarget htarget => exact Or.inr (Or.inr ⟨_, rfl, .head htarget⟩)
      | unitRecStar => exact False.elim (hvalue rfl)
  | unitRecMotive hmotive => exact Or.inl ⟨_, rfl, hmotive⟩
  | unitRecProof hproof => exact Or.inr (Or.inl ⟨_, rfl, hproof⟩)
  | unitRecValue hvalueStep => exact Or.inr (Or.inr ⟨_, rfl, hvalueStep⟩)

theorem CompatibleStep.let_components
    {type value body target : CoreTerm}
    (h : CompatibleStep (.letE type value body) target) :
    (∃ type', target = .letE type' value body ∧ CompatibleStep type type') ∨
      (∃ value', target = .letE type value' body ∧ CompatibleStep value value') ∨
      (∃ body', target = .letE type value body' ∧ CompatibleStep body body') ∨
      target = _root_.MiniKernel.substTop value body := by
  cases h with
  | head hstep =>
      cases hstep with
      | letE => exact Or.inr (Or.inr (Or.inr rfl))
  | letType htype => exact Or.inl ⟨_, rfl, htype⟩
  | letValue hvalue => exact Or.inr (Or.inl ⟨_, rfl, hvalue⟩)
  | letBody hbody => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hbody⟩))

theorem CompatibleStep.app_components_of_no_lambda
    {fn arg target : CoreTerm}
    (hnoLambda : ∀ domain body, fn ≠ .lam domain body)
    (h : CompatibleStep (.app fn arg) target) :
    (∃ fn', target = .app fn' arg ∧ CompatibleStep fn fn') ∨
      (∃ arg', target = .app fn arg' ∧ CompatibleStep arg arg') := by
  cases h with
  | head hstep =>
      cases hstep with
      | appFunction hfn => exact Or.inl ⟨_, rfl, .head hfn⟩
      | beta domain body => exact False.elim (hnoLambda domain body rfl)
  | appFunction hfn => exact Or.inl ⟨_, rfl, hfn⟩
  | appArgument harg => exact Or.inr ⟨_, rfl, harg⟩

theorem CompatibleStep.app_lambda_components
    {domain body arg target : CoreTerm}
    (h : CompatibleStep (.app (.lam domain body) arg) target) :
    (∃ domain', target = .app (.lam domain' body) arg ∧ CompatibleStep domain domain') ∨
      (∃ body', target = .app (.lam domain body') arg ∧ CompatibleStep body body') ∨
      (∃ arg', target = .app (.lam domain body) arg' ∧ CompatibleStep arg arg') ∨
      target = _root_.MiniKernel.substTop arg body := by
  cases h with
  | head hstep =>
      cases hstep with
      | appFunction hfn => cases hfn
      | beta => exact Or.inr (Or.inr (Or.inr rfl))
  | appFunction hfn =>
      rcases CompatibleStep.lam_components hfn with
        ⟨domain', hfnEq, hdomain⟩ | ⟨body', hfnEq, hbody⟩
      · exact Or.inl ⟨domain', by simp [hfnEq], hdomain⟩
      · exact Or.inr (Or.inl ⟨body', by simp [hfnEq], hbody⟩)
  | appArgument harg => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, harg⟩))

theorem CompatibleStep.fst_pair_components
    {type first second target : CoreTerm}
    (h : CompatibleStep (.fst (.pair type first second)) target) :
    (∃ type', target = .fst (.pair type' first second) ∧ CompatibleStep type type') ∨
      (∃ first', target = .fst (.pair type first' second) ∧ CompatibleStep first first') ∨
      (∃ second', target = .fst (.pair type first second') ∧ CompatibleStep second second') ∨
      target = first := by
  cases h with
  | head hstep =>
      cases hstep with
      | fstTarget hpair => cases hpair
      | fstPair _ _ _ => exact Or.inr (Or.inr (Or.inr rfl))
  | fst hpair =>
      cases hpair with
      | head hstep => cases hstep
      | pairType htype => exact Or.inl ⟨_, rfl, htype⟩
      | pairFirst hfirst => exact Or.inr (Or.inl ⟨_, rfl, hfirst⟩)
      | pairSecond hsecond => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hsecond⟩))

theorem CompatibleStep.snd_pair_components
    {type first second target : CoreTerm}
    (h : CompatibleStep (.snd (.pair type first second)) target) :
    (∃ type', target = .snd (.pair type' first second) ∧ CompatibleStep type type') ∨
      (∃ first', target = .snd (.pair type first' second) ∧ CompatibleStep first first') ∨
      (∃ second', target = .snd (.pair type first second') ∧ CompatibleStep second second') ∨
      target = second := by
  cases h with
  | head hstep =>
      cases hstep with
      | sndTarget hpair => cases hpair
      | sndPair _ _ _ => exact Or.inr (Or.inr (Or.inr rfl))
  | snd hpair =>
      cases hpair with
      | head hstep => cases hstep
      | pairType htype => exact Or.inl ⟨_, rfl, htype⟩
      | pairFirst hfirst => exact Or.inr (Or.inl ⟨_, rfl, hfirst⟩)
      | pairSecond hsecond => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hsecond⟩))

theorem CompatibleStep.fst_components_of_no_pair
    {pair target : CoreTerm}
    (hnoPair : ∀ type first second, pair ≠ .pair type first second)
    (h : CompatibleStep (.fst pair) target) :
    ∃ pair', target = .fst pair' ∧ CompatibleStep pair pair' := by
  cases h with
  | head hstep =>
      cases hstep with
      | fstTarget hpair => exact ⟨_, rfl, .head hpair⟩
      | fstPair _ _ _ => exact False.elim (hnoPair _ _ _ rfl)
  | fst hpair => exact ⟨_, rfl, hpair⟩

theorem CompatibleStep.snd_components_of_no_pair
    {pair target : CoreTerm}
    (hnoPair : ∀ type first second, pair ≠ .pair type first second)
    (h : CompatibleStep (.snd pair) target) :
    ∃ pair', target = .snd pair' ∧ CompatibleStep pair pair' := by
  cases h with
  | head hstep =>
      cases hstep with
      | sndTarget hpair => exact ⟨_, rfl, .head hpair⟩
      | sndPair _ _ _ => exact False.elim (hnoPair _ _ _ rfl)
  | snd hpair => exact ⟨_, rfl, hpair⟩

theorem CompatibleStep.unitRec_components
    {motive proof value target : CoreTerm}
    (h : CompatibleStep (.unitRec motive proof value) target) :
    (∃ motive', target = .unitRec motive' proof value ∧ CompatibleStep motive motive') ∨
      (∃ proof', target = .unitRec motive proof' value ∧ CompatibleStep proof proof') ∨
      (∃ value', target = .unitRec motive proof value' ∧ CompatibleStep value value') ∨
      (value = .star ∧ target = proof) := by
  cases h with
  | head hstep =>
      cases hstep with
      | unitRecTarget htarget => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, .head htarget⟩))
      | unitRecStar => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | unitRecMotive hmotive => exact Or.inl ⟨_, rfl, hmotive⟩
  | unitRecProof hproof => exact Or.inr (Or.inl ⟨_, rfl, hproof⟩)
  | unitRecValue hvalue => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue⟩))

theorem CompatibleStep.unitRec_star_components
    {motive proof target : CoreTerm}
    (h : CompatibleStep (.unitRec motive proof .star) target) :
    (∃ motive', target = .unitRec motive' proof .star ∧ CompatibleStep motive motive') ∨
      (∃ proof', target = .unitRec motive proof' .star ∧ CompatibleStep proof proof') ∨
      target = proof := by
  rcases CompatibleStep.unitRec_components h with hmotive | hproof | hvalue | hroot
  · exact Or.inl hmotive
  · exact Or.inr (Or.inl hproof)
  · obtain ⟨value', htarget, hstep⟩ := hvalue
    have hnoStep : ¬ CompatibleStep .star value' := by
      intro hvalueStep
      cases hvalueStep with
      | head hhead => cases hhead
    exact False.elim (hnoStep hstep)
  · exact Or.inr (Or.inr hroot.2)

theorem CompatibleStep.succ_components {number target : CoreTerm}
    (h : CompatibleStep (.succ number) target) :
    ∃ number', target = .succ number' ∧ CompatibleStep number number' := by
  cases h with
  | head hstep =>
      cases hstep with
      | succ hnumber => exact ⟨_, rfl, .head hnumber⟩
  | succ hnumber => exact ⟨_, rfl, hnumber⟩

inductive MultiStep (Step : CoreTerm → CoreTerm → Prop) :
    CoreTerm → CoreTerm → Prop where
  | refl (term : CoreTerm) : MultiStep Step term term
  | tail {source middle target : CoreTerm} :
      Step source middle → MultiStep Step middle target → MultiStep Step source target

theorem MultiStep.trans {Step : CoreTerm → CoreTerm → Prop}
    {left middle right : CoreTerm} (h₁ : MultiStep Step left middle)
    (h₂ : MultiStep Step middle right) : MultiStep Step left right := by
  induction h₁ with
  | refl => exact h₂
  | tail hstep _ ih => exact .tail hstep (ih h₂)

theorem MultiStep.map {Step : CoreTerm → CoreTerm → Prop}
    {left right : CoreTerm} (context : CoreTerm → CoreTerm)
    (hcontext : ∀ {a b}, Step a b → Step (context a) (context b))
    (h : MultiStep Step left right) :
    MultiStep Step (context left) (context right) := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (hcontext hstep) ih

theorem MultiStep.sigmaRec_congr
    {sigmaTy sigmaTy' motive motive' branch branch' target target' : CoreTerm}
    (hsigma : MultiStep CompatibleStep sigmaTy sigmaTy')
    (hmotive : MultiStep CompatibleStep motive motive')
    (hbranch : MultiStep CompatibleStep branch branch')
    (htarget : MultiStep CompatibleStep target target') :
    MultiStep CompatibleStep (.sigmaRec sigmaTy motive branch target)
      (.sigmaRec sigmaTy' motive' branch' target') := by
  have hs := hsigma.map (fun x => .sigmaRec x motive branch target)
    (by intro a b h; exact CompatibleStep.sigmaRecSigmaTy h)
  have hm := hmotive.map (fun x => .sigmaRec sigmaTy' x branch target)
    (by intro a b h; exact CompatibleStep.sigmaRecMotive h)
  have hb := hbranch.map (fun x => .sigmaRec sigmaTy' motive' x target)
    (by intro a b h; exact CompatibleStep.sigmaRecBranch h)
  have ht := htarget.map (fun x => .sigmaRec sigmaTy' motive' branch' x)
    (by intro a b h; exact CompatibleStep.sigmaRecTarget h)
  exact hs.trans (hm.trans (hb.trans ht))

theorem BetaParallel.sigmaRecPair_toMultiStepCompatible
    {sigmaTy motive branch branch' pairTy first first' second second' : CoreTerm}
    (hbranch : MultiStep CompatibleStep branch branch')
    (hfirst : MultiStep CompatibleStep first first')
    (hsecond : MultiStep CompatibleStep second second') :
    MultiStep CompatibleStep (.sigmaRec sigmaTy motive branch
      (.pair pairTy first second)) (.app (.app branch' first') second') := by
  have hb := hbranch.map (fun c => .sigmaRec sigmaTy motive c (.pair pairTy first second))
    (by intro a b h; exact CompatibleStep.sigmaRecBranch h)
  have hf := hfirst.map (fun a => .sigmaRec sigmaTy motive branch'
      (.pair pairTy a second))
    (by intro a b h; exact CompatibleStep.sigmaRecTarget (CompatibleStep.pairFirst h))
  have hs := hsecond.map (fun b => .sigmaRec sigmaTy motive branch'
      (.pair pairTy first' b))
    (by intro a b h; exact CompatibleStep.sigmaRecTarget (CompatibleStep.pairSecond h))
  exact hb.trans (hf.trans (hs.trans
    (.tail (.head (.sigmaRecPair sigmaTy pairTy motive branch' first' second'))
      (.refl _))))

/-- Parallel reduction of a compact natural numeral can be replayed by
compatible reduction. This is the first constructor family in the reverse
simulation; the recursive case expands the head numeral equation, then
replays the predecessor path below `succ`. -/
theorem BetaParallel.natLit_toMultiStepCompatible
    {number : Nat} {target : CoreTerm}
    (h : BetaParallel (.natLit number) target) :
    MultiStep CompatibleStep (.natLit number) target := by
  induction number using Nat.strongRecOn generalizing target with
  | ind number ih =>
      cases h with
      | refl => exact .refl (.natLit number)
      | natLitZero => exact .tail (.natLitZero) (.refl _)
      | natLitSucc predecessor hpredecessor =>
          have hlt : predecessor < predecessor + 1 := by omega
          exact (MultiStep.tail (CompatibleStep.natLitSucc predecessor)
              (MultiStep.refl _)).trans
            (MultiStep.map (fun x => _root_.MiniKernel.Term.succ x)
              (fun hstep => CompatibleStep.succ hstep)
              (ih predecessor hlt hpredecessor))

/-- Replay the congruence application case once its two field simulations
have been established. -/
theorem BetaParallel.app_congr_toMultiStepCompatible
    {fn fn' arg arg' : CoreTerm}
    (hfn : MultiStep CompatibleStep fn fn')
    (harg : MultiStep CompatibleStep arg arg') :
    MultiStep CompatibleStep (.app fn arg) (.app fn' arg') := by
  exact (MultiStep.map (fun x => _root_.MiniKernel.Term.app x arg)
      (fun hstep => CompatibleStep.appFunction hstep) hfn).trans
    (MultiStep.map (fun x => _root_.MiniKernel.Term.app fn' x)
      (fun hstep => CompatibleStep.appArgument hstep) harg)

/-- Congruence replay helpers for the ordinary core constructors. -/
theorem BetaParallel.lam_congr_toMultiStepCompatible
    {domain domain' body body' : CoreTerm}
    (hdomain : MultiStep CompatibleStep domain domain')
    (hbody : MultiStep CompatibleStep body body') :
    MultiStep CompatibleStep (.lam domain body) (.lam domain' body') := by
  exact (MultiStep.map (fun x => _root_.MiniKernel.Term.lam x body)
      (fun hstep => CompatibleStep.lamDomain hstep) hdomain).trans
    (MultiStep.map (fun x => _root_.MiniKernel.Term.lam domain' x)
      (fun hstep => CompatibleStep.lamBody hstep) hbody)

theorem BetaParallel.pi_congr_toMultiStepCompatible
    {domain domain' codomain codomain' : CoreTerm}
    (hdomain : MultiStep CompatibleStep domain domain')
    (hcodomain : MultiStep CompatibleStep codomain codomain') :
    MultiStep CompatibleStep (.pi domain codomain) (.pi domain' codomain') := by
  exact (MultiStep.map (fun x => _root_.MiniKernel.Term.pi x codomain)
      (fun hstep => CompatibleStep.piDomain hstep) hdomain).trans
    (MultiStep.map (fun x => _root_.MiniKernel.Term.pi domain' x)
      (fun hstep => CompatibleStep.piCodomain hstep) hcodomain)

theorem BetaParallel.sigma_congr_toMultiStepCompatible
    {domain domain' codomain codomain' : CoreTerm}
    (hdomain : MultiStep CompatibleStep domain domain')
    (hcodomain : MultiStep CompatibleStep codomain codomain') :
    MultiStep CompatibleStep (.sigma domain codomain) (.sigma domain' codomain') := by
  exact (MultiStep.map (fun x => _root_.MiniKernel.Term.sigma x codomain)
      (fun hstep => CompatibleStep.sigmaDomain hstep) hdomain).trans
    (MultiStep.map (fun x => _root_.MiniKernel.Term.sigma domain' x)
      (fun hstep => CompatibleStep.sigmaCodomain hstep) hcodomain)

theorem BetaParallel.pair_congr_toMultiStepCompatible
    {type type' first first' second second' : CoreTerm}
    (htype : MultiStep CompatibleStep type type')
    (hfirst : MultiStep CompatibleStep first first')
    (hsecond : MultiStep CompatibleStep second second') :
    MultiStep CompatibleStep (.pair type first second)
      (.pair type' first' second') := by
  have htype' := MultiStep.map (fun x => _root_.MiniKernel.Term.pair x first second)
    (fun hstep => CompatibleStep.pairType hstep) htype
  have hfirst' := MultiStep.map (fun x => _root_.MiniKernel.Term.pair type' x second)
    (fun hstep => CompatibleStep.pairFirst hstep) hfirst
  have hsecond' := MultiStep.map (fun x => _root_.MiniKernel.Term.pair type' first' x)
    (fun hstep => CompatibleStep.pairSecond hstep) hsecond
  exact htype'.trans (hfirst'.trans hsecond')

theorem BetaParallel.sum_congr_toMultiStepCompatible
    {left left' right right' : CoreTerm}
    (hleft : MultiStep CompatibleStep left left')
    (hright : MultiStep CompatibleStep right right') :
    MultiStep CompatibleStep (.sum left right) (.sum left' right') := by
  exact (MultiStep.map (fun x => _root_.MiniKernel.Term.sum x right)
      (fun hstep => CompatibleStep.sumLeft hstep) hleft).trans
    (MultiStep.map (fun x => _root_.MiniKernel.Term.sum left' x)
      (fun hstep => CompatibleStep.sumRight hstep) hright)

theorem BetaParallel.eq_congr_toMultiStepCompatible
    {type type' left left' right right' : CoreTerm}
    (htype : MultiStep CompatibleStep type type')
    (hleft : MultiStep CompatibleStep left left')
    (hright : MultiStep CompatibleStep right right') :
    MultiStep CompatibleStep (.eq type left right) (.eq type' left' right') := by
  have htype' := MultiStep.map (fun x => _root_.MiniKernel.Term.eq x left right)
    (fun hstep => CompatibleStep.eqType hstep) htype
  have hleft' := MultiStep.map (fun x => _root_.MiniKernel.Term.eq type' x right)
    (fun hstep => CompatibleStep.eqLeft hstep) hleft
  have hright' := MultiStep.map (fun x => _root_.MiniKernel.Term.eq type' left' x)
    (fun hstep => CompatibleStep.eqRight hstep) hright
  exact htype'.trans (hleft'.trans hright')

theorem BetaParallel.refl_congr_toMultiStepCompatible
    {type type' value value' : CoreTerm}
    (htype : MultiStep CompatibleStep type type')
    (hvalue : MultiStep CompatibleStep value value') :
    MultiStep CompatibleStep (.refl type value) (.refl type' value') := by
  exact (MultiStep.map (fun x => _root_.MiniKernel.Term.refl x value)
      (fun hstep => CompatibleStep.reflType hstep) htype).trans
    (MultiStep.map (fun x => _root_.MiniKernel.Term.refl type' x)
      (fun hstep => CompatibleStep.reflValue hstep) hvalue)

theorem BetaParallel.succ_congr_toMultiStepCompatible
    {number number' : CoreTerm}
    (hnumber : MultiStep CompatibleStep number number') :
    MultiStep CompatibleStep (.succ number) (.succ number') :=
  MultiStep.map _root_.MiniKernel.Term.succ
    (fun hstep => CompatibleStep.succ hstep) hnumber

theorem BetaParallel.inl_congr_toMultiStepCompatible
    {type type' value value' : CoreTerm}
    (htype : MultiStep CompatibleStep type type')
    (hvalue : MultiStep CompatibleStep value value') :
    MultiStep CompatibleStep (.inl type value) (.inl type' value') := by
  exact (MultiStep.map (fun x => _root_.MiniKernel.Term.inl x value)
      (fun hstep => CompatibleStep.inlType hstep) htype).trans
    (MultiStep.map (fun x => _root_.MiniKernel.Term.inl type' x)
      (fun hstep => CompatibleStep.inlValue hstep) hvalue)

theorem BetaParallel.inr_congr_toMultiStepCompatible
    {type type' value value' : CoreTerm}
    (htype : MultiStep CompatibleStep type type')
    (hvalue : MultiStep CompatibleStep value value') :
    MultiStep CompatibleStep (.inr type value) (.inr type' value') := by
  exact (MultiStep.map (fun x => _root_.MiniKernel.Term.inr x value)
      (fun hstep => CompatibleStep.inrType hstep) htype).trans
    (MultiStep.map (fun x => _root_.MiniKernel.Term.inr type' x)
      (fun hstep => CompatibleStep.inrValue hstep) hvalue)

theorem BetaParallel.fst_congr_toMultiStepCompatible
    {pair pair' : CoreTerm} (hpair : MultiStep CompatibleStep pair pair') :
    MultiStep CompatibleStep (.fst pair) (.fst pair') :=
  MultiStep.map _root_.MiniKernel.Term.fst
    (fun hstep => CompatibleStep.fst hstep) hpair

theorem BetaParallel.snd_congr_toMultiStepCompatible
    {pair pair' : CoreTerm} (hpair : MultiStep CompatibleStep pair pair') :
    MultiStep CompatibleStep (.snd pair) (.snd pair') :=
  MultiStep.map _root_.MiniKernel.Term.snd
    (fun hstep => CompatibleStep.snd hstep) hpair

theorem BetaParallel.natRec_congr_toMultiStepCompatible
    {motive motive' base base' step step' target target' : CoreTerm}
    (hmotive : MultiStep CompatibleStep motive motive')
    (hbase : MultiStep CompatibleStep base base')
    (hstep : MultiStep CompatibleStep step step')
    (htarget : MultiStep CompatibleStep target target') :
    MultiStep CompatibleStep (.natRec motive base step target)
      (.natRec motive' base' step' target') := by
  have hmotive' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.natRec x base step target)
    (fun hstep => CompatibleStep.natRecMotive hstep) hmotive
  have hbase' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.natRec motive' x step target)
    (fun hstep => CompatibleStep.natRecBase hstep) hbase
  have hstep' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.natRec motive' base' x target)
    (fun hstep => CompatibleStep.natRecStep hstep) hstep
  have htarget' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.natRec motive' base' step' x)
    (fun hstep => CompatibleStep.natRecTarget hstep) htarget
  exact hmotive'.trans (hbase'.trans (hstep'.trans htarget'))

theorem BetaParallel.eqRec_congr_toMultiStepCompatible
    {type type' left left' motive motive' proof proof' value value'
      equation equation' : CoreTerm}
    (htype : MultiStep CompatibleStep type type')
    (hleft : MultiStep CompatibleStep left left')
    (hmotive : MultiStep CompatibleStep motive motive')
    (hproof : MultiStep CompatibleStep proof proof')
    (hvalue : MultiStep CompatibleStep value value')
    (hequation : MultiStep CompatibleStep equation equation') :
    MultiStep CompatibleStep
      (.eqRec type left motive proof value equation)
      (.eqRec type' left' motive' proof' value' equation') := by
  have htype' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.eqRec x left motive proof value equation)
    (fun hstep => CompatibleStep.eqRecType hstep) htype
  have hleft' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.eqRec type' x motive proof value equation)
    (fun hstep => CompatibleStep.eqRecLeft hstep) hleft
  have hmotive' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.eqRec type' left' x proof value equation)
    (fun hstep => CompatibleStep.eqRecMotive hstep) hmotive
  have hproof' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.eqRec type' left' motive' x value equation)
    (fun hstep => CompatibleStep.eqRecProof hstep) hproof
  have hvalue' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.eqRec type' left' motive' proof' x equation)
    (fun hstep => CompatibleStep.eqRecValue hstep) hvalue
  have hequation' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.eqRec type' left' motive' proof' value' x)
    (fun hstep => CompatibleStep.eqRecEquation hstep) hequation
  exact htype'.trans (hleft'.trans (hmotive'.trans
    (hproof'.trans (hvalue'.trans hequation'))))

theorem BetaParallel.emptyRec_congr_toMultiStepCompatible
    {motive motive' proof proof' : CoreTerm}
    (hmotive : MultiStep CompatibleStep motive motive')
    (hproof : MultiStep CompatibleStep proof proof') :
    MultiStep CompatibleStep (.emptyRec motive proof) (.emptyRec motive' proof') := by
  exact (MultiStep.map (fun x => _root_.MiniKernel.Term.emptyRec x proof)
      (fun hstep => CompatibleStep.emptyRecMotive hstep) hmotive).trans
    (MultiStep.map (fun x => _root_.MiniKernel.Term.emptyRec motive' x)
      (fun hstep => CompatibleStep.emptyRecProof hstep) hproof)

theorem BetaParallel.unitRec_congr_toMultiStepCompatible
    {motive motive' proof proof' value value' : CoreTerm}
    (hmotive : MultiStep CompatibleStep motive motive')
    (hproof : MultiStep CompatibleStep proof proof')
    (hvalue : MultiStep CompatibleStep value value') :
    MultiStep CompatibleStep (.unitRec motive proof value)
      (.unitRec motive' proof' value') := by
  have hmotive' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.unitRec x proof value)
    (fun hstep => CompatibleStep.unitRecMotive hstep) hmotive
  have hproof' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.unitRec motive' x value)
    (fun hstep => CompatibleStep.unitRecProof hstep) hproof
  have hvalue' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.unitRec motive' proof' x)
    (fun hstep => CompatibleStep.unitRecValue hstep) hvalue
  exact hmotive'.trans (hproof'.trans hvalue')

theorem BetaParallel.sumRec_congr_toMultiStepCompatible
    {motive motive' left left' right right' target target' : CoreTerm}
    (hmotive : MultiStep CompatibleStep motive motive')
    (hleft : MultiStep CompatibleStep left left')
    (hright : MultiStep CompatibleStep right right')
    (htarget : MultiStep CompatibleStep target target') :
    MultiStep CompatibleStep (.sumRec motive left right target)
      (.sumRec motive' left' right' target') := by
  have hmotive' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.sumRec x left right target)
    (fun hstep => CompatibleStep.sumRecMotive hstep) hmotive
  have hleft' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.sumRec motive' x right target)
    (fun hstep => CompatibleStep.sumRecLeft hstep) hleft
  have hright' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.sumRec motive' left' x target)
    (fun hstep => CompatibleStep.sumRecRight hstep) hright
  have htarget' := MultiStep.map
    (fun x => _root_.MiniKernel.Term.sumRec motive' left' right' x)
    (fun hstep => CompatibleStep.sumRecTarget hstep) htarget
  exact hmotive'.trans (hleft'.trans (hright'.trans htarget'))

/-- Replay a parallel beta contraction: first replay body and argument
reductions in their compatible contexts, then perform the compatible beta
step. -/
theorem BetaParallel.beta_toMultiStepCompatible
    {domain body body' arg arg' : CoreTerm}
    (hbody : MultiStep CompatibleStep body body')
    (harg : MultiStep CompatibleStep arg arg') :
    MultiStep CompatibleStep (.app (.lam domain body) arg)
      (_root_.MiniKernel.substTop arg' body') := by
  have hbodyInLambda :
      MultiStep CompatibleStep (.lam domain body) (.lam domain body') :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.lam domain x)
      (fun hstep => CompatibleStep.lamBody hstep) hbody
  have hbodyInFunction :
      MultiStep CompatibleStep (.app (.lam domain body) arg)
        (.app (.lam domain body') arg) :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.app x arg)
      (fun hstep => CompatibleStep.appFunction hstep) hbodyInLambda
  have hargInApplication :
      MultiStep CompatibleStep (.app (.lam domain body') arg)
        (.app (.lam domain body') arg') :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.app (.lam domain body') x)
      (fun hstep => CompatibleStep.appArgument hstep) harg
  exact hbodyInFunction.trans (hargInApplication.trans
    (.tail (.head (.beta domain body' arg')) (.refl _)))

/-- Replay the zero NatRec equation after reducing its selected base case. -/
theorem BetaParallel.natRecZero_toMultiStepCompatible
    {motive base base' step : CoreTerm}
    (hbase : MultiStep CompatibleStep base base') :
    MultiStep CompatibleStep (.natRec motive base step .zero) base' := by
  have hbaseField :
      MultiStep CompatibleStep (.natRec motive base step .zero)
        (.natRec motive base' step .zero) :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.natRec motive x step .zero)
      (fun hstep => CompatibleStep.natRecBase hstep) hbase
  exact hbaseField.trans
    (.tail (.head (.natRecZero motive base' step)) (.refl _))

/-- Replay the unary successor NatRec equation. The root step exposes a
nested application; the step function, predecessor, and recursive result
then reduce in their respective contexts. -/
theorem BetaParallel.natRecSucc_toMultiStepCompatible
    {motive base step step' number number' recursive' : CoreTerm}
    (hstep : MultiStep CompatibleStep step step')
    (hnumber : MultiStep CompatibleStep number number')
    (hrecursive : MultiStep CompatibleStep
      (.natRec motive base step number) recursive') :
    MultiStep CompatibleStep (.natRec motive base step (.succ number))
      (.app (.app step' number') recursive') := by
  have hroot : MultiStep CompatibleStep
      (.natRec motive base step (.succ number))
      (.app (.app step number) (.natRec motive base step number)) :=
    .tail (.head (.natRecSucc motive base step number)) (.refl _)
  have hstepNumber :=
    BetaParallel.app_congr_toMultiStepCompatible hstep hnumber
  have hstepNumberInOuter : MultiStep CompatibleStep
      (.app (.app step number) (.natRec motive base step number))
      (.app (.app step' number') (.natRec motive base step number)) :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.app x
        (.natRec motive base step number))
      (fun hstep => CompatibleStep.appFunction hstep) hstepNumber
  have hrecursiveInOuter : MultiStep CompatibleStep
      (.app (.app step' number') (.natRec motive base step number))
      (.app (.app step' number') recursive') :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.app (.app step' number') x)
      (fun hstep => CompatibleStep.appArgument hstep) hrecursive
  exact hroot.trans (hstepNumberInOuter.trans hrecursiveInOuter)

/-- Compact numeral NatRec replay lemmas. -/
theorem BetaParallel.natRecNumeralZero_toMultiStepCompatible
    {motive base base' step : CoreTerm}
    (hbase : MultiStep CompatibleStep base base') :
    MultiStep CompatibleStep (.natRec motive base step (.natLit 0)) base' := by
  have hbaseField :
      MultiStep CompatibleStep (.natRec motive base step (.natLit 0))
        (.natRec motive base' step (.natLit 0)) :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.natRec motive x step (.natLit 0))
      (fun hstep => CompatibleStep.natRecBase hstep) hbase
  exact hbaseField.trans
    (.tail (.head (.natRecNumeralZero motive base' step)) (.refl _))

theorem BetaParallel.natRecNumeralSucc_toMultiStepCompatible
    {motive base step step' : CoreTerm} {number : Nat}
    {number' recursive' : CoreTerm}
    (hstep : MultiStep CompatibleStep step step')
    (hnumber : MultiStep CompatibleStep (.natLit number) number')
    (hrecursive : MultiStep CompatibleStep
      (.natRec motive base step (.natLit number)) recursive') :
    MultiStep CompatibleStep
      (.natRec motive base step (.natLit (number + 1)))
      (.app (.app step' number') recursive') := by
  have hroot : MultiStep CompatibleStep
      (.natRec motive base step (.natLit (number + 1)))
      (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number))) :=
    .tail (.head (.natRecNumeralSucc motive base step number)) (.refl _)
  have hstepNumber :=
    BetaParallel.app_congr_toMultiStepCompatible hstep hnumber
  have hstepNumberInOuter : MultiStep CompatibleStep
      (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number)))
      (.app (.app step' number')
        (.natRec motive base step (.natLit number))) :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.app x
        (.natRec motive base step (.natLit number)))
      (fun hstep => CompatibleStep.appFunction hstep) hstepNumber
  have hrecursiveInOuter : MultiStep CompatibleStep
      (.app (.app step' number')
        (.natRec motive base step (.natLit number)))
      (.app (.app step' number') recursive') :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.app (.app step' number') x)
      (fun hstep => CompatibleStep.appArgument hstep) hrecursive
  exact hroot.trans (hstepNumberInOuter.trans hrecursiveInOuter)

/-- Replay EqRec's reflexivity equation after reducing the selected proof. -/
theorem BetaParallel.eqRecRefl_toMultiStepCompatible
    {type left motive proof proof' value equationType equationValue : CoreTerm}
    (hproof : MultiStep CompatibleStep proof proof') :
    MultiStep CompatibleStep
      (.eqRec type left motive proof value (.refl equationType equationValue))
      proof' := by
  have hproofField : MultiStep CompatibleStep
      (.eqRec type left motive proof value (.refl equationType equationValue))
      (.eqRec type left motive proof' value (.refl equationType equationValue)) :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.eqRec type left motive x value
        (.refl equationType equationValue))
      (fun hstep => CompatibleStep.eqRecProof hstep) hproof
  exact hproofField.trans
    (.tail (.head (.eqRecRefl type left motive proof' value equationType equationValue))
      (.refl _))

/-- Replay UnitRec's star equation after reducing its selected proof. -/
theorem BetaParallel.unitRecStar_toMultiStepCompatible
    {motive proof proof' : CoreTerm}
    (hproof : MultiStep CompatibleStep proof proof') :
    MultiStep CompatibleStep (.unitRec motive proof .star) proof' := by
  have hproofField : MultiStep CompatibleStep
      (.unitRec motive proof .star) (.unitRec motive proof' .star) :=
    MultiStep.map (fun x => _root_.MiniKernel.Term.unitRec motive x .star)
      (fun hstep => CompatibleStep.unitRecProof hstep) hproof
  exact hproofField.trans
    (.tail (.head (.unitRecStar motive proof')) (.refl _))

/-- Replay Sigma projection equations, then the selected component path. -/
theorem BetaParallel.fstPair_toMultiStepCompatible
    {type first first' second : CoreTerm}
    (hfirst : MultiStep CompatibleStep first first') :
    MultiStep CompatibleStep (.fst (.pair type first second)) first' := by
  exact (MultiStep.tail (CompatibleStep.head (HeadStep.fstPair type first second))
      (MultiStep.refl _)).trans hfirst

theorem BetaParallel.sndPair_toMultiStepCompatible
    {type first second second' : CoreTerm}
    (hsecond : MultiStep CompatibleStep second second') :
    MultiStep CompatibleStep (.snd (.pair type first second)) second' := by
  exact (MultiStep.tail (CompatibleStep.head (HeadStep.sndPair type first second))
      (MultiStep.refl _)).trans hsecond

/-- Replay SumRec injection equations and reductions in the chosen handler
and injected value. -/
theorem BetaParallel.sumRecInl_toMultiStepCompatible
    {motive left left' right type value value' : CoreTerm}
    (hleft : MultiStep CompatibleStep left left')
    (hvalue : MultiStep CompatibleStep value value') :
    MultiStep CompatibleStep (.sumRec motive left right (.inl type value))
      (.app left' value') := by
  have hroot : MultiStep CompatibleStep
      (.sumRec motive left right (.inl type value)) (.app left value) :=
    .tail (.head (.sumRecInl motive left right type value)) (.refl _)
  exact hroot.trans
    (BetaParallel.app_congr_toMultiStepCompatible hleft hvalue)

theorem BetaParallel.sumRecInr_toMultiStepCompatible
    {motive left right right' type value value' : CoreTerm}
    (hright : MultiStep CompatibleStep right right')
    (hvalue : MultiStep CompatibleStep value value') :
    MultiStep CompatibleStep (.sumRec motive left right (.inr type value))
      (.app right' value') := by
  have hroot : MultiStep CompatibleStep
      (.sumRec motive left right (.inr type value)) (.app right value) :=
    .tail (.head (.sumRecInr motive left right type value)) (.refl _)
  exact hroot.trans
    (BetaParallel.app_congr_toMultiStepCompatible hright hvalue)

theorem MultiStep.confluent_of_diamond
    {Step : CoreTerm → CoreTerm → Prop}
    (hdiamond : ∀ {source left right}, Step source left → Step source right →
      ∃ common, Step left common ∧ Step right common)
    {source left right : CoreTerm}
    (hleft : MultiStep Step source left) (hright : MultiStep Step source right) :
    ∃ common, MultiStep Step left common ∧ MultiStep Step right common := by
  have stepAgainstMulti : ∀ {source left right : CoreTerm},
      Step source left → MultiStep Step source right →
        ∃ common, MultiStep Step left common ∧ MultiStep Step right common := by
    intro source left right hstep hpath
    refine MultiStep.rec
      (motive := fun source right _ =>
        ∀ left, Step source left →
          ∃ common, MultiStep Step left common ∧ MultiStep Step right common)
      ?_ ?_ hpath left hstep
    · intro term left hstep
      exact ⟨left, .refl _, .tail hstep (.refl _)⟩
    · intro source middle right hnext htail ih left hstep
      obtain ⟨peak, hleftPeak, hmiddlePeak⟩ := hdiamond hstep hnext
      obtain ⟨common, hpeakPath, hrightPath⟩ := ih peak hmiddlePeak
      exact ⟨common, .tail hleftPeak hpeakPath, hrightPath⟩
  refine MultiStep.rec
    (motive := fun source left _ =>
      ∀ right, MultiStep Step source right →
        ∃ common, MultiStep Step left common ∧ MultiStep Step right common)
    ?_ ?_ hleft right hright
  · intro term right hright
    exact ⟨right, hright, .refl _⟩
  · intro source middle left hstep htail ih right hright
    obtain ⟨peak, hmiddlePeak, hrightPeak⟩ :=
      stepAgainstMulti hstep hright
    obtain ⟨common, hleftPath, hpeakPath⟩ := ih peak hmiddlePeak
    exact ⟨common, hleftPath, hrightPeak.trans hpeakPath⟩

theorem BetaParallel.multiStep_confluent {source left right : CoreTerm}
    (hleft : MultiStep BetaParallel source left)
    (hright : MultiStep BetaParallel source right) :
    ∃ common, MultiStep BetaParallel left common ∧
      MultiStep BetaParallel right common :=
  MultiStep.confluent_of_diamond BetaParallel.diamond hleft hright

theorem MultiStep.confluent_of_wellFounded_and_locallyConfluent
    {Step : CoreTerm → CoreTerm → Prop}
    (hwellFounded : WellFounded (fun target source => Step source target))
    (hlocal : ∀ {source left right}, Step source left → Step source right →
      ∃ common, MultiStep Step left common ∧ MultiStep Step right common)
    {source left right : CoreTerm}
    (hleft : MultiStep Step source left) (hright : MultiStep Step source right) :
    ∃ common, MultiStep Step left common ∧ MultiStep Step right common := by
  have confluenceFrom : ∀ source, ∀ {left right : CoreTerm},
      MultiStep Step source left → MultiStep Step source right →
        ∃ common, MultiStep Step left common ∧ MultiStep Step right common := by
    intro source
    refine WellFounded.induction
      (C := fun source => ∀ {left right : CoreTerm},
        MultiStep Step source left → MultiStep Step source right →
          ∃ common, MultiStep Step left common ∧ MultiStep Step right common)
      hwellFounded source ?_
    intro source ih left right hleft hright
    cases hleft with
    | refl => exact ⟨right, hright, .refl _⟩
    | @tail source first left hfirst hleftTail =>
        cases hright with
        | refl => exact ⟨left, .refl _, .tail hfirst hleftTail⟩
        | @tail source second right hsecond hrightTail =>
            obtain ⟨peak, hfirstPeak, hsecondPeak⟩ := hlocal hfirst hsecond
            obtain ⟨firstCommon, hleftPath, hfirstPeakPath⟩ :=
              ih first hfirst hleftTail hfirstPeak
            obtain ⟨secondCommon, hrightPath, hsecondPeakPath⟩ :=
              ih second hsecond hrightTail hsecondPeak
            have hfirstToFirstCommon : MultiStep Step first firstCommon :=
              hfirstPeak.trans hfirstPeakPath
            have hfirstToSecondCommon : MultiStep Step first secondCommon :=
              hfirstPeak.trans hsecondPeakPath
            obtain ⟨common, hfirstCommonPath, hsecondCommonPath⟩ :=
              ih first hfirst hfirstToFirstCommon hfirstToSecondCommon
            exact ⟨common, hleftPath.trans hfirstCommonPath,
              hrightPath.trans hsecondCommonPath⟩
  exact confluenceFrom source hleft hright

theorem MultiStep.confluent_from_accessible_and_locallyConfluent
    {Step : CoreTerm → CoreTerm → Prop} {source : CoreTerm}
    (haccessible : Acc (fun target source => Step source target) source)
    (hlocal : ∀ {source left right}, Step source left → Step source right →
      ∃ common, MultiStep Step left common ∧ MultiStep Step right common)
    {left right : CoreTerm}
    (hleft : MultiStep Step source left) (hright : MultiStep Step source right) :
    ∃ common, MultiStep Step left common ∧ MultiStep Step right common := by
  refine Acc.rec
    (motive := fun source _ => ∀ {left right},
      MultiStep Step source left → MultiStep Step source right →
        ∃ common, MultiStep Step left common ∧ MultiStep Step right common)
    ?_ haccessible hleft hright
  intro source hacc ih left right hleft hright
  cases hleft with
  | refl => exact ⟨right, hright, .refl _⟩
  | @tail source first left hfirst hleftTail =>
      cases hright with
      | refl => exact ⟨left, .refl _, .tail hfirst hleftTail⟩
      | @tail source second right hsecond hrightTail =>
          obtain ⟨peak, hfirstPeak, hsecondPeak⟩ := hlocal hfirst hsecond
          obtain ⟨firstCommon, hleftPath, hfirstPeakPath⟩ :=
            ih first hfirst hleftTail hfirstPeak
          obtain ⟨secondCommon, hrightPath, hsecondPeakPath⟩ :=
            ih second hsecond hrightTail hsecondPeak
          have hfirstToFirstCommon : MultiStep Step first firstCommon :=
            hfirstPeak.trans hfirstPeakPath
          have hfirstToSecondCommon : MultiStep Step first secondCommon :=
            hfirstPeak.trans hsecondPeakPath
          obtain ⟨common, hfirstCommonPath, hsecondCommonPath⟩ :=
            ih first hfirst hfirstToFirstCommon hfirstToSecondCommon
          exact ⟨common, hleftPath.trans hfirstCommonPath,
            hrightPath.trans hsecondCommonPath⟩

theorem MultiStep.confluent_of_simulations
    {LeftStep RightStep : CoreTerm → CoreTerm → Prop}
    (hleftToRight : ∀ {left right}, LeftStep left right →
      MultiStep RightStep left right)
    (hrightToLeft : ∀ {left right}, RightStep left right →
      MultiStep LeftStep left right)
    (hdiamond : ∀ {source left right}, RightStep source left →
      RightStep source right → ∃ common, RightStep left common ∧
        RightStep right common)
    {source left right : CoreTerm}
    (hleft : MultiStep LeftStep source left)
    (hright : MultiStep LeftStep source right) :
    ∃ common, MultiStep LeftStep left common ∧
      MultiStep LeftStep right common := by
  have mapLeft : ∀ {a b}, MultiStep LeftStep a b → MultiStep RightStep a b := by
    intro a b h
    induction h with
    | refl => exact .refl _
    | tail hstep _ ih => exact (hleftToRight hstep).trans ih
  have mapRight : ∀ {a b}, MultiStep RightStep a b → MultiStep LeftStep a b := by
    intro a b h
    induction h with
    | refl => exact .refl _
    | tail hstep _ ih => exact (hrightToLeft hstep).trans ih
  obtain ⟨common, hleftCommon, hrightCommon⟩ :=
    MultiStep.confluent_of_diamond hdiamond (mapLeft hleft) (mapLeft hright)
  exact ⟨common, mapRight hleftCommon, mapRight hrightCommon⟩

def LocallyJoinableAt (term : CoreTerm) : Prop :=
  ∀ {left right : CoreTerm}, CompatibleStep term left → CompatibleStep term right →
    ∃ common, MultiStep CompatibleStep left common ∧
      MultiStep CompatibleStep right common

/-- A local-join certificate for a term together with all its subterms.
    This strengthened induction invariant exposes the components needed by
    computation rules whose active subterm is selected by syntax. -/
def LocallyJoinableTree : CoreTerm → Prop
  | .sort level => LocallyJoinableAt (.sort level) ∧ True
  | .var index => LocallyJoinableAt (.var index) ∧ True
  | .const name => LocallyJoinableAt (.const name) ∧ True
  | .app fn arg => LocallyJoinableAt (.app fn arg) ∧ LocallyJoinableTree fn ∧ LocallyJoinableTree arg
  | .lam domain body => LocallyJoinableAt (.lam domain body) ∧ LocallyJoinableTree domain ∧ LocallyJoinableTree body
  | .pi domain codomain => LocallyJoinableAt (.pi domain codomain) ∧ LocallyJoinableTree domain ∧ LocallyJoinableTree codomain
  | .letE type value body => LocallyJoinableAt (.letE type value body) ∧ LocallyJoinableTree type ∧ LocallyJoinableTree value ∧ LocallyJoinableTree body
  | .sigma domain codomain => LocallyJoinableAt (.sigma domain codomain) ∧ LocallyJoinableTree domain ∧ LocallyJoinableTree codomain
  | .sigmaRec sigmaTy motive branch target => LocallyJoinableAt (.sigmaRec sigmaTy motive branch target) ∧
      LocallyJoinableTree sigmaTy ∧ LocallyJoinableTree motive ∧
      LocallyJoinableTree branch ∧ LocallyJoinableTree target
  | .natTy => LocallyJoinableAt .natTy ∧ True
  | .zero => LocallyJoinableAt .zero ∧ True
  | .natLit number => LocallyJoinableAt (.natLit number) ∧ True
  | .succ number => LocallyJoinableAt (.succ number) ∧ LocallyJoinableTree number
  | .natRec motive base step target => LocallyJoinableAt (.natRec motive base step target) ∧ LocallyJoinableTree motive ∧ LocallyJoinableTree base ∧ LocallyJoinableTree step ∧ LocallyJoinableTree target
  | .eq type left right => LocallyJoinableAt (.eq type left right) ∧ LocallyJoinableTree type ∧ LocallyJoinableTree left ∧ LocallyJoinableTree right
  | .refl type value => LocallyJoinableAt (.refl type value) ∧ LocallyJoinableTree type ∧ LocallyJoinableTree value
  | .eqRec type left motive proof value equation => LocallyJoinableAt (.eqRec type left motive proof value equation) ∧ LocallyJoinableTree type ∧ LocallyJoinableTree left ∧ LocallyJoinableTree motive ∧ LocallyJoinableTree proof ∧ LocallyJoinableTree value ∧ LocallyJoinableTree equation
  | .empty => LocallyJoinableAt .empty ∧ True
  | .emptyRec motive proof => LocallyJoinableAt (.emptyRec motive proof) ∧ LocallyJoinableTree motive ∧ LocallyJoinableTree proof
  | .unit => LocallyJoinableAt .unit ∧ True
  | .star => LocallyJoinableAt .star ∧ True
  | .unitRec motive proof value => LocallyJoinableAt (.unitRec motive proof value) ∧ LocallyJoinableTree motive ∧ LocallyJoinableTree proof ∧ LocallyJoinableTree value
  | .pair type first second => LocallyJoinableAt (.pair type first second) ∧ LocallyJoinableTree type ∧ LocallyJoinableTree first ∧ LocallyJoinableTree second
  | .fst pair => LocallyJoinableAt (.fst pair) ∧ LocallyJoinableTree pair
  | .snd pair => LocallyJoinableAt (.snd pair) ∧ LocallyJoinableTree pair
  | .sum left right => LocallyJoinableAt (.sum left right) ∧ LocallyJoinableTree left ∧ LocallyJoinableTree right
  | .inl type value => LocallyJoinableAt (.inl type value) ∧ LocallyJoinableTree type ∧ LocallyJoinableTree value
  | .inr type value => LocallyJoinableAt (.inr type value) ∧ LocallyJoinableTree type ∧ LocallyJoinableTree value
  | .sumRec motive left right target => LocallyJoinableAt (.sumRec motive left right target) ∧ LocallyJoinableTree motive ∧ LocallyJoinableTree left ∧ LocallyJoinableTree right ∧ LocallyJoinableTree target

theorem LocallyJoinableAt.of_no_step {term : CoreTerm}
    (h : ∀ target, ¬ CompatibleStep term target) : LocallyJoinableAt term := by
  intro left right hleft _
  exact False.elim (h left hleft)

theorem CompatibleStep.sort_no_step {level : Nat} {target : CoreTerm} :
    ¬ CompatibleStep (.sort level) target := by
  intro h
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.var_no_step {index : Nat} {target : CoreTerm} :
    ¬ CompatibleStep (.var index) target := by
  intro h
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.const_no_step {name : String} {target : CoreTerm} :
    ¬ CompatibleStep (.const name) target := by
  intro h
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.natTy_no_step {target : CoreTerm} :
    ¬ CompatibleStep .natTy target := by
  intro h
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.zero_no_step {target : CoreTerm} :
    ¬ CompatibleStep .zero target := by
  intro h
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.empty_no_step {target : CoreTerm} :
    ¬ CompatibleStep .empty target := by
  intro h
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.unit_no_step {target : CoreTerm} :
    ¬ CompatibleStep .unit target := by
  intro h
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.star_no_step {target : CoreTerm} :
    ¬ CompatibleStep .star target := by
  intro h
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.natLit_locally_joinable (number : Nat) :
    LocallyJoinableAt (.natLit number) := by
  intro left right hleft hright
  cases hleft with
  | head hstep => cases hstep
  | natLitZero =>
      cases hright with
      | head hstep => cases hstep
      | natLitZero => exact ⟨.zero, .refl _, .refl _⟩
  | natLitSucc first =>
      cases hright with
      | head hstep => cases hstep
      | natLitSucc => exact ⟨.succ (.natLit first), .refl _, .refl _⟩

theorem CompatibleStep.sort_locally_joinable (level : Nat) :
    LocallyJoinableAt (.sort level) :=
  LocallyJoinableAt.of_no_step (fun _ h => CompatibleStep.sort_no_step h)

theorem CompatibleStep.var_locally_joinable (index : Nat) :
    LocallyJoinableAt (.var index) :=
  LocallyJoinableAt.of_no_step (fun _ h => CompatibleStep.var_no_step h)

theorem CompatibleStep.const_locally_joinable (name : String) :
    LocallyJoinableAt (.const name) :=
  LocallyJoinableAt.of_no_step (fun _ h => CompatibleStep.const_no_step h)

theorem CompatibleStep.natTy_locally_joinable : LocallyJoinableAt .natTy :=
  LocallyJoinableAt.of_no_step (fun _ h => CompatibleStep.natTy_no_step h)

theorem CompatibleStep.zero_locally_joinable : LocallyJoinableAt .zero :=
  LocallyJoinableAt.of_no_step (fun _ h => CompatibleStep.zero_no_step h)

theorem CompatibleStep.empty_locally_joinable : LocallyJoinableAt .empty :=
  LocallyJoinableAt.of_no_step (fun _ h => CompatibleStep.empty_no_step h)

theorem CompatibleStep.unit_locally_joinable : LocallyJoinableAt .unit :=
  LocallyJoinableAt.of_no_step (fun _ h => CompatibleStep.unit_no_step h)

theorem CompatibleStep.star_locally_joinable : LocallyJoinableAt .star :=
  LocallyJoinableAt.of_no_step (fun _ h => CompatibleStep.star_no_step h)

theorem CompatibleStep.oneField_locally_joinable
    (constructor : CoreTerm → CoreTerm)
    (step : ∀ {a a'}, CompatibleStep a a' →
      CompatibleStep (constructor a) (constructor a'))
    {field : CoreTerm}
    (decompose : ∀ {target}, CompatibleStep (constructor field) target →
      ∃ field', target = constructor field' ∧ CompatibleStep field field')
    (hfield : LocallyJoinableAt field) :
    LocallyJoinableAt (constructor field) := by
  intro left right hleft hright
  obtain ⟨leftField, hleftEq, hleftStep⟩ := decompose hleft
  obtain ⟨rightField, hrightEq, hrightStep⟩ := decompose hright
  subst left
  subst right
  obtain ⟨common, hpath₁, hpath₂⟩ := hfield hleftStep hrightStep
  refine ⟨constructor common, ?_, ?_⟩
  · exact MultiStep.map constructor (by intro a b h; exact step h) hpath₁
  · exact MultiStep.map constructor (by intro a b h; exact step h) hpath₂

theorem CompatibleStep.twoField_locally_joinable
    (constructor : CoreTerm → CoreTerm → CoreTerm)
    (stepFirst : ∀ {a a' b}, CompatibleStep a a' →
      CompatibleStep (constructor a b) (constructor a' b))
    (stepSecond : ∀ {a b b'}, CompatibleStep b b' →
      CompatibleStep (constructor a b) (constructor a b'))
    {first second : CoreTerm}
    (decompose : ∀ {target}, CompatibleStep (constructor first second) target →
      (∃ first', target = constructor first' second ∧ CompatibleStep first first') ∨
      (∃ second', target = constructor first second' ∧ CompatibleStep second second'))
    (hfirst : LocallyJoinableAt first) (hsecond : LocallyJoinableAt second) :
    LocallyJoinableAt (constructor first second) := by
  intro left right hleft hright
  rcases decompose hleft with ⟨first₁, hleftEq, hfirst₁⟩ |
    ⟨second₁, hleftEq, hsecond₁⟩
  · subst left
    rcases decompose hright with ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hfirst hfirst₁ hfirst₂
      refine ⟨constructor common second, ?_, ?_⟩
      · exact MultiStep.map (fun value => constructor value second)
          (by intro a b h; exact stepFirst h) hpath₁
      · exact MultiStep.map (fun value => constructor value second)
          (by intro a b h; exact stepFirst h) hpath₂
    · subst right
      exact ⟨constructor first₁ second₂,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
  · subst left
    rcases decompose hright with ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩
    · subst right
      exact ⟨constructor first₂ second₁,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hsecond hsecond₁ hsecond₂
      refine ⟨constructor first common, ?_, ?_⟩
      · exact MultiStep.map (fun value => constructor first value)
          (by intro a b h; exact stepSecond h) hpath₁
      · exact MultiStep.map (fun value => constructor first value)
          (by intro a b h; exact stepSecond h) hpath₂

theorem CompatibleStep.app_locally_joinable_of_no_lambda
    {fn arg : CoreTerm}
    (hnoLambda : ∀ domain body, fn ≠ .lam domain body)
    (hfn : LocallyJoinableAt fn) (harg : LocallyJoinableAt arg) :
    LocallyJoinableAt (.app fn arg) := by
  exact CompatibleStep.twoField_locally_joinable (fun f a => .app f a)
    (fun h => CompatibleStep.appFunction h)
    (fun h => CompatibleStep.appArgument h)
    (fun h => CompatibleStep.app_components_of_no_lambda hnoLambda h)
    hfn harg

theorem CompatibleStep.threeField_locally_joinable
    (constructor : CoreTerm → CoreTerm → CoreTerm → CoreTerm)
    (stepFirst : ∀ {a a' b c}, CompatibleStep a a' →
      CompatibleStep (constructor a b c) (constructor a' b c))
    (stepSecond : ∀ {a b b' c}, CompatibleStep b b' →
      CompatibleStep (constructor a b c) (constructor a b' c))
    (stepThird : ∀ {a b c c'}, CompatibleStep c c' →
      CompatibleStep (constructor a b c) (constructor a b c'))
    {first second third : CoreTerm}
    (decompose : ∀ {target}, CompatibleStep (constructor first second third) target →
      (∃ first', target = constructor first' second third ∧ CompatibleStep first first') ∨
      (∃ second', target = constructor first second' third ∧ CompatibleStep second second') ∨
      (∃ third', target = constructor first second third' ∧ CompatibleStep third third'))
    (hfirst : LocallyJoinableAt first) (hsecond : LocallyJoinableAt second)
    (hthird : LocallyJoinableAt third) :
    LocallyJoinableAt (constructor first second third) := by
  intro left right hleft hright
  rcases decompose hleft with
    ⟨first₁, hleftEq, hfirst₁⟩ | ⟨second₁, hleftEq, hsecond₁⟩ |
    ⟨third₁, hleftEq, hthird₁⟩
  · subst left
    rcases decompose hright with
      ⟨first₂, hrightEq, hfirst₂⟩ | ⟨second₂, hrightEq, hsecond₂⟩ |
      ⟨third₂, hrightEq, hthird₂⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hfirst hfirst₁ hfirst₂
      refine ⟨constructor common second third, ?_, ?_⟩
      · exact MultiStep.map (fun value => constructor value second third)
          (by intro a b h; exact stepFirst h) hpath₁
      · exact MultiStep.map (fun value => constructor value second third)
          (by intro a b h; exact stepFirst h) hpath₂
    · subst right
      exact ⟨constructor first₁ second₂ third,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · subst right
      exact ⟨constructor first₁ second third₂,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
  · subst left
    rcases decompose hright with
      ⟨first₂, hrightEq, hfirst₂⟩ | ⟨second₂, hrightEq, hsecond₂⟩ |
      ⟨third₂, hrightEq, hthird₂⟩
    · subst right
      exact ⟨constructor first₂ second₁ third,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hsecond hsecond₁ hsecond₂
      refine ⟨constructor first common third, ?_, ?_⟩
      · exact MultiStep.map (fun value => constructor first value third)
          (by intro a b h; exact stepSecond h) hpath₁
      · exact MultiStep.map (fun value => constructor first value third)
          (by intro a b h; exact stepSecond h) hpath₂
    · subst right
      exact ⟨constructor first second₁ third₂,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
  · subst left
    rcases decompose hright with
      ⟨first₂, hrightEq, hfirst₂⟩ | ⟨second₂, hrightEq, hsecond₂⟩ |
      ⟨third₂, hrightEq, hthird₂⟩
    · subst right
      exact ⟨constructor first₂ second third₁,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · subst right
      exact ⟨constructor first second₂ third₁,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hthird hthird₁ hthird₂
      refine ⟨constructor first second common, ?_, ?_⟩
      · exact MultiStep.map (fun value => constructor first second value)
          (by intro a b h; exact stepThird h) hpath₁
      · exact MultiStep.map (fun value => constructor first second value)
          (by intro a b h; exact stepThird h) hpath₂

theorem CompatibleStep.fourField_locally_joinable_of_decompositions
    (constructor : CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm)
    (stepFirst : ∀ {a a' b c d}, CompatibleStep a a' →
      CompatibleStep (constructor a b c d) (constructor a' b c d))
    (stepSecond : ∀ {a b b' c d}, CompatibleStep b b' →
      CompatibleStep (constructor a b c d) (constructor a b' c d))
    (stepThird : ∀ {a b c c' d}, CompatibleStep c c' →
      CompatibleStep (constructor a b c d) (constructor a b c' d))
    (stepFourth : ∀ {a b c d d'}, CompatibleStep d d' →
      CompatibleStep (constructor a b c d) (constructor a b c d'))
    {first second third fourth : CoreTerm}
    (decomposeLeft : ∀ {target},
      CompatibleStep (constructor first second third fourth) target →
      (∃ first', target = constructor first' second third fourth ∧
        CompatibleStep first first') ∨
      (∃ second', target = constructor first second' third fourth ∧
        CompatibleStep second second') ∨
      (∃ third', target = constructor first second third' fourth ∧
        CompatibleStep third third') ∨
      (∃ fourth', target = constructor first second third fourth' ∧
        CompatibleStep fourth fourth'))
    (decomposeRight : ∀ {target},
      CompatibleStep (constructor first second third fourth) target →
      (∃ first', target = constructor first' second third fourth ∧
        CompatibleStep first first') ∨
      (∃ second', target = constructor first second' third fourth ∧
        CompatibleStep second second') ∨
      (∃ third', target = constructor first second third' fourth ∧
        CompatibleStep third third') ∨
      (∃ fourth', target = constructor first second third fourth' ∧
        CompatibleStep fourth fourth'))
    (hfirst : LocallyJoinableAt first) (hsecond : LocallyJoinableAt second)
    (hthird : LocallyJoinableAt third) (hfourth : LocallyJoinableAt fourth) :
    LocallyJoinableAt (constructor first second third fourth) := by
  intro left right hleft hright
  rcases decomposeLeft hleft with ⟨a₁, rfl, ha₁⟩ | ⟨b₁, rfl, hb₁⟩ |
    ⟨c₁, rfl, hc₁⟩ | ⟨d₁, rfl, hd₁⟩
  · rcases decomposeRight hright with ⟨a₂, rfl, ha₂⟩ | ⟨b₂, rfl, hb₂⟩ |
      ⟨c₂, rfl, hc₂⟩ | ⟨d₂, rfl, hd₂⟩
    · obtain ⟨v, p, q⟩ := hfirst ha₁ ha₂
      refine ⟨constructor v second third fourth, ?_, ?_⟩
      · exact MultiStep.map (fun a => constructor a second third fourth)
          (by intro a b h; exact stepFirst h) p
      · exact MultiStep.map (fun a => constructor a second third fourth)
          (by intro a b h; exact stepFirst h) q
    · exact ⟨constructor a₁ b₂ third fourth,
        .tail (stepSecond hb₂) (.refl _), .tail (stepFirst ha₁) (.refl _)⟩
    · exact ⟨constructor a₁ second c₂ fourth,
        .tail (stepThird hc₂) (.refl _), .tail (stepFirst ha₁) (.refl _)⟩
    · exact ⟨constructor a₁ second third d₂,
        .tail (stepFourth hd₂) (.refl _), .tail (stepFirst ha₁) (.refl _)⟩
  · rcases decomposeRight hright with ⟨a₂, rfl, ha₂⟩ | ⟨b₂, rfl, hb₂⟩ |
      ⟨c₂, rfl, hc₂⟩ | ⟨d₂, rfl, hd₂⟩
    · exact ⟨constructor a₂ b₁ third fourth,
        .tail (stepFirst ha₂) (.refl _), .tail (stepSecond hb₁) (.refl _)⟩
    · obtain ⟨v, p, q⟩ := hsecond hb₁ hb₂
      refine ⟨constructor first v third fourth, ?_, ?_⟩
      · exact MultiStep.map (fun b => constructor first b third fourth)
          (by intro a b h; exact stepSecond h) p
      · exact MultiStep.map (fun b => constructor first b third fourth)
          (by intro a b h; exact stepSecond h) q
    · exact ⟨constructor first b₁ c₂ fourth,
        .tail (stepThird hc₂) (.refl _), .tail (stepSecond hb₁) (.refl _)⟩
    · exact ⟨constructor first b₁ third d₂,
        .tail (stepFourth hd₂) (.refl _), .tail (stepSecond hb₁) (.refl _)⟩
  · rcases decomposeRight hright with ⟨a₂, rfl, ha₂⟩ | ⟨b₂, rfl, hb₂⟩ |
      ⟨c₂, rfl, hc₂⟩ | ⟨d₂, rfl, hd₂⟩
    · exact ⟨constructor a₂ second c₁ fourth,
        .tail (stepFirst ha₂) (.refl _), .tail (stepThird hc₁) (.refl _)⟩
    · exact ⟨constructor first b₂ c₁ fourth,
        .tail (stepSecond hb₂) (.refl _), .tail (stepThird hc₁) (.refl _)⟩
    · obtain ⟨v, p, q⟩ := hthird hc₁ hc₂
      refine ⟨constructor first second v fourth, ?_, ?_⟩
      · exact MultiStep.map (fun c => constructor first second c fourth)
          (by intro a b h; exact stepThird h) p
      · exact MultiStep.map (fun c => constructor first second c fourth)
          (by intro a b h; exact stepThird h) q
    · exact ⟨constructor first second c₁ d₂,
        .tail (stepFourth hd₂) (.refl _), .tail (stepThird hc₁) (.refl _)⟩
  · rcases decomposeRight hright with ⟨a₂, rfl, ha₂⟩ | ⟨b₂, rfl, hb₂⟩ |
      ⟨c₂, rfl, hc₂⟩ | ⟨d₂, rfl, hd₂⟩
    · exact ⟨constructor a₂ second third d₁,
        .tail (stepFirst ha₂) (.refl _), .tail (stepFourth hd₁) (.refl _)⟩
    · exact ⟨constructor first b₂ third d₁,
        .tail (stepSecond hb₂) (.refl _), .tail (stepFourth hd₁) (.refl _)⟩
    · exact ⟨constructor first second c₂ d₁,
        .tail (stepThird hc₂) (.refl _), .tail (stepFourth hd₁) (.refl _)⟩
    · obtain ⟨v, p, q⟩ := hfourth hd₁ hd₂
      refine ⟨constructor first second third v, ?_, ?_⟩
      · exact MultiStep.map (fun d => constructor first second third d)
          (by intro a b h; exact stepFourth h) p
      · exact MultiStep.map (fun d => constructor first second third d)
          (by intro a b h; exact stepFourth h) q

theorem CompatibleStep.fourField_pair_joinable_of_decompositions
    (constructor : CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm)
    (stepFirst : ∀ {a a' b c d}, CompatibleStep a a' →
      CompatibleStep (constructor a b c d) (constructor a' b c d))
    (stepSecond : ∀ {a b b' c d}, CompatibleStep b b' →
      CompatibleStep (constructor a b c d) (constructor a b' c d))
    (stepThird : ∀ {a b c c' d}, CompatibleStep c c' →
      CompatibleStep (constructor a b c d) (constructor a b c' d))
    (stepFourth : ∀ {a b c d d'}, CompatibleStep d d' →
      CompatibleStep (constructor a b c d) (constructor a b c d'))
    {first second third fourth targetLeft targetRight : CoreTerm}
    (hleft : CompatibleStep (constructor first second third fourth) targetLeft)
    (hright : CompatibleStep (constructor first second third fourth) targetRight)
    (decomposeLeft :
      (∃ first', targetLeft = constructor first' second third fourth ∧
        CompatibleStep first first') ∨
      (∃ second', targetLeft = constructor first second' third fourth ∧
        CompatibleStep second second') ∨
      (∃ third', targetLeft = constructor first second third' fourth ∧
        CompatibleStep third third') ∨
      (∃ fourth', targetLeft = constructor first second third fourth' ∧
        CompatibleStep fourth fourth'))
    (decomposeRight :
      (∃ first', targetRight = constructor first' second third fourth ∧
        CompatibleStep first first') ∨
      (∃ second', targetRight = constructor first second' third fourth ∧
        CompatibleStep second second') ∨
      (∃ third', targetRight = constructor first second third' fourth ∧
        CompatibleStep third third') ∨
      (∃ fourth', targetRight = constructor first second third fourth' ∧
        CompatibleStep fourth fourth'))
    (hfirst : LocallyJoinableAt first) (hsecond : LocallyJoinableAt second)
    (hthird : LocallyJoinableAt third) (hfourth : LocallyJoinableAt fourth) :
    ∃ common, MultiStep CompatibleStep targetLeft common ∧
      MultiStep CompatibleStep targetRight common := by
  rcases decomposeLeft with ⟨a₁, rfl, ha₁⟩ | ⟨b₁, rfl, hb₁⟩ |
    ⟨c₁, rfl, hc₁⟩ | ⟨d₁, rfl, hd₁⟩
  · rcases decomposeRight with ⟨a₂, rfl, ha₂⟩ | ⟨b₂, rfl, hb₂⟩ |
      ⟨c₂, rfl, hc₂⟩ | ⟨d₂, rfl, hd₂⟩
    · obtain ⟨v, p, q⟩ := hfirst ha₁ ha₂
      refine ⟨constructor v second third fourth, ?_, ?_⟩
      · exact MultiStep.map (fun a => constructor a second third fourth)
          (by intro a b h; exact stepFirst h) p
      · exact MultiStep.map (fun a => constructor a second third fourth)
          (by intro a b h; exact stepFirst h) q
    · exact ⟨constructor a₁ b₂ third fourth,
        .tail (stepSecond hb₂) (.refl _), .tail (stepFirst ha₁) (.refl _)⟩
    · exact ⟨constructor a₁ second c₂ fourth,
        .tail (stepThird hc₂) (.refl _), .tail (stepFirst ha₁) (.refl _)⟩
    · exact ⟨constructor a₁ second third d₂,
        .tail (stepFourth hd₂) (.refl _), .tail (stepFirst ha₁) (.refl _)⟩
  · rcases decomposeRight with ⟨a₂, rfl, ha₂⟩ | ⟨b₂, rfl, hb₂⟩ |
      ⟨c₂, rfl, hc₂⟩ | ⟨d₂, rfl, hd₂⟩
    · exact ⟨constructor a₂ b₁ third fourth,
        .tail (stepFirst ha₂) (.refl _), .tail (stepSecond hb₁) (.refl _)⟩
    · obtain ⟨v, p, q⟩ := hsecond hb₁ hb₂
      refine ⟨constructor first v third fourth, ?_, ?_⟩
      · exact MultiStep.map (fun b => constructor first b third fourth)
          (by intro a b h; exact stepSecond h) p
      · exact MultiStep.map (fun b => constructor first b third fourth)
          (by intro a b h; exact stepSecond h) q
    · exact ⟨constructor first b₁ c₂ fourth,
        .tail (stepThird hc₂) (.refl _), .tail (stepSecond hb₁) (.refl _)⟩
    · exact ⟨constructor first b₁ third d₂,
        .tail (stepFourth hd₂) (.refl _), .tail (stepSecond hb₁) (.refl _)⟩
  · rcases decomposeRight with ⟨a₂, rfl, ha₂⟩ | ⟨b₂, rfl, hb₂⟩ |
      ⟨c₂, rfl, hc₂⟩ | ⟨d₂, rfl, hd₂⟩
    · exact ⟨constructor a₂ second c₁ fourth,
        .tail (stepFirst ha₂) (.refl _), .tail (stepThird hc₁) (.refl _)⟩
    · exact ⟨constructor first b₂ c₁ fourth,
        .tail (stepSecond hb₂) (.refl _), .tail (stepThird hc₁) (.refl _)⟩
    · obtain ⟨v, p, q⟩ := hthird hc₁ hc₂
      refine ⟨constructor first second v fourth, ?_, ?_⟩
      · exact MultiStep.map (fun c => constructor first second c fourth)
          (by intro a b h; exact stepThird h) p
      · exact MultiStep.map (fun c => constructor first second c fourth)
          (by intro a b h; exact stepThird h) q
    · exact ⟨constructor first second c₁ d₂,
        .tail (stepFourth hd₂) (.refl _), .tail (stepThird hc₁) (.refl _)⟩
  · rcases decomposeRight with ⟨a₂, rfl, ha₂⟩ | ⟨b₂, rfl, hb₂⟩ |
      ⟨c₂, rfl, hc₂⟩ | ⟨d₂, rfl, hd₂⟩
    · exact ⟨constructor a₂ second third d₁,
        .tail (stepFirst ha₂) (.refl _), .tail (stepFourth hd₁) (.refl _)⟩
    · exact ⟨constructor first b₂ third d₁,
        .tail (stepSecond hb₂) (.refl _), .tail (stepFourth hd₁) (.refl _)⟩
    · exact ⟨constructor first second c₂ d₁,
        .tail (stepThird hc₂) (.refl _), .tail (stepFourth hd₁) (.refl _)⟩
    · obtain ⟨v, p, q⟩ := hfourth hd₁ hd₂
      refine ⟨constructor first second third v, ?_, ?_⟩
      · exact MultiStep.map (fun d => constructor first second third d)
          (by intro a b h; exact stepFourth h) p
      · exact MultiStep.map (fun d => constructor first second third d)
          (by intro a b h; exact stepFourth h) q

theorem CompatibleStep.sevenField_pair_joinable_of_decompositions
    (constructor : CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm)
    (stepFirst : ∀ {first first' second third fourth fifth sixth seventh}, CompatibleStep first first' →
      CompatibleStep (constructor first second third fourth fifth sixth seventh) (constructor first' second third fourth fifth sixth seventh))
    (stepSecond : ∀ {second second' first third fourth fifth sixth seventh}, CompatibleStep second second' →
      CompatibleStep (constructor first second third fourth fifth sixth seventh) (constructor first second' third fourth fifth sixth seventh))
    (stepThird : ∀ {third third' first second fourth fifth sixth seventh}, CompatibleStep third third' →
      CompatibleStep (constructor first second third fourth fifth sixth seventh) (constructor first second third' fourth fifth sixth seventh))
    (stepFourth : ∀ {fourth fourth' first second third fifth sixth seventh}, CompatibleStep fourth fourth' →
      CompatibleStep (constructor first second third fourth fifth sixth seventh) (constructor first second third fourth' fifth sixth seventh))
    (stepFifth : ∀ {fifth fifth' first second third fourth sixth seventh}, CompatibleStep fifth fifth' →
      CompatibleStep (constructor first second third fourth fifth sixth seventh) (constructor first second third fourth fifth' sixth seventh))
    (stepSixth : ∀ {sixth sixth' first second third fourth fifth seventh}, CompatibleStep sixth sixth' →
      CompatibleStep (constructor first second third fourth fifth sixth seventh) (constructor first second third fourth fifth sixth' seventh))
    (stepSeventh : ∀ {seventh seventh' first second third fourth fifth sixth}, CompatibleStep seventh seventh' →
      CompatibleStep (constructor first second third fourth fifth sixth seventh) (constructor first second third fourth fifth sixth seventh'))
    {first second third fourth fifth sixth seventh targetLeft targetRight}
    (hleft : CompatibleStep (constructor first second third fourth fifth sixth seventh) targetLeft)
    (hright : CompatibleStep (constructor first second third fourth fifth sixth seventh) targetRight)
    (decomposeTargetLeft :
      (∃ first', targetLeft = constructor first' second third fourth fifth sixth seventh ∧
        CompatibleStep first first') ∨
      (∃ second', targetLeft = constructor first second' third fourth fifth sixth seventh ∧
        CompatibleStep second second') ∨
      (∃ third', targetLeft = constructor first second third' fourth fifth sixth seventh ∧
        CompatibleStep third third') ∨
      (∃ fourth', targetLeft = constructor first second third fourth' fifth sixth seventh ∧
        CompatibleStep fourth fourth') ∨
      (∃ fifth', targetLeft = constructor first second third fourth fifth' sixth seventh ∧
        CompatibleStep fifth fifth') ∨
      (∃ sixth', targetLeft = constructor first second third fourth fifth sixth' seventh ∧
        CompatibleStep sixth sixth') ∨
      (∃ seventh', targetLeft = constructor first second third fourth fifth sixth seventh' ∧
        CompatibleStep seventh seventh'))
    (decomposeTargetRight :
      (∃ first', targetRight = constructor first' second third fourth fifth sixth seventh ∧
        CompatibleStep first first') ∨
      (∃ second', targetRight = constructor first second' third fourth fifth sixth seventh ∧
        CompatibleStep second second') ∨
      (∃ third', targetRight = constructor first second third' fourth fifth sixth seventh ∧
        CompatibleStep third third') ∨
      (∃ fourth', targetRight = constructor first second third fourth' fifth sixth seventh ∧
        CompatibleStep fourth fourth') ∨
      (∃ fifth', targetRight = constructor first second third fourth fifth' sixth seventh ∧
        CompatibleStep fifth fifth') ∨
      (∃ sixth', targetRight = constructor first second third fourth fifth sixth' seventh ∧
        CompatibleStep sixth sixth') ∨
      (∃ seventh', targetRight = constructor first second third fourth fifth sixth seventh' ∧
        CompatibleStep seventh seventh'))
    (hfirst : LocallyJoinableAt first)
    (hsecond : LocallyJoinableAt second)
    (hthird : LocallyJoinableAt third)
    (hfourth : LocallyJoinableAt fourth)
    (hfifth : LocallyJoinableAt fifth)
    (hsixth : LocallyJoinableAt sixth)
    (hseventh : LocallyJoinableAt seventh)
    : ∃ common, MultiStep CompatibleStep targetLeft common ∧
      MultiStep CompatibleStep targetRight common := by
  rcases decomposeTargetLeft with ⟨first₁, rfl, hfirst₁⟩ |
    ⟨second₁, rfl, hsecond₁⟩ |
    ⟨third₁, rfl, hthird₁⟩ |
    ⟨fourth₁, rfl, hfourth₁⟩ |
    ⟨fifth₁, rfl, hfifth₁⟩ |
    ⟨sixth₁, rfl, hsixth₁⟩ |
    ⟨seventh₁, rfl, hseventh₁⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩ |
      ⟨seventh₂, rfl, hseventh₂⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hfirst hfirst₁ hfirst₂
      refine ⟨constructor commonField second third fourth fifth sixth seventh, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor commonField second third fourth fifth sixth seventh)
          (by intro a b h; exact stepFirst h) path₁
      · exact MultiStep.map (fun commonField => constructor commonField second third fourth fifth sixth seventh)
          (by intro a b h; exact stepFirst h) path₂
    · exact ⟨constructor first₁ second₂ third fourth fifth sixth seventh,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · exact ⟨constructor first₁ second third₂ fourth fifth sixth seventh,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · exact ⟨constructor first₁ second third fourth₂ fifth sixth seventh,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · exact ⟨constructor first₁ second third fourth fifth₂ sixth seventh,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · exact ⟨constructor first₁ second third fourth fifth sixth₂ seventh,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · exact ⟨constructor first₁ second third fourth fifth sixth seventh₂,
        .tail (stepSeventh hseventh₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩ |
      ⟨seventh₂, rfl, hseventh₂⟩
    · exact ⟨constructor first₂ second₁ third fourth fifth sixth seventh,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hsecond hsecond₁ hsecond₂
      refine ⟨constructor first commonField third fourth fifth sixth seventh, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first commonField third fourth fifth sixth seventh)
          (by intro a b h; exact stepSecond h) path₁
      · exact MultiStep.map (fun commonField => constructor first commonField third fourth fifth sixth seventh)
          (by intro a b h; exact stepSecond h) path₂
    · exact ⟨constructor first second₁ third₂ fourth fifth sixth seventh,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · exact ⟨constructor first second₁ third fourth₂ fifth sixth seventh,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · exact ⟨constructor first second₁ third fourth fifth₂ sixth seventh,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · exact ⟨constructor first second₁ third fourth fifth sixth₂ seventh,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · exact ⟨constructor first second₁ third fourth fifth sixth seventh₂,
        .tail (stepSeventh hseventh₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩ |
      ⟨seventh₂, rfl, hseventh₂⟩
    · exact ⟨constructor first₂ second third₁ fourth fifth sixth seventh,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · exact ⟨constructor first second₂ third₁ fourth fifth sixth seventh,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hthird hthird₁ hthird₂
      refine ⟨constructor first second commonField fourth fifth sixth seventh, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first second commonField fourth fifth sixth seventh)
          (by intro a b h; exact stepThird h) path₁
      · exact MultiStep.map (fun commonField => constructor first second commonField fourth fifth sixth seventh)
          (by intro a b h; exact stepThird h) path₂
    · exact ⟨constructor first second third₁ fourth₂ fifth sixth seventh,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · exact ⟨constructor first second third₁ fourth fifth₂ sixth seventh,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · exact ⟨constructor first second third₁ fourth fifth sixth₂ seventh,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · exact ⟨constructor first second third₁ fourth fifth sixth seventh₂,
        .tail (stepSeventh hseventh₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩ |
      ⟨seventh₂, rfl, hseventh₂⟩
    · exact ⟨constructor first₂ second third fourth₁ fifth sixth seventh,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
    · exact ⟨constructor first second₂ third fourth₁ fifth sixth seventh,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
    · exact ⟨constructor first second third₂ fourth₁ fifth sixth seventh,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hfourth hfourth₁ hfourth₂
      refine ⟨constructor first second third commonField fifth sixth seventh, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first second third commonField fifth sixth seventh)
          (by intro a b h; exact stepFourth h) path₁
      · exact MultiStep.map (fun commonField => constructor first second third commonField fifth sixth seventh)
          (by intro a b h; exact stepFourth h) path₂
    · exact ⟨constructor first second third fourth₁ fifth₂ sixth seventh,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth₁ fifth sixth₂ seventh,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth₁ fifth sixth seventh₂,
        .tail (stepSeventh hseventh₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩ |
      ⟨seventh₂, rfl, hseventh₂⟩
    · exact ⟨constructor first₂ second third fourth fifth₁ sixth seventh,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
    · exact ⟨constructor first second₂ third fourth fifth₁ sixth seventh,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
    · exact ⟨constructor first second third₂ fourth fifth₁ sixth seventh,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth₂ fifth₁ sixth seventh,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hfifth hfifth₁ hfifth₂
      refine ⟨constructor first second third fourth commonField sixth seventh, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first second third fourth commonField sixth seventh)
          (by intro a b h; exact stepFifth h) path₁
      · exact MultiStep.map (fun commonField => constructor first second third fourth commonField sixth seventh)
          (by intro a b h; exact stepFifth h) path₂
    · exact ⟨constructor first second third fourth fifth₁ sixth₂ seventh,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth fifth₁ sixth seventh₂,
        .tail (stepSeventh hseventh₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩ |
      ⟨seventh₂, rfl, hseventh₂⟩
    · exact ⟨constructor first₂ second third fourth fifth sixth₁ seventh,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · exact ⟨constructor first second₂ third fourth fifth sixth₁ seventh,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · exact ⟨constructor first second third₂ fourth fifth sixth₁ seventh,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth₂ fifth sixth₁ seventh,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth fifth₂ sixth₁ seventh,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hsixth hsixth₁ hsixth₂
      refine ⟨constructor first second third fourth fifth commonField seventh, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first second third fourth fifth commonField seventh)
          (by intro a b h; exact stepSixth h) path₁
      · exact MultiStep.map (fun commonField => constructor first second third fourth fifth commonField seventh)
          (by intro a b h; exact stepSixth h) path₂
    · exact ⟨constructor first second third fourth fifth sixth₁ seventh₂,
        .tail (stepSeventh hseventh₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩ |
      ⟨seventh₂, rfl, hseventh₂⟩
    · exact ⟨constructor first₂ second third fourth fifth sixth seventh₁,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepSeventh hseventh₁) (.refl _)⟩
    · exact ⟨constructor first second₂ third fourth fifth sixth seventh₁,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepSeventh hseventh₁) (.refl _)⟩
    · exact ⟨constructor first second third₂ fourth fifth sixth seventh₁,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepSeventh hseventh₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth₂ fifth sixth seventh₁,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepSeventh hseventh₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth fifth₂ sixth seventh₁,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepSeventh hseventh₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth fifth sixth₂ seventh₁,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepSeventh hseventh₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hseventh hseventh₁ hseventh₂
      refine ⟨constructor first second third fourth fifth sixth commonField, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first second third fourth fifth sixth commonField)
          (by intro a b h; exact stepSeventh h) path₁
      · exact MultiStep.map (fun commonField => constructor first second third fourth fifth sixth commonField)
          (by intro a b h; exact stepSeventh h) path₂

theorem CompatibleStep.sixField_pair_joinable_of_decompositions
    (constructor : CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm)
    (stepFirst : ∀ {first first' second third fourth fifth sixth}, CompatibleStep first first' →
      CompatibleStep (constructor first second third fourth fifth sixth) (constructor first' second third fourth fifth sixth))
    (stepSecond : ∀ {second second' first third fourth fifth sixth}, CompatibleStep second second' →
      CompatibleStep (constructor first second third fourth fifth sixth) (constructor first second' third fourth fifth sixth))
    (stepThird : ∀ {third third' first second fourth fifth sixth}, CompatibleStep third third' →
      CompatibleStep (constructor first second third fourth fifth sixth) (constructor first second third' fourth fifth sixth))
    (stepFourth : ∀ {fourth fourth' first second third fifth sixth}, CompatibleStep fourth fourth' →
      CompatibleStep (constructor first second third fourth fifth sixth) (constructor first second third fourth' fifth sixth))
    (stepFifth : ∀ {fifth fifth' first second third fourth sixth}, CompatibleStep fifth fifth' →
      CompatibleStep (constructor first second third fourth fifth sixth) (constructor first second third fourth fifth' sixth))
    (stepSixth : ∀ {sixth sixth' first second third fourth fifth}, CompatibleStep sixth sixth' →
      CompatibleStep (constructor first second third fourth fifth sixth) (constructor first second third fourth fifth sixth'))
    {first second third fourth fifth sixth targetLeft targetRight}
    (hleft : CompatibleStep (constructor first second third fourth fifth sixth) targetLeft)
    (hright : CompatibleStep (constructor first second third fourth fifth sixth) targetRight)
    (decomposeTargetLeft :
      (∃ first', targetLeft = constructor first' second third fourth fifth sixth ∧
        CompatibleStep first first') ∨
      (∃ second', targetLeft = constructor first second' third fourth fifth sixth ∧
        CompatibleStep second second') ∨
      (∃ third', targetLeft = constructor first second third' fourth fifth sixth ∧
        CompatibleStep third third') ∨
      (∃ fourth', targetLeft = constructor first second third fourth' fifth sixth ∧
        CompatibleStep fourth fourth') ∨
      (∃ fifth', targetLeft = constructor first second third fourth fifth' sixth ∧
        CompatibleStep fifth fifth') ∨
      (∃ sixth', targetLeft = constructor first second third fourth fifth sixth' ∧
        CompatibleStep sixth sixth'))
    (decomposeTargetRight :
      (∃ first', targetRight = constructor first' second third fourth fifth sixth ∧
        CompatibleStep first first') ∨
      (∃ second', targetRight = constructor first second' third fourth fifth sixth ∧
        CompatibleStep second second') ∨
      (∃ third', targetRight = constructor first second third' fourth fifth sixth ∧
        CompatibleStep third third') ∨
      (∃ fourth', targetRight = constructor first second third fourth' fifth sixth ∧
        CompatibleStep fourth fourth') ∨
      (∃ fifth', targetRight = constructor first second third fourth fifth' sixth ∧
        CompatibleStep fifth fifth') ∨
      (∃ sixth', targetRight = constructor first second third fourth fifth sixth' ∧
        CompatibleStep sixth sixth'))
    (hfirst : LocallyJoinableAt first)
    (hsecond : LocallyJoinableAt second)
    (hthird : LocallyJoinableAt third)
    (hfourth : LocallyJoinableAt fourth)
    (hfifth : LocallyJoinableAt fifth)
    (hsixth : LocallyJoinableAt sixth)
    : ∃ common, MultiStep CompatibleStep targetLeft common ∧
      MultiStep CompatibleStep targetRight common := by
  rcases decomposeTargetLeft with ⟨first₁, rfl, hfirst₁⟩ |
    ⟨second₁, rfl, hsecond₁⟩ |
    ⟨third₁, rfl, hthird₁⟩ |
    ⟨fourth₁, rfl, hfourth₁⟩ |
    ⟨fifth₁, rfl, hfifth₁⟩ |
    ⟨sixth₁, rfl, hsixth₁⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hfirst hfirst₁ hfirst₂
      refine ⟨constructor commonField second third fourth fifth sixth, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor commonField second third fourth fifth sixth)
          (by intro a b h; exact stepFirst h) path₁
      · exact MultiStep.map (fun commonField => constructor commonField second third fourth fifth sixth)
          (by intro a b h; exact stepFirst h) path₂
    · exact ⟨constructor first₁ second₂ third fourth fifth sixth,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · exact ⟨constructor first₁ second third₂ fourth fifth sixth,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · exact ⟨constructor first₁ second third fourth₂ fifth sixth,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · exact ⟨constructor first₁ second third fourth fifth₂ sixth,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
    · exact ⟨constructor first₁ second third fourth fifth sixth₂,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepFirst hfirst₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩
    · exact ⟨constructor first₂ second₁ third fourth fifth sixth,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hsecond hsecond₁ hsecond₂
      refine ⟨constructor first commonField third fourth fifth sixth, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first commonField third fourth fifth sixth)
          (by intro a b h; exact stepSecond h) path₁
      · exact MultiStep.map (fun commonField => constructor first commonField third fourth fifth sixth)
          (by intro a b h; exact stepSecond h) path₂
    · exact ⟨constructor first second₁ third₂ fourth fifth sixth,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · exact ⟨constructor first second₁ third fourth₂ fifth sixth,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · exact ⟨constructor first second₁ third fourth fifth₂ sixth,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
    · exact ⟨constructor first second₁ third fourth fifth sixth₂,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepSecond hsecond₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩
    · exact ⟨constructor first₂ second third₁ fourth fifth sixth,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · exact ⟨constructor first second₂ third₁ fourth fifth sixth,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hthird hthird₁ hthird₂
      refine ⟨constructor first second commonField fourth fifth sixth, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first second commonField fourth fifth sixth)
          (by intro a b h; exact stepThird h) path₁
      · exact MultiStep.map (fun commonField => constructor first second commonField fourth fifth sixth)
          (by intro a b h; exact stepThird h) path₂
    · exact ⟨constructor first second third₁ fourth₂ fifth sixth,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · exact ⟨constructor first second third₁ fourth fifth₂ sixth,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
    · exact ⟨constructor first second third₁ fourth fifth sixth₂,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepThird hthird₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩
    · exact ⟨constructor first₂ second third fourth₁ fifth sixth,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
    · exact ⟨constructor first second₂ third fourth₁ fifth sixth,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
    · exact ⟨constructor first second third₂ fourth₁ fifth sixth,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hfourth hfourth₁ hfourth₂
      refine ⟨constructor first second third commonField fifth sixth, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first second third commonField fifth sixth)
          (by intro a b h; exact stepFourth h) path₁
      · exact MultiStep.map (fun commonField => constructor first second third commonField fifth sixth)
          (by intro a b h; exact stepFourth h) path₂
    · exact ⟨constructor first second third fourth₁ fifth₂ sixth,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth₁ fifth sixth₂,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepFourth hfourth₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩
    · exact ⟨constructor first₂ second third fourth fifth₁ sixth,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
    · exact ⟨constructor first second₂ third fourth fifth₁ sixth,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
    · exact ⟨constructor first second third₂ fourth fifth₁ sixth,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth₂ fifth₁ sixth,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hfifth hfifth₁ hfifth₂
      refine ⟨constructor first second third fourth commonField sixth, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first second third fourth commonField sixth)
          (by intro a b h; exact stepFifth h) path₁
      · exact MultiStep.map (fun commonField => constructor first second third fourth commonField sixth)
          (by intro a b h; exact stepFifth h) path₂
    · exact ⟨constructor first second third fourth fifth₁ sixth₂,
        .tail (stepSixth hsixth₂) (.refl _),
        .tail (stepFifth hfifth₁) (.refl _)⟩
  · rcases decomposeTargetRight with ⟨first₂, rfl, hfirst₂⟩ |
      ⟨second₂, rfl, hsecond₂⟩ |
      ⟨third₂, rfl, hthird₂⟩ |
      ⟨fourth₂, rfl, hfourth₂⟩ |
      ⟨fifth₂, rfl, hfifth₂⟩ |
      ⟨sixth₂, rfl, hsixth₂⟩
    · exact ⟨constructor first₂ second third fourth fifth sixth₁,
        .tail (stepFirst hfirst₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · exact ⟨constructor first second₂ third fourth fifth sixth₁,
        .tail (stepSecond hsecond₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · exact ⟨constructor first second third₂ fourth fifth sixth₁,
        .tail (stepThird hthird₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth₂ fifth sixth₁,
        .tail (stepFourth hfourth₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · exact ⟨constructor first second third fourth fifth₂ sixth₁,
        .tail (stepFifth hfifth₂) (.refl _),
        .tail (stepSixth hsixth₁) (.refl _)⟩
    · obtain ⟨commonField, path₁, path₂⟩ := hsixth hsixth₁ hsixth₂
      refine ⟨constructor first second third fourth fifth commonField, ?_, ?_⟩
      · exact MultiStep.map (fun commonField => constructor first second third fourth fifth commonField)
          (by intro a b h; exact stepSixth h) path₁
      · exact MultiStep.map (fun commonField => constructor first second third fourth fifth commonField)
          (by intro a b h; exact stepSixth h) path₂

theorem CompatibleStep.sixField_locally_joinable_of_decomposition
    (constructor : CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm)
    (stepFirst : ∀ {first first' second third fourth fifth sixth}, CompatibleStep first first' →
      CompatibleStep (constructor first second third fourth fifth sixth)
        (constructor first' second third fourth fifth sixth))
    (stepSecond : ∀ {second second' first third fourth fifth sixth}, CompatibleStep second second' →
      CompatibleStep (constructor first second third fourth fifth sixth)
        (constructor first second' third fourth fifth sixth))
    (stepThird : ∀ {third third' first second fourth fifth sixth}, CompatibleStep third third' →
      CompatibleStep (constructor first second third fourth fifth sixth)
        (constructor first second third' fourth fifth sixth))
    (stepFourth : ∀ {fourth fourth' first second third fifth sixth}, CompatibleStep fourth fourth' →
      CompatibleStep (constructor first second third fourth fifth sixth)
        (constructor first second third fourth' fifth sixth))
    (stepFifth : ∀ {fifth fifth' first second third fourth sixth}, CompatibleStep fifth fifth' →
      CompatibleStep (constructor first second third fourth fifth sixth)
        (constructor first second third fourth fifth' sixth))
    (stepSixth : ∀ {sixth sixth' first second third fourth fifth}, CompatibleStep sixth sixth' →
      CompatibleStep (constructor first second third fourth fifth sixth)
        (constructor first second third fourth fifth sixth'))
    {first second third fourth fifth sixth : CoreTerm}
    (decompose : ∀ {target}, CompatibleStep (constructor first second third fourth fifth sixth) target →
      (∃ first', target = constructor first' second third fourth fifth sixth ∧
        CompatibleStep first first') ∨
      (∃ second', target = constructor first second' third fourth fifth sixth ∧
        CompatibleStep second second') ∨
      (∃ third', target = constructor first second third' fourth fifth sixth ∧
        CompatibleStep third third') ∨
      (∃ fourth', target = constructor first second third fourth' fifth sixth ∧
        CompatibleStep fourth fourth') ∨
      (∃ fifth', target = constructor first second third fourth fifth' sixth ∧
        CompatibleStep fifth fifth') ∨
      (∃ sixth', target = constructor first second third fourth fifth sixth' ∧
        CompatibleStep sixth sixth'))
    (hfirst : LocallyJoinableAt first) (hsecond : LocallyJoinableAt second)
    (hthird : LocallyJoinableAt third) (hfourth : LocallyJoinableAt fourth)
    (hfifth : LocallyJoinableAt fifth) (hsixth : LocallyJoinableAt sixth) :
    LocallyJoinableAt (constructor first second third fourth fifth sixth) := by
  intro targetLeft targetRight hleft hright
  exact CompatibleStep.sixField_pair_joinable_of_decompositions
    constructor stepFirst stepSecond stepThird stepFourth stepFifth stepSixth
    hleft hright (decompose hleft) (decompose hright)
    hfirst hsecond hthird hfourth hfifth hsixth

theorem CompatibleStep.fourField_locally_joinable
    (constructor : CoreTerm → CoreTerm → CoreTerm → CoreTerm → CoreTerm)
    (stepFirst : ∀ {a a' b c d}, CompatibleStep a a' →
      CompatibleStep (constructor a b c d) (constructor a' b c d))
    (stepSecond : ∀ {a b b' c d}, CompatibleStep b b' →
      CompatibleStep (constructor a b c d) (constructor a b' c d))
    (stepThird : ∀ {a b c c' d}, CompatibleStep c c' →
      CompatibleStep (constructor a b c d) (constructor a b c' d))
    (stepFourth : ∀ {a b c d d'}, CompatibleStep d d' →
      CompatibleStep (constructor a b c d) (constructor a b c d'))
    {first second third fourth : CoreTerm}
    (decompose : ∀ {target},
      CompatibleStep (constructor first second third fourth) target →
      (∃ first', target = constructor first' second third fourth ∧
        CompatibleStep first first') ∨
      (∃ second', target = constructor first second' third fourth ∧
        CompatibleStep second second') ∨
      (∃ third', target = constructor first second third' fourth ∧
        CompatibleStep third third') ∨
      (∃ fourth', target = constructor first second third fourth' ∧
        CompatibleStep fourth fourth'))
    (hfirst : LocallyJoinableAt first) (hsecond : LocallyJoinableAt second)
    (hthird : LocallyJoinableAt third) (hfourth : LocallyJoinableAt fourth) :
    LocallyJoinableAt (constructor first second third fourth) :=
  CompatibleStep.fourField_locally_joinable_of_decompositions
    constructor stepFirst stepSecond stepThird stepFourth decompose decompose
    hfirst hsecond hthird hfourth

theorem CompatibleStep.sumRec_neutral_locally_joinable
    {motive left right target : CoreTerm}
    (hnoInl : ∀ type value, target ≠ .inl type value)
    (hnoInr : ∀ type value, target ≠ .inr type value)
    (hmotive : LocallyJoinableAt motive) (hleft : LocallyJoinableAt left)
    (hright : LocallyJoinableAt right) (htarget : LocallyJoinableAt target) :
    LocallyJoinableAt (.sumRec motive left right target) := by
  change ∀ {result₁ result₂},
    CompatibleStep (.sumRec motive left right target) result₁ →
    CompatibleStep (.sumRec motive left right target) result₂ →
    ∃ common, MultiStep CompatibleStep result₁ common ∧
      MultiStep CompatibleStep result₂ common
  exact CompatibleStep.fourField_locally_joinable
    (fun m l r t => .sumRec m l r t)
    (fun h => CompatibleStep.sumRecMotive h)
    (fun h => CompatibleStep.sumRecLeft h)
    (fun h => CompatibleStep.sumRecRight h)
    (fun h => CompatibleStep.sumRecTarget h)
    (by
      intro result h
      cases h with
      | head hroot =>
          cases hroot with
          | sumRecTarget hnext =>
              exact Or.inr (Or.inr (Or.inr ⟨_, rfl, .head hnext⟩))
          | sumRecInl _ _ _ type value =>
              exact False.elim (hnoInl type value rfl)
          | sumRecInr _ _ _ type value =>
              exact False.elim (hnoInr type value rfl)
      | sumRecMotive hnext => exact Or.inl ⟨_, rfl, hnext⟩
      | sumRecLeft hnext => exact Or.inr (Or.inl ⟨_, rfl, hnext⟩)
      | sumRecRight hnext => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hnext⟩))
      | sumRecTarget hnext =>
          exact Or.inr (Or.inr (Or.inr ⟨_, rfl, hnext⟩)))
    hmotive hleft hright htarget

theorem CompatibleStep.succ_locally_joinable {number : CoreTerm}
    (hnumber : LocallyJoinableAt number) :
    LocallyJoinableAt (.succ number) := by
  exact CompatibleStep.oneField_locally_joinable .succ CompatibleStep.succ
    (fun h => CompatibleStep.succ_components h) hnumber

theorem CompatibleStep.pair_locally_joinable {type first second : CoreTerm}
    (htype : LocallyJoinableAt type) (hfirst : LocallyJoinableAt first)
    (hsecond : LocallyJoinableAt second) :
    LocallyJoinableAt (.pair type first second) := by
  exact CompatibleStep.threeField_locally_joinable .pair
    CompatibleStep.pairType CompatibleStep.pairFirst CompatibleStep.pairSecond
    (fun h => CompatibleStep.pair_components h) htype hfirst hsecond

theorem CompatibleStep.refl_locally_joinable {type value : CoreTerm}
    (htype : LocallyJoinableAt type) (hvalue : LocallyJoinableAt value) :
    LocallyJoinableAt (.refl type value) := by
  exact CompatibleStep.twoField_locally_joinable .refl
    CompatibleStep.reflType CompatibleStep.reflValue
    (fun h => CompatibleStep.refl_components h) htype hvalue

theorem CompatibleStep.inl_locally_joinable {type value : CoreTerm}
    (htype : LocallyJoinableAt type) (hvalue : LocallyJoinableAt value) :
    LocallyJoinableAt (.inl type value) := by
  exact CompatibleStep.twoField_locally_joinable .inl
    CompatibleStep.inlType CompatibleStep.inlValue
    (fun h => CompatibleStep.inl_components h) htype hvalue

theorem CompatibleStep.inr_locally_joinable {type value : CoreTerm}
    (htype : LocallyJoinableAt type) (hvalue : LocallyJoinableAt value) :
    LocallyJoinableAt (.inr type value) := by
  exact CompatibleStep.twoField_locally_joinable .inr
    CompatibleStep.inrType CompatibleStep.inrValue
    (fun h => CompatibleStep.inr_components h) htype hvalue

theorem CompatibleStep.emptyRec_locally_joinable {motive proof : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hproof : LocallyJoinableAt proof) :
    LocallyJoinableAt (.emptyRec motive proof) := by
  exact CompatibleStep.twoField_locally_joinable .emptyRec
    CompatibleStep.emptyRecMotive CompatibleStep.emptyRecProof
    (fun h => CompatibleStep.emptyRec_components h) hmotive hproof

theorem CompatibleStep.unitRec_locally_joinable_of_ne_star
    {motive proof value : CoreTerm} (hvalue : value ≠ .star)
    (hmotive : LocallyJoinableAt motive) (hproof : LocallyJoinableAt proof)
    (hvalueLocal : LocallyJoinableAt value) :
    LocallyJoinableAt (.unitRec motive proof value) := by
  exact CompatibleStep.threeField_locally_joinable .unitRec
    CompatibleStep.unitRecMotive CompatibleStep.unitRecProof CompatibleStep.unitRecValue
    (fun h => CompatibleStep.unitRec_components_of_ne_star hvalue h)
    hmotive hproof hvalueLocal

theorem CompatibleStep.pi_locally_joinable {domain codomain : CoreTerm}
    (hdomain : LocallyJoinableAt domain)
    (hcodomain : LocallyJoinableAt codomain) :
    LocallyJoinableAt (.pi domain codomain) := by
  intro left right hleft hright
  rcases CompatibleStep.pi_components hleft with
    ⟨domain₁, hleftEq, hdomain₁⟩ | ⟨codomain₁, hleftEq, hcodomain₁⟩
  · subst left
    rcases CompatibleStep.pi_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨codomain₂, hrightEq, hcodomain₂⟩
    · subst right
      obtain ⟨common, h₁, h₂⟩ := hdomain hdomain₁ hdomain₂
      refine ⟨.pi common codomain, ?_, ?_⟩
      · exact MultiStep.map (fun value => .pi value codomain)
          (by intro a b h; exact CompatibleStep.piDomain h) h₁
      · exact MultiStep.map (fun value => .pi value codomain)
          (by intro a b h; exact CompatibleStep.piDomain h) h₂
    · subst right
      exact ⟨.pi domain₁ codomain₂,
        .tail (.piCodomain hcodomain₂) (.refl _),
        .tail (.piDomain hdomain₁) (.refl _)⟩
  · subst left
    rcases CompatibleStep.pi_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨codomain₂, hrightEq, hcodomain₂⟩
    · subst right
      exact ⟨.pi domain₂ codomain₁,
        .tail (.piDomain hdomain₂) (.refl _),
        .tail (.piCodomain hcodomain₁) (.refl _)⟩
    · subst right
      obtain ⟨common, h₁, h₂⟩ := hcodomain hcodomain₁ hcodomain₂
      refine ⟨.pi domain common, ?_, ?_⟩
      · exact MultiStep.map (fun value => .pi domain value)
          (by intro a b h; exact CompatibleStep.piCodomain h) h₁
      · exact MultiStep.map (fun value => .pi domain value)
          (by intro a b h; exact CompatibleStep.piCodomain h) h₂

theorem CompatibleStep.lam_locally_joinable {domain body : CoreTerm}
    (hdomain : LocallyJoinableAt domain) (hbody : LocallyJoinableAt body) :
    LocallyJoinableAt (.lam domain body) := by
  intro left right hleft hright
  rcases CompatibleStep.lam_components hleft with
    ⟨domain₁, hleftEq, hdomain₁⟩ | ⟨body₁, hleftEq, hbody₁⟩
  · subst left
    rcases CompatibleStep.lam_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨body₂, hrightEq, hbody₂⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hdomain hdomain₁ hdomain₂
      refine ⟨.lam common body, ?_, ?_⟩
      · exact MultiStep.map (fun value => .lam value body)
          (by intro a b h; exact CompatibleStep.lamDomain h) hpath₁
      · exact MultiStep.map (fun value => .lam value body)
          (by intro a b h; exact CompatibleStep.lamDomain h) hpath₂
    · subst right
      exact ⟨.lam domain₁ body₂,
        .tail (.lamBody hbody₂) (.refl _), .tail (.lamDomain hdomain₁) (.refl _)⟩
  · subst left
    rcases CompatibleStep.lam_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨body₂, hrightEq, hbody₂⟩
    · subst right
      exact ⟨.lam domain₂ body₁,
        .tail (.lamDomain hdomain₂) (.refl _), .tail (.lamBody hbody₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hbody hbody₁ hbody₂
      refine ⟨.lam domain common, ?_, ?_⟩
      · exact MultiStep.map (fun value => .lam domain value)
          (by intro a b h; exact CompatibleStep.lamBody h) hpath₁
      · exact MultiStep.map (fun value => .lam domain value)
          (by intro a b h; exact CompatibleStep.lamBody h) hpath₂

theorem CompatibleStep.sigma_locally_joinable {domain codomain : CoreTerm}
    (hdomain : LocallyJoinableAt domain) (hcodomain : LocallyJoinableAt codomain) :
    LocallyJoinableAt (.sigma domain codomain) := by
  intro left right hleft hright
  rcases CompatibleStep.sigma_components hleft with
    ⟨domain₁, hleftEq, hdomain₁⟩ | ⟨codomain₁, hleftEq, hcodomain₁⟩
  · subst left
    rcases CompatibleStep.sigma_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨codomain₂, hrightEq, hcodomain₂⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hdomain hdomain₁ hdomain₂
      refine ⟨.sigma common codomain, ?_, ?_⟩
      · exact MultiStep.map (fun value => .sigma value codomain)
          (by intro a b h; exact CompatibleStep.sigmaDomain h) hpath₁
      · exact MultiStep.map (fun value => .sigma value codomain)
          (by intro a b h; exact CompatibleStep.sigmaDomain h) hpath₂
    · subst right
      exact ⟨.sigma domain₁ codomain₂,
        .tail (.sigmaCodomain hcodomain₂) (.refl _),
        .tail (.sigmaDomain hdomain₁) (.refl _)⟩
  · subst left
    rcases CompatibleStep.sigma_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨codomain₂, hrightEq, hcodomain₂⟩
    · subst right
      exact ⟨.sigma domain₂ codomain₁,
        .tail (.sigmaDomain hdomain₂) (.refl _),
        .tail (.sigmaCodomain hcodomain₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hcodomain hcodomain₁ hcodomain₂
      refine ⟨.sigma domain common, ?_, ?_⟩
      · exact MultiStep.map (fun value => .sigma domain value)
          (by intro a b h; exact CompatibleStep.sigmaCodomain h) hpath₁
      · exact MultiStep.map (fun value => .sigma domain value)
          (by intro a b h; exact CompatibleStep.sigmaCodomain h) hpath₂

theorem CompatibleStep.sum_locally_joinable {left right : CoreTerm}
    (hleftField : LocallyJoinableAt left) (hrightField : LocallyJoinableAt right) :
    LocallyJoinableAt (.sum left right) := by
  intro first second hfirst hsecond
  rcases CompatibleStep.sum_components hfirst with
    ⟨left₁, hfirstEq, hleft₁⟩ | ⟨right₁, hfirstEq, hright₁⟩
  · subst first
    rcases CompatibleStep.sum_components hsecond with
      ⟨left₂, hsecondEq, hleft₂⟩ | ⟨right₂, hsecondEq, hright₂⟩
    · subst second
      obtain ⟨common, hpath₁, hpath₂⟩ := hleftField hleft₁ hleft₂
      refine ⟨.sum common right, ?_, ?_⟩
      · exact MultiStep.map (fun value => .sum value right)
          (by intro a b h; exact CompatibleStep.sumLeft h) hpath₁
      · exact MultiStep.map (fun value => .sum value right)
          (by intro a b h; exact CompatibleStep.sumLeft h) hpath₂
    · subst second
      exact ⟨.sum left₁ right₂,
        .tail (.sumRight hright₂) (.refl _),
        .tail (.sumLeft hleft₁) (.refl _)⟩
  · subst first
    rcases CompatibleStep.sum_components hsecond with
      ⟨left₂, hsecondEq, hleft₂⟩ | ⟨right₂, hsecondEq, hright₂⟩
    · subst second
      exact ⟨.sum left₂ right₁,
        .tail (.sumLeft hleft₂) (.refl _),
        .tail (.sumRight hright₁) (.refl _)⟩
    · subst second
      obtain ⟨common, hpath₁, hpath₂⟩ := hrightField hright₁ hright₂
      refine ⟨.sum left common, ?_, ?_⟩
      · exact MultiStep.map (fun value => .sum left value)
          (by intro a b h; exact CompatibleStep.sumRight h) hpath₁
      · exact MultiStep.map (fun value => .sum left value)
          (by intro a b h; exact CompatibleStep.sumRight h) hpath₂

theorem CompatibleStep.eq_locally_joinable {type left right : CoreTerm}
    (htype : LocallyJoinableAt type) (hleftField : LocallyJoinableAt left)
    (hrightField : LocallyJoinableAt right) :
    LocallyJoinableAt (.eq type left right) := by
  intro first second hfirst hsecond
  rcases CompatibleStep.eq_components hfirst with
    ⟨type₁, hfirstEq, htype₁⟩ |
    ⟨left₁, hfirstEq, hleft₁⟩ |
    ⟨right₁, hfirstEq, hright₁⟩
  · subst first
    rcases CompatibleStep.eq_components hsecond with
      ⟨type₂, hsecondEq, htype₂⟩ |
      ⟨left₂, hsecondEq, hleft₂⟩ |
      ⟨right₂, hsecondEq, hright₂⟩
    · subst second
      obtain ⟨common, hpath₁, hpath₂⟩ := htype htype₁ htype₂
      refine ⟨.eq common left right, ?_, ?_⟩
      · exact MultiStep.map (fun value => .eq value left right)
          (by intro a b h; exact CompatibleStep.eqType h) hpath₁
      · exact MultiStep.map (fun value => .eq value left right)
          (by intro a b h; exact CompatibleStep.eqType h) hpath₂
    · subst second
      exact ⟨.eq type₁ left₂ right,
        .tail (.eqLeft hleft₂) (.refl _),
        .tail (.eqType htype₁) (.refl _)⟩
    · subst second
      exact ⟨.eq type₁ left right₂,
        .tail (.eqRight hright₂) (.refl _),
        .tail (.eqType htype₁) (.refl _)⟩
  · subst first
    rcases CompatibleStep.eq_components hsecond with
      ⟨type₂, hsecondEq, htype₂⟩ |
      ⟨left₂, hsecondEq, hleft₂⟩ |
      ⟨right₂, hsecondEq, hright₂⟩
    · subst second
      exact ⟨.eq type₂ left₁ right,
        .tail (.eqType htype₂) (.refl _),
        .tail (.eqLeft hleft₁) (.refl _)⟩
    · subst second
      obtain ⟨common, hpath₁, hpath₂⟩ := hleftField hleft₁ hleft₂
      refine ⟨.eq type common right, ?_, ?_⟩
      · exact MultiStep.map (fun value => .eq type value right)
          (by intro a b h; exact CompatibleStep.eqLeft h) hpath₁
      · exact MultiStep.map (fun value => .eq type value right)
          (by intro a b h; exact CompatibleStep.eqLeft h) hpath₂
    · subst second
      exact ⟨.eq type left₁ right₂,
        .tail (.eqRight hright₂) (.refl _),
        .tail (.eqLeft hleft₁) (.refl _)⟩
  · subst first
    rcases CompatibleStep.eq_components hsecond with
      ⟨type₂, hsecondEq, htype₂⟩ |
      ⟨left₂, hsecondEq, hleft₂⟩ |
      ⟨right₂, hsecondEq, hright₂⟩
    · subst second
      exact ⟨.eq type₂ left right₁,
        .tail (.eqType htype₂) (.refl _),
        .tail (.eqRight hright₁) (.refl _)⟩
    · subst second
      exact ⟨.eq type left₂ right₁,
        .tail (.eqLeft hleft₂) (.refl _),
        .tail (.eqRight hright₁) (.refl _)⟩
    · subst second
      obtain ⟨common, hpath₁, hpath₂⟩ := hrightField hright₁ hright₂
      refine ⟨.eq type left common, ?_, ?_⟩
      · exact MultiStep.map (fun value => .eq type left value)
          (by intro a b h; exact CompatibleStep.eqRight h) hpath₁
      · exact MultiStep.map (fun value => .eq type left value)
          (by intro a b h; exact CompatibleStep.eqRight h) hpath₂

theorem CompatibleStep.unitRec_motive_peak
    {motive motive' proof : CoreTerm}
    (hmotive : CompatibleStep motive motive') :
    ∃ common,
      CompatibleStep (.unitRec motive proof .star) proof ∧
      CompatibleStep (.unitRec motive proof .star) (.unitRec motive' proof .star) ∧
      MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep (.unitRec motive' proof .star) common := by
  exact ⟨proof, .head (.unitRecStar motive proof), .unitRecMotive hmotive,
    .refl _, .tail (.head (.unitRecStar motive' proof)) (.refl _)⟩

theorem CompatibleStep.unitRec_proof_peak
    {motive proof proof' : CoreTerm}
    (hproof : CompatibleStep proof proof') :
    ∃ common,
      CompatibleStep (.unitRec motive proof .star) proof ∧
      CompatibleStep (.unitRec motive proof .star) (.unitRec motive proof' .star) ∧
      MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep (.unitRec motive proof' .star) common := by
  exact ⟨proof', .head (.unitRecStar motive proof), .unitRecProof hproof,
    .tail hproof (.refl _), .tail (.head (.unitRecStar motive proof')) (.refl _)⟩

theorem CompatibleStep.unitRec_locally_joinable_star
    {motive proof : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hproof : LocallyJoinableAt proof) :
    LocallyJoinableAt (.unitRec motive proof .star) := by
  intro left right hleft hright
  rcases CompatibleStep.unitRec_star_components hleft with
    ⟨motive₁, hleftEq, hmotive₁⟩ | ⟨proof₁, hleftEq, hproof₁⟩ | hleftEq
  · subst left
    rcases CompatibleStep.unitRec_star_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨proof₂, hrightEq, hproof₂⟩ | hrightEq
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hmotive hmotive₁ hmotive₂
      refine ⟨.unitRec common proof .star, ?_, ?_⟩
      · exact MultiStep.map (fun value => .unitRec value proof .star)
          (by intro a b h; exact CompatibleStep.unitRecMotive h) hpath₁
      · exact MultiStep.map (fun value => .unitRec value proof .star)
          (by intro a b h; exact CompatibleStep.unitRecMotive h) hpath₂
    · subst right
      exact ⟨.unitRec motive₁ proof₂ .star,
        .tail (.unitRecProof hproof₂) (.refl _),
        .tail (.unitRecMotive hmotive₁) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.unitRec_motive_peak hmotive₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.unitRec_star_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨proof₂, hrightEq, hproof₂⟩ | hrightEq
    · subst right
      exact ⟨.unitRec motive₂ proof₁ .star,
        .tail (.unitRecMotive hmotive₂) (.refl _),
        .tail (.unitRecProof hproof₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hproof hproof₁ hproof₂
      refine ⟨.unitRec motive common .star, ?_, ?_⟩
      · exact MultiStep.map (fun value => .unitRec motive value .star)
          (by intro a b h; exact CompatibleStep.unitRecProof h) hpath₁
      · exact MultiStep.map (fun value => .unitRec motive value .star)
          (by intro a b h; exact CompatibleStep.unitRecProof h) hpath₂
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.unitRec_proof_peak hproof₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.unitRec_star_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨proof₂, hrightEq, hproof₂⟩ | hrightEq
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.unitRec_motive_peak hmotive₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.unitRec_proof_peak hproof₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      exact ⟨proof, .refl _, .refl _⟩

theorem CompatibleStep.unitRec_locally_joinable
    {motive proof value : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hproof : LocallyJoinableAt proof)
    (hvalue : LocallyJoinableAt value) :
    LocallyJoinableAt (.unitRec motive proof value) := by
  by_cases hstar : value = .star
  · subst value
    exact CompatibleStep.unitRec_locally_joinable_star hmotive hproof
  · exact CompatibleStep.unitRec_locally_joinable_of_ne_star
      hstar hmotive hproof hvalue

theorem CompatibleStep.no_step_from_star {target : CoreTerm} :
    ¬ CompatibleStep .star target := by
  intro h
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.fst_pair_first_peak
    {type first first' second : CoreTerm}
    (hfirst : CompatibleStep first first') :
    ∃ common,
      CompatibleStep (.fst (.pair type first second)) first ∧
      CompatibleStep (.fst (.pair type first second)) (.fst (.pair type first' second)) ∧
      MultiStep CompatibleStep first common ∧
      MultiStep CompatibleStep (.fst (.pair type first' second)) common := by
  exact ⟨first', .head (.fstPair type first second), .fst (.pairFirst hfirst),
    .tail hfirst (.refl _), .tail (.head (.fstPair type first' second)) (.refl _)⟩

theorem CompatibleStep.fst_pair_erased_field_peak
    {type type' first second : CoreTerm}
    (htype : CompatibleStep type type') :
    ∃ common,
      CompatibleStep (.fst (.pair type first second)) first ∧
      CompatibleStep (.fst (.pair type first second)) (.fst (.pair type' first second)) ∧
      MultiStep CompatibleStep first common ∧
      MultiStep CompatibleStep (.fst (.pair type' first second)) common := by
  exact ⟨first, .head (.fstPair type first second), .fst (.pairType htype),
    .refl _, .tail (.head (.fstPair type' first second)) (.refl _)⟩

theorem CompatibleStep.fst_pair_second_peak
    {type first second second' : CoreTerm}
    (hsecond : CompatibleStep second second') :
    ∃ common,
      CompatibleStep (.fst (.pair type first second)) first ∧
      CompatibleStep (.fst (.pair type first second)) (.fst (.pair type first second')) ∧
      MultiStep CompatibleStep first common ∧
      MultiStep CompatibleStep (.fst (.pair type first second')) common := by
  exact ⟨first, .head (.fstPair type first second), .fst (.pairSecond hsecond),
    .refl _, .tail (.head (.fstPair type first second')) (.refl _)⟩

theorem CompatibleStep.fst_pair_locally_joinable
    {type first second : CoreTerm}
    (htype : LocallyJoinableAt type) (hfirst : LocallyJoinableAt first)
    (hsecond : LocallyJoinableAt second) :
    LocallyJoinableAt (.fst (.pair type first second)) := by
  intro left right hleft hright
  rcases CompatibleStep.fst_pair_components hleft with
    ⟨type₁, hleftEq, htype₁⟩ | ⟨first₁, hleftEq, hfirst₁⟩ |
    ⟨second₁, hleftEq, hsecond₁⟩ | hleftRoot
  · subst left
    rcases CompatibleStep.fst_pair_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := htype htype₁ htype₂
      refine ⟨.fst (.pair common first second), ?_, ?_⟩
      · exact MultiStep.map (fun t => .fst (.pair t first second))
          (by intro a b h; exact .fst (.pairType h)) hpath₁
      · exact MultiStep.map (fun t => .fst (.pair t first second))
          (by intro a b h; exact .fst (.pairType h)) hpath₂
    · subst right
      exact ⟨.fst (.pair type₁ first₂ second),
        .tail (.fst (.pairFirst hfirst₂)) (.refl _),
        .tail (.fst (.pairType htype₁)) (.refl _)⟩
    · subst right
      exact ⟨.fst (.pair type₁ first second₂),
        .tail (.fst (.pairSecond hsecond₂)) (.refl _),
        .tail (.fst (.pairType htype₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.fst_pair_erased_field_peak htype₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.fst_pair_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩ | hrightRoot
    · subst right
      exact ⟨.fst (.pair type₂ first₁ second),
        .tail (.fst (.pairType htype₂)) (.refl _),
        .tail (.fst (.pairFirst hfirst₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hfirst hfirst₁ hfirst₂
      refine ⟨.fst (.pair type common second), ?_, ?_⟩
      · exact MultiStep.map (fun x => .fst (.pair type x second))
          (by intro a b h; exact .fst (.pairFirst h)) hpath₁
      · exact MultiStep.map (fun x => .fst (.pair type x second))
          (by intro a b h; exact .fst (.pairFirst h)) hpath₂
    · subst right
      exact ⟨.fst (.pair type first₁ second₂),
        .tail (.fst (.pairSecond hsecond₂)) (.refl _),
        .tail (.fst (.pairFirst hfirst₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.fst_pair_first_peak hfirst₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.fst_pair_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩ | hrightRoot
    · subst right
      exact ⟨.fst (.pair type₂ first second₁),
        .tail (.fst (.pairType htype₂)) (.refl _),
        .tail (.fst (.pairSecond hsecond₁)) (.refl _)⟩
    · subst right
      exact ⟨.fst (.pair type first₂ second₁),
        .tail (.fst (.pairFirst hfirst₂)) (.refl _),
        .tail (.fst (.pairSecond hsecond₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hsecond hsecond₁ hsecond₂
      refine ⟨.fst (.pair type first common), ?_, ?_⟩
      · exact MultiStep.map (fun x => .fst (.pair type first x))
          (by intro a b h; exact .fst (.pairSecond h)) hpath₁
      · exact MultiStep.map (fun x => .fst (.pair type first x))
          (by intro a b h; exact .fst (.pairSecond h)) hpath₂
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.fst_pair_second_peak hsecond₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.fst_pair_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.fst_pair_erased_field_peak htype₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.fst_pair_first_peak hfirst₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.fst_pair_second_peak hsecond₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      exact ⟨first, .refl _, .refl _⟩

theorem CompatibleStep.snd_pair_second_peak
    {type first second second' : CoreTerm}
    (hsecond : CompatibleStep second second') :
    ∃ common,
      CompatibleStep (.snd (.pair type first second)) second ∧
      CompatibleStep (.snd (.pair type first second)) (.snd (.pair type first second')) ∧
      MultiStep CompatibleStep second common ∧
      MultiStep CompatibleStep (.snd (.pair type first second')) common := by
  exact ⟨second', .head (.sndPair type first second), .snd (.pairSecond hsecond),
    .tail hsecond (.refl _), .tail (.head (.sndPair type first second')) (.refl _)⟩

theorem CompatibleStep.snd_pair_erased_field_peak
    {type type' first second : CoreTerm}
    (htype : CompatibleStep type type') :
    ∃ common,
      CompatibleStep (.snd (.pair type first second)) second ∧
      CompatibleStep (.snd (.pair type first second)) (.snd (.pair type' first second)) ∧
      MultiStep CompatibleStep second common ∧
      MultiStep CompatibleStep (.snd (.pair type' first second)) common := by
  exact ⟨second, .head (.sndPair type first second), .snd (.pairType htype),
    .refl _, .tail (.head (.sndPair type' first second)) (.refl _)⟩

theorem CompatibleStep.snd_pair_first_peak
    {type first first' second : CoreTerm}
    (hfirst : CompatibleStep first first') :
    ∃ common,
      CompatibleStep (.snd (.pair type first second)) second ∧
      CompatibleStep (.snd (.pair type first second)) (.snd (.pair type first' second)) ∧
      MultiStep CompatibleStep second common ∧
      MultiStep CompatibleStep (.snd (.pair type first' second)) common := by
  exact ⟨second, .head (.sndPair type first second), .snd (.pairFirst hfirst),
    .refl _, .tail (.head (.sndPair type first' second)) (.refl _)⟩

theorem CompatibleStep.snd_pair_locally_joinable
    {type first second : CoreTerm}
    (htype : LocallyJoinableAt type) (hfirst : LocallyJoinableAt first)
    (hsecond : LocallyJoinableAt second) :
    LocallyJoinableAt (.snd (.pair type first second)) := by
  intro left right hleft hright
  rcases CompatibleStep.snd_pair_components hleft with
    ⟨type₁, hleftEq, htype₁⟩ | ⟨first₁, hleftEq, hfirst₁⟩ |
    ⟨second₁, hleftEq, hsecond₁⟩ | hleftRoot
  · subst left
    rcases CompatibleStep.snd_pair_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := htype htype₁ htype₂
      refine ⟨.snd (.pair common first second), ?_, ?_⟩
      · exact MultiStep.map (fun t => .snd (.pair t first second))
          (by intro a b h; exact .snd (.pairType h)) hpath₁
      · exact MultiStep.map (fun t => .snd (.pair t first second))
          (by intro a b h; exact .snd (.pairType h)) hpath₂
    · subst right
      exact ⟨.snd (.pair type₁ first₂ second),
        .tail (.snd (.pairFirst hfirst₂)) (.refl _),
        .tail (.snd (.pairType htype₁)) (.refl _)⟩
    · subst right
      exact ⟨.snd (.pair type₁ first second₂),
        .tail (.snd (.pairSecond hsecond₂)) (.refl _),
        .tail (.snd (.pairType htype₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.snd_pair_erased_field_peak htype₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.snd_pair_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩ | hrightRoot
    · subst right
      exact ⟨.snd (.pair type₂ first₁ second),
        .tail (.snd (.pairType htype₂)) (.refl _),
        .tail (.snd (.pairFirst hfirst₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hfirst hfirst₁ hfirst₂
      refine ⟨.snd (.pair type common second), ?_, ?_⟩
      · exact MultiStep.map (fun x => .snd (.pair type x second))
          (by intro a b h; exact .snd (.pairFirst h)) hpath₁
      · exact MultiStep.map (fun x => .snd (.pair type x second))
          (by intro a b h; exact .snd (.pairFirst h)) hpath₂
    · subst right
      exact ⟨.snd (.pair type first₁ second₂),
        .tail (.snd (.pairSecond hsecond₂)) (.refl _),
        .tail (.snd (.pairFirst hfirst₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.snd_pair_first_peak hfirst₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.snd_pair_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩ | hrightRoot
    · subst right
      exact ⟨.snd (.pair type₂ first second₁),
        .tail (.snd (.pairType htype₂)) (.refl _),
        .tail (.snd (.pairSecond hsecond₁)) (.refl _)⟩
    · subst right
      exact ⟨.snd (.pair type first₂ second₁),
        .tail (.snd (.pairFirst hfirst₂)) (.refl _),
        .tail (.snd (.pairSecond hsecond₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hsecond hsecond₁ hsecond₂
      refine ⟨.snd (.pair type first common), ?_, ?_⟩
      · exact MultiStep.map (fun x => .snd (.pair type first x))
          (by intro a b h; exact .snd (.pairSecond h)) hpath₁
      · exact MultiStep.map (fun x => .snd (.pair type first x))
          (by intro a b h; exact .snd (.pairSecond h)) hpath₂
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.snd_pair_second_peak hsecond₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.snd_pair_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨first₂, hrightEq, hfirst₂⟩ |
      ⟨second₂, hrightEq, hsecond₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.snd_pair_erased_field_peak htype₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.snd_pair_first_peak hfirst₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.snd_pair_second_peak hsecond₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      exact ⟨second, .refl _, .refl _⟩

theorem CompatibleStep.fst_locally_joinable {pair : CoreTerm}
    (hshape :
      (LocallyJoinableAt pair ∧
        (∀ type first second, pair ≠ .pair type first second)) ∨
      (∃ type first second, pair = .pair type first second ∧
        LocallyJoinableAt type ∧ LocallyJoinableAt first ∧ LocallyJoinableAt second)) :
    LocallyJoinableAt (.fst pair) := by
  rcases hshape with ⟨hpair, hnoPair⟩ |
    ⟨type, first, second, hpairEq, htype, hfirst, hsecond⟩
  · exact CompatibleStep.oneField_locally_joinable .fst CompatibleStep.fst
      (fun h => CompatibleStep.fst_components_of_no_pair hnoPair h) hpair
  · subst pair
    exact CompatibleStep.fst_pair_locally_joinable htype hfirst hsecond

theorem CompatibleStep.snd_locally_joinable {pair : CoreTerm}
    (hshape :
      (LocallyJoinableAt pair ∧
        (∀ type first second, pair ≠ .pair type first second)) ∨
      (∃ type first second, pair = .pair type first second ∧
        LocallyJoinableAt type ∧ LocallyJoinableAt first ∧ LocallyJoinableAt second)) :
    LocallyJoinableAt (.snd pair) := by
  rcases hshape with ⟨hpair, hnoPair⟩ |
    ⟨type, first, second, hpairEq, htype, hfirst, hsecond⟩
  · exact CompatibleStep.oneField_locally_joinable .snd CompatibleStep.snd
      (fun h => CompatibleStep.snd_components_of_no_pair hnoPair h) hpair
  · subst pair
    exact CompatibleStep.snd_pair_locally_joinable htype hfirst hsecond

theorem CompatibleStep.natRec_compactZero_peak
    {motive base step : CoreTerm} :
    ∃ common,
      CompatibleStep (.natRec motive base step (.natLit 0)) base ∧
      CompatibleStep (.natRec motive base step (.natLit 0))
        (.natRec motive base step .zero) ∧
      MultiStep CompatibleStep base common ∧
      MultiStep CompatibleStep (.natRec motive base step .zero) common := by
  exact ⟨base, .head (.natRecNumeralZero motive base step),
    .natRecTarget .natLitZero, .refl _,
    .tail (.head (.natRecZero motive base step)) (.refl _)⟩

theorem CompatibleStep.natRec_compactSucc_peak
    {motive base step : CoreTerm} (number : Nat) :
    ∃ common,
      CompatibleStep (.natRec motive base step (.natLit (number + 1)))
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number))) ∧
      CompatibleStep (.natRec motive base step (.natLit (number + 1)))
        (.natRec motive base step (.succ (.natLit number))) ∧
      MultiStep CompatibleStep
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number))) common ∧
      MultiStep CompatibleStep
        (.natRec motive base step (.succ (.natLit number))) common := by
  let common : CoreTerm := .app (.app step (.natLit number))
    (.natRec motive base step (.natLit number))
  refine ⟨common, .head (.natRecNumeralSucc motive base step number),
    .natRecTarget (.natLitSucc number), .refl _, ?_⟩
  exact .tail (.head (.natRecSucc motive base step (.natLit number))) (.refl _)

theorem CompatibleStep.natRec_succ_motive_peak
    {motive motive' base step number : CoreTerm}
    (hmotive : CompatibleStep motive motive') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.succ number))
        (.app (.app step number) (.natRec motive base step number)) ∧
      CompatibleStep (.natRec motive base step (.succ number))
        (.natRec motive' base step (.succ number)) ∧
      MultiStep CompatibleStep
        (.app (.app step number) (.natRec motive base step number)) common ∧
      MultiStep CompatibleStep
        (.natRec motive' base step (.succ number)) common := by
  let common : CoreTerm := .app (.app step number) (.natRec motive' base step number)
  refine ⟨common, .head (.natRecSucc motive base step number),
    .natRecMotive hmotive, ?_, ?_⟩
  · exact .tail (.appArgument (.natRecMotive hmotive)) (.refl _)
  · exact .tail (.head (.natRecSucc motive' base step number)) (.refl _)

theorem CompatibleStep.natRec_succ_base_peak
    {motive base base' step number : CoreTerm}
    (hbase : CompatibleStep base base') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.succ number))
        (.app (.app step number) (.natRec motive base step number)) ∧
      CompatibleStep (.natRec motive base step (.succ number))
        (.natRec motive base' step (.succ number)) ∧
      MultiStep CompatibleStep
        (.app (.app step number) (.natRec motive base step number)) common ∧
      MultiStep CompatibleStep
        (.natRec motive base' step (.succ number)) common := by
  let common : CoreTerm := .app (.app step number) (.natRec motive base' step number)
  refine ⟨common, .head (.natRecSucc motive base step number),
    .natRecBase hbase, ?_, ?_⟩
  · exact .tail (.appArgument (.natRecBase hbase)) (.refl _)
  · exact .tail (.head (.natRecSucc motive base' step number)) (.refl _)

theorem CompatibleStep.natRec_succ_step_peak
    {motive base step step' number : CoreTerm}
    (hstep : CompatibleStep step step') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.succ number))
        (.app (.app step number) (.natRec motive base step number)) ∧
      CompatibleStep (.natRec motive base step (.succ number))
        (.natRec motive base step' (.succ number)) ∧
      MultiStep CompatibleStep
        (.app (.app step number) (.natRec motive base step number)) common ∧
      MultiStep CompatibleStep
        (.natRec motive base step' (.succ number)) common := by
  let common : CoreTerm := .app (.app step' number) (.natRec motive base step' number)
  refine ⟨common, .head (.natRecSucc motive base step number),
    .natRecStep hstep, ?_, ?_⟩
  · exact .tail (.appFunction (.appFunction hstep))
      (.tail (.appArgument (.natRecStep hstep)) (.refl _))
  · exact .tail (.head (.natRecSucc motive base step' number)) (.refl _)

theorem CompatibleStep.natRec_zero_motive_peak
    {motive motive' base step : CoreTerm}
    (hmotive : CompatibleStep motive motive') :
    ∃ common,
      CompatibleStep (.natRec motive base step .zero) base ∧
      CompatibleStep (.natRec motive base step .zero)
        (.natRec motive' base step .zero) ∧
      MultiStep CompatibleStep base common ∧
      MultiStep CompatibleStep (.natRec motive' base step .zero) common := by
  exact ⟨base, .head (.natRecZero motive base step), .natRecMotive hmotive,
    .refl _, .tail (.head (.natRecZero motive' base step)) (.refl _)⟩

theorem CompatibleStep.natRec_zero_base_peak
    {motive base base' step : CoreTerm}
    (hbase : CompatibleStep base base') :
    ∃ common,
      CompatibleStep (.natRec motive base step .zero) base ∧
      CompatibleStep (.natRec motive base step .zero)
        (.natRec motive base' step .zero) ∧
      MultiStep CompatibleStep base common ∧
      MultiStep CompatibleStep (.natRec motive base' step .zero) common := by
  exact ⟨base', .head (.natRecZero motive base step), .natRecBase hbase,
    .tail hbase (.refl _),
    .tail (.head (.natRecZero motive base' step)) (.refl _)⟩

theorem CompatibleStep.natRec_zero_step_peak
    {motive base step step' : CoreTerm}
    (hstep : CompatibleStep step step') :
    ∃ common,
      CompatibleStep (.natRec motive base step .zero) base ∧
      CompatibleStep (.natRec motive base step .zero)
        (.natRec motive base step' .zero) ∧
      MultiStep CompatibleStep base common ∧
      MultiStep CompatibleStep (.natRec motive base step' .zero) common := by
  exact ⟨base, .head (.natRecZero motive base step), .natRecStep hstep,
    .refl _, .tail (.head (.natRecZero motive base step')) (.refl _)⟩

theorem CompatibleStep.natRec_zero_components
    {motive base step target : CoreTerm}
    (h : CompatibleStep (.natRec motive base step .zero) target) :
    (∃ motive', target = .natRec motive' base step .zero ∧ CompatibleStep motive motive') ∨
      (∃ base', target = .natRec motive base' step .zero ∧ CompatibleStep base base') ∨
      (∃ step', target = .natRec motive base step' .zero ∧ CompatibleStep step step') ∨
      target = base := by
  cases h with
  | head hstep =>
      cases hstep with
      | natRecTarget htarget => cases htarget
      | natRecZero => exact Or.inr (Or.inr (Or.inr rfl))
  | natRecMotive hmotive => exact Or.inl ⟨_, rfl, hmotive⟩
  | natRecBase hbase => exact Or.inr (Or.inl ⟨_, rfl, hbase⟩)
  | natRecStep hstep => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hstep⟩))
  | natRecTarget htarget => exact False.elim (CompatibleStep.zero_no_step htarget)

theorem CompatibleStep.natRec_succ_components
    {motive base step number target : CoreTerm}
    (h : CompatibleStep (.natRec motive base step (.succ number)) target) :
    (∃ motive', target = .natRec motive' base step (.succ number) ∧ CompatibleStep motive motive') ∨
      (∃ base', target = .natRec motive base' step (.succ number) ∧ CompatibleStep base base') ∨
      (∃ step', target = .natRec motive base step' (.succ number) ∧ CompatibleStep step step') ∨
      (∃ number', target = .natRec motive base step (.succ number') ∧ CompatibleStep number number') ∨
      target = .app (.app step number) (.natRec motive base step number) := by
  cases h with
  | head hstep =>
      cases hstep with
      | natRecTarget htarget =>
          cases htarget with
          | succ hnumber =>
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, .head hnumber⟩)))
      | natRecSucc => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | natRecMotive hmotive => exact Or.inl ⟨_, rfl, hmotive⟩
  | natRecBase hbase => exact Or.inr (Or.inl ⟨_, rfl, hbase⟩)
  | natRecStep hstep => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hstep⟩))
  | natRecTarget htarget =>
      rcases CompatibleStep.succ_components htarget with ⟨number', rfl, hnumber⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨number', rfl, hnumber⟩)))

theorem CompatibleStep.natRec_zero_locally_joinable
    {motive base step : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hbase : LocallyJoinableAt base)
    (hstep : LocallyJoinableAt step) :
    LocallyJoinableAt (.natRec motive base step .zero) := by
  intro left right hleft hright
  rcases CompatibleStep.natRec_zero_components hleft with
    ⟨motive₁, hleftEq, hmotive₁⟩ | ⟨base₁, hleftEq, hbase₁⟩ |
    ⟨step₁, hleftEq, hstep₁⟩ | hleftRoot
  · subst left
    rcases CompatibleStep.natRec_zero_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨base₂, hrightEq, hbase₂⟩ |
      ⟨step₂, hrightEq, hstep₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hmotive hmotive₁ hmotive₂
      refine ⟨.natRec common base step .zero, ?_, ?_⟩
      · exact MultiStep.map (fun m => .natRec m base step .zero)
          (by intro a b h; exact CompatibleStep.natRecMotive h) hpath₁
      · exact MultiStep.map (fun m => .natRec m base step .zero)
          (by intro a b h; exact CompatibleStep.natRecMotive h) hpath₂
    · subst right
      exact ⟨.natRec motive₁ base₂ step .zero,
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
    · subst right
      exact ⟨.natRec motive₁ base step₂ .zero,
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_zero_motive_peak hmotive₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.natRec_zero_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨base₂, hrightEq, hbase₂⟩ |
      ⟨step₂, hrightEq, hstep₂⟩ | hrightRoot
    · subst right
      exact ⟨.natRec motive₂ base₁ step .zero,
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hbase hbase₁ hbase₂
      refine ⟨.natRec motive common step .zero, ?_, ?_⟩
      · exact MultiStep.map (fun b => .natRec motive b step .zero)
          (by intro a b h; exact CompatibleStep.natRecBase h) hpath₁
      · exact MultiStep.map (fun b => .natRec motive b step .zero)
          (by intro a b h; exact CompatibleStep.natRecBase h) hpath₂
    · subst right
      exact ⟨.natRec motive base₁ step₂ .zero,
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_zero_base_peak hbase₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.natRec_zero_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨base₂, hrightEq, hbase₂⟩ |
      ⟨step₂, hrightEq, hstep₂⟩ | hrightRoot
    · subst right
      exact ⟨.natRec motive₂ base step₁ .zero,
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
    · subst right
      exact ⟨.natRec motive base₂ step₁ .zero,
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hstep hstep₁ hstep₂
      refine ⟨.natRec motive base common .zero, ?_, ?_⟩
      · exact MultiStep.map (fun s => .natRec motive base s .zero)
          (by intro a b h; exact CompatibleStep.natRecStep h) hpath₁
      · exact MultiStep.map (fun s => .natRec motive base s .zero)
          (by intro a b h; exact CompatibleStep.natRecStep h) hpath₂
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_zero_step_peak hstep₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.natRec_zero_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨base₂, hrightEq, hbase₂⟩ |
      ⟨step₂, hrightEq, hstep₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_zero_motive_peak hmotive₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_zero_base_peak hbase₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_zero_step_peak hstep₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      exact ⟨base, .refl _, .refl _⟩

theorem CompatibleStep.natRec_compactZero_motive_peak
    {motive motive' base step : CoreTerm}
    (hmotive : CompatibleStep motive motive') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.natLit 0)) base ∧
      CompatibleStep (.natRec motive base step (.natLit 0))
        (.natRec motive' base step (.natLit 0)) ∧
      MultiStep CompatibleStep base common ∧
      MultiStep CompatibleStep (.natRec motive' base step (.natLit 0)) common := by
  exact ⟨base, .head (.natRecNumeralZero motive base step), .natRecMotive hmotive,
    .refl _, .tail (.head (.natRecNumeralZero motive' base step)) (.refl _)⟩

theorem CompatibleStep.natRec_compactZero_base_peak
    {motive base base' step : CoreTerm}
    (hbase : CompatibleStep base base') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.natLit 0)) base ∧
      CompatibleStep (.natRec motive base step (.natLit 0))
        (.natRec motive base' step (.natLit 0)) ∧
      MultiStep CompatibleStep base common ∧
      MultiStep CompatibleStep (.natRec motive base' step (.natLit 0)) common := by
  exact ⟨base', .head (.natRecNumeralZero motive base step), .natRecBase hbase,
    .tail hbase (.refl _),
    .tail (.head (.natRecNumeralZero motive base' step)) (.refl _)⟩

theorem CompatibleStep.natRec_compactZero_step_peak
    {motive base step step' : CoreTerm}
    (hstep : CompatibleStep step step') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.natLit 0)) base ∧
      CompatibleStep (.natRec motive base step (.natLit 0))
        (.natRec motive base step' (.natLit 0)) ∧
      MultiStep CompatibleStep base common ∧
      MultiStep CompatibleStep (.natRec motive base step' (.natLit 0)) common := by
  exact ⟨base, .head (.natRecNumeralZero motive base step), .natRecStep hstep,
    .refl _, .tail (.head (.natRecNumeralZero motive base step')) (.refl _)⟩

theorem CompatibleStep.natRec_compactZero_components
    {motive base step target : CoreTerm}
    (h : CompatibleStep (.natRec motive base step (.natLit 0)) target) :
    (∃ motive', target = .natRec motive' base step (.natLit 0) ∧
      CompatibleStep motive motive') ∨
    (∃ base', target = .natRec motive base' step (.natLit 0) ∧
      CompatibleStep base base') ∨
    (∃ step', target = .natRec motive base step' (.natLit 0) ∧
      CompatibleStep step step') ∨
    target = base ∨ target = .natRec motive base step .zero := by
  cases h with
  | head hstep =>
      cases hstep with
      | natRecNumeralZero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | natRecTarget htarget => cases htarget
  | natRecMotive hmotive => exact Or.inl ⟨_, rfl, hmotive⟩
  | natRecBase hbase => exact Or.inr (Or.inl ⟨_, rfl, hbase⟩)
  | natRecStep hstep => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hstep⟩))
  | natRecTarget htarget =>
      cases htarget with
      | head hhead => cases hhead
      | natLitZero => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem CompatibleStep.natRec_compactZero_field_pair
    {motive base step left right : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hbase : LocallyJoinableAt base)
    (hstep : LocallyJoinableAt step)
    (hleft :
      (∃ motive', left = .natRec motive' base step (.natLit 0) ∧
        CompatibleStep motive motive') ∨
      (∃ base', left = .natRec motive base' step (.natLit 0) ∧
        CompatibleStep base base') ∨
      (∃ step', left = .natRec motive base step' (.natLit 0) ∧
        CompatibleStep step step'))
    (hright :
      (∃ motive', right = .natRec motive' base step (.natLit 0) ∧
        CompatibleStep motive motive') ∨
      (∃ base', right = .natRec motive base' step (.natLit 0) ∧
        CompatibleStep base base') ∨
      (∃ step', right = .natRec motive base step' (.natLit 0) ∧
        CompatibleStep step step')) :
    ∃ common, MultiStep CompatibleStep left common ∧
      MultiStep CompatibleStep right common := by
  rcases hleft with ⟨motive₁, rfl, hmotive₁⟩ | ⟨base₁, rfl, hbase₁⟩ |
    ⟨step₁, rfl, hstep₁⟩
  · rcases hright with ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩
    · obtain ⟨common, p₁, p₂⟩ := hmotive hmotive₁ hmotive₂
      refine ⟨.natRec common base step (.natLit 0), ?_, ?_⟩
      · exact MultiStep.map (fun m => .natRec m base step (.natLit 0))
          (by intro a b h; exact CompatibleStep.natRecMotive h) p₁
      · exact MultiStep.map (fun m => .natRec m base step (.natLit 0))
          (by intro a b h; exact CompatibleStep.natRecMotive h) p₂
    · exact ⟨.natRec motive₁ base₂ step (.natLit 0),
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
    · exact ⟨.natRec motive₁ base step₂ (.natLit 0),
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
  · rcases hright with ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩
    · exact ⟨.natRec motive₂ base₁ step (.natLit 0),
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
    · obtain ⟨common, p₁, p₂⟩ := hbase hbase₁ hbase₂
      refine ⟨.natRec motive common step (.natLit 0), ?_, ?_⟩
      · exact MultiStep.map (fun b => .natRec motive b step (.natLit 0))
          (by intro a b h; exact CompatibleStep.natRecBase h) p₁
      · exact MultiStep.map (fun b => .natRec motive b step (.natLit 0))
          (by intro a b h; exact CompatibleStep.natRecBase h) p₂
    · exact ⟨.natRec motive base₁ step₂ (.natLit 0),
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
  · rcases hright with ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩
    · exact ⟨.natRec motive₂ base step₁ (.natLit 0),
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
    · exact ⟨.natRec motive base₂ step₁ (.natLit 0),
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
    · obtain ⟨common, p₁, p₂⟩ := hstep hstep₁ hstep₂
      refine ⟨.natRec motive base common (.natLit 0), ?_, ?_⟩
      · exact MultiStep.map (fun s => .natRec motive base s (.natLit 0))
          (by intro a b h; exact CompatibleStep.natRecStep h) p₁
      · exact MultiStep.map (fun s => .natRec motive base s (.natLit 0))
          (by intro a b h; exact CompatibleStep.natRecStep h) p₂

theorem CompatibleStep.natRec_compactZero_root_overlap
    {motive base step left right : CoreTerm}
    (hleft : left = base ∨ left = .natRec motive base step .zero)
    (hright : CompatibleStep (.natRec motive base step (.natLit 0)) right) :
    ∃ common, MultiStep CompatibleStep left common ∧
      MultiStep CompatibleStep right common := by
  rcases hleft with hleftBase | hleftExpand
  · subst left
    rcases CompatibleStep.natRec_compactZero_components hright with
      ⟨motive', rfl, hmotive⟩ | ⟨base', rfl, hbase⟩ |
      ⟨step', rfl, hstep⟩ | hroot | hexpand
    · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.natRec_compactZero_motive_peak hmotive
      exact ⟨common, hrootPath, hfieldPath⟩
    · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.natRec_compactZero_base_peak hbase
      exact ⟨common, hrootPath, hfieldPath⟩
    · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.natRec_compactZero_step_peak hstep
      exact ⟨common, hrootPath, hfieldPath⟩
    · subst right
      exact ⟨base, .refl _, .refl _⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hexpandPath⟩ :=
        CompatibleStep.natRec_compactZero_peak
      exact ⟨common, hrootPath, hexpandPath⟩
  · subst left
    rcases CompatibleStep.natRec_compactZero_components hright with
      ⟨motive', rfl, hmotive⟩ | ⟨base', rfl, hbase⟩ |
      ⟨step', rfl, hstep⟩ | hroot | hexpand
    ·
      let common : CoreTerm := .natRec motive' base step .zero
      exact ⟨common, .tail (.natRecMotive hmotive) (.refl _),
        .tail (.natRecTarget .natLitZero) (.refl _)⟩
    ·
      let common : CoreTerm := .natRec motive base' step .zero
      exact ⟨common, .tail (.natRecBase hbase) (.refl _),
        .tail (.natRecTarget .natLitZero) (.refl _)⟩
    ·
      let common : CoreTerm := .natRec motive base step' .zero
      exact ⟨common, .tail (.natRecStep hstep) (.refl _),
        .tail (.natRecTarget .natLitZero) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hexpandPath⟩ :=
        CompatibleStep.natRec_compactZero_peak
      exact ⟨common, hexpandPath, hrootPath⟩
    · subst right
      exact ⟨.natRec motive base step .zero, .refl _, .refl _⟩

theorem CompatibleStep.natRec_compactZero_locally_joinable
    {motive base step : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hbase : LocallyJoinableAt base)
    (hstep : LocallyJoinableAt step) :
    LocallyJoinableAt (.natRec motive base step (.natLit 0)) := by
  intro left right hleft hright
  have reverse {a b : CoreTerm}
      (h : ∃ common, MultiStep CompatibleStep a common ∧
        MultiStep CompatibleStep b common) :
      ∃ common, MultiStep CompatibleStep b common ∧
        MultiStep CompatibleStep a common := by
    obtain ⟨common, ha, hb⟩ := h
    exact ⟨common, hb, ha⟩
  rcases CompatibleStep.natRec_compactZero_components hleft with
    ⟨motive₁, rfl, hmotive₁⟩ | ⟨base₁, rfl, hbase₁⟩ |
    ⟨step₁, rfl, hstep₁⟩ | hleftRoot | hleftExpand
  · rcases CompatibleStep.natRec_compactZero_components hright with
      ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩ | hrightRoot | hrightExpand
    · exact CompatibleStep.natRec_compactZero_field_pair hmotive hbase hstep
        (Or.inl ⟨motive₁, rfl, hmotive₁⟩) (Or.inl ⟨motive₂, rfl, hmotive₂⟩)
    · exact CompatibleStep.natRec_compactZero_field_pair hmotive hbase hstep
        (Or.inl ⟨motive₁, rfl, hmotive₁⟩) (Or.inr (Or.inl ⟨base₂, rfl, hbase₂⟩))
    · exact CompatibleStep.natRec_compactZero_field_pair hmotive hbase hstep
        (Or.inl ⟨motive₁, rfl, hmotive₁⟩)
        (Or.inr (Or.inr ⟨step₂, rfl, hstep₂⟩))
    · exact reverse (CompatibleStep.natRec_compactZero_root_overlap
        (Or.inl hrightRoot) hleft)
    · subst right
      exact ⟨.natRec motive₁ base step .zero,
        .tail (.natRecTarget .natLitZero) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
  · rcases CompatibleStep.natRec_compactZero_components hright with
      ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩ | hrightRoot | hrightExpand
    · exact CompatibleStep.natRec_compactZero_field_pair hmotive hbase hstep
        (Or.inr (Or.inl ⟨base₁, rfl, hbase₁⟩))
        (Or.inl ⟨motive₂, rfl, hmotive₂⟩)
    · exact CompatibleStep.natRec_compactZero_field_pair hmotive hbase hstep
        (Or.inr (Or.inl ⟨base₁, rfl, hbase₁⟩))
        (Or.inr (Or.inl ⟨base₂, rfl, hbase₂⟩))
    · exact CompatibleStep.natRec_compactZero_field_pair hmotive hbase hstep
        (Or.inr (Or.inl ⟨base₁, rfl, hbase₁⟩))
        (Or.inr (Or.inr ⟨step₂, rfl, hstep₂⟩))
    · exact reverse (CompatibleStep.natRec_compactZero_root_overlap
        (Or.inl hrightRoot) hleft)
    · subst right
      exact ⟨.natRec motive base₁ step .zero,
        .tail (.natRecTarget .natLitZero) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
  · rcases CompatibleStep.natRec_compactZero_components hright with
      ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩ | hrightRoot | hrightExpand
    · exact CompatibleStep.natRec_compactZero_field_pair hmotive hbase hstep
        (Or.inr (Or.inr ⟨step₁, rfl, hstep₁⟩))
        (Or.inl ⟨motive₂, rfl, hmotive₂⟩)
    · exact CompatibleStep.natRec_compactZero_field_pair hmotive hbase hstep
        (Or.inr (Or.inr ⟨step₁, rfl, hstep₁⟩))
        (Or.inr (Or.inl ⟨base₂, rfl, hbase₂⟩))
    · exact CompatibleStep.natRec_compactZero_field_pair hmotive hbase hstep
        (Or.inr (Or.inr ⟨step₁, rfl, hstep₁⟩))
        (Or.inr (Or.inr ⟨step₂, rfl, hstep₂⟩))
    · exact reverse (CompatibleStep.natRec_compactZero_root_overlap
        (Or.inl hrightRoot) hleft)
    · subst right
      exact ⟨.natRec motive base step₁ .zero,
        .tail (.natRecTarget .natLitZero) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
  · exact CompatibleStep.natRec_compactZero_root_overlap
      (Or.inl hleftRoot) hright
  · subst left
    rcases CompatibleStep.natRec_compactZero_components hright with
      ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩ | hrightRoot | hrightExpand
    · exact ⟨.natRec motive₂ base step .zero,
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecTarget .natLitZero) (.refl _)⟩
    · exact ⟨.natRec motive base₂ step .zero,
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecTarget .natLitZero) (.refl _)⟩
    · exact ⟨.natRec motive base step₂ .zero,
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecTarget .natLitZero) (.refl _)⟩
    · exact reverse (CompatibleStep.natRec_compactZero_root_overlap
        (Or.inl hrightRoot) hleft)
    · subst right
      exact ⟨.natRec motive base step .zero, .refl _, .refl _⟩

theorem CompatibleStep.natRec_compactSucc_components
    {motive base step target : CoreTerm} (number : Nat)
    (h : CompatibleStep (.natRec motive base step (.natLit (number + 1))) target) :
    (∃ motive', target = .natRec motive' base step (.natLit (number + 1)) ∧
      CompatibleStep motive motive') ∨
    (∃ base', target = .natRec motive base' step (.natLit (number + 1)) ∧
      CompatibleStep base base') ∨
    (∃ step', target = .natRec motive base step' (.natLit (number + 1)) ∧
      CompatibleStep step step') ∨
    target = .app (.app step (.natLit number))
      (.natRec motive base step (.natLit number)) ∨
    target = .natRec motive base step (.succ (.natLit number)) := by
  cases h with
  | head hstep =>
      cases hstep with
      | natRecNumeralSucc => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | natRecTarget htarget => cases htarget
  | natRecMotive hmotive => exact Or.inl ⟨_, rfl, hmotive⟩
  | natRecBase hbase => exact Or.inr (Or.inl ⟨_, rfl, hbase⟩)
  | natRecStep hstep => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hstep⟩))
  | natRecTarget htarget =>
      cases htarget with
      | head hhead => cases hhead
      | natLitSucc number' => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))


theorem CompatibleStep.natRec_compactSucc_motive_peak
    {motive motive' base step : CoreTerm} (number : Nat)
    (hmotive : CompatibleStep motive motive') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.natLit (number + 1)))
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number))) ∧
      CompatibleStep (.natRec motive base step (.natLit (number + 1)))
        (.natRec motive' base step (.natLit (number + 1))) ∧
      MultiStep CompatibleStep
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number))) common ∧
      MultiStep CompatibleStep
        (.natRec motive' base step (.natLit (number + 1))) common := by
  let common : CoreTerm := .app (.app step (.natLit number))
    (.natRec motive' base step (.natLit number))
  exact ⟨common, .head (.natRecNumeralSucc motive base step number),
    .natRecMotive hmotive,
    .tail (.appArgument (.natRecMotive hmotive)) (.refl _),
    .tail (.head (.natRecNumeralSucc motive' base step number)) (.refl _)⟩

theorem CompatibleStep.natRec_compactSucc_base_peak
    {motive base base' step : CoreTerm} (number : Nat)
    (hbase : CompatibleStep base base') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.natLit (number + 1)))
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number))) ∧
      CompatibleStep (.natRec motive base step (.natLit (number + 1)))
        (.natRec motive base' step (.natLit (number + 1))) ∧
      MultiStep CompatibleStep
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number))) common ∧
      MultiStep CompatibleStep
        (.natRec motive base' step (.natLit (number + 1))) common := by
  let common : CoreTerm := .app (.app step (.natLit number))
    (.natRec motive base' step (.natLit number))
  exact ⟨common, .head (.natRecNumeralSucc motive base step number),
    .natRecBase hbase,
    .tail (.appArgument (.natRecBase hbase)) (.refl _),
    .tail (.head (.natRecNumeralSucc motive base' step number)) (.refl _)⟩

theorem CompatibleStep.natRec_compactSucc_step_peak
    {motive base step step' : CoreTerm} (number : Nat)
    (hstep : CompatibleStep step step') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.natLit (number + 1)))
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number))) ∧
      CompatibleStep (.natRec motive base step (.natLit (number + 1)))
        (.natRec motive base step' (.natLit (number + 1))) ∧
      MultiStep CompatibleStep
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number))) common ∧
      MultiStep CompatibleStep
        (.natRec motive base step' (.natLit (number + 1))) common := by
  let common : CoreTerm := .app (.app step' (.natLit number))
    (.natRec motive base step' (.natLit number))
  refine ⟨common, .head (.natRecNumeralSucc motive base step number),
    .natRecStep hstep, ?_,
    .tail (.head (.natRecNumeralSucc motive base step' number)) (.refl _)⟩
  exact .tail (.appFunction (.appFunction hstep))
    (.tail (.appArgument (.natRecStep hstep)) (.refl _))

theorem CompatibleStep.natRec_compactSucc_field_pair
    {motive base step left right : CoreTerm} (number : Nat)
    (hmotive : LocallyJoinableAt motive) (hbase : LocallyJoinableAt base)
    (hstep : LocallyJoinableAt step)
    (hleft :
      (∃ motive', left = .natRec motive' base step (.natLit (number + 1)) ∧
        CompatibleStep motive motive') ∨
      (∃ base', left = .natRec motive base' step (.natLit (number + 1)) ∧
        CompatibleStep base base') ∨
      (∃ step', left = .natRec motive base step' (.natLit (number + 1)) ∧
        CompatibleStep step step'))
    (hright :
      (∃ motive', right = .natRec motive' base step (.natLit (number + 1)) ∧
        CompatibleStep motive motive') ∨
      (∃ base', right = .natRec motive base' step (.natLit (number + 1)) ∧
        CompatibleStep base base') ∨
      (∃ step', right = .natRec motive base step' (.natLit (number + 1)) ∧
        CompatibleStep step step')) :
    ∃ common, MultiStep CompatibleStep left common ∧
      MultiStep CompatibleStep right common := by
  rcases hleft with ⟨motive₁, rfl, hmotive₁⟩ | ⟨base₁, rfl, hbase₁⟩ |
    ⟨step₁, rfl, hstep₁⟩
  · rcases hright with ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩
    · obtain ⟨common, p₁, p₂⟩ := hmotive hmotive₁ hmotive₂
      refine ⟨.natRec common base step (.natLit (number + 1)), ?_, ?_⟩
      · exact MultiStep.map (fun m => .natRec m base step (.natLit (number + 1)))
          (by intro a b h; exact CompatibleStep.natRecMotive h) p₁
      · exact MultiStep.map (fun m => .natRec m base step (.natLit (number + 1)))
          (by intro a b h; exact CompatibleStep.natRecMotive h) p₂
    · exact ⟨.natRec motive₁ base₂ step (.natLit (number + 1)),
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
    · exact ⟨.natRec motive₁ base step₂ (.natLit (number + 1)),
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
  · rcases hright with ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩
    · exact ⟨.natRec motive₂ base₁ step (.natLit (number + 1)),
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
    · obtain ⟨common, p₁, p₂⟩ := hbase hbase₁ hbase₂
      refine ⟨.natRec motive common step (.natLit (number + 1)), ?_, ?_⟩
      · exact MultiStep.map (fun b => .natRec motive b step (.natLit (number + 1)))
          (by intro a b h; exact CompatibleStep.natRecBase h) p₁
      · exact MultiStep.map (fun b => .natRec motive b step (.natLit (number + 1)))
          (by intro a b h; exact CompatibleStep.natRecBase h) p₂
    · exact ⟨.natRec motive base₁ step₂ (.natLit (number + 1)),
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
  · rcases hright with ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩
    · exact ⟨.natRec motive₂ base step₁ (.natLit (number + 1)),
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
    · exact ⟨.natRec motive base₂ step₁ (.natLit (number + 1)),
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
    · obtain ⟨common, p₁, p₂⟩ := hstep hstep₁ hstep₂
      refine ⟨.natRec motive base common (.natLit (number + 1)), ?_, ?_⟩
      · exact MultiStep.map (fun s => .natRec motive base s (.natLit (number + 1)))
          (by intro a b h; exact CompatibleStep.natRecStep h) p₁
      · exact MultiStep.map (fun s => .natRec motive base s (.natLit (number + 1)))
          (by intro a b h; exact CompatibleStep.natRecStep h) p₂

theorem CompatibleStep.natRec_compactSucc_root_overlap
    {motive base step left right : CoreTerm} (number : Nat)
    (hleft :
      left = .app (.app step (.natLit number))
        (.natRec motive base step (.natLit number)) ∨
      left = .natRec motive base step (.succ (.natLit number)))
    (hright :
      CompatibleStep (.natRec motive base step (.natLit (number + 1))) right) :
    ∃ common, MultiStep CompatibleStep left common ∧
      MultiStep CompatibleStep right common := by
  rcases hleft with hleftRoot | hleftExpand
  · subst left
    rcases CompatibleStep.natRec_compactSucc_components number hright with
      ⟨motive', rfl, hmotive⟩ | ⟨base', rfl, hbase⟩ |
      ⟨step', rfl, hstep⟩ | hroot | hexpand
    · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.natRec_compactSucc_motive_peak number hmotive
      exact ⟨common, hrootPath, hfieldPath⟩
    · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.natRec_compactSucc_base_peak number hbase
      exact ⟨common, hrootPath, hfieldPath⟩
    · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.natRec_compactSucc_step_peak number hstep
      exact ⟨common, hrootPath, hfieldPath⟩
    · subst right
      exact ⟨.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number)), .refl _, .refl _⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hexpandPath⟩ :=
        CompatibleStep.natRec_compactSucc_peak number
      exact ⟨common, hrootPath, hexpandPath⟩
  · subst left
    rcases CompatibleStep.natRec_compactSucc_components number hright with
      ⟨motive', rfl, hmotive⟩ | ⟨base', rfl, hbase⟩ |
      ⟨step', rfl, hstep⟩ | hroot | hexpand
    · exact ⟨.natRec motive' base step (.succ (.natLit number)),
        .tail (.natRecMotive hmotive) (.refl _),
        .tail (.natRecTarget (.natLitSucc number)) (.refl _)⟩
    · exact ⟨.natRec motive base' step (.succ (.natLit number)),
        .tail (.natRecBase hbase) (.refl _),
        .tail (.natRecTarget (.natLitSucc number)) (.refl _)⟩
    · exact ⟨.natRec motive base step' (.succ (.natLit number)),
        .tail (.natRecStep hstep) (.refl _),
        .tail (.natRecTarget (.natLitSucc number)) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hexpandPath⟩ :=
        CompatibleStep.natRec_compactSucc_peak number
      exact ⟨common, hexpandPath, hrootPath⟩
    · subst right
      exact ⟨.natRec motive base step (.succ (.natLit number)), .refl _, .refl _⟩

theorem CompatibleStep.natRec_compactSucc_locally_joinable
    {motive base step : CoreTerm} (number : Nat)
    (hmotive : LocallyJoinableAt motive) (hbase : LocallyJoinableAt base)
    (hstep : LocallyJoinableAt step) :
    LocallyJoinableAt (.natRec motive base step (.natLit (number + 1))) := by
  intro left right hleft hright
  have reverse {a b : CoreTerm}
      (h : ∃ common, MultiStep CompatibleStep a common ∧
        MultiStep CompatibleStep b common) :
      ∃ common, MultiStep CompatibleStep b common ∧
        MultiStep CompatibleStep a common := by
    obtain ⟨common, ha, hb⟩ := h
    exact ⟨common, hb, ha⟩
  rcases CompatibleStep.natRec_compactSucc_components number hleft with
    ⟨motive₁, rfl, hmotive₁⟩ | ⟨base₁, rfl, hbase₁⟩ |
    ⟨step₁, rfl, hstep₁⟩ | hleftRoot | hleftExpand
  · rcases CompatibleStep.natRec_compactSucc_components number hright with
      ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩ | hrightRoot | hrightExpand
    · exact CompatibleStep.natRec_compactSucc_field_pair number hmotive hbase hstep
        (Or.inl ⟨motive₁, rfl, hmotive₁⟩) (Or.inl ⟨motive₂, rfl, hmotive₂⟩)
    · exact CompatibleStep.natRec_compactSucc_field_pair number hmotive hbase hstep
        (Or.inl ⟨motive₁, rfl, hmotive₁⟩) (Or.inr (Or.inl ⟨base₂, rfl, hbase₂⟩))
    · exact CompatibleStep.natRec_compactSucc_field_pair number hmotive hbase hstep
        (Or.inl ⟨motive₁, rfl, hmotive₁⟩)
        (Or.inr (Or.inr ⟨step₂, rfl, hstep₂⟩))
    · exact reverse (CompatibleStep.natRec_compactSucc_root_overlap number
        (Or.inl hrightRoot) hleft)
    · subst right
      exact ⟨.natRec motive₁ base step (.succ (.natLit number)),
        .tail (.natRecTarget (.natLitSucc number)) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
  · rcases CompatibleStep.natRec_compactSucc_components number hright with
      ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩ | hrightRoot | hrightExpand
    · exact CompatibleStep.natRec_compactSucc_field_pair number hmotive hbase hstep
        (Or.inr (Or.inl ⟨base₁, rfl, hbase₁⟩))
        (Or.inl ⟨motive₂, rfl, hmotive₂⟩)
    · exact CompatibleStep.natRec_compactSucc_field_pair number hmotive hbase hstep
        (Or.inr (Or.inl ⟨base₁, rfl, hbase₁⟩))
        (Or.inr (Or.inl ⟨base₂, rfl, hbase₂⟩))
    · exact CompatibleStep.natRec_compactSucc_field_pair number hmotive hbase hstep
        (Or.inr (Or.inl ⟨base₁, rfl, hbase₁⟩))
        (Or.inr (Or.inr ⟨step₂, rfl, hstep₂⟩))
    · exact reverse (CompatibleStep.natRec_compactSucc_root_overlap number
        (Or.inl hrightRoot) hleft)
    · subst right
      exact ⟨.natRec motive base₁ step (.succ (.natLit number)),
        .tail (.natRecTarget (.natLitSucc number)) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
  · rcases CompatibleStep.natRec_compactSucc_components number hright with
      ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩ | hrightRoot | hrightExpand
    · exact CompatibleStep.natRec_compactSucc_field_pair number hmotive hbase hstep
        (Or.inr (Or.inr ⟨step₁, rfl, hstep₁⟩))
        (Or.inl ⟨motive₂, rfl, hmotive₂⟩)
    · exact CompatibleStep.natRec_compactSucc_field_pair number hmotive hbase hstep
        (Or.inr (Or.inr ⟨step₁, rfl, hstep₁⟩))
        (Or.inr (Or.inl ⟨base₂, rfl, hbase₂⟩))
    · exact CompatibleStep.natRec_compactSucc_field_pair number hmotive hbase hstep
        (Or.inr (Or.inr ⟨step₁, rfl, hstep₁⟩))
        (Or.inr (Or.inr ⟨step₂, rfl, hstep₂⟩))
    · exact reverse (CompatibleStep.natRec_compactSucc_root_overlap number
        (Or.inl hrightRoot) hleft)
    · subst right
      exact ⟨.natRec motive base step₁ (.succ (.natLit number)),
        .tail (.natRecTarget (.natLitSucc number)) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
  · exact CompatibleStep.natRec_compactSucc_root_overlap number
      (Or.inl hleftRoot) hright
  · subst left
    rcases CompatibleStep.natRec_compactSucc_components number hright with
      ⟨motive₂, rfl, hmotive₂⟩ | ⟨base₂, rfl, hbase₂⟩ |
      ⟨step₂, rfl, hstep₂⟩ | hrightRoot | hrightExpand
    · exact ⟨.natRec motive₂ base step (.succ (.natLit number)),
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecTarget (.natLitSucc number)) (.refl _)⟩
    · exact ⟨.natRec motive base₂ step (.succ (.natLit number)),
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecTarget (.natLitSucc number)) (.refl _)⟩
    · exact ⟨.natRec motive base step₂ (.succ (.natLit number)),
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecTarget (.natLitSucc number)) (.refl _)⟩
    · exact reverse (CompatibleStep.natRec_compactSucc_root_overlap number
        (Or.inl hrightRoot) hleft)
    · subst right
      exact ⟨.natRec motive base step (.succ (.natLit number)), .refl _, .refl _⟩

theorem CompatibleStep.natRec_numeral_locally_joinable
    {motive base step : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hbase : LocallyJoinableAt base)
    (hstep : LocallyJoinableAt step) (number : Nat) :
    LocallyJoinableAt (.natRec motive base step (.natLit number)) := by
  cases number with
  | zero =>
      change LocallyJoinableAt (.natRec motive base step (.natLit 0))
      exact CompatibleStep.natRec_compactZero_locally_joinable hmotive hbase hstep
  | succ number =>
      change LocallyJoinableAt
        (.natRec motive base step (.natLit (number + 1)))
      exact CompatibleStep.natRec_compactSucc_locally_joinable
        number hmotive hbase hstep

theorem CompatibleStep.natRec_neutral_locally_joinable
    {motive base step target : CoreTerm}
    (hnoZero : target ≠ .zero)
    (hnoSucc : ∀ number, target ≠ .succ number)
    (hnoNatLit : ∀ number, target ≠ .natLit number)
    (hmotive : LocallyJoinableAt motive) (hbase : LocallyJoinableAt base)
    (hstep : LocallyJoinableAt step) (htarget : LocallyJoinableAt target) :
    LocallyJoinableAt (.natRec motive base step target) := by
  change ∀ {left right}, CompatibleStep (.natRec motive base step target) left →
    CompatibleStep (.natRec motive base step target) right →
      ∃ common, MultiStep CompatibleStep left common ∧
        MultiStep CompatibleStep right common
  exact CompatibleStep.fourField_locally_joinable
    (fun m b s n => .natRec m b s n)
    (fun h => CompatibleStep.natRecMotive h)
    (fun h => CompatibleStep.natRecBase h)
    (fun h => CompatibleStep.natRecStep h)
    (fun h => CompatibleStep.natRecTarget h)
    (by
      intro result h
      cases h with
      | head hroot =>
          cases hroot with
          | natRecTarget hnext =>
              exact Or.inr (Or.inr (Or.inr ⟨_, rfl, .head hnext⟩))
          | natRecZero => exact False.elim (hnoZero rfl)
          | natRecSucc _ _ _ number => exact False.elim (hnoSucc number rfl)
          | natRecNumeralZero _ _ _ => exact False.elim (hnoNatLit 0 rfl)
          | natRecNumeralSucc _ _ _ number =>
              exact False.elim (hnoNatLit (number + 1) rfl)
      | natRecMotive hnext => exact Or.inl ⟨_, rfl, hnext⟩
      | natRecBase hnext => exact Or.inr (Or.inl ⟨_, rfl, hnext⟩)
      | natRecStep hnext => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hnext⟩))
      | natRecTarget hnext =>
          exact Or.inr (Or.inr (Or.inr ⟨_, rfl, hnext⟩)))
    hmotive hbase hstep htarget

theorem CompatibleStep.eqRec_type_peak
    {type type' left motive proof value reflType reflValue : CoreTerm}
    (htype : CompatibleStep type type') :
    ∃ common,
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue)) proof ∧
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue))
        (.eqRec type' left motive proof value (.refl reflType reflValue)) ∧
      MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep
        (.eqRec type' left motive proof value (.refl reflType reflValue)) common := by
  exact ⟨proof, .head (.eqRecRefl type left motive proof value reflType reflValue),
    .eqRecType htype, .refl _,
    .tail (.head (.eqRecRefl type' left motive proof value reflType reflValue)) (.refl _)⟩

theorem CompatibleStep.eqRec_left_peak
    {type left left' motive proof value reflType reflValue : CoreTerm}
    (hleft : CompatibleStep left left') :
    ∃ common,
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue)) proof ∧
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue))
        (.eqRec type left' motive proof value (.refl reflType reflValue)) ∧
      MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep
        (.eqRec type left' motive proof value (.refl reflType reflValue)) common := by
  exact ⟨proof, .head (.eqRecRefl type left motive proof value reflType reflValue),
    .eqRecLeft hleft, .refl _,
    .tail (.head (.eqRecRefl type left' motive proof value reflType reflValue)) (.refl _)⟩

theorem CompatibleStep.eqRec_motive_peak
    {type left motive motive' proof value reflType reflValue : CoreTerm}
    (hmotive : CompatibleStep motive motive') :
    ∃ common,
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue)) proof ∧
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue))
        (.eqRec type left motive' proof value (.refl reflType reflValue)) ∧
      MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep
        (.eqRec type left motive' proof value (.refl reflType reflValue)) common := by
  exact ⟨proof, .head (.eqRecRefl type left motive proof value reflType reflValue),
    .eqRecMotive hmotive, .refl _,
    .tail (.head (.eqRecRefl type left motive' proof value reflType reflValue)) (.refl _)⟩

theorem CompatibleStep.eqRec_proof_peak
    {type left motive proof proof' value reflType reflValue : CoreTerm}
    (hproof : CompatibleStep proof proof') :
    ∃ common,
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue)) proof ∧
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue))
        (.eqRec type left motive proof' value (.refl reflType reflValue)) ∧
      MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep
        (.eqRec type left motive proof' value (.refl reflType reflValue)) common := by
  exact ⟨proof', .head (.eqRecRefl type left motive proof value reflType reflValue),
    .eqRecProof hproof, .tail hproof (.refl _),
    .tail (.head (.eqRecRefl type left motive proof' value reflType reflValue)) (.refl _)⟩

theorem CompatibleStep.eqRec_value_peak
    {type left motive proof value value' reflType reflValue : CoreTerm}
    (hvalue : CompatibleStep value value') :
    ∃ common,
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue)) proof ∧
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue))
        (.eqRec type left motive proof value' (.refl reflType reflValue)) ∧
      MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep
        (.eqRec type left motive proof value' (.refl reflType reflValue)) common := by
  exact ⟨proof, .head (.eqRecRefl type left motive proof value reflType reflValue),
    .eqRecValue hvalue, .refl _,
    .tail (.head (.eqRecRefl type left motive proof value' reflType reflValue)) (.refl _)⟩

theorem CompatibleStep.eqRec_refl_type_peak
    {type left motive proof value reflType reflType' reflValue : CoreTerm}
    (hreflType : CompatibleStep reflType reflType') :
    ∃ common,
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue)) proof ∧
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue))
        (.eqRec type left motive proof value (.refl reflType' reflValue)) ∧
      MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep
        (.eqRec type left motive proof value (.refl reflType' reflValue)) common := by
  exact ⟨proof, .head (.eqRecRefl type left motive proof value reflType reflValue),
    .eqRecEquation (.reflType hreflType), .refl _,
    .tail (.head (.eqRecRefl type left motive proof value reflType' reflValue)) (.refl _)⟩

theorem CompatibleStep.eqRec_refl_value_peak
    {type left motive proof value reflType reflValue reflValue' : CoreTerm}
    (hreflValue : CompatibleStep reflValue reflValue') :
    ∃ common,
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue)) proof ∧
      CompatibleStep (.eqRec type left motive proof value (.refl reflType reflValue))
        (.eqRec type left motive proof value (.refl reflType reflValue')) ∧
      MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep
        (.eqRec type left motive proof value (.refl reflType reflValue')) common := by
  exact ⟨proof, .head (.eqRecRefl type left motive proof value reflType reflValue),
    .eqRecEquation (.reflValue hreflValue), .refl _,
    .tail (.head (.eqRecRefl type left motive proof value reflType reflValue')) (.refl _)⟩

theorem CompatibleStep.eqRec_refl_root_overlap
    {type left motive proof value reflType reflValue other : CoreTerm}
    (hother : CompatibleStep
      (.eqRec type left motive proof value (.refl reflType reflValue)) other) :
    ∃ common, MultiStep CompatibleStep proof common ∧
      MultiStep CompatibleStep other common := by
  cases hother with
  | head hroot =>
      cases hroot with
      | eqRecRefl => exact ⟨proof, .refl _, .refl _⟩
      | eqRecTarget htarget => cases htarget
  | eqRecType hnext =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.eqRec_type_peak hnext
      exact ⟨common, hrootPath, hfieldPath⟩
  | eqRecLeft hnext =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.eqRec_left_peak hnext
      exact ⟨common, hrootPath, hfieldPath⟩
  | eqRecMotive hnext =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.eqRec_motive_peak hnext
      exact ⟨common, hrootPath, hfieldPath⟩
  | eqRecProof hnext =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.eqRec_proof_peak hnext
      exact ⟨common, hrootPath, hfieldPath⟩
  | eqRecValue hnext =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.eqRec_value_peak hnext
      exact ⟨common, hrootPath, hfieldPath⟩
  | eqRecEquation hnext =>
      rcases CompatibleStep.refl_components hnext with
        ⟨reflType', rfl, htype⟩ | ⟨reflValue', rfl, hvalue⟩
      · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
          CompatibleStep.eqRec_refl_type_peak htype
        exact ⟨common, hrootPath, hfieldPath⟩
      · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
          CompatibleStep.eqRec_refl_value_peak hvalue
        exact ⟨common, hrootPath, hfieldPath⟩

theorem CompatibleStep.eqRec_refl_locally_joinable
    {type left motive proof value reflType reflValue : CoreTerm}
    (htypeLocal : LocallyJoinableAt type) (hleftLocal : LocallyJoinableAt left)
    (hmotiveLocal : LocallyJoinableAt motive) (hproofLocal : LocallyJoinableAt proof)
    (hvalueLocal : LocallyJoinableAt value) (hreflTypeLocal : LocallyJoinableAt reflType)
    (hreflValueLocal : LocallyJoinableAt reflValue) :
    LocallyJoinableAt (.eqRec type left motive proof value (.refl reflType reflValue)) := by
  intro result₁ result₂ h₁ h₂
  cases h₁ with
  | head hroot =>
      cases hroot with
      | eqRecRefl => exact CompatibleStep.eqRec_refl_root_overlap h₂
      | eqRecTarget htarget => cases htarget
  | eqRecType htype_one =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | eqRecRefl =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.eqRec_refl_root_overlap (.eqRecType htype_one)
              exact ⟨common, hfieldPath, hrootPath⟩
          | eqRecTarget htarget => cases htarget
      | eqRecType htype_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecType htype_one) (.eqRecType htype_two)
            (Or.inl ⟨_, rfl, htype_one⟩) (Or.inl ⟨_, rfl, htype_two⟩)
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecLeft hleft_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecType htype_one) (.eqRecLeft hleft_two)
            (Or.inl ⟨_, rfl, htype_one⟩) (Or.inr (Or.inl ⟨_, rfl, hleft_two⟩))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecMotive hmotive_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecType htype_one) (.eqRecMotive hmotive_two)
            (Or.inl ⟨_, rfl, htype_one⟩) (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_two⟩)))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecProof hproof_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecType htype_one) (.eqRecProof hproof_two)
            (Or.inl ⟨_, rfl, htype_one⟩) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_two⟩))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecValue hvalue_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecType htype_one) (.eqRecValue hvalue_two)
            (Or.inl ⟨_, rfl, htype_one⟩) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_two⟩)))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecEquation heq₂ =>
          rcases CompatibleStep.refl_components heq₂ with
            ⟨reflType₂, rfl, hreflType_two⟩ | ⟨reflValue₂, rfl, hreflValue_two⟩
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecType htype_one) (.eqRecEquation (.reflType hreflType_two))
              (Or.inl ⟨_, rfl, htype_one⟩) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_two⟩))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecType htype_one) (.eqRecEquation (.reflValue hreflValue_two))
              (Or.inl ⟨_, rfl, htype_one⟩) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_two⟩)))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
  | eqRecLeft hleft_one =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | eqRecRefl =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.eqRec_refl_root_overlap (.eqRecLeft hleft_one)
              exact ⟨common, hfieldPath, hrootPath⟩
          | eqRecTarget htarget => cases htarget
      | eqRecType htype_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecLeft hleft_one) (.eqRecType htype_two)
            (Or.inr (Or.inl ⟨_, rfl, hleft_one⟩)) (Or.inl ⟨_, rfl, htype_two⟩)
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecLeft hleft_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecLeft hleft_one) (.eqRecLeft hleft_two)
            (Or.inr (Or.inl ⟨_, rfl, hleft_one⟩)) (Or.inr (Or.inl ⟨_, rfl, hleft_two⟩))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecMotive hmotive_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecLeft hleft_one) (.eqRecMotive hmotive_two)
            (Or.inr (Or.inl ⟨_, rfl, hleft_one⟩)) (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_two⟩)))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecProof hproof_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecLeft hleft_one) (.eqRecProof hproof_two)
            (Or.inr (Or.inl ⟨_, rfl, hleft_one⟩)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_two⟩))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecValue hvalue_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecLeft hleft_one) (.eqRecValue hvalue_two)
            (Or.inr (Or.inl ⟨_, rfl, hleft_one⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_two⟩)))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecEquation heq₂ =>
          rcases CompatibleStep.refl_components heq₂ with
            ⟨reflType₂, rfl, hreflType_two⟩ | ⟨reflValue₂, rfl, hreflValue_two⟩
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecLeft hleft_one) (.eqRecEquation (.reflType hreflType_two))
              (Or.inr (Or.inl ⟨_, rfl, hleft_one⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_two⟩))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecLeft hleft_one) (.eqRecEquation (.reflValue hreflValue_two))
              (Or.inr (Or.inl ⟨_, rfl, hleft_one⟩)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_two⟩)))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
  | eqRecMotive hmotive_one =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | eqRecRefl =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.eqRec_refl_root_overlap (.eqRecMotive hmotive_one)
              exact ⟨common, hfieldPath, hrootPath⟩
          | eqRecTarget htarget => cases htarget
      | eqRecType htype_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecMotive hmotive_one) (.eqRecType htype_two)
            (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_one⟩))) (Or.inl ⟨_, rfl, htype_two⟩)
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecLeft hleft_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecMotive hmotive_one) (.eqRecLeft hleft_two)
            (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_one⟩))) (Or.inr (Or.inl ⟨_, rfl, hleft_two⟩))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecMotive hmotive_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecMotive hmotive_one) (.eqRecMotive hmotive_two)
            (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_one⟩))) (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_two⟩)))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecProof hproof_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecMotive hmotive_one) (.eqRecProof hproof_two)
            (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_one⟩))) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_two⟩))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecValue hvalue_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecMotive hmotive_one) (.eqRecValue hvalue_two)
            (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_one⟩))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_two⟩)))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecEquation heq₂ =>
          rcases CompatibleStep.refl_components heq₂ with
            ⟨reflType₂, rfl, hreflType_two⟩ | ⟨reflValue₂, rfl, hreflValue_two⟩
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecMotive hmotive_one) (.eqRecEquation (.reflType hreflType_two))
              (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_one⟩))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_two⟩))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecMotive hmotive_one) (.eqRecEquation (.reflValue hreflValue_two))
              (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_one⟩))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_two⟩)))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
  | eqRecProof hproof_one =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | eqRecRefl =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.eqRec_refl_root_overlap (.eqRecProof hproof_one)
              exact ⟨common, hfieldPath, hrootPath⟩
          | eqRecTarget htarget => cases htarget
      | eqRecType htype_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecProof hproof_one) (.eqRecType htype_two)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_one⟩)))) (Or.inl ⟨_, rfl, htype_two⟩)
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecLeft hleft_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecProof hproof_one) (.eqRecLeft hleft_two)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_one⟩)))) (Or.inr (Or.inl ⟨_, rfl, hleft_two⟩))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecMotive hmotive_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecProof hproof_one) (.eqRecMotive hmotive_two)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_one⟩)))) (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_two⟩)))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecProof hproof_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecProof hproof_one) (.eqRecProof hproof_two)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_one⟩)))) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_two⟩))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecValue hvalue_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecProof hproof_one) (.eqRecValue hvalue_two)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_one⟩)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_two⟩)))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecEquation heq₂ =>
          rcases CompatibleStep.refl_components heq₂ with
            ⟨reflType₂, rfl, hreflType_two⟩ | ⟨reflValue₂, rfl, hreflValue_two⟩
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecProof hproof_one) (.eqRecEquation (.reflType hreflType_two))
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_one⟩)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_two⟩))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecProof hproof_one) (.eqRecEquation (.reflValue hreflValue_two))
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_one⟩)))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_two⟩)))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
  | eqRecValue hvalue_one =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | eqRecRefl =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.eqRec_refl_root_overlap (.eqRecValue hvalue_one)
              exact ⟨common, hfieldPath, hrootPath⟩
          | eqRecTarget htarget => cases htarget
      | eqRecType htype_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecValue hvalue_one) (.eqRecType htype_two)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_one⟩))))) (Or.inl ⟨_, rfl, htype_two⟩)
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecLeft hleft_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecValue hvalue_one) (.eqRecLeft hleft_two)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_one⟩))))) (Or.inr (Or.inl ⟨_, rfl, hleft_two⟩))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecMotive hmotive_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecValue hvalue_one) (.eqRecMotive hmotive_two)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_one⟩))))) (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_two⟩)))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecProof hproof_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecValue hvalue_one) (.eqRecProof hproof_two)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_one⟩))))) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_two⟩))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecValue hvalue_two =>
          exact CompatibleStep.sevenField_pair_joinable_of_decompositions
            (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
            (fun h => CompatibleStep.eqRecType h)
            (fun h => CompatibleStep.eqRecLeft h)
            (fun h => CompatibleStep.eqRecMotive h)
            (fun h => CompatibleStep.eqRecProof h)
            (fun h => CompatibleStep.eqRecValue h)
            (fun h => CompatibleStep.eqRecEquation (.reflType h))
            (fun h => CompatibleStep.eqRecEquation (.reflValue h))
            (.eqRecValue hvalue_one) (.eqRecValue hvalue_two)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_one⟩))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_two⟩)))))
            htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
            hreflTypeLocal hreflValueLocal
      | eqRecEquation heq₂ =>
          rcases CompatibleStep.refl_components heq₂ with
            ⟨reflType₂, rfl, hreflType_two⟩ | ⟨reflValue₂, rfl, hreflValue_two⟩
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecValue hvalue_one) (.eqRecEquation (.reflType hreflType_two))
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_one⟩))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_two⟩))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
          ·
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecValue hvalue_one) (.eqRecEquation (.reflValue hreflValue_two))
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_one⟩))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_two⟩)))))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
  | eqRecEquation heq₁ =>
      rcases CompatibleStep.refl_components heq₁ with
        ⟨reflType₁, rfl, hreflType_one⟩ | ⟨reflValue₁, rfl, hreflValue_one⟩
      ·
        cases h₂ with
        | head hroot =>
            cases hroot with
            | eqRecRefl =>
                obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.eqRec_refl_root_overlap (.eqRecEquation (.reflType hreflType_one))
                exact ⟨common, hfieldPath, hrootPath⟩
            | eqRecTarget htarget => cases htarget
        | eqRecType htype_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflType hreflType_one)) (.eqRecType htype_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_one⟩)))))) (Or.inl ⟨_, rfl, htype_two⟩)
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecLeft hleft_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflType hreflType_one)) (.eqRecLeft hleft_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_one⟩)))))) (Or.inr (Or.inl ⟨_, rfl, hleft_two⟩))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecMotive hmotive_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflType hreflType_one)) (.eqRecMotive hmotive_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_one⟩)))))) (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_two⟩)))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecProof hproof_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflType hreflType_one)) (.eqRecProof hproof_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_one⟩)))))) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_two⟩))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecValue hvalue_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflType hreflType_one)) (.eqRecValue hvalue_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_one⟩)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_two⟩)))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecEquation heq₂ =>
            rcases CompatibleStep.refl_components heq₂ with
              ⟨reflType₂, rfl, hreflType_two⟩ | ⟨reflValue₂, rfl, hreflValue_two⟩
            ·
              exact CompatibleStep.sevenField_pair_joinable_of_decompositions
                (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
                (fun h => CompatibleStep.eqRecType h)
                (fun h => CompatibleStep.eqRecLeft h)
                (fun h => CompatibleStep.eqRecMotive h)
                (fun h => CompatibleStep.eqRecProof h)
                (fun h => CompatibleStep.eqRecValue h)
                (fun h => CompatibleStep.eqRecEquation (.reflType h))
                (fun h => CompatibleStep.eqRecEquation (.reflValue h))
                (.eqRecEquation (.reflType hreflType_one)) (.eqRecEquation (.reflType hreflType_two))
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_one⟩)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_two⟩))))))
                htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
                hreflTypeLocal hreflValueLocal
            ·
              exact CompatibleStep.sevenField_pair_joinable_of_decompositions
                (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
                (fun h => CompatibleStep.eqRecType h)
                (fun h => CompatibleStep.eqRecLeft h)
                (fun h => CompatibleStep.eqRecMotive h)
                (fun h => CompatibleStep.eqRecProof h)
                (fun h => CompatibleStep.eqRecValue h)
                (fun h => CompatibleStep.eqRecEquation (.reflType h))
                (fun h => CompatibleStep.eqRecEquation (.reflValue h))
                (.eqRecEquation (.reflType hreflType_one)) (.eqRecEquation (.reflValue hreflValue_two))
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_one⟩)))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_two⟩)))))))
                htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
                hreflTypeLocal hreflValueLocal
      ·
        cases h₂ with
        | head hroot =>
            cases hroot with
            | eqRecRefl =>
                obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.eqRec_refl_root_overlap (.eqRecEquation (.reflValue hreflValue_one))
                exact ⟨common, hfieldPath, hrootPath⟩
            | eqRecTarget htarget => cases htarget
        | eqRecType htype_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflValue hreflValue_one)) (.eqRecType htype_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_one⟩))))))) (Or.inl ⟨_, rfl, htype_two⟩)
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecLeft hleft_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflValue hreflValue_one)) (.eqRecLeft hleft_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_one⟩))))))) (Or.inr (Or.inl ⟨_, rfl, hleft_two⟩))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecMotive hmotive_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflValue hreflValue_one)) (.eqRecMotive hmotive_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_one⟩))))))) (Or.inr (Or.inr (Or.inl ⟨_, rfl, hmotive_two⟩)))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecProof hproof_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflValue hreflValue_one)) (.eqRecProof hproof_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_one⟩))))))) (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hproof_two⟩))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecValue hvalue_two =>
            exact CompatibleStep.sevenField_pair_joinable_of_decompositions
              (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
              (fun h => CompatibleStep.eqRecType h)
              (fun h => CompatibleStep.eqRecLeft h)
              (fun h => CompatibleStep.eqRecMotive h)
              (fun h => CompatibleStep.eqRecProof h)
              (fun h => CompatibleStep.eqRecValue h)
              (fun h => CompatibleStep.eqRecEquation (.reflType h))
              (fun h => CompatibleStep.eqRecEquation (.reflValue h))
              (.eqRecEquation (.reflValue hreflValue_one)) (.eqRecValue hvalue_two)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_one⟩))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hvalue_two⟩)))))
              htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
              hreflTypeLocal hreflValueLocal
        | eqRecEquation heq₂ =>
            rcases CompatibleStep.refl_components heq₂ with
              ⟨reflType₂, rfl, hreflType_two⟩ | ⟨reflValue₂, rfl, hreflValue_two⟩
            ·
              exact CompatibleStep.sevenField_pair_joinable_of_decompositions
                (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
                (fun h => CompatibleStep.eqRecType h)
                (fun h => CompatibleStep.eqRecLeft h)
                (fun h => CompatibleStep.eqRecMotive h)
                (fun h => CompatibleStep.eqRecProof h)
                (fun h => CompatibleStep.eqRecValue h)
                (fun h => CompatibleStep.eqRecEquation (.reflType h))
                (fun h => CompatibleStep.eqRecEquation (.reflValue h))
                (.eqRecEquation (.reflValue hreflValue_one)) (.eqRecEquation (.reflType hreflType_two))
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_one⟩))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hreflType_two⟩))))))
                htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
                hreflTypeLocal hreflValueLocal
            ·
              exact CompatibleStep.sevenField_pair_joinable_of_decompositions
                (fun t l m p v rt rv => .eqRec t l m p v (.refl rt rv))
                (fun h => CompatibleStep.eqRecType h)
                (fun h => CompatibleStep.eqRecLeft h)
                (fun h => CompatibleStep.eqRecMotive h)
                (fun h => CompatibleStep.eqRecProof h)
                (fun h => CompatibleStep.eqRecValue h)
                (fun h => CompatibleStep.eqRecEquation (.reflType h))
                (fun h => CompatibleStep.eqRecEquation (.reflValue h))
                (.eqRecEquation (.reflValue hreflValue_one)) (.eqRecEquation (.reflValue hreflValue_two))
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_one⟩))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl, hreflValue_two⟩)))))))
                htypeLocal hleftLocal hmotiveLocal hproofLocal hvalueLocal
                hreflTypeLocal hreflValueLocal

theorem CompatibleStep.eqRec_neutral_locally_joinable
    {type left motive proof value target : CoreTerm}
    (hnoRefl : ∀ reflType reflValue, target ≠ .refl reflType reflValue)
    (htype : LocallyJoinableAt type) (hleft : LocallyJoinableAt left)
    (hmotive : LocallyJoinableAt motive) (hproof : LocallyJoinableAt proof)
    (hvalue : LocallyJoinableAt value) (htarget : LocallyJoinableAt target) :
    LocallyJoinableAt (.eqRec type left motive proof value target) := by
  exact CompatibleStep.sixField_locally_joinable_of_decomposition
    (fun t l m p v e => .eqRec t l m p v e)
    (fun h => CompatibleStep.eqRecType h)
    (fun h => CompatibleStep.eqRecLeft h)
    (fun h => CompatibleStep.eqRecMotive h)
    (fun h => CompatibleStep.eqRecProof h)
    (fun h => CompatibleStep.eqRecValue h)
    (fun h => CompatibleStep.eqRecEquation h)
    (by
      intro result h
      cases h with
      | head hroot =>
          cases hroot with
          | eqRecTarget hnext =>
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, .head hnext⟩))))
          | eqRecRefl => exact False.elim (hnoRefl _ _ rfl)
      | eqRecType hnext => exact Or.inl ⟨_, rfl, hnext⟩
      | eqRecLeft hnext => exact Or.inr (Or.inl ⟨_, rfl, hnext⟩)
      | eqRecMotive hnext => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hnext⟩))
      | eqRecProof hnext => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hnext⟩)))
      | eqRecValue hnext => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hnext⟩))))
      | eqRecEquation hnext => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hnext⟩)))))
    htype hleft hmotive hproof hvalue htarget

theorem CompatibleStep.sumRec_inl_motive_peak
    {motive motive' left right type value : CoreTerm}
    (hmotive : CompatibleStep motive motive') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inl type value)) (.app left value) ∧
      CompatibleStep (.sumRec motive left right (.inl type value))
        (.sumRec motive' left right (.inl type value)) ∧
      MultiStep CompatibleStep (.app left value) common ∧
      MultiStep CompatibleStep (.sumRec motive' left right (.inl type value)) common := by
  exact ⟨.app left value, .head (.sumRecInl motive left right type value),
    .sumRecMotive hmotive, .refl _,
    .tail (.head (.sumRecInl motive' left right type value)) (.refl _)⟩

theorem CompatibleStep.sumRec_inl_left_peak
    {motive left left' right type value : CoreTerm}
    (hleft : CompatibleStep left left') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inl type value)) (.app left value) ∧
      CompatibleStep (.sumRec motive left right (.inl type value))
        (.sumRec motive left' right (.inl type value)) ∧
      MultiStep CompatibleStep (.app left value) common ∧
      MultiStep CompatibleStep (.sumRec motive left' right (.inl type value)) common := by
  exact ⟨.app left' value, .head (.sumRecInl motive left right type value),
    .sumRecLeft hleft, .tail (.appFunction hleft) (.refl _),
    .tail (.head (.sumRecInl motive left' right type value)) (.refl _)⟩

theorem CompatibleStep.sumRec_inl_right_peak
    {motive left right right' type value : CoreTerm}
    (hright : CompatibleStep right right') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inl type value)) (.app left value) ∧
      CompatibleStep (.sumRec motive left right (.inl type value))
        (.sumRec motive left right' (.inl type value)) ∧
      MultiStep CompatibleStep (.app left value) common ∧
      MultiStep CompatibleStep (.sumRec motive left right' (.inl type value)) common := by
  exact ⟨.app left value, .head (.sumRecInl motive left right type value),
    .sumRecRight hright, .refl _,
    .tail (.head (.sumRecInl motive left right' type value)) (.refl _)⟩

theorem CompatibleStep.sumRec_inl_annotation_peak
    {motive left right type type' value : CoreTerm}
    (htype : CompatibleStep type type') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inl type value)) (.app left value) ∧
      CompatibleStep (.sumRec motive left right (.inl type value))
        (.sumRec motive left right (.inl type' value)) ∧
      MultiStep CompatibleStep (.app left value) common ∧
      MultiStep CompatibleStep (.sumRec motive left right (.inl type' value)) common := by
  exact ⟨.app left value, .head (.sumRecInl motive left right type value),
    .sumRecTarget (.inlType htype), .refl _,
    .tail (.head (.sumRecInl motive left right type' value)) (.refl _)⟩

theorem CompatibleStep.sumRec_inl_value_peak
    {motive left right type value value' : CoreTerm}
    (hvalue : CompatibleStep value value') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inl type value)) (.app left value) ∧
      CompatibleStep (.sumRec motive left right (.inl type value))
        (.sumRec motive left right (.inl type value')) ∧
      MultiStep CompatibleStep (.app left value) common ∧
      MultiStep CompatibleStep (.sumRec motive left right (.inl type value')) common := by
  exact ⟨.app left value', .head (.sumRecInl motive left right type value),
    .sumRecTarget (.inlValue hvalue), .tail (.appArgument hvalue) (.refl _),
    .tail (.head (.sumRecInl motive left right type value')) (.refl _)⟩

theorem CompatibleStep.sumRec_inr_motive_peak
    {motive motive' left right type value : CoreTerm}
    (hmotive : CompatibleStep motive motive') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inr type value)) (.app right value) ∧
      CompatibleStep (.sumRec motive left right (.inr type value))
        (.sumRec motive' left right (.inr type value)) ∧
      MultiStep CompatibleStep (.app right value) common ∧
      MultiStep CompatibleStep (.sumRec motive' left right (.inr type value)) common := by
  exact ⟨.app right value, .head (.sumRecInr motive left right type value),
    .sumRecMotive hmotive, .refl _,
    .tail (.head (.sumRecInr motive' left right type value)) (.refl _)⟩

theorem CompatibleStep.sumRec_inr_left_peak
    {motive left left' right type value : CoreTerm}
    (hleft : CompatibleStep left left') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inr type value)) (.app right value) ∧
      CompatibleStep (.sumRec motive left right (.inr type value))
        (.sumRec motive left' right (.inr type value)) ∧
      MultiStep CompatibleStep (.app right value) common ∧
      MultiStep CompatibleStep (.sumRec motive left' right (.inr type value)) common := by
  exact ⟨.app right value, .head (.sumRecInr motive left right type value),
    .sumRecLeft hleft, .refl _,
    .tail (.head (.sumRecInr motive left' right type value)) (.refl _)⟩

theorem CompatibleStep.sumRec_inr_right_peak
    {motive left right right' type value : CoreTerm}
    (hright : CompatibleStep right right') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inr type value)) (.app right value) ∧
      CompatibleStep (.sumRec motive left right (.inr type value))
        (.sumRec motive left right' (.inr type value)) ∧
      MultiStep CompatibleStep (.app right value) common ∧
      MultiStep CompatibleStep (.sumRec motive left right' (.inr type value)) common := by
  exact ⟨.app right' value, .head (.sumRecInr motive left right type value),
    .sumRecRight hright, .tail (.appFunction hright) (.refl _),
    .tail (.head (.sumRecInr motive left right' type value)) (.refl _)⟩

theorem CompatibleStep.sumRec_inr_annotation_peak
    {motive left right type type' value : CoreTerm}
    (htype : CompatibleStep type type') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inr type value)) (.app right value) ∧
      CompatibleStep (.sumRec motive left right (.inr type value))
        (.sumRec motive left right (.inr type' value)) ∧
      MultiStep CompatibleStep (.app right value) common ∧
      MultiStep CompatibleStep (.sumRec motive left right (.inr type' value)) common := by
  exact ⟨.app right value, .head (.sumRecInr motive left right type value),
    .sumRecTarget (.inrType htype), .refl _,
    .tail (.head (.sumRecInr motive left right type' value)) (.refl _)⟩

theorem CompatibleStep.sumRec_inr_value_peak
    {motive left right type value value' : CoreTerm}
    (hvalue : CompatibleStep value value') :
    ∃ common,
      CompatibleStep (.sumRec motive left right (.inr type value)) (.app right value) ∧
      CompatibleStep (.sumRec motive left right (.inr type value))
        (.sumRec motive left right (.inr type value')) ∧
      MultiStep CompatibleStep (.app right value) common ∧
      MultiStep CompatibleStep (.sumRec motive left right (.inr type value')) common := by
  exact ⟨.app right value', .head (.sumRecInr motive left right type value),
    .sumRecTarget (.inrValue hvalue), .tail (.appArgument hvalue) (.refl _),
    .tail (.head (.sumRecInr motive left right type value')) (.refl _)⟩

theorem CompatibleStep.sumRec_inl_root_overlap
    {motive left right type value other : CoreTerm}
    (hother : CompatibleStep (.sumRec motive left right (.inl type value)) other) :
    ∃ common, MultiStep CompatibleStep (.app left value) common ∧
      MultiStep CompatibleStep other common := by
  cases hother with
  | head hroot =>
      cases hroot with
      | sumRecInl => exact ⟨.app left value, .refl _, .refl _⟩
      | sumRecTarget htarget => cases htarget
  | sumRecMotive hmotive =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.sumRec_inl_motive_peak hmotive
      exact ⟨common, hrootPath, hfieldPath⟩
  | sumRecLeft hleft =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.sumRec_inl_left_peak hleft
      exact ⟨common, hrootPath, hfieldPath⟩
  | sumRecRight hright =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.sumRec_inl_right_peak hright
      exact ⟨common, hrootPath, hfieldPath⟩
  | sumRecTarget htarget =>
      rcases CompatibleStep.inl_components htarget with
        ⟨type', rfl, htype⟩ | ⟨value', rfl, hvalue⟩
      · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
          CompatibleStep.sumRec_inl_annotation_peak htype
        exact ⟨common, hrootPath, hfieldPath⟩
      · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
          CompatibleStep.sumRec_inl_value_peak hvalue
        exact ⟨common, hrootPath, hfieldPath⟩

theorem CompatibleStep.sumRec_inr_root_overlap
    {motive left right type value other : CoreTerm}
    (hother : CompatibleStep (.sumRec motive left right (.inr type value)) other) :
    ∃ common, MultiStep CompatibleStep (.app right value) common ∧
      MultiStep CompatibleStep other common := by
  cases hother with
  | head hroot =>
      cases hroot with
      | sumRecInr => exact ⟨.app right value, .refl _, .refl _⟩
      | sumRecTarget htarget => cases htarget
  | sumRecMotive hmotive =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.sumRec_inr_motive_peak hmotive
      exact ⟨common, hrootPath, hfieldPath⟩
  | sumRecLeft hleft =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.sumRec_inr_left_peak hleft
      exact ⟨common, hrootPath, hfieldPath⟩
  | sumRecRight hright =>
      obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
        CompatibleStep.sumRec_inr_right_peak hright
      exact ⟨common, hrootPath, hfieldPath⟩
  | sumRecTarget htarget =>
      rcases CompatibleStep.inr_components htarget with
        ⟨type', rfl, htype⟩ | ⟨value', rfl, hvalue⟩
      · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
          CompatibleStep.sumRec_inr_annotation_peak htype
        exact ⟨common, hrootPath, hfieldPath⟩
      · obtain ⟨common, _, _, hrootPath, hfieldPath⟩ :=
          CompatibleStep.sumRec_inr_value_peak hvalue
        exact ⟨common, hrootPath, hfieldPath⟩

theorem CompatibleStep.sumRec_inl_field_pair
    {motive left right type value result₁ result₂ : CoreTerm}
    (h₁ : CompatibleStep (.sumRec motive left right (.inl type value)) result₁)
    (h₂ : CompatibleStep (.sumRec motive left right (.inl type value)) result₂)
    (h₁root : result₁ ≠ .app left value) (h₂root : result₂ ≠ .app left value)
    (hmotive : LocallyJoinableAt motive) (hleft : LocallyJoinableAt left)
    (hright : LocallyJoinableAt right) (htype : LocallyJoinableAt type)
    (hvalue : LocallyJoinableAt value) :
    ∃ common, MultiStep CompatibleStep result₁ common ∧
      MultiStep CompatibleStep result₂ common := by
  have decompose₁ :
      (∃ motive', result₁ = .sumRec motive' left right (.inl type value) ∧
        CompatibleStep motive motive') ∨
      (∃ left', result₁ = .sumRec motive left' right (.inl type value) ∧
        CompatibleStep left left') ∨
      (∃ right', result₁ = .sumRec motive left right' (.inl type value) ∧
        CompatibleStep right right') ∨
      (∃ target', result₁ = .sumRec motive left right target' ∧
        CompatibleStep (.inl type value) target') := by
    cases h₁ with
    | head hroot =>
        cases hroot with
        | sumRecInl => exact False.elim (h₁root rfl)
        | sumRecTarget htarget => cases htarget
    | sumRecMotive hnext => exact Or.inl ⟨_, rfl, hnext⟩
    | sumRecLeft hnext => exact Or.inr (Or.inl ⟨_, rfl, hnext⟩)
    | sumRecRight hnext => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hnext⟩))
    | sumRecTarget hnext => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, hnext⟩))
  have decompose₂ :
      (∃ motive', result₂ = .sumRec motive' left right (.inl type value) ∧
        CompatibleStep motive motive') ∨
      (∃ left', result₂ = .sumRec motive left' right (.inl type value) ∧
        CompatibleStep left left') ∨
      (∃ right', result₂ = .sumRec motive left right' (.inl type value) ∧
        CompatibleStep right right') ∨
      (∃ target', result₂ = .sumRec motive left right target' ∧
        CompatibleStep (.inl type value) target') := by
    cases h₂ with
    | head hroot =>
        cases hroot with
        | sumRecInl => exact False.elim (h₂root rfl)
        | sumRecTarget htarget => cases htarget
    | sumRecMotive hnext => exact Or.inl ⟨_, rfl, hnext⟩
    | sumRecLeft hnext => exact Or.inr (Or.inl ⟨_, rfl, hnext⟩)
    | sumRecRight hnext => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hnext⟩))
    | sumRecTarget hnext => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, hnext⟩))
  exact CompatibleStep.fourField_pair_joinable_of_decompositions
    (fun m l r t => .sumRec m l r t)
    (fun h => CompatibleStep.sumRecMotive h)
    (fun h => CompatibleStep.sumRecLeft h)
    (fun h => CompatibleStep.sumRecRight h)
    (fun h => CompatibleStep.sumRecTarget h)
    h₁ h₂ decompose₁ decompose₂ hmotive hleft hright
    (CompatibleStep.inl_locally_joinable htype hvalue)

theorem CompatibleStep.sumRec_inr_field_pair
    {motive left right type value result₁ result₂ : CoreTerm}
    (h₁ : CompatibleStep (.sumRec motive left right (.inr type value)) result₁)
    (h₂ : CompatibleStep (.sumRec motive left right (.inr type value)) result₂)
    (h₁root : result₁ ≠ .app right value) (h₂root : result₂ ≠ .app right value)
    (hmotive : LocallyJoinableAt motive) (hleft : LocallyJoinableAt left)
    (hright : LocallyJoinableAt right) (htype : LocallyJoinableAt type)
    (hvalue : LocallyJoinableAt value) :
    ∃ common, MultiStep CompatibleStep result₁ common ∧
      MultiStep CompatibleStep result₂ common := by
  have decompose₁ :
      (∃ motive', result₁ = .sumRec motive' left right (.inr type value) ∧
        CompatibleStep motive motive') ∨
      (∃ left', result₁ = .sumRec motive left' right (.inr type value) ∧
        CompatibleStep left left') ∨
      (∃ right', result₁ = .sumRec motive left right' (.inr type value) ∧
        CompatibleStep right right') ∨
      (∃ target', result₁ = .sumRec motive left right target' ∧
        CompatibleStep (.inr type value) target') := by
    cases h₁ with
    | head hroot =>
        cases hroot with
        | sumRecInr => exact False.elim (h₁root rfl)
        | sumRecTarget htarget => cases htarget
    | sumRecMotive hnext => exact Or.inl ⟨_, rfl, hnext⟩
    | sumRecLeft hnext => exact Or.inr (Or.inl ⟨_, rfl, hnext⟩)
    | sumRecRight hnext => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hnext⟩))
    | sumRecTarget hnext => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, hnext⟩))
  have decompose₂ :
      (∃ motive', result₂ = .sumRec motive' left right (.inr type value) ∧
        CompatibleStep motive motive') ∨
      (∃ left', result₂ = .sumRec motive left' right (.inr type value) ∧
        CompatibleStep left left') ∨
      (∃ right', result₂ = .sumRec motive left right' (.inr type value) ∧
        CompatibleStep right right') ∨
      (∃ target', result₂ = .sumRec motive left right target' ∧
        CompatibleStep (.inr type value) target') := by
    cases h₂ with
    | head hroot =>
        cases hroot with
        | sumRecInr => exact False.elim (h₂root rfl)
        | sumRecTarget htarget => cases htarget
    | sumRecMotive hnext => exact Or.inl ⟨_, rfl, hnext⟩
    | sumRecLeft hnext => exact Or.inr (Or.inl ⟨_, rfl, hnext⟩)
    | sumRecRight hnext => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hnext⟩))
    | sumRecTarget hnext => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, hnext⟩))
  exact CompatibleStep.fourField_pair_joinable_of_decompositions
    (fun m l r t => .sumRec m l r t)
    (fun h => CompatibleStep.sumRecMotive h)
    (fun h => CompatibleStep.sumRecLeft h)
    (fun h => CompatibleStep.sumRecRight h)
    (fun h => CompatibleStep.sumRecTarget h)
    h₁ h₂ decompose₁ decompose₂ hmotive hleft hright
    (CompatibleStep.inr_locally_joinable htype hvalue)

theorem CompatibleStep.sumRec_inl_locally_joinable
    {motive left right type value : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hleft : LocallyJoinableAt left)
    (hright : LocallyJoinableAt right) (htype : LocallyJoinableAt type)
    (hvalue : LocallyJoinableAt value) :
    LocallyJoinableAt (.sumRec motive left right (.inl type value)) := by
  intro result₁ result₂ h₁ h₂
  cases h₁ with
  | head hroot =>
      cases hroot with
      | sumRecInl => exact CompatibleStep.sumRec_inl_root_overlap h₂
      | sumRecTarget htarget => cases htarget
  | sumRecMotive hm₁ =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | sumRecInl =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.sumRec_inl_root_overlap (.sumRecMotive hm₁)
              exact ⟨common, hfieldPath, hrootPath⟩
          | sumRecTarget htarget => cases htarget
      | sumRecMotive hm₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecMotive hm₁) (.sumRecMotive hm₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecLeft hl₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecMotive hm₁) (.sumRecLeft hl₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecRight hr₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecMotive hm₁) (.sumRecRight hr₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecTarget ht₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecMotive hm₁) (.sumRecTarget ht₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
  | sumRecLeft hl₁ =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | sumRecInl =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.sumRec_inl_root_overlap (.sumRecLeft hl₁)
              exact ⟨common, hfieldPath, hrootPath⟩
          | sumRecTarget htarget => cases htarget
      | sumRecMotive hm₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecLeft hl₁) (.sumRecMotive hm₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecLeft hl₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecLeft hl₁) (.sumRecLeft hl₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecRight hr₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecLeft hl₁) (.sumRecRight hr₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecTarget ht₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecLeft hl₁) (.sumRecTarget ht₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
  | sumRecRight hr₁ =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | sumRecInl =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.sumRec_inl_root_overlap (.sumRecRight hr₁)
              exact ⟨common, hfieldPath, hrootPath⟩
          | sumRecTarget htarget => cases htarget
      | sumRecMotive hm₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecRight hr₁) (.sumRecMotive hm₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecLeft hl₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecRight hr₁) (.sumRecLeft hl₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecRight hr₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecRight hr₁) (.sumRecRight hr₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecTarget ht₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecRight hr₁) (.sumRecTarget ht₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
  | sumRecTarget ht₁ =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | sumRecInl =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.sumRec_inl_root_overlap (.sumRecTarget ht₁)
              exact ⟨common, hfieldPath, hrootPath⟩
          | sumRecTarget htarget => cases htarget
      | sumRecMotive hm₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecTarget ht₁) (.sumRecMotive hm₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecLeft hl₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecTarget ht₁) (.sumRecLeft hl₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecRight hr₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecTarget ht₁) (.sumRecRight hr₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecTarget ht₂ =>
          exact CompatibleStep.sumRec_inl_field_pair
            (.sumRecTarget ht₁) (.sumRecTarget ht₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue

theorem CompatibleStep.sumRec_inr_locally_joinable
    {motive left right type value : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hleft : LocallyJoinableAt left)
    (hright : LocallyJoinableAt right) (htype : LocallyJoinableAt type)
    (hvalue : LocallyJoinableAt value) :
    LocallyJoinableAt (.sumRec motive left right (.inr type value)) := by
  intro result₁ result₂ h₁ h₂
  cases h₁ with
  | head hroot =>
      cases hroot with
      | sumRecInr => exact CompatibleStep.sumRec_inr_root_overlap h₂
      | sumRecTarget htarget => cases htarget
  | sumRecMotive hm₁ =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | sumRecInr =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.sumRec_inr_root_overlap (.sumRecMotive hm₁)
              exact ⟨common, hfieldPath, hrootPath⟩
          | sumRecTarget htarget => cases htarget
      | sumRecMotive hm₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecMotive hm₁) (.sumRecMotive hm₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecLeft hl₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecMotive hm₁) (.sumRecLeft hl₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecRight hr₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecMotive hm₁) (.sumRecRight hr₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecTarget ht₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecMotive hm₁) (.sumRecTarget ht₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
  | sumRecLeft hl₁ =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | sumRecInr =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.sumRec_inr_root_overlap (.sumRecLeft hl₁)
              exact ⟨common, hfieldPath, hrootPath⟩
          | sumRecTarget htarget => cases htarget
      | sumRecMotive hm₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecLeft hl₁) (.sumRecMotive hm₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecLeft hl₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecLeft hl₁) (.sumRecLeft hl₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecRight hr₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecLeft hl₁) (.sumRecRight hr₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecTarget ht₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecLeft hl₁) (.sumRecTarget ht₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
  | sumRecRight hr₁ =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | sumRecInr =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.sumRec_inr_root_overlap (.sumRecRight hr₁)
              exact ⟨common, hfieldPath, hrootPath⟩
          | sumRecTarget htarget => cases htarget
      | sumRecMotive hm₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecRight hr₁) (.sumRecMotive hm₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecLeft hl₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecRight hr₁) (.sumRecLeft hl₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecRight hr₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecRight hr₁) (.sumRecRight hr₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecTarget ht₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecRight hr₁) (.sumRecTarget ht₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
  | sumRecTarget ht₁ =>
      cases h₂ with
      | head hroot =>
          cases hroot with
          | sumRecInr =>
              obtain ⟨common, hrootPath, hfieldPath⟩ :=
                CompatibleStep.sumRec_inr_root_overlap (.sumRecTarget ht₁)
              exact ⟨common, hfieldPath, hrootPath⟩
          | sumRecTarget htarget => cases htarget
      | sumRecMotive hm₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecTarget ht₁) (.sumRecMotive hm₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecLeft hl₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecTarget ht₁) (.sumRecLeft hl₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecRight hr₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecTarget ht₁) (.sumRecRight hr₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue
      | sumRecTarget ht₂ =>
          exact CompatibleStep.sumRec_inr_field_pair
            (.sumRecTarget ht₁) (.sumRecTarget ht₂)
            (by intro heq; cases heq) (by intro heq; cases heq)
            hmotive hleft hright htype hvalue

theorem CompatibleSteps.pi_components {source target : CoreTerm}
    (h : MultiStep CompatibleStep source target) {domain codomain : CoreTerm}
    (hsource : source = .pi domain codomain) :
    ∃ domain' codomain', target = .pi domain' codomain' ∧
      MultiStep CompatibleStep domain domain' ∧
      MultiStep CompatibleStep codomain codomain' := by
  induction h generalizing domain codomain with
  | refl term =>
      subst term
      exact ⟨domain, codomain, rfl, .refl _, .refl _⟩
  | @tail source middle target hstep hrest ih =>
      subst source
      rcases hstep.pi_components with hdomain | hcodomain
      · obtain ⟨domain₁, hmiddle, hdomainStep⟩ := hdomain
        subst middle
        obtain ⟨domain', codomain', htarget, hdomainRest, hcodomain⟩ :=
          ih (domain := domain₁) (codomain := codomain) rfl
        exact ⟨domain', codomain', htarget,
          .tail hdomainStep hdomainRest, hcodomain⟩
      · obtain ⟨codomain₁, hmiddle, hcodomainStep⟩ := hcodomain
        subst middle
        obtain ⟨domain', codomain', htarget, hdomain, hcodomainRest⟩ :=
          ih (domain := domain) (codomain := codomain₁) rfl
        exact ⟨domain', codomain', htarget,
          hdomain, .tail hcodomainStep hcodomainRest⟩

theorem CompatibleSteps.sigma_components {source target : CoreTerm}
    (h : MultiStep CompatibleStep source target) {domain codomain : CoreTerm}
    (hsource : source = .sigma domain codomain) :
    ∃ domain' codomain', target = .sigma domain' codomain' ∧
      MultiStep CompatibleStep domain domain' ∧
      MultiStep CompatibleStep codomain codomain' := by
  induction h generalizing domain codomain with
  | refl term =>
      subst term
      exact ⟨domain, codomain, rfl, .refl _, .refl _⟩
  | @tail source middle target hstep hrest ih =>
      subst source
      rcases hstep.sigma_components with hdomain | hcodomain
      · obtain ⟨domain₁, hmiddle, hdomainStep⟩ := hdomain
        subst middle
        obtain ⟨domain', codomain', htarget, hdomainRest, hcodomain⟩ :=
          ih (domain := domain₁) (codomain := codomain) rfl
        exact ⟨domain', codomain', htarget,
          .tail hdomainStep hdomainRest, hcodomain⟩
      · obtain ⟨codomain₁, hmiddle, hcodomainStep⟩ := hcodomain
        subst middle
        obtain ⟨domain', codomain', htarget, hdomain, hcodomainRest⟩ :=
          ih (domain := domain) (codomain := codomain₁) rfl
        exact ⟨domain', codomain', htarget,
          hdomain, .tail hcodomainStep hcodomainRest⟩

theorem CompatibleSteps.eq_components {source target : CoreTerm}
    (h : MultiStep CompatibleStep source target) {type left right : CoreTerm}
    (hsource : source = .eq type left right) :
    ∃ type' left' right', target = .eq type' left' right' ∧
      MultiStep CompatibleStep type type' ∧ MultiStep CompatibleStep left left' ∧
      MultiStep CompatibleStep right right' := by
  induction h generalizing type left right with
  | refl term =>
      subst term
      exact ⟨type, left, right, rfl, .refl _, .refl _, .refl _⟩
  | @tail source middle target hstep hrest ih =>
      subst source
      rcases hstep.eq_components with htype | hleft | hright
      · obtain ⟨type₁, hmiddle, htypeStep⟩ := htype
        subst middle
        obtain ⟨type', left', right', htarget, htypeRest, hleftRest, hrightRest⟩ :=
          ih (type := type₁) (left := left) (right := right) rfl
        exact ⟨type', left', right', htarget, .tail htypeStep htypeRest,
          hleftRest, hrightRest⟩
      · obtain ⟨left₁, hmiddle, hleftStep⟩ := hleft
        subst middle
        obtain ⟨type', left', right', htarget, htypeRest, hleftRest, hrightRest⟩ :=
          ih (type := type) (left := left₁) (right := right) rfl
        exact ⟨type', left', right', htarget, htypeRest,
          .tail hleftStep hleftRest, hrightRest⟩
      · obtain ⟨right₁, hmiddle, hrightStep⟩ := hright
        subst middle
        obtain ⟨type', left', right', htarget, htypeRest, hleftRest, hrightRest⟩ :=
          ih (type := type) (left := left) (right := right₁) rfl
        exact ⟨type', left', right', htarget, htypeRest, hleftRest,
          .tail hrightStep hrightRest⟩

inductive HeadSteps : CoreTerm → CoreTerm → Prop where
  | refl (term : CoreTerm) : HeadSteps term term
  | tail {source middle target : CoreTerm} :
      HeadStep source middle → HeadSteps middle target → HeadSteps source target

theorem HeadSteps.eq_of_terminal {source target : CoreTerm}
    (h : HeadSteps source target) (hterminal : ∀ next, ¬ HeadStep source next) :
    target = source := by
  induction h with
  | refl => rfl
  | tail hstep _ ih => exact False.elim (hterminal _ hstep)

theorem HeadStep.natRec_succ_target_critical_pair
    {motive base step number number' : CoreTerm}
    (hnumber : HeadStep number number') :
    ∃ target₁ target₂,
      HeadStep (.natRec motive base step (.succ number)) target₁ ∧
      HeadStep (.natRec motive base step (.succ number)) target₂ ∧
      target₁ = .natRec motive base step (.succ number') ∧
      target₂ = .app (.app step number) (.natRec motive base step number) := by
  exact ⟨.natRec motive base step (.succ number'),
    .app (.app step number) (.natRec motive base step number),
    .natRecTarget (.succ hnumber), .natRecSucc motive base step number, rfl, rfl⟩

theorem Value.no_head_step {term target : CoreTerm} (hvalue : Value term) :
    ¬ HeadStep term target := by
  induction hvalue generalizing target with
  | sort level => intro h; cases h
  | pi domain codomain => intro h; cases h
  | sigma domain codomain => intro h; cases h
  | lam domain body => intro h; cases h
  | natTy => intro h; cases h
  | empty => intro h; cases h
  | zero => intro h; cases h
  | natLit number => intro h; cases h
  | succ hnumber ih =>
      intro h
      cases h with
      | succ hstep => exact ih hstep
  | unit => intro h; cases h
  | star => intro h; cases h
  | eqType type left right => intro h; cases h
  | reflTerm type value => intro h; cases h
  | pair type first second => intro h; cases h

theorem HeadStep.no_step_from_lambda {domain body target : CoreTerm} :
    ¬ HeadStep (.lam domain body) target := by
  intro h
  cases h

theorem HeadStep.no_step_from_zero {target : CoreTerm} : ¬ HeadStep .zero target := by
  intro h
  cases h

theorem HeadStep.no_step_from_natLit {number : Nat} {target : CoreTerm} :
    ¬ HeadStep (.natLit number) target := by
  intro h
  cases h

theorem HeadStep.no_step_from_neutral_application {index : Nat}
    {argument target : CoreTerm} :
    ¬ HeadStep (.app (.var index) argument) target := by
  intro h
  cases h with
  | appFunction hfn => cases hfn

theorem HeadStep.no_step_from_neutral_application_spine {index : Nat}
    {first second target : CoreTerm} :
    ¬ HeadStep (.app (.app (.var index) first) second) target := by
  intro h
  cases h with
  | appFunction hfn => exact no_step_from_neutral_application hfn

theorem natRec_successor_peak_joins_under_contexts
    (Step : CoreTerm → CoreTerm → Prop)
    (head : ∀ {source target}, HeadStep source target → Step source target)
    (appFunction : ∀ {fn fn' arg}, Step fn fn' →
      Step (.app fn arg) (.app fn' arg))
    (appArgument : ∀ {fn arg arg'}, Step arg arg' →
      Step (.app fn arg) (.app fn arg'))
    (succ : ∀ {number number'}, Step number number' →
      Step (.succ number) (.succ number'))
    (natRecTarget : ∀ {motive base step target target'}, Step target target' →
      Step (.natRec motive base step target) (.natRec motive base step target'))
    {motive base step number number' : CoreTerm}
    (hnumber : Step number number') :
    ∃ common,
      Step (.natRec motive base step (.succ number))
        (.app (.app step number) (.natRec motive base step number)) ∧
      MultiStep Step (.natRec motive base step (.succ number)) common ∧
      MultiStep Step (.app (.app step number) (.natRec motive base step number)) common := by
  let source : CoreTerm := .natRec motive base step (.succ number)
  let common : CoreTerm := .app (.app step number') (.natRec motive base step number')
  let middle : CoreTerm := .natRec motive base step (.succ number')
  let reduced : CoreTerm := .app (.app step number') (.natRec motive base step number)
  have hsourceMiddle : Step source middle := by
    dsimp [source, middle]
    exact natRecTarget (succ hnumber)
  have hmiddleCommon : Step middle common := by
    dsimp [middle, common]
    exact head (HeadStep.natRecSucc motive base step number')
  have hsourceCommon : MultiStep Step source common :=
    .tail hsourceMiddle (.tail hmiddleCommon (.refl common))
  have hrightReduced : Step
      (.app (.app step number) (.natRec motive base step number)) reduced := by
    dsimp [reduced]
    exact appFunction (appArgument hnumber)
  have hrightCommon : Step reduced common := by
    dsimp [reduced, common]
    exact appArgument (natRecTarget hnumber)
  have hrightPath : MultiStep Step
      (.app (.app step number) (.natRec motive base step number)) common :=
    .tail hrightReduced (.tail hrightCommon (.refl common))
  exact ⟨common, head (HeadStep.natRecSucc motive base step number),
    by simpa [source] using hsourceCommon, hrightPath⟩

theorem HeadStep.natRec_successor_peak_not_joinable :
    ∃ source left right middle,
      HeadStep source middle ∧ HeadStep middle left ∧ HeadStep source right ∧
      left ≠ right ∧ (∀ target, ¬ HeadStep left target) ∧
      (∀ target, ¬ HeadStep right target) := by
  let number : CoreTerm := .app (.lam .natTy .zero) .zero
  let source : CoreTerm := .natRec .natTy .zero (.var 0) (.succ number)
  let left : CoreTerm := .app (.app (.var 0) .zero)
    (.natRec .natTy .zero (.var 0) .zero)
  let right : CoreTerm := .app (.app (.var 0) number)
    (.natRec .natTy .zero (.var 0) number)
  let middle : CoreTerm := .natRec .natTy .zero (.var 0) (.succ .zero)
  refine ⟨source, left, right, middle, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [source, middle, number]
    exact HeadStep.natRecTarget (.succ (.beta .natTy .zero .zero))
  · dsimp [middle, left]
    exact HeadStep.natRecSucc .natTy .zero (.var 0) .zero
  · dsimp [source, right, number]
    exact HeadStep.natRecSucc .natTy .zero (.var 0) number
  · dsimp [left, right, number]
    intro heq
    injection heq with hfn
    injection hfn with hvar harg
    exact Term.noConfusion harg
  · intro target hstep
    exact no_step_from_neutral_application_spine hstep
  · intro target hstep
    exact no_step_from_neutral_application_spine hstep

theorem HeadStep.natRec_successor_peak_no_common_descendant :
    ∃ source left right,
      HeadSteps source left ∧ HeadSteps source right ∧ left ≠ right ∧
      ¬ ∃ common, HeadSteps left common ∧ HeadSteps right common := by
  obtain ⟨source, left, right, middle, hsm, hml, hsr, hneq, hleft, hright⟩ :=
    HeadStep.natRec_successor_peak_not_joinable
  refine ⟨source, left, right, .tail hsm (.tail hml (.refl left)),
    .tail hsr (.refl right), hneq, ?_⟩
  rintro ⟨common, hleftStar, hrightStar⟩
  have hleftEq := hleftStar.eq_of_terminal hleft
  have hrightEq := hrightStar.eq_of_terminal hright
  exact hneq (hleftEq.symm.trans hrightEq)

theorem HeadStep.beta_target_unique {domain body arg target : CoreTerm}
    (h : HeadStep (.app (.lam domain body) arg) target) :
    target = _root_.MiniKernel.substTop arg body := by
  cases h with
  | appFunction hfn => exact False.elim (HeadStep.no_step_from_lambda hfn)
  | beta => rfl

theorem HeadStep.natRec_zero_target_unique {motive base step target : CoreTerm}
    (h : HeadStep (.natRec motive base step .zero) target) : target = base := by
  cases h with
  | natRecTarget htarget => exact False.elim (HeadStep.no_step_from_zero htarget)
  | natRecZero => rfl

theorem HeadStep.natRec_succ_value_target_unique
    {motive base step number target : CoreTerm}
    (hvalue : Value number)
    (h : HeadStep (.natRec motive base step (.succ number)) target) :
    target = .app (.app step number) (.natRec motive base step number) := by
  cases h with
  | natRecTarget hnumber =>
      have hsucc : ¬ ∃ result, HeadStep (.succ number) result := by
        rintro ⟨result, hstep⟩
        cases hstep with
        | succ hinner => exact hvalue.no_head_step hinner
      exact False.elim (hsucc ⟨_, hnumber⟩)
  | natRecSucc => rfl

theorem HeadStep.natRec_compactZero_target_unique
    {motive base step target : CoreTerm}
    (h : HeadStep (.natRec motive base step (.natLit 0)) target) : target = base := by
  cases h with
  | natRecTarget htarget => exact False.elim (HeadStep.no_step_from_natLit htarget)
  | natRecNumeralZero => rfl

theorem HeadStep.natRec_compactSucc_target_unique
    {motive base step target : CoreTerm} {number : Nat}
    (h : HeadStep (.natRec motive base step (.natLit (number + 1))) target) :
    target = .app (.app step (.natLit number))
      (.natRec motive base step (.natLit number)) := by
  cases h with
  | natRecTarget htarget => exact False.elim (HeadStep.no_step_from_natLit htarget)
  | natRecNumeralSucc => rfl

theorem HeadStep.natRec_value_target_unique
    {motive base step number target₁ target₂ : CoreTerm}
    (hvalue : Value number)
    (h₁ : HeadStep (.natRec motive base step number) target₁)
    (h₂ : HeadStep (.natRec motive base step number) target₂) :
    target₁ = target₂ := by
  cases hvalue with
  | sort level =>
      cases h₁ with
      | natRecTarget htarget =>
          exact False.elim ((Value.sort level).no_head_step htarget)
  | pi domain codomain =>
      cases h₁ with
      | natRecTarget htarget =>
          exact False.elim ((Value.pi domain codomain).no_head_step htarget)
  | sigma domain codomain =>
      cases h₁ with
      | natRecTarget htarget =>
          exact False.elim ((Value.sigma domain codomain).no_head_step htarget)
  | lam domain body =>
      cases h₁ with
      | natRecTarget htarget =>
          exact False.elim ((Value.lam domain body).no_head_step htarget)
  | natTy =>
      cases h₁ with
      | natRecTarget htarget => exact False.elim (Value.natTy.no_head_step htarget)
  | zero =>
      rw [HeadStep.natRec_zero_target_unique h₁,
        HeadStep.natRec_zero_target_unique h₂]
  | natLit numeral =>
      cases numeral with
      | zero =>
          rw [HeadStep.natRec_compactZero_target_unique h₁,
            HeadStep.natRec_compactZero_target_unique h₂]
      | succ numeral =>
          rw [HeadStep.natRec_compactSucc_target_unique h₁,
            HeadStep.natRec_compactSucc_target_unique h₂]
  | succ hnumber =>
      rw [HeadStep.natRec_succ_value_target_unique hnumber h₁,
        HeadStep.natRec_succ_value_target_unique hnumber h₂]
  | empty => cases h₁ with
      | natRecTarget htarget => exact False.elim ((Value.empty).no_head_step htarget)
  | unit => cases h₁ with
      | natRecTarget htarget => exact False.elim ((Value.unit).no_head_step htarget)
  | star => cases h₁ with
      | natRecTarget htarget => exact False.elim ((Value.star).no_head_step htarget)
  | eqType _ _ _ => cases h₁ with | natRecTarget htarget => cases htarget
  | reflTerm _ _ => cases h₁ with | natRecTarget htarget => cases htarget
  | pair type first second =>
      cases h₁ with
      | natRecTarget htarget =>
          exact False.elim ((Value.pair type first second).no_head_step htarget)

theorem HeadStep.substAt {source target : CoreTerm} (h : HeadStep source target)
    (replacement : CoreTerm) (cutoff : Nat) :
    HeadStep (_root_.MiniKernel.substAt replacement cutoff source)
      (_root_.MiniKernel.substAt replacement cutoff target) := by
  induction h generalizing replacement cutoff with
  | appFunction hstep ih =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.appFunction (ih replacement cutoff)
  | succ hstep ih =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.succ (ih replacement cutoff)
  | natRecTarget hstep ih =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.natRecTarget (ih replacement cutoff)
  | beta domain body arg =>
      simp only [_root_.MiniKernel.substAt]
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement arg cutoff 0 body
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 body) =
          _root_.MiniKernel.substAt
            (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) body) := by
        simpa using hfusion
      change HeadStep _
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 body))
      rw [hfusion']
      exact HeadStep.beta (_root_.MiniKernel.substAt replacement cutoff domain)
        (_root_.MiniKernel.substAt replacement (cutoff + 1) body)
        (_root_.MiniKernel.substAt replacement cutoff arg)
  | letE type value body =>
      simp only [_root_.MiniKernel.substAt]
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement value cutoff 0 body
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt value 0 body) =
          _root_.MiniKernel.substAt
            (_root_.MiniKernel.substAt replacement cutoff value) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) body) := by
        simpa using hfusion
      change HeadStep _
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt value 0 body))
      rw [hfusion']
      exact HeadStep.letE (_root_.MiniKernel.substAt replacement cutoff type)
        (_root_.MiniKernel.substAt replacement cutoff value)
        (_root_.MiniKernel.substAt replacement (cutoff + 1) body)
  | emptyRecProof hstep ih =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.emptyRecProof (ih replacement cutoff)
  | eqRecTarget hstep ih =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.eqRecTarget (ih replacement cutoff)
  | eqRecRefl type left motive proof value reflType reflValue =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.eqRecRefl
          (_root_.MiniKernel.substAt replacement cutoff type)
          (_root_.MiniKernel.substAt replacement cutoff left)
          (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff proof)
          (_root_.MiniKernel.substAt replacement cutoff value)
          (_root_.MiniKernel.substAt replacement cutoff reflType)
          (_root_.MiniKernel.substAt replacement cutoff reflValue)
  | fstTarget hstep ih =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.fstTarget (ih replacement cutoff)
  | fstPair type first second =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.fstPair
        (_root_.MiniKernel.substAt replacement cutoff type)
        (_root_.MiniKernel.substAt replacement cutoff first)
        (_root_.MiniKernel.substAt replacement cutoff second)
  | sndTarget hstep ih =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.sndTarget (ih replacement cutoff)
  | sndPair type first second =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.sndPair
        (_root_.MiniKernel.substAt replacement cutoff type)
        (_root_.MiniKernel.substAt replacement cutoff first)
        (_root_.MiniKernel.substAt replacement cutoff second)
  | sumRecTarget hstep ih =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.sumRecTarget (ih replacement cutoff)
  | sumRecInl motive left right type value =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.sumRecInl (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff left)
          (_root_.MiniKernel.substAt replacement cutoff right)
          (_root_.MiniKernel.substAt replacement cutoff type)
          (_root_.MiniKernel.substAt replacement cutoff value)
  | sumRecInr motive left right type value =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.sumRecInr (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff left)
          (_root_.MiniKernel.substAt replacement cutoff right)
          (_root_.MiniKernel.substAt replacement cutoff type)
          (_root_.MiniKernel.substAt replacement cutoff value)
  | unitRecTarget hstep ih =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.unitRecTarget (ih replacement cutoff)
  | unitRecStar motive proof =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.unitRecStar (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff proof)
  | natRecZero motive base step =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.natRecZero (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff base)
          (_root_.MiniKernel.substAt replacement cutoff step)
  | natRecSucc motive base step number =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.natRecSucc (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff base)
          (_root_.MiniKernel.substAt replacement cutoff step)
          (_root_.MiniKernel.substAt replacement cutoff number)
  | natRecNumeralZero motive base step =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.natRecNumeralZero (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff base)
          (_root_.MiniKernel.substAt replacement cutoff step)
  | natRecNumeralSucc motive base step number =>
      simpa [_root_.MiniKernel.substAt] using
        HeadStep.natRecNumeralSucc (_root_.MiniKernel.substAt replacement cutoff motive)
          (_root_.MiniKernel.substAt replacement cutoff base)
          (_root_.MiniKernel.substAt replacement cutoff step)
          number
  | sigmaRecTarget hstep ih =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.sigmaRecTarget (ih replacement cutoff)
  | sigmaRecPair sigmaTy pairTy motive branch first second =>
      simpa [_root_.MiniKernel.substAt] using HeadStep.sigmaRecPair
        (_root_.MiniKernel.substAt replacement cutoff sigmaTy)
        (_root_.MiniKernel.substAt replacement cutoff pairTy)
        (_root_.MiniKernel.substAt replacement cutoff motive)
        (_root_.MiniKernel.substAt replacement cutoff branch)
        (_root_.MiniKernel.substAt replacement cutoff first)
        (_root_.MiniKernel.substAt replacement cutoff second)

theorem HeadStep.liftBy {source target : CoreTerm} (h : HeadStep source target)
    (amount cutoff : Nat) :
    HeadStep (_root_.MiniKernel.liftBy amount cutoff source)
      (_root_.MiniKernel.liftBy amount cutoff target) := by
  induction h generalizing amount cutoff with
  | appFunction hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.appFunction (ih amount cutoff)
  | succ hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.succ (ih amount cutoff)
  | natRecTarget hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.natRecTarget (ih amount cutoff)
  | beta domain body arg =>
      simp only [_root_.MiniKernel.liftBy]
      rw [_root_.MiniKernel.liftBy_substTop]
      exact HeadStep.beta (_root_.MiniKernel.liftBy amount cutoff domain)
        (_root_.MiniKernel.liftBy amount (cutoff + 1) body)
        (_root_.MiniKernel.liftBy amount cutoff arg)
  | letE type value body =>
      simp only [_root_.MiniKernel.liftBy]
      rw [_root_.MiniKernel.liftBy_substTop]
      exact HeadStep.letE (_root_.MiniKernel.liftBy amount cutoff type)
        (_root_.MiniKernel.liftBy amount cutoff value)
        (_root_.MiniKernel.liftBy amount (cutoff + 1) body)
  | emptyRecProof hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.emptyRecProof (ih amount cutoff)
  | eqRecTarget hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.eqRecTarget (ih amount cutoff)
  | eqRecRefl type left motive proof value reflType reflValue =>
      simpa [_root_.MiniKernel.liftBy] using
        HeadStep.eqRecRefl (_root_.MiniKernel.liftBy amount cutoff type)
          (_root_.MiniKernel.liftBy amount cutoff left)
          (_root_.MiniKernel.liftBy amount cutoff motive)
          (_root_.MiniKernel.liftBy amount cutoff proof)
          (_root_.MiniKernel.liftBy amount cutoff value)
          (_root_.MiniKernel.liftBy amount cutoff reflType)
          (_root_.MiniKernel.liftBy amount cutoff reflValue)
  | fstTarget hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.fstTarget (ih amount cutoff)
  | fstPair type first second =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.fstPair
        (_root_.MiniKernel.liftBy amount cutoff type)
        (_root_.MiniKernel.liftBy amount cutoff first)
        (_root_.MiniKernel.liftBy amount cutoff second)
  | sndTarget hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.sndTarget (ih amount cutoff)
  | sndPair type first second =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.sndPair
        (_root_.MiniKernel.liftBy amount cutoff type)
        (_root_.MiniKernel.liftBy amount cutoff first)
        (_root_.MiniKernel.liftBy amount cutoff second)
  | sumRecTarget hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.sumRecTarget (ih amount cutoff)
  | sumRecInl motive left right type value =>
      simpa [_root_.MiniKernel.liftBy] using
        HeadStep.sumRecInl (_root_.MiniKernel.liftBy amount cutoff motive)
          (_root_.MiniKernel.liftBy amount cutoff left)
          (_root_.MiniKernel.liftBy amount cutoff right)
          (_root_.MiniKernel.liftBy amount cutoff type)
          (_root_.MiniKernel.liftBy amount cutoff value)
  | sumRecInr motive left right type value =>
      simpa [_root_.MiniKernel.liftBy] using
        HeadStep.sumRecInr (_root_.MiniKernel.liftBy amount cutoff motive)
          (_root_.MiniKernel.liftBy amount cutoff left)
          (_root_.MiniKernel.liftBy amount cutoff right)
          (_root_.MiniKernel.liftBy amount cutoff type)
          (_root_.MiniKernel.liftBy amount cutoff value)
  | unitRecTarget hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.unitRecTarget (ih amount cutoff)
  | unitRecStar motive proof =>
      simpa [_root_.MiniKernel.liftBy] using
        HeadStep.unitRecStar (_root_.MiniKernel.liftBy amount cutoff motive)
          (_root_.MiniKernel.liftBy amount cutoff proof)
  | natRecZero motive base step =>
      simpa [_root_.MiniKernel.liftBy] using
        HeadStep.natRecZero (_root_.MiniKernel.liftBy amount cutoff motive)
          (_root_.MiniKernel.liftBy amount cutoff base)
          (_root_.MiniKernel.liftBy amount cutoff step)
  | natRecSucc motive base step number =>
      simpa [_root_.MiniKernel.liftBy] using
        HeadStep.natRecSucc (_root_.MiniKernel.liftBy amount cutoff motive)
          (_root_.MiniKernel.liftBy amount cutoff base)
          (_root_.MiniKernel.liftBy amount cutoff step)
          (_root_.MiniKernel.liftBy amount cutoff number)
  | natRecNumeralZero motive base step =>
      simpa [_root_.MiniKernel.liftBy] using
        HeadStep.natRecNumeralZero (_root_.MiniKernel.liftBy amount cutoff motive)
          (_root_.MiniKernel.liftBy amount cutoff base)
          (_root_.MiniKernel.liftBy amount cutoff step)
  | natRecNumeralSucc motive base step number =>
      simpa [_root_.MiniKernel.liftBy] using
        HeadStep.natRecNumeralSucc (_root_.MiniKernel.liftBy amount cutoff motive)
          (_root_.MiniKernel.liftBy amount cutoff base)
          (_root_.MiniKernel.liftBy amount cutoff step) number
  | sigmaRecTarget hstep ih =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.sigmaRecTarget (ih amount cutoff)
  | sigmaRecPair sigmaTy pairTy motive branch first second =>
      simpa [_root_.MiniKernel.liftBy] using HeadStep.sigmaRecPair
        (_root_.MiniKernel.liftBy amount cutoff sigmaTy)
        (_root_.MiniKernel.liftBy amount cutoff pairTy)
        (_root_.MiniKernel.liftBy amount cutoff motive)
        (_root_.MiniKernel.liftBy amount cutoff branch)
        (_root_.MiniKernel.liftBy amount cutoff first)
        (_root_.MiniKernel.liftBy amount cutoff second)

theorem HeadStep.preserves_scoped {source target : CoreTerm}
    (h : HeadStep source target) (contextDepth : Nat)
    (hsource : _root_.MiniKernel.Scoped contextDepth source) :
    _root_.MiniKernel.Scoped contextDepth target := by
  induction h with
  | appFunction hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih hsource.1, hsource.2⟩
  | succ hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ih hsource
  | natRecTarget hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, ih hsource.2.2.2⟩
  | beta domain body arg =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact _root_.MiniKernel.substTop_preserves_scoped contextDepth arg body
        hsource.2 hsource.1.2
  | letE type value body =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact _root_.MiniKernel.substTop_preserves_scoped contextDepth value body
        hsource.2.1 hsource.2.2
  | emptyRecProof hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih hsource.2⟩
  | eqRecTarget hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1,
        hsource.2.2.2.2.1, ih hsource.2.2.2.2.2⟩
  | eqRecRefl =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact hsource.2.2.2.1
  | fstTarget hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ih hsource
  | fstPair =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact hsource.2.1
  | sndTarget hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ih hsource
  | sndPair =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact hsource.2.2
  | sumRecTarget hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, ih hsource.2.2.2⟩
  | sumRecInl =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.2.1, hsource.2.2.2.2⟩
  | sumRecInr =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.2.2.1, hsource.2.2.2.2⟩
  | unitRecTarget hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, ih hsource.2.2⟩
  | unitRecStar =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact hsource.2.1
  | natRecZero motive base step =>
      simpa [_root_.MiniKernel.Scoped] using hsource.2.1
  | natRecSucc motive base step number =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨⟨hsource.2.2.1, hsource.2.2.2⟩,
        ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2⟩⟩
  | natRecNumeralZero motive base step =>
      simpa [_root_.MiniKernel.Scoped] using hsource.2.1
  | natRecNumeralSucc motive base step number =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨⟨hsource.2.2.1, by trivial⟩,
        ⟨hsource.1, hsource.2.1, hsource.2.2.1, by trivial⟩⟩
  | sigmaRecTarget hstep ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, ih hsource.2.2.2⟩
  | sigmaRecPair =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨⟨hsource.2.2.1, hsource.2.2.2.2.1⟩, hsource.2.2.2.2.2⟩

/- Convertibility is the equivalence and constructor congruence closure of the
   fragment's head computation. It is kept separate from HasType so the
   existing exact-syntax typing rules remain explicit. -/
inductive Conv : CoreTerm → CoreTerm → Prop where
  | refl (term : CoreTerm) : Conv term term
  | step {left right : CoreTerm} : HeadStep left right → Conv left right
  | symm {left right : CoreTerm} : Conv left right → Conv right left
  | trans {left middle right : CoreTerm} :
      Conv left middle → Conv middle right → Conv left right
  | app {f f' a a' : CoreTerm} : Conv f f' → Conv a a' → Conv (.app f a) (.app f' a')
  | lam {a a' b b' : CoreTerm} : Conv a a' → Conv b b' → Conv (.lam a b) (.lam a' b')
  | pi {a a' b b' : CoreTerm} : Conv a a' → Conv b b' → Conv (.pi a b) (.pi a' b')
  | letE {a a' v v' b b' : CoreTerm} :
      Conv a a' → Conv v v' → Conv b b' → Conv (.letE a v b) (.letE a' v' b')
  | sigma {a a' b b' : CoreTerm} : Conv a a' → Conv b b' → Conv (.sigma a b) (.sigma a' b')
  | sigmaRec {s s' m m' c c' p p' : CoreTerm} :
      Conv s s' → Conv m m' → Conv c c' → Conv p p' →
      Conv (.sigmaRec s m c p) (.sigmaRec s' m' c' p')
  | succ {n n' : CoreTerm} : Conv n n' → Conv (.succ n) (.succ n')
  | natRec {m m' z z' s s' n n' : CoreTerm} :
      Conv m m' → Conv z z' → Conv s s' → Conv n n' →
      Conv (.natRec m z s n) (.natRec m' z' s' n')
  | eq {a a' x x' y y' : CoreTerm} :
      Conv a a' → Conv x x' → Conv y y' → Conv (.eq a x y) (.eq a' x' y')
  | reflTerm {a a' x x' : CoreTerm} :
      Conv a a' → Conv x x' → Conv (.refl a x) (.refl a' x')
  | eqRec {a a' l l' m m' h h' x x' e e' : CoreTerm} :
      Conv a a' → Conv l l' → Conv m m' → Conv h h' → Conv x x' → Conv e e' →
      Conv (.eqRec a l m h x e) (.eqRec a' l' m' h' x' e')
  | emptyRec {m m' h h' : CoreTerm} :
      Conv m m' → Conv h h' → Conv (.emptyRec m h) (.emptyRec m' h')
  | unitRec {m m' h h' u u' : CoreTerm} :
      Conv m m' → Conv h h' → Conv u u' → Conv (.unitRec m h u) (.unitRec m' h' u')
  | pair {s s' a a' b b' : CoreTerm} :
      Conv s s' → Conv a a' → Conv b b' → Conv (.pair s a b) (.pair s' a' b')
  | fst {p p' : CoreTerm} : Conv p p' → Conv (.fst p) (.fst p')
  | snd {p p' : CoreTerm} : Conv p p' → Conv (.snd p) (.snd p')
  | sum {a a' b b' : CoreTerm} : Conv a a' → Conv b b' → Conv (.sum a b) (.sum a' b')
  | inl {s s' a a' : CoreTerm} : Conv s s' → Conv a a' → Conv (.inl s a) (.inl s' a')
  | inr {s s' b b' : CoreTerm} : Conv s s' → Conv b b' → Conv (.inr s b) (.inr s' b')
  | sumRec {m m' l l' r r' s s' : CoreTerm} :
      Conv m m' → Conv l l' → Conv r r' → Conv s s' →
      Conv (.sumRec m l r s) (.sumRec m' l' r' s')
  | natLitZero : Conv (.natLit 0) .zero
  | natLitSucc (number : Nat) :
      Conv (.natLit (number + 1)) (.succ (.natLit number))

theorem CompatibleStep.toConv {source target : CoreTerm}
    (h : CompatibleStep source target) : Conv source target := by
  induction h with
  | head h => exact Conv.step h
  | appFunction h ih => exact Conv.app ih (Conv.refl _)
  | appArgument h ih => exact Conv.app (Conv.refl _) ih
  | lamDomain h ih => exact Conv.lam ih (Conv.refl _)
  | lamBody h ih => exact Conv.lam (Conv.refl _) ih
  | piDomain h ih => exact Conv.pi ih (Conv.refl _)
  | piCodomain h ih => exact Conv.pi (Conv.refl _) ih
  | letType h ih => exact Conv.letE ih (Conv.refl _) (Conv.refl _)
  | letValue h ih => exact Conv.letE (Conv.refl _) ih (Conv.refl _)
  | letBody h ih => exact Conv.letE (Conv.refl _) (Conv.refl _) ih
  | sigmaDomain h ih => exact Conv.sigma ih (Conv.refl _)
  | sigmaCodomain h ih => exact Conv.sigma (Conv.refl _) ih
  | sigmaRecSigmaTy h ih => exact Conv.sigmaRec ih (Conv.refl _) (Conv.refl _) (Conv.refl _)
  | sigmaRecMotive h ih => exact Conv.sigmaRec (Conv.refl _) ih (Conv.refl _) (Conv.refl _)
  | sigmaRecBranch h ih => exact Conv.sigmaRec (Conv.refl _) (Conv.refl _) ih (Conv.refl _)
  | sigmaRecTarget h ih => exact Conv.sigmaRec (Conv.refl _) (Conv.refl _) (Conv.refl _) ih
  | succ h ih => exact Conv.succ ih
  | natRecMotive h ih => exact Conv.natRec ih (Conv.refl _) (Conv.refl _) (Conv.refl _)
  | natRecBase h ih => exact Conv.natRec (Conv.refl _) ih (Conv.refl _) (Conv.refl _)
  | natRecStep h ih => exact Conv.natRec (Conv.refl _) (Conv.refl _) ih (Conv.refl _)
  | natRecTarget h ih => exact Conv.natRec (Conv.refl _) (Conv.refl _) (Conv.refl _) ih
  | eqType h ih => exact Conv.eq ih (Conv.refl _) (Conv.refl _)
  | eqLeft h ih => exact Conv.eq (Conv.refl _) ih (Conv.refl _)
  | eqRight h ih => exact Conv.eq (Conv.refl _) (Conv.refl _) ih
  | reflType h ih => exact Conv.reflTerm ih (Conv.refl _)
  | reflValue h ih => exact Conv.reflTerm (Conv.refl _) ih
  | eqRecType h ih => exact Conv.eqRec ih (Conv.refl _) (Conv.refl _) (Conv.refl _) (Conv.refl _) (Conv.refl _)
  | eqRecLeft h ih => exact Conv.eqRec (Conv.refl _) ih (Conv.refl _) (Conv.refl _) (Conv.refl _) (Conv.refl _)
  | eqRecMotive h ih => exact Conv.eqRec (Conv.refl _) (Conv.refl _) ih (Conv.refl _) (Conv.refl _) (Conv.refl _)
  | eqRecProof h ih => exact Conv.eqRec (Conv.refl _) (Conv.refl _) (Conv.refl _) ih (Conv.refl _) (Conv.refl _)
  | eqRecValue h ih => exact Conv.eqRec (Conv.refl _) (Conv.refl _) (Conv.refl _) (Conv.refl _) ih (Conv.refl _)
  | eqRecEquation h ih => exact Conv.eqRec (Conv.refl _) (Conv.refl _) (Conv.refl _) (Conv.refl _) (Conv.refl _) ih
  | emptyRecMotive h ih => exact Conv.emptyRec ih (Conv.refl _)
  | emptyRecProof h ih => exact Conv.emptyRec (Conv.refl _) ih
  | unitRecMotive h ih => exact Conv.unitRec ih (Conv.refl _) (Conv.refl _)
  | unitRecProof h ih => exact Conv.unitRec (Conv.refl _) ih (Conv.refl _)
  | unitRecValue h ih => exact Conv.unitRec (Conv.refl _) (Conv.refl _) ih
  | pairType h ih => exact Conv.pair ih (Conv.refl _) (Conv.refl _)
  | pairFirst h ih => exact Conv.pair (Conv.refl _) ih (Conv.refl _)
  | pairSecond h ih => exact Conv.pair (Conv.refl _) (Conv.refl _) ih
  | fst h ih => exact Conv.fst ih
  | snd h ih => exact Conv.snd ih
  | sumLeft h ih => exact Conv.sum ih (Conv.refl _)
  | sumRight h ih => exact Conv.sum (Conv.refl _) ih
  | inlType h ih => exact Conv.inl ih (Conv.refl _)
  | inlValue h ih => exact Conv.inl (Conv.refl _) ih
  | inrType h ih => exact Conv.inr ih (Conv.refl _)
  | inrValue h ih => exact Conv.inr (Conv.refl _) ih
  | sumRecMotive h ih => exact Conv.sumRec ih (Conv.refl _) (Conv.refl _) (Conv.refl _)
  | sumRecLeft h ih => exact Conv.sumRec (Conv.refl _) ih (Conv.refl _) (Conv.refl _)
  | sumRecRight h ih => exact Conv.sumRec (Conv.refl _) (Conv.refl _) ih (Conv.refl _)
  | sumRecTarget h ih => exact Conv.sumRec (Conv.refl _) (Conv.refl _) (Conv.refl _) ih
  | natLitZero => exact Conv.natLitZero
  | natLitSucc number => exact Conv.natLitSucc number

/-- The executable kernels store decimal naturals compactly as `NatLit n`,
while the computation rules also expose the corresponding unary `succ` spine.
This theorem records that the two representations denote convertible terms. -/
def unaryNumeral : Nat → CoreTerm
  | 0 => .zero
  | n + 1 => .succ (unaryNumeral n)

theorem Conv.natLit_to_unary (number : Nat) :
    Conv (.natLit number) (unaryNumeral number) := by
  induction number with
  | zero =>
      simpa [unaryNumeral] using (Conv.natLitZero : Conv (.natLit 0) .zero)
  | succ number ih =>
      simpa [unaryNumeral, Nat.succ_eq_add_one] using
        (Conv.trans (Conv.natLitSucc number) (Conv.succ ih))

theorem CompatibleStep.sigma_decompose {domain codomain target : CoreTerm}
    (h : CompatibleStep (.sigma domain codomain) target) :
    ∃ domain' codomain', target = .sigma domain' codomain' ∧
      Conv domain domain' ∧ Conv codomain codomain' := by
  rcases h.sigma_components with ⟨domain', rfl, hdomain⟩ | ⟨codomain', rfl, hcodomain⟩
  · exact ⟨domain', _, rfl, hdomain.toConv, Conv.refl _⟩
  · exact ⟨_, codomain', rfl, Conv.refl _, hcodomain.toConv⟩

theorem CompatibleStep.natRec_successor_peak_joins
    {motive base step number number' : CoreTerm}
    (hnumber : CompatibleStep number number') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.succ number))
        (.app (.app step number) (.natRec motive base step number)) ∧
      MultiStep CompatibleStep (.natRec motive base step (.succ number)) common ∧
      MultiStep CompatibleStep (.app (.app step number) (.natRec motive base step number))
        common :=
  natRec_successor_peak_joins_under_contexts CompatibleStep .head
    .appFunction .appArgument .succ .natRecTarget hnumber

theorem CompatibleStep.natRec_successor_target_peak
    {motive base step number number' : CoreTerm}
    (hnumber : CompatibleStep number number') :
    ∃ common,
      CompatibleStep (.natRec motive base step (.succ number))
        (.app (.app step number) (.natRec motive base step number)) ∧
      CompatibleStep (.natRec motive base step (.succ number))
        (.natRec motive base step (.succ number')) ∧
      MultiStep CompatibleStep
        (.app (.app step number) (.natRec motive base step number)) common ∧
      MultiStep CompatibleStep
        (.natRec motive base step (.succ number')) common := by
  let common : CoreTerm := .app (.app step number')
    (.natRec motive base step number')
  refine ⟨common, .head (.natRecSucc motive base step number),
    .natRecTarget (.succ hnumber), ?_, ?_⟩
  · exact .tail (.appFunction (.appArgument hnumber))
      (.tail (.appArgument (.natRecTarget hnumber)) (.refl _))
  · exact .tail (.head (.natRecSucc motive base step number')) (.refl _)

theorem CompatibleStep.natRec_succ_locally_joinable
    {motive base step number : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hbase : LocallyJoinableAt base)
    (hstep : LocallyJoinableAt step) (hnumber : LocallyJoinableAt number) :
    LocallyJoinableAt (.natRec motive base step (.succ number)) := by
  intro left right hleft hright
  rcases CompatibleStep.natRec_succ_components hleft with
    ⟨motive₁, hleftEq, hmotive₁⟩ | ⟨base₁, hleftEq, hbase₁⟩ |
    ⟨step₁, hleftEq, hstep₁⟩ | ⟨number₁, hleftEq, hnumber₁⟩ | hleftRoot
  · subst left
    rcases CompatibleStep.natRec_succ_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨base₂, hrightEq, hbase₂⟩ |
      ⟨step₂, hrightEq, hstep₂⟩ | ⟨number₂, hrightEq, hnumber₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hmotive hmotive₁ hmotive₂
      refine ⟨.natRec common base step (.succ number), ?_, ?_⟩
      · exact MultiStep.map (fun m => .natRec m base step (.succ number))
          (by intro a b h; exact CompatibleStep.natRecMotive h) hpath₁
      · exact MultiStep.map (fun m => .natRec m base step (.succ number))
          (by intro a b h; exact CompatibleStep.natRecMotive h) hpath₂
    · subst right
      exact ⟨.natRec motive₁ base₂ step (.succ number),
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
    · subst right
      exact ⟨.natRec motive₁ base step₂ (.succ number),
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
    · subst right
      exact ⟨.natRec motive₁ base step (.succ number₂),
        .tail (.natRecTarget (.succ hnumber₂)) (.refl _),
        .tail (.natRecMotive hmotive₁) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_succ_motive_peak hmotive₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.natRec_succ_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨base₂, hrightEq, hbase₂⟩ |
      ⟨step₂, hrightEq, hstep₂⟩ | ⟨number₂, hrightEq, hnumber₂⟩ | hrightRoot
    · subst right
      exact ⟨.natRec motive₂ base₁ step (.succ number),
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hbase hbase₁ hbase₂
      refine ⟨.natRec motive common step (.succ number), ?_, ?_⟩
      · exact MultiStep.map (fun b => .natRec motive b step (.succ number))
          (by intro a b h; exact CompatibleStep.natRecBase h) hpath₁
      · exact MultiStep.map (fun b => .natRec motive b step (.succ number))
          (by intro a b h; exact CompatibleStep.natRecBase h) hpath₂
    · subst right
      exact ⟨.natRec motive base₁ step₂ (.succ number),
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
    · subst right
      exact ⟨.natRec motive base₁ step (.succ number₂),
        .tail (.natRecTarget (.succ hnumber₂)) (.refl _),
        .tail (.natRecBase hbase₁) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_succ_base_peak hbase₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.natRec_succ_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨base₂, hrightEq, hbase₂⟩ |
      ⟨step₂, hrightEq, hstep₂⟩ | ⟨number₂, hrightEq, hnumber₂⟩ | hrightRoot
    · subst right
      exact ⟨.natRec motive₂ base step₁ (.succ number),
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
    · subst right
      exact ⟨.natRec motive base₂ step₁ (.succ number),
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hstep hstep₁ hstep₂
      refine ⟨.natRec motive base common (.succ number), ?_, ?_⟩
      · exact MultiStep.map (fun s => .natRec motive base s (.succ number))
          (by intro a b h; exact CompatibleStep.natRecStep h) hpath₁
      · exact MultiStep.map (fun s => .natRec motive base s (.succ number))
          (by intro a b h; exact CompatibleStep.natRecStep h) hpath₂
    · subst right
      exact ⟨.natRec motive base step₁ (.succ number₂),
        .tail (.natRecTarget (.succ hnumber₂)) (.refl _),
        .tail (.natRecStep hstep₁) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_succ_step_peak hstep₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.natRec_succ_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨base₂, hrightEq, hbase₂⟩ |
      ⟨step₂, hrightEq, hstep₂⟩ | ⟨number₂, hrightEq, hnumber₂⟩ | hrightRoot
    · subst right
      exact ⟨.natRec motive₂ base step (.succ number₁),
        .tail (.natRecMotive hmotive₂) (.refl _),
        .tail (.natRecTarget (.succ hnumber₁)) (.refl _)⟩
    · subst right
      exact ⟨.natRec motive base₂ step (.succ number₁),
        .tail (.natRecBase hbase₂) (.refl _),
        .tail (.natRecTarget (.succ hnumber₁)) (.refl _)⟩
    · subst right
      exact ⟨.natRec motive base step₂ (.succ number₁),
        .tail (.natRecStep hstep₂) (.refl _),
        .tail (.natRecTarget (.succ hnumber₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hnumber hnumber₁ hnumber₂
      refine ⟨.natRec motive base step (.succ common), ?_, ?_⟩
      · exact MultiStep.map (fun n => .natRec motive base step (.succ n))
          (by intro a b h; exact CompatibleStep.natRecTarget (.succ h)) hpath₁
      · exact MultiStep.map (fun n => .natRec motive base step (.succ n))
          (by intro a b h; exact CompatibleStep.natRecTarget (.succ h)) hpath₂
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_successor_target_peak hnumber₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.natRec_succ_components hright with
      ⟨motive₂, hrightEq, hmotive₂⟩ | ⟨base₂, hrightEq, hbase₂⟩ |
      ⟨step₂, hrightEq, hstep₂⟩ | ⟨number₂, hrightEq, hnumber₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_succ_motive_peak hmotive₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_succ_base_peak hbase₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_succ_step_peak hstep₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.natRec_successor_target_peak hnumber₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      exact ⟨.app (.app step number) (.natRec motive base step number),
        .refl _, .refl _⟩

theorem CompatibleStep.natRec_locally_joinable
    {motive base step target : CoreTerm}
    (hmotive : LocallyJoinableAt motive) (hbase : LocallyJoinableAt base)
    (hstep : LocallyJoinableAt step)
    (hsuccLocal : ∀ number, target = .succ number → LocallyJoinableAt number)
    (htarget : LocallyJoinableAt target) :
    LocallyJoinableAt (.natRec motive base step target) := by
  cases target
  all_goals
    first
    | exact CompatibleStep.natRec_zero_locally_joinable hmotive hbase hstep
    | exact CompatibleStep.natRec_succ_locally_joinable
        hmotive hbase hstep (hsuccLocal _ rfl)
    | exact CompatibleStep.natRec_numeral_locally_joinable hmotive hbase hstep _
    | exact CompatibleStep.natRec_neutral_locally_joinable
        (by intro h; cases h)
        (by intro _ h; cases h)
        (by intro _ h; cases h)
        hmotive hbase hstep htarget

theorem CompatibleStep.preserves_scoped {source target : CoreTerm}
    (h : CompatibleStep source target) (contextDepth : Nat)
    (hsource : _root_.MiniKernel.Scoped contextDepth source) :
    _root_.MiniKernel.Scoped contextDepth target := by
  induction h generalizing contextDepth with
  | head h => exact h.preserves_scoped contextDepth hsource
  | appFunction h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2⟩
  | appArgument h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2⟩
  | lamDomain h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2⟩
  | lamBody h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih (contextDepth + 1) hsource.2⟩
  | piDomain h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2⟩
  | piCodomain h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih (contextDepth + 1) hsource.2⟩
  | letType h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2.1, hsource.2.2⟩
  | letValue h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2.1, hsource.2.2⟩
  | letBody h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, ih (contextDepth + 1) hsource.2.2⟩
  | sigmaDomain h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2⟩
  | sigmaCodomain h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih (contextDepth + 1) hsource.2⟩
  | succ h ih => simpa only [_root_.MiniKernel.Scoped] using ih contextDepth hsource
  | natRecMotive h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2⟩
  | natRecBase h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2.1, hsource.2.2.1, hsource.2.2.2⟩
  | natRecStep h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, ih contextDepth hsource.2.2.1, hsource.2.2.2⟩
  | natRecTarget h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, ih contextDepth hsource.2.2.2⟩
  | eqType h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2.1, hsource.2.2⟩
  | eqLeft h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2.1, hsource.2.2⟩
  | eqRight h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, ih contextDepth hsource.2.2⟩
  | reflType h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2⟩
  | reflValue h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2⟩
  | eqRecType h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2.1, hsource.2.2.1,
        hsource.2.2.2.1, hsource.2.2.2.2.1, hsource.2.2.2.2.2⟩
  | eqRecLeft h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2.1, hsource.2.2.1,
        hsource.2.2.2.1, hsource.2.2.2.2.1, hsource.2.2.2.2.2⟩
  | eqRecMotive h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, ih contextDepth hsource.2.2.1,
        hsource.2.2.2.1, hsource.2.2.2.2.1, hsource.2.2.2.2.2⟩
  | eqRecProof h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        ih contextDepth hsource.2.2.2.1, hsource.2.2.2.2.1, hsource.2.2.2.2.2⟩
  | eqRecValue h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1,
        ih contextDepth hsource.2.2.2.2.1, hsource.2.2.2.2.2⟩
  | eqRecEquation h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1,
        hsource.2.2.2.2.1, ih contextDepth hsource.2.2.2.2.2⟩
  | emptyRecMotive h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2⟩
  | emptyRecProof h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2⟩
  | unitRecMotive h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2.1, hsource.2.2⟩
  | unitRecProof h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2.1, hsource.2.2⟩
  | unitRecValue h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, ih contextDepth hsource.2.2⟩
  | pairType h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2.1, hsource.2.2⟩
  | pairFirst h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2.1, hsource.2.2⟩
  | pairSecond h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, ih contextDepth hsource.2.2⟩
  | fst h ih | snd h ih => simpa only [_root_.MiniKernel.Scoped] using ih contextDepth hsource
  | sumLeft h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2⟩
  | sumRight h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2⟩
  | inlType h ih | inrType h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2⟩
  | inlValue h ih | inrValue h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2⟩
  | sumRecMotive h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2⟩
  | sumRecLeft h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2.1, hsource.2.2.1, hsource.2.2.2⟩
  | sumRecRight h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, ih contextDepth hsource.2.2.1, hsource.2.2.2⟩
  | sumRecTarget h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, ih contextDepth hsource.2.2.2⟩
  | sigmaRecSigmaTy h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨ih contextDepth hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2⟩
  | sigmaRecMotive h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, ih contextDepth hsource.2.1, hsource.2.2.1, hsource.2.2.2⟩
  | sigmaRecBranch h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, ih contextDepth hsource.2.2.1, hsource.2.2.2⟩
  | sigmaRecTarget h ih =>
      simp only [_root_.MiniKernel.Scoped] at hsource ⊢
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, ih contextDepth hsource.2.2.2⟩
  | natLitZero => simp [_root_.MiniKernel.Scoped]
  | natLitSucc number => simp [_root_.MiniKernel.Scoped]

theorem CompatibleSteps.preserves_scoped {source target : CoreTerm}
    (h : MultiStep CompatibleStep source target) (contextDepth : Nat)
    (hsource : _root_.MiniKernel.Scoped contextDepth source) :
    _root_.MiniKernel.Scoped contextDepth target := by
  induction h with
  | refl => exact hsource
  | tail hstep _ ih =>
      exact ih (CompatibleStep.preserves_scoped hstep contextDepth hsource)

theorem CompatibleStep.substAt {source target replacement : CoreTerm}
    (h : CompatibleStep source target) (cutoff : Nat) :
    CompatibleStep (_root_.MiniKernel.substAt replacement cutoff source)
      (_root_.MiniKernel.substAt replacement cutoff target) := by
  induction h generalizing replacement cutoff with
  | head h => exact .head (h.substAt replacement cutoff)
  | appFunction h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.appFunction (ih (replacement := replacement) cutoff)
  | appArgument h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.appArgument (ih (replacement := replacement) cutoff)
  | lamDomain h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.lamDomain (ih (replacement := replacement) cutoff)
  | lamBody h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.lamBody (ih (replacement := replacement) (cutoff + 1))
  | piDomain h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.piDomain (ih (replacement := replacement) cutoff)
  | piCodomain h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.piCodomain (ih (replacement := replacement) (cutoff + 1))
  | letType h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.letType (ih (replacement := replacement) cutoff)
  | letValue h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.letValue (ih (replacement := replacement) cutoff)
  | letBody h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.letBody (ih (replacement := replacement) (cutoff + 1))
  | sigmaDomain h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sigmaDomain (ih (replacement := replacement) cutoff)
  | sigmaCodomain h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sigmaCodomain (ih (replacement := replacement) (cutoff + 1))
  | succ h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.succ (ih (replacement := replacement) cutoff)
  | natRecMotive h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.natRecMotive (ih (replacement := replacement) cutoff)
  | natRecBase h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.natRecBase (ih (replacement := replacement) cutoff)
  | natRecStep h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.natRecStep (ih (replacement := replacement) cutoff)
  | natRecTarget h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.natRecTarget (ih (replacement := replacement) cutoff)
  | eqType h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.eqType (ih (replacement := replacement) cutoff)
  | eqLeft h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.eqLeft (ih (replacement := replacement) cutoff)
  | eqRight h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.eqRight (ih (replacement := replacement) cutoff)
  | reflType h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.reflType (ih (replacement := replacement) cutoff)
  | reflValue h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.reflValue (ih (replacement := replacement) cutoff)
  | eqRecType h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.eqRecType (ih (replacement := replacement) cutoff)
  | eqRecLeft h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.eqRecLeft (ih (replacement := replacement) cutoff)
  | eqRecMotive h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.eqRecMotive (ih (replacement := replacement) cutoff)
  | eqRecProof h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.eqRecProof (ih (replacement := replacement) cutoff)
  | eqRecValue h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.eqRecValue (ih (replacement := replacement) cutoff)
  | eqRecEquation h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.eqRecEquation (ih (replacement := replacement) cutoff)
  | emptyRecMotive h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.emptyRecMotive (ih (replacement := replacement) cutoff)
  | emptyRecProof h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.emptyRecProof (ih (replacement := replacement) cutoff)
  | unitRecMotive h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.unitRecMotive (ih (replacement := replacement) cutoff)
  | unitRecProof h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.unitRecProof (ih (replacement := replacement) cutoff)
  | unitRecValue h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.unitRecValue (ih (replacement := replacement) cutoff)
  | pairType h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.pairType (ih (replacement := replacement) cutoff)
  | pairFirst h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.pairFirst (ih (replacement := replacement) cutoff)
  | pairSecond h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.pairSecond (ih (replacement := replacement) cutoff)
  | fst h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.fst (ih (replacement := replacement) cutoff)
  | snd h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.snd (ih (replacement := replacement) cutoff)
  | sumLeft h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sumLeft (ih (replacement := replacement) cutoff)
  | sumRight h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sumRight (ih (replacement := replacement) cutoff)
  | inlType h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.inlType (ih (replacement := replacement) cutoff)
  | inlValue h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.inlValue (ih (replacement := replacement) cutoff)
  | inrType h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.inrType (ih (replacement := replacement) cutoff)
  | inrValue h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.inrValue (ih (replacement := replacement) cutoff)
  | sumRecMotive h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sumRecMotive (ih (replacement := replacement) cutoff)
  | sumRecLeft h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sumRecLeft (ih (replacement := replacement) cutoff)
  | sumRecRight h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sumRecRight (ih (replacement := replacement) cutoff)
  | sumRecTarget h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sumRecTarget (ih (replacement := replacement) cutoff)
  | sigmaRecSigmaTy h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sigmaRecSigmaTy (ih (replacement := replacement) cutoff)
  | sigmaRecMotive h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sigmaRecMotive (ih (replacement := replacement) cutoff)
  | sigmaRecBranch h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sigmaRecBranch (ih (replacement := replacement) cutoff)
  | sigmaRecTarget h ih => simpa [_root_.MiniKernel.substAt] using CompatibleStep.sigmaRecTarget (ih (replacement := replacement) cutoff)
  | natLitZero => simpa [_root_.MiniKernel.substAt] using CompatibleStep.natLitZero
  | natLitSucc number => simpa [_root_.MiniKernel.substAt] using CompatibleStep.natLitSucc number

theorem CompatibleStep.app_lambda_function_peak
    {domain body body' arg : CoreTerm}
    (hbody : CompatibleStep body body') :
    ∃ common,
      CompatibleStep (.app (.lam domain body) arg)
        (_root_.MiniKernel.substTop arg body) ∧
      CompatibleStep (.app (.lam domain body) arg) (.app (.lam domain body') arg) ∧
      MultiStep CompatibleStep (_root_.MiniKernel.substTop arg body) common ∧
      MultiStep CompatibleStep (.app (.lam domain body') arg) common := by
  refine ⟨_root_.MiniKernel.substTop arg body', .head (.beta domain body arg),
    .appFunction (.lamBody hbody), ?_, ?_⟩
  · have hsub : CompatibleStep (_root_.MiniKernel.substTop arg body)
        (_root_.MiniKernel.substTop arg body') := by
      simpa only [_root_.MiniKernel.substTop] using
        (hbody.substAt (replacement := arg) 0)
    exact .tail hsub (.refl _)
  · exact .tail (.head (.beta domain body' arg)) (.refl _)

theorem CompatibleStep.app_lambda_domain_peak
    {domain domain' body arg : CoreTerm}
    (hdomain : CompatibleStep domain domain') :
    ∃ common,
      CompatibleStep (.app (.lam domain body) arg)
        (_root_.MiniKernel.substTop arg body) ∧
      CompatibleStep (.app (.lam domain body) arg) (.app (.lam domain' body) arg) ∧
      MultiStep CompatibleStep (_root_.MiniKernel.substTop arg body) common ∧
      MultiStep CompatibleStep (.app (.lam domain' body) arg) common := by
  refine ⟨_root_.MiniKernel.substTop arg body, .head (.beta domain body arg),
    .appFunction (.lamDomain hdomain), .refl _, ?_⟩
  exact .tail (.head (.beta domain' body arg)) (.refl _)

theorem CompatibleStep.liftBy {source target : CoreTerm}
    (h : CompatibleStep source target) (amount cutoff : Nat) :
    CompatibleStep (_root_.MiniKernel.liftBy amount cutoff source)
      (_root_.MiniKernel.liftBy amount cutoff target) := by
  induction h generalizing amount cutoff with
  | head h => exact .head (h.liftBy amount cutoff)
  | appFunction h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.appFunction (ih amount cutoff)
  | appArgument h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.appArgument (ih amount cutoff)
  | lamDomain h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.lamDomain (ih amount cutoff)
  | lamBody h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.lamBody (ih amount (cutoff + 1))
  | piDomain h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.piDomain (ih amount cutoff)
  | piCodomain h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.piCodomain (ih amount (cutoff + 1))
  | letType h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.letType (ih amount cutoff)
  | letValue h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.letValue (ih amount cutoff)
  | letBody h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.letBody (ih amount (cutoff + 1))
  | sigmaDomain h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sigmaDomain (ih amount cutoff)
  | sigmaCodomain h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sigmaCodomain (ih amount (cutoff + 1))
  | succ h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.succ (ih amount cutoff)
  | natRecMotive h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.natRecMotive (ih amount cutoff)
  | natRecBase h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.natRecBase (ih amount cutoff)
  | natRecStep h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.natRecStep (ih amount cutoff)
  | natRecTarget h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.natRecTarget (ih amount cutoff)
  | eqType h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.eqType (ih amount cutoff)
  | eqLeft h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.eqLeft (ih amount cutoff)
  | eqRight h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.eqRight (ih amount cutoff)
  | reflType h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.reflType (ih amount cutoff)
  | reflValue h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.reflValue (ih amount cutoff)
  | eqRecType h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.eqRecType (ih amount cutoff)
  | eqRecLeft h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.eqRecLeft (ih amount cutoff)
  | eqRecMotive h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.eqRecMotive (ih amount cutoff)
  | eqRecProof h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.eqRecProof (ih amount cutoff)
  | eqRecValue h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.eqRecValue (ih amount cutoff)
  | eqRecEquation h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.eqRecEquation (ih amount cutoff)
  | emptyRecMotive h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.emptyRecMotive (ih amount cutoff)
  | emptyRecProof h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.emptyRecProof (ih amount cutoff)
  | unitRecMotive h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.unitRecMotive (ih amount cutoff)
  | unitRecProof h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.unitRecProof (ih amount cutoff)
  | unitRecValue h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.unitRecValue (ih amount cutoff)
  | pairType h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.pairType (ih amount cutoff)
  | pairFirst h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.pairFirst (ih amount cutoff)
  | pairSecond h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.pairSecond (ih amount cutoff)
  | fst h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.fst (ih amount cutoff)
  | snd h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.snd (ih amount cutoff)
  | sumLeft h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sumLeft (ih amount cutoff)
  | sumRight h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sumRight (ih amount cutoff)
  | inlType h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.inlType (ih amount cutoff)
  | inlValue h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.inlValue (ih amount cutoff)
  | inrType h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.inrType (ih amount cutoff)
  | inrValue h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.inrValue (ih amount cutoff)
  | sumRecMotive h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sumRecMotive (ih amount cutoff)
  | sumRecLeft h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sumRecLeft (ih amount cutoff)
  | sumRecRight h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sumRecRight (ih amount cutoff)
  | sumRecTarget h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sumRecTarget (ih amount cutoff)
  | sigmaRecSigmaTy h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sigmaRecSigmaTy (ih amount cutoff)
  | sigmaRecMotive h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sigmaRecMotive (ih amount cutoff)
  | sigmaRecBranch h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sigmaRecBranch (ih amount cutoff)
  | sigmaRecTarget h ih => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.sigmaRecTarget (ih amount cutoff)
  | natLitZero => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.natLitZero
  | natLitSucc number => simpa [_root_.MiniKernel.liftBy] using CompatibleStep.natLitSucc number

theorem MultiStep.liftBy {source target : CoreTerm}
    (h : MultiStep CompatibleStep source target) (amount cutoff : Nat) :
    MultiStep CompatibleStep (_root_.MiniKernel.liftBy amount cutoff source)
      (_root_.MiniKernel.liftBy amount cutoff target) := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (hstep.liftBy amount cutoff) ih

/-- Compatible reduction is preserved by substituting into the subject.
This is needed to carry reductions in a let body through the value substituted
when the enclosing let is eliminated. -/
theorem MultiStep.substAt_source {source target replacement : CoreTerm}
    (h : MultiStep CompatibleStep source target) (cutoff : Nat) :
    MultiStep CompatibleStep
      (_root_.MiniKernel.substAt replacement cutoff source)
      (_root_.MiniKernel.substAt replacement cutoff target) := by
  induction h with
  | refl term => exact .refl _
  | tail hstep _ ih =>
      exact .tail (hstep.substAt (replacement := replacement) cutoff) ih

theorem MultiStep.substAt_replacement {replacement replacement' term : CoreTerm}
    (hreplacement : MultiStep CompatibleStep replacement replacement') (cutoff : Nat) :
    MultiStep CompatibleStep
      (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement' cutoff term) := by
  induction term generalizing cutoff with
  | sort level => exact .refl _
  | const name => exact .refl _
  | natTy | zero | empty | unit | star => exact .refl _
  | natLit value => exact .refl _
  | var index =>
      by_cases hbefore : index < cutoff
      · simpa [_root_.MiniKernel.substAt, hbefore] using
          (MultiStep.refl (.var index) : MultiStep CompatibleStep (.var index) (.var index))
      · by_cases hat : index = cutoff
        · subst index
          simpa [_root_.MiniKernel.substAt] using hreplacement.liftBy cutoff 0
        · simpa [_root_.MiniKernel.substAt, hbefore, hat] using
            (MultiStep.refl (.var (index - 1)) :
              MultiStep CompatibleStep (.var (index - 1)) (.var (index - 1)))
  | app fn arg ihfn iharg =>
      simp only [_root_.MiniKernel.substAt]
      exact (ihfn cutoff).map (fun f => .app f (_root_.MiniKernel.substAt replacement cutoff arg))
          (by intro a b h; exact .appFunction h) |>.trans
        ((iharg cutoff).map (fun a => .app (_root_.MiniKernel.substAt replacement' cutoff fn) a)
          (by intro a b h; exact .appArgument h))
  | lam domain body ihdomain ihbody =>
      simp only [_root_.MiniKernel.substAt]
      exact (ihdomain cutoff).map (fun d => .lam d (_root_.MiniKernel.substAt replacement (cutoff + 1) body))
          (by intro a b h; exact .lamDomain h) |>.trans
        ((ihbody (cutoff + 1)).map (fun b => .lam (_root_.MiniKernel.substAt replacement' cutoff domain) b)
          (by intro a b h; exact .lamBody h))
  | pi domain codomain ihdomain ihcodomain =>
      simp only [_root_.MiniKernel.substAt]
      exact (ihdomain cutoff).map (fun d => .pi d (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain))
          (by intro a b h; exact .piDomain h) |>.trans
        ((ihcodomain (cutoff + 1)).map (fun b => .pi (_root_.MiniKernel.substAt replacement' cutoff domain) b)
          (by intro a b h; exact .piCodomain h))
  | letE type value body ihtype ihvalue ihbody =>
      simp only [_root_.MiniKernel.substAt]
      exact ((ihtype cutoff).map (fun t => .letE t (_root_.MiniKernel.substAt replacement cutoff value)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) body))
          (by intro a b h; exact .letType h)).trans
        (((ihvalue cutoff).map (fun v => .letE (_root_.MiniKernel.substAt replacement' cutoff type) v
            (_root_.MiniKernel.substAt replacement (cutoff + 1) body))
          (by intro a b h; exact .letValue h)).trans
          ((ihbody (cutoff + 1)).map (fun b => .letE (_root_.MiniKernel.substAt replacement' cutoff type)
              (_root_.MiniKernel.substAt replacement' cutoff value) b)
            (by intro a b h; exact .letBody h)))
  | sigma domain codomain ihdomain ihcodomain =>
      simp only [_root_.MiniKernel.substAt]
      exact (ihdomain cutoff).map (fun d => .sigma d (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain))
          (by intro a b h; exact .sigmaDomain h) |>.trans
        ((ihcodomain (cutoff + 1)).map (fun b => .sigma (_root_.MiniKernel.substAt replacement' cutoff domain) b)
          (by intro a b h; exact .sigmaCodomain h))
  | sigmaRec sigmaTy motive branch target ihSigma ihMotive ihBranch ihTarget =>
      exact MultiStep.sigmaRec_congr (ihSigma cutoff) (ihMotive cutoff)
        (ihBranch cutoff) (ihTarget cutoff)
  | succ number ih =>
      simpa only [_root_.MiniKernel.substAt] using
        (ih cutoff).map _root_.MiniKernel.Term.succ (by intro a b h; exact .succ h)
  | natRec motive base step target ihm ihb ihs iht =>
      simp only [_root_.MiniKernel.substAt]
      exact (((ihm cutoff).map (fun m => .natRec m (_root_.MiniKernel.substAt replacement cutoff base)
            (_root_.MiniKernel.substAt replacement cutoff step) (_root_.MiniKernel.substAt replacement cutoff target))
          (by intro a b h; exact .natRecMotive h)).trans
        ((ihb cutoff).map (fun z => .natRec (_root_.MiniKernel.substAt replacement' cutoff motive) z
            (_root_.MiniKernel.substAt replacement cutoff step) (_root_.MiniKernel.substAt replacement cutoff target))
          (by intro a b h; exact .natRecBase h))).trans
        (((ihs cutoff).map (fun s => .natRec (_root_.MiniKernel.substAt replacement' cutoff motive)
            (_root_.MiniKernel.substAt replacement' cutoff base) s
            (_root_.MiniKernel.substAt replacement cutoff target))
          (by intro a b h; exact .natRecStep h)).trans
        ((iht cutoff).map (fun n => .natRec (_root_.MiniKernel.substAt replacement' cutoff motive)
            (_root_.MiniKernel.substAt replacement' cutoff base) (_root_.MiniKernel.substAt replacement' cutoff step) n)
          (by intro a b h; exact .natRecTarget h)))
  | eq type left right iht ihl ihr =>
      simp only [_root_.MiniKernel.substAt]
      exact (((iht cutoff).map (fun a => .eq a (_root_.MiniKernel.substAt replacement cutoff left)
            (_root_.MiniKernel.substAt replacement cutoff right))
          (by intro a b h; exact .eqType h)).trans
        ((ihl cutoff).map (fun x => .eq (_root_.MiniKernel.substAt replacement' cutoff type) x
            (_root_.MiniKernel.substAt replacement cutoff right))
          (by intro a b h; exact .eqLeft h))).trans
        ((ihr cutoff).map (fun y => .eq (_root_.MiniKernel.substAt replacement' cutoff type)
            (_root_.MiniKernel.substAt replacement' cutoff left) y)
          (by intro a b h; exact .eqRight h))
  | refl type value iht ihv =>
      simp only [_root_.MiniKernel.substAt]
      exact ((iht cutoff).map (fun a => .refl a (_root_.MiniKernel.substAt replacement cutoff value))
          (by intro a b h; exact .reflType h)).trans
        ((ihv cutoff).map (fun x => .refl (_root_.MiniKernel.substAt replacement' cutoff type) x)
          (by intro a b h; exact .reflValue h))
  | eqRec type left motive proof value equation iht ihl ihm ihp ihv ihe =>
      simp only [_root_.MiniKernel.substAt]
      have h1 := (iht cutoff).map (fun a => .eqRec a (_root_.MiniKernel.substAt replacement cutoff left)
            (_root_.MiniKernel.substAt replacement cutoff motive) (_root_.MiniKernel.substAt replacement cutoff proof)
            (_root_.MiniKernel.substAt replacement cutoff value) (_root_.MiniKernel.substAt replacement cutoff equation))
          (by intro a b h; exact .eqRecType h)
      have h2 := (ihl cutoff).map (fun l => .eqRec (_root_.MiniKernel.substAt replacement' cutoff type) l
            (_root_.MiniKernel.substAt replacement cutoff motive) (_root_.MiniKernel.substAt replacement cutoff proof)
            (_root_.MiniKernel.substAt replacement cutoff value) (_root_.MiniKernel.substAt replacement cutoff equation))
          (by intro a b h; exact .eqRecLeft h)
      have h3 := (ihm cutoff).map (fun m => .eqRec (_root_.MiniKernel.substAt replacement' cutoff type)
            (_root_.MiniKernel.substAt replacement' cutoff left) m (_root_.MiniKernel.substAt replacement cutoff proof)
            (_root_.MiniKernel.substAt replacement cutoff value) (_root_.MiniKernel.substAt replacement cutoff equation))
          (by intro a b h; exact .eqRecMotive h)
      have h4 := (ihp cutoff).map (fun p => .eqRec (_root_.MiniKernel.substAt replacement' cutoff type)
            (_root_.MiniKernel.substAt replacement' cutoff left) (_root_.MiniKernel.substAt replacement' cutoff motive) p
            (_root_.MiniKernel.substAt replacement cutoff value) (_root_.MiniKernel.substAt replacement cutoff equation))
          (by intro a b h; exact .eqRecProof h)
      have h5 := (ihv cutoff).map (fun v => .eqRec (_root_.MiniKernel.substAt replacement' cutoff type)
            (_root_.MiniKernel.substAt replacement' cutoff left) (_root_.MiniKernel.substAt replacement' cutoff motive)
            (_root_.MiniKernel.substAt replacement' cutoff proof) v (_root_.MiniKernel.substAt replacement cutoff equation))
          (by intro a b h; exact .eqRecValue h)
      have h6 := (ihe cutoff).map (fun e => .eqRec (_root_.MiniKernel.substAt replacement' cutoff type)
            (_root_.MiniKernel.substAt replacement' cutoff left) (_root_.MiniKernel.substAt replacement' cutoff motive)
            (_root_.MiniKernel.substAt replacement' cutoff proof) (_root_.MiniKernel.substAt replacement' cutoff value) e)
          (by intro a b h; exact .eqRecEquation h)
      exact (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6)
  | emptyRec motive proof ihm ihp =>
      simp only [_root_.MiniKernel.substAt]
      exact ((ihm cutoff).map (fun m => .emptyRec m (_root_.MiniKernel.substAt replacement cutoff proof))
          (by intro a b h; exact .emptyRecMotive h)).trans
        ((ihp cutoff).map (fun p => .emptyRec (_root_.MiniKernel.substAt replacement' cutoff motive) p)
          (by intro a b h; exact .emptyRecProof h))
  | unitRec motive proof value ihm ihp ihv =>
      simp only [_root_.MiniKernel.substAt]
      exact (((ihm cutoff).map (fun m => .unitRec m (_root_.MiniKernel.substAt replacement cutoff proof)
            (_root_.MiniKernel.substAt replacement cutoff value))
          (by intro a b h; exact .unitRecMotive h)).trans
        ((ihp cutoff).map (fun p => .unitRec (_root_.MiniKernel.substAt replacement' cutoff motive) p
            (_root_.MiniKernel.substAt replacement cutoff value))
          (by intro a b h; exact .unitRecProof h))).trans
        ((ihv cutoff).map (fun u => .unitRec (_root_.MiniKernel.substAt replacement' cutoff motive)
            (_root_.MiniKernel.substAt replacement' cutoff proof) u)
          (by intro a b h; exact .unitRecValue h))
  | pair type first second iht ihf ihs =>
      simp only [_root_.MiniKernel.substAt]
      exact (((iht cutoff).map (fun t => .pair t (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement cutoff second))
          (by intro a b h; exact .pairType h)).trans
        ((ihf cutoff).map (fun a => .pair (_root_.MiniKernel.substAt replacement' cutoff type) a
            (_root_.MiniKernel.substAt replacement cutoff second))
          (by intro a b h; exact .pairFirst h))).trans
        ((ihs cutoff).map (fun b => .pair (_root_.MiniKernel.substAt replacement' cutoff type)
            (_root_.MiniKernel.substAt replacement' cutoff first) b)
          (by intro a b h; exact .pairSecond h))
  | fst pair ih =>
      simpa only [_root_.MiniKernel.substAt] using
        (ih cutoff).map _root_.MiniKernel.Term.fst (by intro a b h; exact .fst h)
  | snd pair ih =>
      simpa only [_root_.MiniKernel.substAt] using
        (ih cutoff).map _root_.MiniKernel.Term.snd (by intro a b h; exact .snd h)
  | sum left right ihl ihr =>
      simp only [_root_.MiniKernel.substAt]
      exact ((ihl cutoff).map (fun a => .sum a (_root_.MiniKernel.substAt replacement cutoff right))
          (by intro a b h; exact .sumLeft h)).trans
        ((ihr cutoff).map (fun b => .sum (_root_.MiniKernel.substAt replacement' cutoff left) b)
          (by intro a b h; exact .sumRight h))
  | inl type value iht ihv =>
      simp only [_root_.MiniKernel.substAt]
      exact ((iht cutoff).map (fun t => .inl t (_root_.MiniKernel.substAt replacement cutoff value))
          (by intro a b h; exact .inlType h)).trans
        ((ihv cutoff).map (fun v => .inl (_root_.MiniKernel.substAt replacement' cutoff type) v)
          (by intro a b h; exact .inlValue h))
  | inr type value iht ihv =>
      simp only [_root_.MiniKernel.substAt]
      exact ((iht cutoff).map (fun t => .inr t (_root_.MiniKernel.substAt replacement cutoff value))
          (by intro a b h; exact .inrType h)).trans
        ((ihv cutoff).map (fun v => .inr (_root_.MiniKernel.substAt replacement' cutoff type) v)
          (by intro a b h; exact .inrValue h))
  | sumRec motive left right target ihm ihl ihr iht =>
      simp only [_root_.MiniKernel.substAt]
      exact ((((ihm cutoff).map (fun m => .sumRec m (_root_.MiniKernel.substAt replacement cutoff left)
            (_root_.MiniKernel.substAt replacement cutoff right) (_root_.MiniKernel.substAt replacement cutoff target))
          (by intro a b h; exact .sumRecMotive h)).trans
        ((ihl cutoff).map (fun l => .sumRec (_root_.MiniKernel.substAt replacement' cutoff motive) l
            (_root_.MiniKernel.substAt replacement cutoff right) (_root_.MiniKernel.substAt replacement cutoff target))
          (by intro a b h; exact .sumRecLeft h))).trans
        ((ihr cutoff).map (fun r => .sumRec (_root_.MiniKernel.substAt replacement' cutoff motive)
            (_root_.MiniKernel.substAt replacement' cutoff left) r (_root_.MiniKernel.substAt replacement cutoff target))
          (by intro a b h; exact .sumRecRight h))).trans
        ((iht cutoff).map (fun t => .sumRec (_root_.MiniKernel.substAt replacement' cutoff motive)
            (_root_.MiniKernel.substAt replacement' cutoff left) (_root_.MiniKernel.substAt replacement' cutoff right) t)
          (by intro a b h; exact .sumRecTarget h))

/-- Replay parallel let congruence after simulating each field path. -/
theorem BetaParallel.letE_congr_toMultiStepCompatible
    {type type' value value' body body' : CoreTerm}
    (htype : MultiStep CompatibleStep type type')
    (hvalue : MultiStep CompatibleStep value value')
    (hbody : MultiStep CompatibleStep body body') :
    MultiStep CompatibleStep (.letE type value body) (.letE type' value' body') := by
  have htype' := MultiStep.map (fun x => _root_.MiniKernel.Term.letE x value body)
    (fun hstep => CompatibleStep.letType hstep) htype
  have hvalue' := MultiStep.map (fun x => _root_.MiniKernel.Term.letE type' x body)
    (fun hstep => CompatibleStep.letValue hstep) hvalue
  have hbody' := MultiStep.map (fun x => _root_.MiniKernel.Term.letE type' value' x)
    (fun hstep => CompatibleStep.letBody hstep) hbody
  exact htype'.trans (hvalue'.trans hbody')

/-- Replay parallel zeta contraction after reducing the value and body in the
let context. -/
theorem BetaParallel.zeta_toMultiStepCompatible
    {type value value' body body' : CoreTerm}
    (hvalue : MultiStep CompatibleStep value value')
    (hbody : MultiStep CompatibleStep body body') :
    MultiStep CompatibleStep (.letE type value body)
      (_root_.MiniKernel.substTop value' body') := by
  have hvalueField := MultiStep.map
    (fun x => _root_.MiniKernel.Term.letE type x body)
    (fun hstep => CompatibleStep.letValue hstep) hvalue
  have hbodyField := MultiStep.map
    (fun x => _root_.MiniKernel.Term.letE type value' x)
    (fun hstep => CompatibleStep.letBody hstep) hbody
  exact hvalueField.trans (hbodyField.trans
    (.tail (.head (.letE type value' body')) (.refl _)))

/-- Every full-syntax parallel reduction is replayable as a finite sequence
of compatible computation steps. Computation constructors use their
specialized replay lemmas; all remaining cases are constructor congruence. -/
theorem BetaParallel.toMultiStepCompatible {source target : CoreTerm}
    (h : BetaParallel source target) :
    MultiStep CompatibleStep source target := by
  induction h with
  | refl term => exact .refl term
  | natLitZero => exact .tail .natLitZero (.refl _)
  | natLitSucc number hnumber ih =>
      exact (MultiStep.tail (CompatibleStep.natLitSucc number)
          (MultiStep.refl _)).trans
        (MultiStep.map (fun x => _root_.MiniKernel.Term.succ x)
          (fun hstep => CompatibleStep.succ hstep) ih)
  | app hfn harg ihfn iharg =>
      exact BetaParallel.app_congr_toMultiStepCompatible ihfn iharg
  | lam hdomain hbody ihdomain ihbody =>
      exact BetaParallel.lam_congr_toMultiStepCompatible ihdomain ihbody
  | beta hbody harg ihbody iharg =>
      exact BetaParallel.beta_toMultiStepCompatible ihbody iharg
  | eq htype hleft hright ihtype ihleft ihright =>
      exact BetaParallel.eq_congr_toMultiStepCompatible ihtype ihleft ihright
  | sigma hdomain hcodomain ihdomain ihcodomain =>
      exact BetaParallel.sigma_congr_toMultiStepCompatible ihdomain ihcodomain
  | sigmaRec hs hm hb ht ihs ihm ihb iht =>
      exact MultiStep.sigmaRec_congr ihs ihm ihb iht
  | sigmaRecPair hs hm hb hp ha hx ihs ihm ihb ihp iha ihx =>
      exact BetaParallel.sigmaRecPair_toMultiStepCompatible ihb iha ihx
  | pair htype hfirst hsecond ihtype ihfirst ihsecond =>
      exact BetaParallel.pair_congr_toMultiStepCompatible ihtype ihfirst ihsecond
  | sum hleft hright ihleft ihright =>
      exact BetaParallel.sum_congr_toMultiStepCompatible ihleft ihright
  | pi hdomain hcodomain ihdomain ihcodomain =>
      exact BetaParallel.pi_congr_toMultiStepCompatible ihdomain ihcodomain
  | letE htype hvalue hbody ihtype ihvalue ihbody =>
      exact BetaParallel.letE_congr_toMultiStepCompatible ihtype ihvalue ihbody
  | zeta htype hvalue hbody ihtype ihvalue ihbody =>
      exact BetaParallel.zeta_toMultiStepCompatible ihvalue ihbody
  | natRecZero hmotive hbase hstep ihmotive ihbase ihstep =>
      exact BetaParallel.natRecZero_toMultiStepCompatible ihbase
  | natRecSucc hmotive hbase hstep hnumber hrecursive
      ihmotive ihbase ihstep ihnumber ihrecursive =>
      exact BetaParallel.natRecSucc_toMultiStepCompatible
        ihstep ihnumber ihrecursive
  | natRecNumeralZero hmotive hbase hstep ihmotive ihbase ihstep =>
      exact BetaParallel.natRecNumeralZero_toMultiStepCompatible ihbase
  | natRecNumeralSucc number hmotive hbase hstep hnumber hrecursive
      ihmotive ihbase ihstep ihnumber ihrecursive =>
      exact BetaParallel.natRecNumeralSucc_toMultiStepCompatible
        ihstep ihnumber ihrecursive
  | natRec hmotive hbase hstep htarget ihmotive ihbase ihstep ihtarget =>
      exact BetaParallel.natRec_congr_toMultiStepCompatible
        ihmotive ihbase ihstep ihtarget
  | succ hnumber ihnumber =>
      exact BetaParallel.succ_congr_toMultiStepCompatible ihnumber
  | reflTerm htype hvalue ihtype ihvalue =>
      exact BetaParallel.refl_congr_toMultiStepCompatible ihtype ihvalue
  | eqRec htype hleft hmotive hproof hvalue hequation
      ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      exact BetaParallel.eqRec_congr_toMultiStepCompatible
        ihtype ihleft ihmotive ihproof ihvalue ihequation
  | eqRecRefl htype hleft hmotive hproof hvalue heqType heqValue
      ihtype ihleft ihmotive ihproof ihvalue iheqType iheqValue =>
      exact BetaParallel.eqRecRefl_toMultiStepCompatible ihproof
  | emptyRec hmotive hproof ihmotive ihproof =>
      exact BetaParallel.emptyRec_congr_toMultiStepCompatible ihmotive ihproof
  | unitRec hmotive hproof hvalue ihmotive ihproof ihvalue =>
      exact BetaParallel.unitRec_congr_toMultiStepCompatible
        ihmotive ihproof ihvalue
  | unitRecStar hmotive hproof ihmotive ihproof =>
      exact BetaParallel.unitRecStar_toMultiStepCompatible ihproof
  | fstPair htype hfirst hsecond ihtype ihfirst ihsecond =>
      exact BetaParallel.fstPair_toMultiStepCompatible ihfirst
  | fst hpair ihpair => exact BetaParallel.fst_congr_toMultiStepCompatible ihpair
  | sndPair htype hfirst hsecond ihtype ihfirst ihsecond =>
      exact BetaParallel.sndPair_toMultiStepCompatible ihsecond
  | snd hpair ihpair => exact BetaParallel.snd_congr_toMultiStepCompatible ihpair
  | inl htype hvalue ihtype ihvalue =>
      exact BetaParallel.inl_congr_toMultiStepCompatible ihtype ihvalue
  | inr htype hvalue ihtype ihvalue =>
      exact BetaParallel.inr_congr_toMultiStepCompatible ihtype ihvalue
  | sumRec hmotive hleft hright htarget ihmotive ihleft ihright ihtarget =>
      exact BetaParallel.sumRec_congr_toMultiStepCompatible
        ihmotive ihleft ihright ihtarget
  | sumRecInl hmotive hleft hright htype hvalue
      ihmotive ihleft ihright ihtype ihvalue =>
      exact BetaParallel.sumRecInl_toMultiStepCompatible ihleft ihvalue
  | sumRecInr hmotive hleft hright htype hvalue
      ihmotive ihleft ihright ihtype ihvalue =>
      exact BetaParallel.sumRecInr_toMultiStepCompatible ihright ihvalue

/-- The complete-development diamond for parallel reduction transfers to
the full compatible computation relation through both finite simulations. -/
theorem CompatibleStep.multiStep_confluent {source left right : CoreTerm}
    (hleft : MultiStep CompatibleStep source left)
    (hright : MultiStep CompatibleStep source right) :
    ∃ common, MultiStep CompatibleStep left common ∧
      MultiStep CompatibleStep right common :=
  @MultiStep.confluent_of_simulations CompatibleStep BetaParallel
    (fun {left right} hstep =>
      .tail (CompatibleStep.toBetaParallel hstep) (.refl _))
    (fun {left right} hstep => BetaParallel.toMultiStepCompatible hstep)
    BetaParallel.diamond source left right hleft hright

theorem CompatibleStep.app_lambda_argument_peak
    {domain body arg arg' : CoreTerm} (harg : CompatibleStep arg arg') :
    ∃ common,
      CompatibleStep (.app (.lam domain body) arg)
        (_root_.MiniKernel.substTop arg body) ∧
      CompatibleStep (.app (.lam domain body) arg)
        (.app (.lam domain body) arg') ∧
      MultiStep CompatibleStep (_root_.MiniKernel.substTop arg body) common ∧
      MultiStep CompatibleStep (.app (.lam domain body) arg') common := by
  refine ⟨_root_.MiniKernel.substTop arg' body,
    .head (.beta domain body arg), .appArgument harg, ?_,
    .tail (.head (.beta domain body arg')) (.refl _)⟩
  have hreplacement : MultiStep CompatibleStep arg arg' := .tail harg (.refl _)
  have hsub := MultiStep.substAt_replacement hreplacement 0 (term := body)
  simpa [_root_.MiniKernel.substTop] using hsub

theorem CompatibleStep.app_lambda_locally_joinable
    {domain body arg : CoreTerm}
    (hdomain : LocallyJoinableAt domain) (hbody : LocallyJoinableAt body)
    (harg : LocallyJoinableAt arg) :
    LocallyJoinableAt (.app (.lam domain body) arg) := by
  intro left right hleft hright
  rcases CompatibleStep.app_lambda_components hleft with
    ⟨domain₁, hleftEq, hdomain₁⟩ | ⟨body₁, hleftEq, hbody₁⟩ |
    ⟨arg₁, hleftEq, harg₁⟩ | hleftRoot
  · subst left
    rcases CompatibleStep.app_lambda_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨body₂, hrightEq, hbody₂⟩ |
      ⟨arg₂, hrightEq, harg₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hdomain hdomain₁ hdomain₂
      refine ⟨.app (.lam common body) arg, ?_, ?_⟩
      · exact MultiStep.map (fun d => .app (.lam d body) arg)
          (by intro a b h; exact CompatibleStep.appFunction (.lamDomain h)) hpath₁
      · exact MultiStep.map (fun d => .app (.lam d body) arg)
          (by intro a b h; exact CompatibleStep.appFunction (.lamDomain h)) hpath₂
    · subst right
      exact ⟨.app (.lam domain₁ body₂) arg,
        .tail (.appFunction (.lamBody hbody₂)) (.refl _),
        .tail (.appFunction (.lamDomain hdomain₁)) (.refl _)⟩
    · subst right
      exact ⟨.app (.lam domain₁ body) arg₂,
        .tail (.appArgument harg₂) (.refl _),
        .tail (.appFunction (.lamDomain hdomain₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.app_lambda_domain_peak hdomain₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.app_lambda_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨body₂, hrightEq, hbody₂⟩ |
      ⟨arg₂, hrightEq, harg₂⟩ | hrightRoot
    · subst right
      exact ⟨.app (.lam domain₂ body₁) arg,
        .tail (.appFunction (.lamDomain hdomain₂)) (.refl _),
        .tail (.appFunction (.lamBody hbody₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hbody hbody₁ hbody₂
      refine ⟨.app (.lam domain common) arg, ?_, ?_⟩
      · exact MultiStep.map (fun b => .app (.lam domain b) arg)
          (by intro a b h; exact CompatibleStep.appFunction (.lamBody h)) hpath₁
      · exact MultiStep.map (fun b => .app (.lam domain b) arg)
          (by intro a b h; exact CompatibleStep.appFunction (.lamBody h)) hpath₂
    · subst right
      exact ⟨.app (.lam domain body₁) arg₂,
        .tail (.appArgument harg₂) (.refl _),
        .tail (.appFunction (.lamBody hbody₁)) (.refl _)⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.app_lambda_function_peak hbody₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.app_lambda_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨body₂, hrightEq, hbody₂⟩ |
      ⟨arg₂, hrightEq, harg₂⟩ | hrightRoot
    · subst right
      exact ⟨.app (.lam domain₂ body) arg₁,
        .tail (.appFunction (.lamDomain hdomain₂)) (.refl _),
        .tail (.appArgument harg₁) (.refl _)⟩
    · subst right
      exact ⟨.app (.lam domain body₂) arg₁,
        .tail (.appFunction (.lamBody hbody₂)) (.refl _),
        .tail (.appArgument harg₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := harg harg₁ harg₂
      refine ⟨.app (.lam domain body) common, ?_, ?_⟩
      · exact MultiStep.map (fun a => .app (.lam domain body) a)
          (by intro a b h; exact CompatibleStep.appArgument h) hpath₁
      · exact MultiStep.map (fun a => .app (.lam domain body) a)
          (by intro a b h; exact CompatibleStep.appArgument h) hpath₂
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.app_lambda_argument_peak harg₁
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.app_lambda_components hright with
      ⟨domain₂, hrightEq, hdomain₂⟩ | ⟨body₂, hrightEq, hbody₂⟩ |
      ⟨arg₂, hrightEq, harg₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.app_lambda_domain_peak hdomain₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.app_lambda_function_peak hbody₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.app_lambda_argument_peak harg₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      exact ⟨_root_.MiniKernel.substTop arg body, .refl _, .refl _⟩

theorem CompatibleStep.app_locally_joinable
    {fn arg : CoreTerm}
    (harg : LocallyJoinableAt arg) (hfn : LocallyJoinableAt fn)
    (hfnShape :
      (∀ domain body, fn ≠ .lam domain body) ∨
        ∃ domain body, fn = .lam domain body ∧
          LocallyJoinableAt domain ∧ LocallyJoinableAt body) :
    LocallyJoinableAt (.app fn arg) := by
  rcases hfnShape with hnoLambda | ⟨domain, body, hfnEq, hdomain, hbody⟩
  · exact CompatibleStep.app_locally_joinable_of_no_lambda hnoLambda hfn harg
  · subst fn
    exact CompatibleStep.app_lambda_locally_joinable hdomain hbody harg

theorem CompatibleStep.let_type_peak
    {type type' value body : CoreTerm} (htype : CompatibleStep type type') :
    ∃ common,
      CompatibleStep (.letE type value body) (_root_.MiniKernel.substTop value body) ∧
      CompatibleStep (.letE type value body) (.letE type' value body) ∧
      MultiStep CompatibleStep (_root_.MiniKernel.substTop value body) common ∧
      MultiStep CompatibleStep (.letE type' value body) common := by
  exact ⟨_root_.MiniKernel.substTop value body, .head (.letE type value body),
    .letType htype, .refl _,
    .tail (.head (.letE type' value body)) (.refl _)⟩

theorem CompatibleStep.let_value_peak
    {type value value' body : CoreTerm} (hvalue : CompatibleStep value value') :
    ∃ common,
      CompatibleStep (.letE type value body) (_root_.MiniKernel.substTop value body) ∧
      CompatibleStep (.letE type value body) (.letE type value' body) ∧
      MultiStep CompatibleStep (_root_.MiniKernel.substTop value body) common ∧
      MultiStep CompatibleStep (.letE type value' body) common := by
  refine ⟨_root_.MiniKernel.substTop value' body, .head (.letE type value body),
    .letValue hvalue, ?_, .tail (.head (.letE type value' body)) (.refl _)⟩
  have hreplacement : MultiStep CompatibleStep value value' := .tail hvalue (.refl _)
  have hsub := MultiStep.substAt_replacement hreplacement 0 (term := body)
  simpa [_root_.MiniKernel.substTop] using hsub

theorem CompatibleStep.let_body_peak
    {type value body body' : CoreTerm} (hbody : CompatibleStep body body') :
    ∃ common,
      CompatibleStep (.letE type value body) (_root_.MiniKernel.substTop value body) ∧
      CompatibleStep (.letE type value body) (.letE type value body') ∧
      MultiStep CompatibleStep (_root_.MiniKernel.substTop value body) common ∧
      MultiStep CompatibleStep (.letE type value body') common := by
  refine ⟨_root_.MiniKernel.substTop value body', .head (.letE type value body),
    .letBody hbody, ?_, .tail (.head (.letE type value body')) (.refl _)⟩
  have hsub : CompatibleStep (_root_.MiniKernel.substTop value body)
      (_root_.MiniKernel.substTop value body') := by
    simpa only [_root_.MiniKernel.substTop] using hbody.substAt (replacement := value) 0
  exact .tail hsub (.refl _)

theorem CompatibleStep.let_locally_joinable
    {type value body : CoreTerm}
    (htype : LocallyJoinableAt type) (hvalue : LocallyJoinableAt value)
    (hbody : LocallyJoinableAt body) :
    LocallyJoinableAt (.letE type value body) := by
  intro left right hleft hright
  rcases CompatibleStep.let_components hleft with
    ⟨type₁, hleftEq, htype₁⟩ | ⟨value₁, hleftEq, hvalue₁⟩ |
    ⟨body₁, hleftEq, hbody₁⟩ | hleftRoot
  · subst left
    rcases CompatibleStep.let_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨value₂, hrightEq, hvalue₂⟩ |
      ⟨body₂, hrightEq, hbody₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := htype htype₁ htype₂
      refine ⟨.letE common value body, ?_, ?_⟩
      · exact MultiStep.map (fun t => .letE t value body)
          (by intro a b h; exact CompatibleStep.letType h) hpath₁
      · exact MultiStep.map (fun t => .letE t value body)
          (by intro a b h; exact CompatibleStep.letType h) hpath₂
    · subst right
      exact ⟨.letE type₁ value₂ body,
        .tail (.letValue hvalue₂) (.refl _),
        .tail (.letType htype₁) (.refl _)⟩
    · subst right
      exact ⟨.letE type₁ value body₂,
        .tail (.letBody hbody₂) (.refl _),
        .tail (.letType htype₁) (.refl _)⟩
    · obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.let_type_peak htype₁
      subst right
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.let_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨value₂, hrightEq, hvalue₂⟩ |
      ⟨body₂, hrightEq, hbody₂⟩ | hrightRoot
    · subst right
      exact ⟨.letE type₂ value₁ body,
        .tail (.letType htype₂) (.refl _),
        .tail (.letValue hvalue₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hvalue hvalue₁ hvalue₂
      refine ⟨.letE type common body, ?_, ?_⟩
      · exact MultiStep.map (fun v => .letE type v body)
          (by intro a b h; exact CompatibleStep.letValue h) hpath₁
      · exact MultiStep.map (fun v => .letE type v body)
          (by intro a b h; exact CompatibleStep.letValue h) hpath₂
    · subst right
      exact ⟨.letE type value₁ body₂,
        .tail (.letBody hbody₂) (.refl _),
        .tail (.letValue hvalue₁) (.refl _)⟩
    · obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.let_value_peak hvalue₁
      subst right
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.let_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨value₂, hrightEq, hvalue₂⟩ |
      ⟨body₂, hrightEq, hbody₂⟩ | hrightRoot
    · subst right
      exact ⟨.letE type₂ value body₁,
        .tail (.letType htype₂) (.refl _),
        .tail (.letBody hbody₁) (.refl _)⟩
    · subst right
      exact ⟨.letE type value₂ body₁,
        .tail (.letValue hvalue₂) (.refl _),
        .tail (.letBody hbody₁) (.refl _)⟩
    · subst right
      obtain ⟨common, hpath₁, hpath₂⟩ := hbody hbody₁ hbody₂
      refine ⟨.letE type value common, ?_, ?_⟩
      · exact MultiStep.map (fun b => .letE type value b)
          (by intro a b h; exact CompatibleStep.letBody h) hpath₁
      · exact MultiStep.map (fun b => .letE type value b)
          (by intro a b h; exact CompatibleStep.letBody h) hpath₂
    · obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.let_body_peak hbody₁
      subst right
      exact ⟨common, hcontextPath, hrootPath⟩
  · subst left
    rcases CompatibleStep.let_components hright with
      ⟨type₂, hrightEq, htype₂⟩ | ⟨value₂, hrightEq, hvalue₂⟩ |
      ⟨body₂, hrightEq, hbody₂⟩ | hrightRoot
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.let_type_peak htype₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.let_value_peak hvalue₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      obtain ⟨common, _, _, hrootPath, hcontextPath⟩ :=
        CompatibleStep.let_body_peak hbody₂
      exact ⟨common, hrootPath, hcontextPath⟩
    · subst right
      exact ⟨_root_.MiniKernel.substTop value body, .refl _, .refl _⟩

inductive CompatibleConv : CoreTerm → CoreTerm → Prop where
  | refl (term : CoreTerm) : CompatibleConv term term
  | step {left right : CoreTerm} : CompatibleStep left right → CompatibleConv left right
  | symm {left right : CoreTerm} : CompatibleConv left right → CompatibleConv right left
  | trans {left middle right : CoreTerm} :
      CompatibleConv left middle → CompatibleConv middle right → CompatibleConv left right

theorem CompatibleConv.joins_when_confluent {left right : CoreTerm}
    (h : CompatibleConv left right)
    (hconfluent : ∀ {source first second : CoreTerm},
      MultiStep CompatibleStep source first →
      MultiStep CompatibleStep source second →
      ∃ common, MultiStep CompatibleStep first common ∧
        MultiStep CompatibleStep second common) :
    ∃ common, MultiStep CompatibleStep left common ∧
      MultiStep CompatibleStep right common := by
  induction h generalizing hconfluent with
  | refl term => exact ⟨term, .refl _, .refl _⟩
  | step hstep => exact ⟨_, .tail hstep (.refl _), .refl _⟩
  | symm h ih =>
      obtain ⟨common, hleft, hright⟩ := ih hconfluent
      exact ⟨common, hright, hleft⟩
  | trans hleft hright ihleft ihright =>
      obtain ⟨leftCommon, hleftPath, hmiddleLeft⟩ := ihleft hconfluent
      obtain ⟨rightCommon, hmiddleRight, hrightPath⟩ := ihright hconfluent
      obtain ⟨common, hleftJoin, hrightJoin⟩ :=
        hconfluent hmiddleLeft hmiddleRight
      exact ⟨common, hleftPath.trans hleftJoin, hrightPath.trans hrightJoin⟩

theorem CompatibleConv.map {left right : CoreTerm} (context : CoreTerm → CoreTerm)
    (hcontext : ∀ {a b}, CompatibleStep a b → CompatibleStep (context a) (context b))
    (h : CompatibleConv left right) : CompatibleConv (context left) (context right) := by
  induction h with
  | refl => exact .refl _
  | step h => exact .step (hcontext h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem CompatibleConv.toConv {left right : CoreTerm} (h : CompatibleConv left right) :
    Conv left right := by
  induction h with
  | refl => exact Conv.refl _
  | step h => exact h.toConv
  | symm _ ih => exact Conv.symm ih
  | trans _ _ ih₁ ih₂ => exact Conv.trans ih₁ ih₂

theorem MultiStep.toCompatibleConv {left right : CoreTerm}
    (h : MultiStep CompatibleStep left right) : CompatibleConv left right := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .trans (.step hstep) ih

/- If two Pi terms have a common forward reduct, their corresponding
   components are definitionally convertible. Thus confluence is sufficient
   to turn the directed Pi-component theorem into Pi injectivity for Conv. -/
theorem CompatibleConv.pi_components_of_joinable
    {leftDomain leftCodomain rightDomain rightCodomain : CoreTerm}
    (hjoin : ∃ common,
      MultiStep CompatibleStep (.pi leftDomain leftCodomain) common ∧
      MultiStep CompatibleStep (.pi rightDomain rightCodomain) common) :
    CompatibleConv leftDomain rightDomain ∧
      CompatibleConv leftCodomain rightCodomain := by
  obtain ⟨common, hleft, hright⟩ := hjoin
  obtain ⟨leftDomain', leftCodomain', hcommonLeft, hleftDomain, hleftCodomain⟩ :=
    CompatibleSteps.pi_components hleft rfl
  obtain ⟨rightDomain', rightCodomain', hcommonRight, hrightDomain, hrightCodomain⟩ :=
    CompatibleSteps.pi_components hright rfl
  have hcomponents : _root_.MiniKernel.Term.pi leftDomain' leftCodomain' =
      .pi rightDomain' rightCodomain' := hcommonLeft.symm.trans hcommonRight
  injection hcomponents with hdomainEq hcodomainEq
  subst rightDomain'
  subst rightCodomain'
  exact ⟨hleftDomain.toCompatibleConv.trans hrightDomain.toCompatibleConv.symm,
    hleftCodomain.toCompatibleConv.trans hrightCodomain.toCompatibleConv.symm⟩

theorem CompatibleConv.sigma_components_of_joinable
    {leftDomain leftCodomain rightDomain rightCodomain : CoreTerm}
    (hjoin : ∃ common,
      MultiStep CompatibleStep (.sigma leftDomain leftCodomain) common ∧
      MultiStep CompatibleStep (.sigma rightDomain rightCodomain) common) :
    CompatibleConv leftDomain rightDomain ∧
      CompatibleConv leftCodomain rightCodomain := by
  obtain ⟨common, hleft, hright⟩ := hjoin
  obtain ⟨leftDomain', leftCodomain', hcommonLeft, hleftDomain, hleftCodomain⟩ :=
    CompatibleSteps.sigma_components hleft rfl
  obtain ⟨rightDomain', rightCodomain', hcommonRight, hrightDomain, hrightCodomain⟩ :=
    CompatibleSteps.sigma_components hright rfl
  have hcomponents : _root_.MiniKernel.Term.sigma leftDomain' leftCodomain' =
      .sigma rightDomain' rightCodomain' := hcommonLeft.symm.trans hcommonRight
  injection hcomponents with hdomainEq hcodomainEq
  subst rightDomain'
  subst rightCodomain'
  exact ⟨hleftDomain.toCompatibleConv.trans hrightDomain.toCompatibleConv.symm,
    hleftCodomain.toCompatibleConv.trans hrightCodomain.toCompatibleConv.symm⟩

theorem CompatibleConv.eq_components_of_joinable
    {leftType leftLeft leftRight rightType rightLeft rightRight : CoreTerm}
    (hjoin : ∃ common,
      MultiStep CompatibleStep (.eq leftType leftLeft leftRight) common ∧
      MultiStep CompatibleStep (.eq rightType rightLeft rightRight) common) :
    CompatibleConv leftType rightType ∧ CompatibleConv leftLeft rightLeft ∧
      CompatibleConv leftRight rightRight := by
  obtain ⟨common, hleft, hright⟩ := hjoin
  obtain ⟨leftType', leftLeft', leftRight', hcommonLeft,
      hleftType, hleftLeft, hleftRight⟩ := CompatibleSteps.eq_components hleft rfl
  obtain ⟨rightType', rightLeft', rightRight', hcommonRight,
      hrightType, hrightLeft, hrightRight⟩ := CompatibleSteps.eq_components hright rfl
  have hcomponents : _root_.MiniKernel.Term.eq leftType' leftLeft' leftRight' =
      .eq rightType' rightLeft' rightRight' := hcommonLeft.symm.trans hcommonRight
  injection hcomponents with htypeEq hleftEq hrightEq
  subst rightType'
  subst rightLeft'
  subst rightRight'
  exact ⟨hleftType.toCompatibleConv.trans hrightType.toCompatibleConv.symm,
    hleftLeft.toCompatibleConv.trans hrightLeft.toCompatibleConv.symm,
    hleftRight.toCompatibleConv.trans hrightRight.toCompatibleConv.symm⟩

theorem Conv.toCompatibleConv {left right : CoreTerm} (h : Conv left right) :
    CompatibleConv left right := by
  induction h with
  | refl term => exact .refl term
  | step h => exact .step (.head h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | @app fn fn' arg arg' hf ha ihf iha =>
      exact .trans
        (CompatibleConv.map (fun term => _root_.MiniKernel.Term.app term arg)
          (by intro a b h; exact .appFunction h) ihf)
        (CompatibleConv.map (fun term => _root_.MiniKernel.Term.app fn' term)
          (by intro a b h; exact .appArgument h) iha)
  | @lam domain domain' body body' hd hb ihd ihb =>
      exact .trans
        (CompatibleConv.map (fun term => _root_.MiniKernel.Term.lam term body)
          (by intro a b h; exact .lamDomain h) ihd)
        (CompatibleConv.map (fun term => _root_.MiniKernel.Term.lam domain' term)
          (by intro a b h; exact .lamBody h) ihb)
  | @pi domain domain' codomain codomain' hd hc ihd ihc =>
      exact .trans
        (CompatibleConv.map (fun term => _root_.MiniKernel.Term.pi term codomain)
          (by intro a b h; exact .piDomain h) ihd)
        (CompatibleConv.map (fun term => _root_.MiniKernel.Term.pi domain' term)
          (by intro a b h; exact .piCodomain h) ihc)
  | @letE type type' value value' body body' ht hv hb iht ihv ihb =>
      exact .trans
        (.trans
          (CompatibleConv.map (fun term => _root_.MiniKernel.Term.letE term value body)
            (by intro a b h; exact .letType h) iht)
          (CompatibleConv.map (fun term => _root_.MiniKernel.Term.letE type' term body)
            (by intro a b h; exact .letValue h) ihv))
        (CompatibleConv.map (fun term => _root_.MiniKernel.Term.letE type' value' term)
          (by intro a b h; exact .letBody h) ihb)
  | @sigma domain domain' codomain codomain' hd hc ihd ihc =>
      exact .trans
        (CompatibleConv.map (fun term => _root_.MiniKernel.Term.sigma term codomain)
          (by intro a b h; exact .sigmaDomain h) ihd)
        (CompatibleConv.map (fun term => _root_.MiniKernel.Term.sigma domain' term)
          (by intro a b h; exact .sigmaCodomain h) ihc)
  | @sigmaRec sigmaTy sigmaTy' motive motive' branch branch' target target'
      hs hm hb ht ihs ihm ihb iht =>
      exact .trans (.trans (.trans
        (CompatibleConv.map (fun x => _root_.MiniKernel.Term.sigmaRec x motive branch target)
          (by intro a b h; exact .sigmaRecSigmaTy h) ihs)
        (CompatibleConv.map (fun x => _root_.MiniKernel.Term.sigmaRec sigmaTy' x branch target)
          (by intro a b h; exact .sigmaRecMotive h) ihm))
        (CompatibleConv.map (fun x => _root_.MiniKernel.Term.sigmaRec sigmaTy' motive' x target)
          (by intro a b h; exact .sigmaRecBranch h) ihb))
        (CompatibleConv.map (fun x => _root_.MiniKernel.Term.sigmaRec sigmaTy' motive' branch' x)
          (by intro a b h; exact .sigmaRecTarget h) iht)
  | @succ number number' hn ihn =>
      exact CompatibleConv.map _root_.MiniKernel.Term.succ (by intro a b h; exact .succ h) ihn
  | @natRec motive motive' base base' step step' target target' hm hz hs ht ihm ihz ihs iht =>
      exact .trans (.trans (.trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.natRec t base step target)
          (by intro a b h; exact .natRecMotive h) ihm)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.natRec motive' t step target)
          (by intro a b h; exact .natRecBase h) ihz))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.natRec motive' base' t target)
          (by intro a b h; exact .natRecStep h) ihs))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.natRec motive' base' step' t)
          (by intro a b h; exact .natRecTarget h) iht)
  | @eq type type' left left' right right' ht hl hr iht ihl ihr =>
      exact .trans (.trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.eq t left right)
          (by intro a b h; exact .eqType h) iht)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.eq type' t right)
          (by intro a b h; exact .eqLeft h) ihl))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.eq type' left' t)
          (by intro a b h; exact .eqRight h) ihr)
  | @reflTerm type type' value value' ht hv iht ihv =>
      exact .trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.refl t value)
          (by intro a b h; exact .reflType h) iht)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.refl type' t)
          (by intro a b h; exact .reflValue h) ihv)
  | @eqRec type type' left left' motive motive' proof proof' value value' equation equation'
      ht hl hm hp hv he iht ihl ihm ihp ihv ihe =>
      exact .trans (.trans (.trans (.trans (.trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.eqRec t left motive proof value equation)
          (by intro a b h; exact .eqRecType h) iht)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.eqRec type' t motive proof value equation)
          (by intro a b h; exact .eqRecLeft h) ihl))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.eqRec type' left' t proof value equation)
          (by intro a b h; exact .eqRecMotive h) ihm))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.eqRec type' left' motive' t value equation)
          (by intro a b h; exact .eqRecProof h) ihp))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.eqRec type' left' motive' proof' t equation)
          (by intro a b h; exact .eqRecValue h) ihv))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.eqRec type' left' motive' proof' value' t)
          (by intro a b h; exact .eqRecEquation h) ihe)
  | @emptyRec motive motive' proof proof' hm hp ihm ihp =>
      exact .trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.emptyRec t proof)
          (by intro a b h; exact .emptyRecMotive h) ihm)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.emptyRec motive' t)
          (by intro a b h; exact .emptyRecProof h) ihp)
  | @unitRec motive motive' proof proof' value value' hm hp hv ihm ihp ihv =>
      exact .trans (.trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.unitRec t proof value)
          (by intro a b h; exact .unitRecMotive h) ihm)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.unitRec motive' t value)
          (by intro a b h; exact .unitRecProof h) ihp))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.unitRec motive' proof' t)
          (by intro a b h; exact .unitRecValue h) ihv)
  | @pair type type' first first' second second' ht hf hs iht ihf ihs =>
      exact .trans (.trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.pair t first second)
          (by intro a b h; exact .pairType h) iht)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.pair type' t second)
          (by intro a b h; exact .pairFirst h) ihf))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.pair type' first' t)
          (by intro a b h; exact .pairSecond h) ihs)
  | @fst pair pair' hp ihp =>
      exact CompatibleConv.map _root_.MiniKernel.Term.fst (by intro a b h; exact .fst h) ihp
  | @snd pair pair' hp ihp =>
      exact CompatibleConv.map _root_.MiniKernel.Term.snd (by intro a b h; exact .snd h) ihp
  | @sum left left' right right' hl hr ihl ihr =>
      exact .trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.sum t right)
          (by intro a b h; exact .sumLeft h) ihl)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.sum left' t)
          (by intro a b h; exact .sumRight h) ihr)
  | @inl type type' value value' ht hv iht ihv =>
      exact .trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.inl t value)
          (by intro a b h; exact .inlType h) iht)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.inl type' t)
          (by intro a b h; exact .inlValue h) ihv)
  | @inr type type' value value' ht hv iht ihv =>
      exact .trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.inr t value)
          (by intro a b h; exact .inrType h) iht)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.inr type' t)
          (by intro a b h; exact .inrValue h) ihv)
  | @sumRec motive motive' left left' right right' target target' hm hl hr ht ihm ihl ihr iht =>
      exact .trans (.trans (.trans
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.sumRec t left right target)
          (by intro a b h; exact .sumRecMotive h) ihm)
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.sumRec motive' t right target)
          (by intro a b h; exact .sumRecLeft h) ihl))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.sumRec motive' left' t target)
          (by intro a b h; exact .sumRecRight h) ihr))
        (CompatibleConv.map (fun t => _root_.MiniKernel.Term.sumRec motive' left' right' t)
          (by intro a b h; exact .sumRecTarget h) iht)
  | natLitZero => exact .step .natLitZero
  | natLitSucc number => exact .step (.natLitSucc number)

theorem Conv.iff_CompatibleConv {left right : CoreTerm} :
    Conv left right ↔ CompatibleConv left right :=
  ⟨Conv.toCompatibleConv, CompatibleConv.toConv⟩

theorem Conv.pi_components_of_confluence
    {leftDomain leftCodomain rightDomain rightCodomain : CoreTerm}
    (hconv : Conv (.pi leftDomain leftCodomain) (.pi rightDomain rightCodomain))
    (hconfluent : ∀ {source first second : CoreTerm},
      MultiStep CompatibleStep source first →
      MultiStep CompatibleStep source second →
      ∃ common, MultiStep CompatibleStep first common ∧
        MultiStep CompatibleStep second common) :
    Conv leftDomain rightDomain ∧ Conv leftCodomain rightCodomain := by
  obtain ⟨hdomain, hcodomain⟩ :=
    CompatibleConv.pi_components_of_joinable
      (hconv.toCompatibleConv.joins_when_confluent hconfluent)
  exact ⟨hdomain.toConv, hcodomain.toConv⟩

/-- Pi conversion is injective because compatible reduction is confluent. -/
theorem Conv.pi_components
    {leftDomain leftCodomain rightDomain rightCodomain : CoreTerm}
    (hconv : Conv (.pi leftDomain leftCodomain) (.pi rightDomain rightCodomain)) :
    Conv leftDomain rightDomain ∧ Conv leftCodomain rightCodomain :=
  Conv.pi_components_of_confluence hconv
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)

/-- Sigma conversion is injective because compatible reduction is confluent. -/
theorem Conv.sigma_components
    {leftDomain leftCodomain rightDomain rightCodomain : CoreTerm}
    (hconv : Conv (.sigma leftDomain leftCodomain) (.sigma rightDomain rightCodomain)) :
    Conv leftDomain rightDomain ∧ Conv leftCodomain rightCodomain := by
  obtain ⟨hdomain, hcodomain⟩ :=
    CompatibleConv.sigma_components_of_joinable
      (hconv.toCompatibleConv.joins_when_confluent
        (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright))
  exact ⟨hdomain.toConv, hcodomain.toConv⟩

theorem MultiStep.atomic_terminal {term target : CoreTerm}
    (h : MultiStep CompatibleStep term target)
    (hstop : ∀ next, ¬ CompatibleStep term next) : term = target := by
  induction h with
  | refl => rfl
  | tail hstep _ ih => exact False.elim (hstop _ hstep)

theorem CompatibleStep.sort_stuck {level : Nat} {target : CoreTerm} :
    ¬ CompatibleStep (.sort level) target := by
  intro h
  cases h with
  | head hhead => cases hhead

theorem CompatibleStep.natTy_stuck {target : CoreTerm} :
    ¬ CompatibleStep .natTy target := by
  intro h
  cases h with
  | head hhead => cases hhead

theorem CompatibleStep.unit_stuck {target : CoreTerm} :
    ¬ CompatibleStep .unit target := by
  intro h
  cases h with
  | head hhead => cases hhead

theorem CompatibleStep.empty_stuck {target : CoreTerm} :
    ¬ CompatibleStep .empty target := by
  intro h
  cases h with
  | head hhead => cases hhead

theorem Conv.sort_not_sigma {level : Nat} {domain codomain : CoreTerm}
    (h : Conv (.sort level) (.sigma domain codomain)) : False := by
  obtain ⟨common, hsort, hsigma⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hsort' := hsort.atomic_terminal (fun _ => CompatibleStep.sort_stuck)
  obtain ⟨domain', codomain', hsigma', _, _⟩ :=
    CompatibleSteps.sigma_components hsigma rfl
  subst common
  cases hsigma'

theorem Conv.pi_not_sigma {left right domain codomain : CoreTerm}
    (h : Conv (.pi left right) (.sigma domain codomain)) : False := by
  obtain ⟨common, hpi, hsigma⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨left', right', hpi', _, _⟩ := CompatibleSteps.pi_components hpi rfl
  obtain ⟨domain', codomain', hsigma', _, _⟩ :=
    CompatibleSteps.sigma_components hsigma rfl
  rw [hpi'] at hsigma'
  cases hsigma'

theorem Conv.sigma_not_pi {domain codomain left right : CoreTerm}
    (h : Conv (.sigma domain codomain) (.pi left right)) : False :=
  Conv.pi_not_sigma h.symm

theorem Conv.natTy_not_sigma {domain codomain : CoreTerm}
    (h : Conv .natTy (.sigma domain codomain)) : False := by
  obtain ⟨common, hnat, hsigma⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hnat' := hnat.atomic_terminal (fun _ => CompatibleStep.natTy_stuck)
  obtain ⟨domain', codomain', hsigma', _, _⟩ :=
    CompatibleSteps.sigma_components hsigma rfl
  subst common
  cases hsigma'

theorem Conv.sigma_not_natTy {domain codomain : CoreTerm}
    (h : Conv (.sigma domain codomain) .natTy) : False :=
  Conv.natTy_not_sigma h.symm

theorem Conv.unit_not_sigma {domain codomain : CoreTerm}
    (h : Conv .unit (.sigma domain codomain)) : False := by
  obtain ⟨common, hunit, hsigma⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hunit' := hunit.atomic_terminal (fun _ => CompatibleStep.unit_stuck)
  obtain ⟨domain', codomain', hsigma', _, _⟩ :=
    CompatibleSteps.sigma_components hsigma rfl
  subst common
  cases hsigma'

theorem Conv.sigma_not_unit {domain codomain : CoreTerm}
    (h : Conv (.sigma domain codomain) .unit) : False :=
  Conv.unit_not_sigma h.symm

theorem Conv.empty_not_sigma {domain codomain : CoreTerm}
    (h : Conv .empty (.sigma domain codomain)) : False := by
  obtain ⟨common, hempty, hsigma⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hempty' := hempty.atomic_terminal (fun _ => CompatibleStep.empty_stuck)
  obtain ⟨domain', codomain', hsigma', _, _⟩ :=
    CompatibleSteps.sigma_components hsigma rfl
  subst common
  cases hsigma'

theorem Conv.sigma_not_empty {domain codomain : CoreTerm}
    (h : Conv (.sigma domain codomain) .empty) : False :=
  Conv.empty_not_sigma h.symm

theorem Conv.unitType_not_sigma {domain codomain : CoreTerm}
    (h : Conv .unit (.sigma domain codomain)) : False := by
  obtain ⟨common, hunit, hsigma⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hunit' := hunit.atomic_terminal (fun _ => CompatibleStep.unit_stuck)
  obtain ⟨domain', codomain', hsigma', _, _⟩ :=
    CompatibleSteps.sigma_components hsigma rfl
  subst common
  cases hsigma'

theorem Conv.eq_not_sigma {type left right domain codomain : CoreTerm}
    (h : Conv (.eq type left right) (.sigma domain codomain)) : False := by
  obtain ⟨common, heq, hsigma⟩ := h.toCompatibleConv.joins_when_confluent
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨type', left', right', heq', _, _, _⟩ :=
    CompatibleSteps.eq_components heq rfl
  obtain ⟨domain', codomain', hsigma', _, _⟩ :=
    CompatibleSteps.sigma_components hsigma rfl
  have hbad : _root_.MiniKernel.Term.eq type' left' right' =
      .sigma domain' codomain' := Eq.trans (Eq.symm heq') hsigma'
  cases hbad

theorem Conv.sigma_not_eq {domain codomain type left right : CoreTerm}
    (h : Conv (.sigma domain codomain) (.eq type left right)) : False :=
  Conv.eq_not_sigma h.symm

theorem Conv.eq_components_of_confluence
    {leftType leftLeft leftRight rightType rightLeft rightRight : CoreTerm}
    (hconv : Conv (.eq leftType leftLeft leftRight) (.eq rightType rightLeft rightRight))
    (hconfluent : ∀ {source first second : CoreTerm},
      MultiStep CompatibleStep source first → MultiStep CompatibleStep source second →
      ∃ common, MultiStep CompatibleStep first common ∧
        MultiStep CompatibleStep second common) :
    Conv leftType rightType ∧ Conv leftLeft rightLeft ∧ Conv leftRight rightRight := by
  obtain ⟨htype, hleft, hright⟩ :=
    CompatibleConv.eq_components_of_joinable
      (hconv.toCompatibleConv.joins_when_confluent hconfluent)
  exact ⟨htype.toConv, hleft.toConv, hright.toConv⟩

theorem Conv.eq_components
    {leftType leftLeft leftRight rightType rightLeft rightRight : CoreTerm}
    (hconv : Conv (.eq leftType leftLeft leftRight) (.eq rightType rightLeft rightRight)) :
    Conv leftType rightType ∧ Conv leftLeft rightLeft ∧ Conv leftRight rightRight :=
  Conv.eq_components_of_confluence hconv
    (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)

theorem Conv.eq_not_unit {type left right : CoreTerm}
    (h : Conv (.eq type left right) .unit) : False := by
  obtain ⟨common, heq, hunit⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨type', left', right', heqTarget, _, _, _⟩ :=
    CompatibleSteps.eq_components heq rfl
  cases hunit with
  | refl _ => cases heqTarget
  | tail hstep _ => cases hstep with | head hhead => cases hhead

theorem Conv.eq_not_sort {type left right : CoreTerm} {level : Nat}
    (h : Conv (.eq type left right) (.sort level)) : False := by
  obtain ⟨common, heq, hsort⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨type', left', right', heqTarget, _, _, _⟩ :=
    CompatibleSteps.eq_components heq rfl
  cases hsort with
  | refl _ => cases heqTarget
  | tail hstep _ => cases hstep with | head hhead => cases hhead

theorem Conv.eq_not_natTy {type left right : CoreTerm}
    (h : Conv (.eq type left right) .natTy) : False := by
  obtain ⟨common, heq, hnat⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨type', left', right', heqTarget, _, _, _⟩ :=
    CompatibleSteps.eq_components heq rfl
  cases hnat with
  | refl _ => cases heqTarget
  | tail hstep _ => cases hstep with | head hhead => cases hhead

theorem Conv.eq_not_pi {type left right domain codomain : CoreTerm}
    (h : Conv (.eq type left right) (.pi domain codomain)) : False := by
  obtain ⟨common, heq, hpi⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨type', left', right', heqTarget, _, _, _⟩ :=
    CompatibleSteps.eq_components heq rfl
  obtain ⟨domain', codomain', hpiTarget, _, _⟩ :=
    CompatibleSteps.pi_components hpi rfl
  have hterms : _root_.MiniKernel.Term.eq type' left' right' = .pi domain' codomain' :=
    heqTarget.symm.trans hpiTarget
  cases hterms

def betaRedexReducingToPi : CoreTerm :=
  .app (.lam .natTy (.pi .natTy (.sort 1))) .zero

def betaRedexReducingToNat : CoreTerm :=
  .app (.lam .natTy .natTy) .zero

theorem Conv.betaRedexReducingToPi_conv :
    Conv betaRedexReducingToPi (.pi .natTy (.sort 1)) := by
  exact .step (.beta .natTy (.pi .natTy (.sort 1)) .zero)

theorem betaRedexReducingToPi_not_pi :
    betaRedexReducingToPi ≠ .pi .natTy (.sort 1) := by
  decide

theorem Conv.betaRedexReducingToNat_conv : Conv betaRedexReducingToNat .natTy := by
  exact .step (.beta .natTy .natTy .zero)

theorem betaRedexReducingToNat_not_natTy : betaRedexReducingToNat ≠ .natTy := by
  decide

theorem betaRedexReducingToPi_is_type :
    HasType [] betaRedexReducingToPi (.sort 2) := by
  have hbody : HasType [.natTy] (.pi .natTy (.sort 1)) (.sort 2) := by
    apply HasType.pi (i := 1) (j := 2)
    · exact HasType.natTy [.natTy]
    · exact HasType.sort [.natTy, .natTy] 1
  have hfunction : HasType []
      (.lam .natTy (.pi .natTy (.sort 1))) (.pi .natTy (.sort 2)) :=
    HasType.lam (HasType.natTy []) hbody
  simpa [betaRedexReducingToPi, _root_.MiniKernel.substTop,
    _root_.MiniKernel.substAt] using
    HasType.app hfunction (HasType.zero [])

theorem betaRedexReducingToNat_is_type :
    HasType [] betaRedexReducingToNat (.sort 1) := by
  have hfunction : HasType [] (.lam .natTy .natTy) (.pi .natTy (.sort 1)) :=
    HasType.lam (HasType.natTy []) (HasType.natTy [.natTy])
  simpa [betaRedexReducingToNat, _root_.MiniKernel.substTop,
    _root_.MiniKernel.substAt] using
    HasType.app hfunction (HasType.zero [])

theorem Conv.substAt {left right : CoreTerm} (h : Conv left right)
    (replacement : CoreTerm) (cutoff : Nat) :
    Conv (_root_.MiniKernel.substAt replacement cutoff left)
      (_root_.MiniKernel.substAt replacement cutoff right) := by
  induction h generalizing replacement cutoff with
  | refl term => exact Conv.refl _
  | step hstep => exact Conv.step (hstep.substAt replacement cutoff)
  | symm _ ih => exact Conv.symm (ih replacement cutoff)
  | trans _ _ ih₁ ih₂ => exact Conv.trans (ih₁ replacement cutoff) (ih₂ replacement cutoff)
  | app hf ha ihf iha =>
      simpa [_root_.MiniKernel.substAt] using Conv.app (ihf replacement cutoff) (iha replacement cutoff)
  | lam ha hb iha ihb =>
      simp only [_root_.MiniKernel.substAt]
      exact Conv.lam (iha replacement cutoff) (ihb replacement (cutoff + 1))
  | pi ha hb iha ihb =>
      simp only [_root_.MiniKernel.substAt]
      exact Conv.pi (iha replacement cutoff) (ihb replacement (cutoff + 1))
  | letE ha hv hb iha ihv ihb =>
      simp only [_root_.MiniKernel.substAt]
      exact Conv.letE (iha replacement cutoff) (ihv replacement cutoff)
        (ihb replacement (cutoff + 1))
  | sigma ha hb iha ihb =>
      simp only [_root_.MiniKernel.substAt]
      exact Conv.sigma (iha replacement cutoff) (ihb replacement (cutoff + 1))
  | sigmaRec hs hm hb hp ihs ihm ihb ihp =>
      simpa [_root_.MiniKernel.substAt] using Conv.sigmaRec
        (ihs replacement cutoff) (ihm replacement cutoff)
        (ihb replacement cutoff) (ihp replacement cutoff)
  | succ hn ihn =>
      simpa [_root_.MiniKernel.substAt] using Conv.succ (ihn replacement cutoff)
  | natRec hm hz hs hn ihm ihz ihs ihn =>
      simpa [_root_.MiniKernel.substAt] using Conv.natRec (ihm replacement cutoff)
        (ihz replacement cutoff) (ihs replacement cutoff) (ihn replacement cutoff)
  | eq ha hx hy iha ihx ihy =>
      simpa [_root_.MiniKernel.substAt] using Conv.eq (iha replacement cutoff)
        (ihx replacement cutoff) (ihy replacement cutoff)
  | reflTerm ha hx iha ihx =>
      simpa [_root_.MiniKernel.substAt] using Conv.reflTerm (iha replacement cutoff)
        (ihx replacement cutoff)
  | eqRec ha hl hm hh hx he iha ihl ihm ihh ihx ihe =>
      simpa [_root_.MiniKernel.substAt] using Conv.eqRec (iha replacement cutoff)
        (ihl replacement cutoff) (ihm replacement cutoff) (ihh replacement cutoff)
        (ihx replacement cutoff) (ihe replacement cutoff)
  | emptyRec hm hh ihm ihh =>
      simpa [_root_.MiniKernel.substAt] using Conv.emptyRec (ihm replacement cutoff)
        (ihh replacement cutoff)
  | unitRec hm hh hu ihm ihh ihu =>
      simpa [_root_.MiniKernel.substAt] using Conv.unitRec (ihm replacement cutoff)
        (ihh replacement cutoff) (ihu replacement cutoff)
  | pair hs ha hb ihs iha ihb =>
      simpa [_root_.MiniKernel.substAt] using Conv.pair (ihs replacement cutoff)
        (iha replacement cutoff) (ihb replacement cutoff)
  | fst hp ih => simpa [_root_.MiniKernel.substAt] using Conv.fst (ih replacement cutoff)
  | snd hp ih => simpa [_root_.MiniKernel.substAt] using Conv.snd (ih replacement cutoff)
  | sum ha hb iha ihb =>
      simpa [_root_.MiniKernel.substAt] using Conv.sum (iha replacement cutoff) (ihb replacement cutoff)
  | inl hs ha ihs iha =>
      simpa [_root_.MiniKernel.substAt] using Conv.inl (ihs replacement cutoff) (iha replacement cutoff)
  | inr hs hb ihs ihb =>
      simpa [_root_.MiniKernel.substAt] using Conv.inr (ihs replacement cutoff) (ihb replacement cutoff)
  | sumRec hm hl hr hs ihm ihl ihr ihs =>
      simpa [_root_.MiniKernel.substAt] using Conv.sumRec (ihm replacement cutoff)
        (ihl replacement cutoff) (ihr replacement cutoff) (ihs replacement cutoff)
  | natLitZero => simpa [_root_.MiniKernel.substAt] using Conv.natLitZero
  | natLitSucc number => simpa [_root_.MiniKernel.substAt] using Conv.natLitSucc number

theorem Conv.liftBy {left right : CoreTerm} (h : Conv left right)
    (amount cutoff : Nat) :
    Conv (_root_.MiniKernel.liftBy amount cutoff left)
      (_root_.MiniKernel.liftBy amount cutoff right) := by
  induction h generalizing amount cutoff with
  | refl term => exact Conv.refl _
  | step hstep => exact Conv.step (hstep.liftBy amount cutoff)
  | symm _ ih => exact Conv.symm (ih amount cutoff)
  | trans _ _ ih₁ ih₂ => exact Conv.trans (ih₁ amount cutoff) (ih₂ amount cutoff)
  | app hf ha ihf iha =>
      simpa [_root_.MiniKernel.liftBy] using Conv.app (ihf amount cutoff) (iha amount cutoff)
  | lam ha hb iha ihb =>
      simp only [_root_.MiniKernel.liftBy]
      exact Conv.lam (iha amount cutoff) (ihb amount (cutoff + 1))
  | pi ha hb iha ihb =>
      simp only [_root_.MiniKernel.liftBy]
      exact Conv.pi (iha amount cutoff) (ihb amount (cutoff + 1))
  | letE ha hv hb iha ihv ihb =>
      simp only [_root_.MiniKernel.liftBy]
      exact Conv.letE (iha amount cutoff) (ihv amount cutoff) (ihb amount (cutoff + 1))
  | sigma ha hb iha ihb =>
      simp only [_root_.MiniKernel.liftBy]
      exact Conv.sigma (iha amount cutoff) (ihb amount (cutoff + 1))
  | sigmaRec hs hm hb hp ihs ihm ihb ihp =>
      simpa [_root_.MiniKernel.liftBy] using Conv.sigmaRec
        (ihs amount cutoff) (ihm amount cutoff)
        (ihb amount cutoff) (ihp amount cutoff)
  | succ hn ihn =>
      simpa [_root_.MiniKernel.liftBy] using Conv.succ (ihn amount cutoff)
  | natRec hm hz hs hn ihm ihz ihs ihn =>
      simpa [_root_.MiniKernel.liftBy] using Conv.natRec (ihm amount cutoff)
        (ihz amount cutoff) (ihs amount cutoff) (ihn amount cutoff)
  | eq ha hx hy iha ihx ihy =>
      simpa [_root_.MiniKernel.liftBy] using Conv.eq (iha amount cutoff)
        (ihx amount cutoff) (ihy amount cutoff)
  | reflTerm ha hx iha ihx =>
      simpa [_root_.MiniKernel.liftBy] using Conv.reflTerm (iha amount cutoff)
        (ihx amount cutoff)
  | eqRec ha hl hm hh hx he iha ihl ihm ihh ihx ihe =>
      simpa [_root_.MiniKernel.liftBy] using Conv.eqRec (iha amount cutoff)
        (ihl amount cutoff) (ihm amount cutoff) (ihh amount cutoff)
        (ihx amount cutoff) (ihe amount cutoff)
  | emptyRec hm hh ihm ihh =>
      simpa [_root_.MiniKernel.liftBy] using Conv.emptyRec (ihm amount cutoff)
        (ihh amount cutoff)
  | unitRec hm hh hu ihm ihh ihu =>
      simpa [_root_.MiniKernel.liftBy] using Conv.unitRec (ihm amount cutoff)
        (ihh amount cutoff) (ihu amount cutoff)
  | pair hs ha hb ihs iha ihb =>
      simpa [_root_.MiniKernel.liftBy] using Conv.pair (ihs amount cutoff)
        (iha amount cutoff) (ihb amount cutoff)
  | fst hp ih => simpa [_root_.MiniKernel.liftBy] using Conv.fst (ih amount cutoff)
  | snd hp ih => simpa [_root_.MiniKernel.liftBy] using Conv.snd (ih amount cutoff)
  | sum ha hb iha ihb =>
      simpa [_root_.MiniKernel.liftBy] using Conv.sum (iha amount cutoff) (ihb amount cutoff)
  | inl hs ha ihs iha =>
      simpa [_root_.MiniKernel.liftBy] using Conv.inl (ihs amount cutoff) (iha amount cutoff)
  | inr hs hb ihs ihb =>
      simpa [_root_.MiniKernel.liftBy] using Conv.inr (ihs amount cutoff) (ihb amount cutoff)
  | sumRec hm hl hr hs ihm ihl ihr ihs =>
      simpa [_root_.MiniKernel.liftBy] using Conv.sumRec (ihm amount cutoff)
        (ihl amount cutoff) (ihr amount cutoff) (ihs amount cutoff)
  | natLitZero => simpa [_root_.MiniKernel.liftBy] using Conv.natLitZero
  | natLitSucc number => simpa [_root_.MiniKernel.liftBy] using Conv.natLitSucc number

theorem Conv.substAt_replacement {replacement replacement' term : CoreTerm}
    (h : Conv replacement replacement') (cutoff : Nat) :
    Conv (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement' cutoff term) := by
  induction term generalizing cutoff with
  | sort level => exact Conv.refl _
  | var index =>
      by_cases hbefore : index < cutoff
      · simpa [_root_.MiniKernel.substAt, hbefore] using
          (Conv.refl (.var index))
      · by_cases hat : index = cutoff
        · subst index
          simpa [_root_.MiniKernel.substAt] using h.liftBy cutoff 0
        · simpa [_root_.MiniKernel.substAt, hbefore, hat] using
            (Conv.refl (.var (index - 1)))
  | const name => exact Conv.refl _
  | app fn arg ihfn iharg =>
      simpa [_root_.MiniKernel.substAt] using
        Conv.app (ihfn cutoff) (iharg cutoff)
  | lam domain body ihdomain ihbody =>
      simp only [_root_.MiniKernel.substAt]
      exact Conv.lam (ihdomain cutoff) (ihbody (cutoff + 1))
  | pi domain codomain ihdomain ihcodomain =>
      simp only [_root_.MiniKernel.substAt]
      exact Conv.pi (ihdomain cutoff) (ihcodomain (cutoff + 1))
  | letE type value body ihtype ihvalue ihbody =>
      simp only [_root_.MiniKernel.substAt]
      exact Conv.letE (ihtype cutoff) (ihvalue cutoff) (ihbody (cutoff + 1))
  | sigma domain codomain ihdomain ihcodomain =>
      simp only [_root_.MiniKernel.substAt]
      exact Conv.sigma (ihdomain cutoff) (ihcodomain (cutoff + 1))
  | sigmaRec sigmaTy motive branch target ihSigma ihMotive ihBranch ihTarget =>
      exact Conv.sigmaRec (ihSigma cutoff) (ihMotive cutoff)
        (ihBranch cutoff) (ihTarget cutoff)
  | natTy | zero | empty | unit | star => exact Conv.refl _
  | natLit value => exact Conv.refl _
  | succ number ih => simpa [_root_.MiniKernel.substAt] using Conv.succ (ih cutoff)
  | natRec motive base step target ihm ihb ihs iht =>
      simpa [_root_.MiniKernel.substAt] using
        Conv.natRec (ihm cutoff) (ihb cutoff) (ihs cutoff) (iht cutoff)
  | eq type left right iht ihl ihr =>
      simpa [_root_.MiniKernel.substAt] using
        Conv.eq (iht cutoff) (ihl cutoff) (ihr cutoff)
  | refl type value iht ihv =>
      simpa [_root_.MiniKernel.substAt] using Conv.reflTerm (iht cutoff) (ihv cutoff)
  | eqRec type left motive proof value equation iht ihl ihm ihp ihv ihe =>
      simpa [_root_.MiniKernel.substAt] using
        Conv.eqRec (iht cutoff) (ihl cutoff) (ihm cutoff) (ihp cutoff)
          (ihv cutoff) (ihe cutoff)
  | emptyRec motive proof ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using Conv.emptyRec (ihm cutoff) (ihp cutoff)
  | unitRec motive proof value ihm ihp ihv =>
      simpa [_root_.MiniKernel.substAt] using
        Conv.unitRec (ihm cutoff) (ihp cutoff) (ihv cutoff)
  | pair type first second iht ihf ihs =>
      simpa [_root_.MiniKernel.substAt] using
        Conv.pair (iht cutoff) (ihf cutoff) (ihs cutoff)
  | fst pair ih => simpa [_root_.MiniKernel.substAt] using Conv.fst (ih cutoff)
  | snd pair ih => simpa [_root_.MiniKernel.substAt] using Conv.snd (ih cutoff)
  | sum left right ihl ihr =>
      simpa [_root_.MiniKernel.substAt] using Conv.sum (ihl cutoff) (ihr cutoff)
  | inl type value iht ihv =>
      simpa [_root_.MiniKernel.substAt] using Conv.inl (iht cutoff) (ihv cutoff)
  | inr type value iht ihv =>
      simpa [_root_.MiniKernel.substAt] using Conv.inr (iht cutoff) (ihv cutoff)
  | sumRec motive left right target ihm ihl ihr iht =>
      simpa [_root_.MiniKernel.substAt] using
        Conv.sumRec (ihm cutoff) (ihl cutoff) (ihr cutoff) (iht cutoff)

/- Conversion usable in a context must keep both endpoints in that context.
   The scope fields prevent symmetry of computation from admitting an
   ill-scoped redex as a type. -/
theorem CompatibleConv.substAt {left right replacement : CoreTerm}
    (h : CompatibleConv left right) (cutoff : Nat) :
    CompatibleConv (_root_.MiniKernel.substAt replacement cutoff left)
      (_root_.MiniKernel.substAt replacement cutoff right) :=
  Conv.toCompatibleConv (h.toConv.substAt replacement cutoff)

theorem CompatibleConv.liftBy {left right : CoreTerm}
    (h : CompatibleConv left right) (amount cutoff : Nat) :
    CompatibleConv (_root_.MiniKernel.liftBy amount cutoff left)
      (_root_.MiniKernel.liftBy amount cutoff right) :=
  Conv.toCompatibleConv (h.toConv.liftBy amount cutoff)

def ScopedConv (contextDepth : Nat) (left right : CoreTerm) : Prop :=
  Conv left right ∧ _root_.MiniKernel.Scoped contextDepth left ∧
    _root_.MiniKernel.Scoped contextDepth right

theorem ScopedConv.substAt {contextDepth depth : Nat} {left right replacement : CoreTerm}
    (h : ScopedConv (contextDepth + depth + 1) left right)
    (hreplacement : _root_.MiniKernel.Scoped contextDepth replacement) :
    ScopedConv (contextDepth + depth)
      (_root_.MiniKernel.substAt replacement depth left)
      (_root_.MiniKernel.substAt replacement depth right) := by
  exact ⟨h.1.substAt replacement depth,
    _root_.MiniKernel.substAt_preserves_scoped contextDepth depth replacement left
      hreplacement h.2.1,
    _root_.MiniKernel.substAt_preserves_scoped contextDepth depth replacement right
      hreplacement h.2.2⟩

theorem ScopedConv.liftBy {contextDepth amount cutoff : Nat} {left right : CoreTerm}
    (h : ScopedConv contextDepth left right) (hcut : cutoff ≤ contextDepth) :
    ScopedConv (contextDepth + amount)
      (_root_.MiniKernel.liftBy amount cutoff left)
      (_root_.MiniKernel.liftBy amount cutoff right) := by
  have hleftScope : _root_.MiniKernel.Scoped ((contextDepth - cutoff) + cutoff) left := by
    simpa [Nat.sub_add_cancel hcut] using h.2.1
  have hrightScope : _root_.MiniKernel.Scoped ((contextDepth - cutoff) + cutoff) right := by
    simpa [Nat.sub_add_cancel hcut] using h.2.2
  have hleft := _root_.MiniKernel.liftBy_preserves_scoped amount
    (contextDepth - cutoff) cutoff left hleftScope
  have hright := _root_.MiniKernel.liftBy_preserves_scoped amount
    (contextDepth - cutoff) cutoff right hrightScope
  have hdepth : (contextDepth - cutoff) + amount + cutoff = contextDepth + amount := by omega
  exact ⟨h.1.liftBy amount cutoff,
    by simpa [hdepth] using hleft,
    by simpa [hdepth] using hright⟩

/- Conversion closure for the established exact-syntax typing rules. -/
inductive HasTypeConv : List CoreTerm → CoreTerm → CoreTerm → Prop where
  | exact {ctx : List CoreTerm} {term ty : CoreTerm} :
      HasType ctx term ty → HasTypeConv ctx term ty
  | convert {ctx : List CoreTerm} {term sourceType targetType : CoreTerm} :
      HasTypeConv ctx term sourceType →
      ScopedConv ctx.length sourceType targetType →
      HasTypeConv ctx term targetType
  | pi {ctx : List CoreTerm} {domain codomain : CoreTerm} {i j : Nat} :
      HasTypeConv ctx domain (.sort i) →
      HasTypeConv (domain :: ctx) codomain (.sort j) →
      HasTypeConv ctx (.pi domain codomain) (.sort (piLevel i j))
  | sigma {ctx : List CoreTerm} {domain codomain : CoreTerm} {i j : Nat} :
      HasTypeConv ctx domain (.sort i) →
      HasTypeConv (domain :: ctx) codomain (.sort j) →
      HasTypeConv ctx (.sigma domain codomain) (.sort (sigmaLevel i j))
  | lam {ctx : List CoreTerm} {domain body codomain : CoreTerm} {i : Nat} :
      HasTypeConv ctx domain (.sort i) →
      HasTypeConv (domain :: ctx) body codomain →
      HasTypeConv ctx (.lam domain body) (.pi domain codomain)
  | app {ctx : List CoreTerm} {domain codomain fn arg : CoreTerm} :
      HasTypeConv ctx fn (.pi domain codomain) →
      HasTypeConv ctx arg domain →
      HasTypeConv ctx (.app fn arg) (_root_.MiniKernel.substTop arg codomain)
  | pair {ctx : List CoreTerm} {domain codomain first second : CoreTerm}
      {i j : Nat} :
      HasTypeConv ctx domain (.sort i) →
      HasTypeConv (domain :: ctx) codomain (.sort j) →
      HasTypeConv ctx first domain →
      HasTypeConv ctx second (_root_.MiniKernel.substTop first codomain) →
      HasTypeConv ctx (.pair (.sigma domain codomain) first second)
        (.sigma domain codomain)
  | fst {ctx : List CoreTerm} {pair domain codomain : CoreTerm} :
      HasTypeConv ctx pair (.sigma domain codomain) →
      HasTypeConv ctx (.fst pair) domain
  | snd {ctx : List CoreTerm} {pair domain codomain : CoreTerm} :
      HasTypeConv ctx pair (.sigma domain codomain) →
      HasTypeConv ctx (.snd pair)
        (_root_.MiniKernel.substTop (.fst pair) codomain)
  | succ {ctx : List CoreTerm} {number : CoreTerm} :
      HasTypeConv ctx number .natTy → HasTypeConv ctx (.succ number) .natTy
  | natRec {ctx : List CoreTerm} {motive base step target : CoreTerm} {level : Nat} :
      HasTypeConv ctx motive (.pi .natTy (.sort level)) →
      HasTypeConv ctx base (.app motive .zero) →
      HasTypeConv ctx step (.pi .natTy
        (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
          (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1))))) →
      HasTypeConv ctx target .natTy →
      HasTypeConv ctx (.natRec motive base step target) (.app motive target)
  | empty (ctx : List CoreTerm) : HasTypeConv ctx .empty (.sort 0)
  | emptyRec {ctx : List CoreTerm} {motive proof : CoreTerm} {level : Nat} :
      HasTypeConv ctx motive (.sort level) → HasTypeConv ctx proof .empty →
      HasTypeConv ctx (.emptyRec motive proof) motive
  | unit (ctx : List CoreTerm) : HasTypeConv ctx .unit (.sort 1)
  | star (ctx : List CoreTerm) : HasTypeConv ctx .star .unit
  | unitRec {ctx : List CoreTerm} {motive proof target : CoreTerm} {level : Nat} :
      HasTypeConv ctx motive (.pi .unit (.sort level)) →
      HasTypeConv ctx proof (.app motive .star) →
      HasTypeConv ctx target .unit →
      HasTypeConv ctx (.unitRec motive proof target) (.app motive target)
  | eq {ctx : List CoreTerm} {type left right : CoreTerm} {level : Nat} :
      HasTypeConv ctx type (.sort level) →
      HasTypeConv ctx left type →
      HasTypeConv ctx right type →
      HasTypeConv ctx (.eq type left right) (.sort level)
  | refl {ctx : List CoreTerm} {type value : CoreTerm} {level : Nat} :
      HasTypeConv ctx type (.sort level) →
      HasTypeConv ctx value type →
      HasTypeConv ctx (.refl type value) (.eq type value value)
  | eqRec {ctx : List CoreTerm} {type left motive proof value equation : CoreTerm}
      {level motiveLevel : Nat} :
      HasTypeConv ctx type (.sort level) →
      HasTypeConv ctx left type →
      HasTypeConv ctx motive (.pi type
        (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel))) →
      HasTypeConv ctx proof (.app (.app motive left) (.refl type left)) →
      HasTypeConv ctx value type →
      HasTypeConv ctx equation (.eq type left value) →
      HasTypeConv ctx (.eqRec type left motive proof value equation)
        (.app (.app motive value) equation)

/-- Terms admitted by the conversion-closed dependent typing fragment. -/
inductive TypingFragmentSubject : CoreTerm → Prop where
  | sort (level : Nat) : TypingFragmentSubject (.sort level)
  | var (index : Nat) : TypingFragmentSubject (.var index)
  | pi (domain codomain : CoreTerm) : TypingFragmentSubject (.pi domain codomain)
  | sigma (domain codomain : CoreTerm) : TypingFragmentSubject (.sigma domain codomain)
  | lam (domain body : CoreTerm) : TypingFragmentSubject (.lam domain body)
  | app (fn arg : CoreTerm) : TypingFragmentSubject (.app fn arg)
  | pair (type first second : CoreTerm) :
      TypingFragmentSubject (.pair type first second)
  | fst (pair : CoreTerm) : TypingFragmentSubject (.fst pair)
  | snd (pair : CoreTerm) : TypingFragmentSubject (.snd pair)
  | natTy : TypingFragmentSubject .natTy
  | zero : TypingFragmentSubject .zero
  | natLit (number : Nat) : TypingFragmentSubject (.natLit number)
  | succ (number : CoreTerm) : TypingFragmentSubject (.succ number)
  | natRec (motive base step target : CoreTerm) :
      TypingFragmentSubject (.natRec motive base step target)
  | empty : TypingFragmentSubject .empty
  | emptyRec (motive proof : CoreTerm) : TypingFragmentSubject (.emptyRec motive proof)
  | unit : TypingFragmentSubject .unit
  | star : TypingFragmentSubject .star
  | unitRec (motive proof target : CoreTerm) :
      TypingFragmentSubject (.unitRec motive proof target)
  | eqType (type left right : CoreTerm) :
      TypingFragmentSubject (.eq type left right)
  | reflTerm (type value : CoreTerm) : TypingFragmentSubject (.refl type value)
  | eqRec (type left motive proof value equation : CoreTerm) :
      TypingFragmentSubject (.eqRec type left motive proof value equation)

theorem HasTypeConv.subject_in_typing_fragment
    {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeConv ctx term ty) : TypingFragmentSubject term := by
  induction h with
  | exact hexact =>
      cases hexact with
      | sort _ level => exact .sort level
      | var _ => exact .var _
      | pi _ _ => exact .pi _ _
      | sigma _ _ => exact .sigma _ _
      | lam _ _ => exact .lam _ _
      | app _ _ => exact .app _ _
      | pair _ _ _ => exact .pair _ _ _
      | fst _ => exact .fst _
      | snd _ => exact .snd _
      | natTy _ => exact .natTy
      | zero _ => exact .zero
      | natLit _ number => exact .natLit number
      | succ _ => exact .succ _
      | natRec _ _ _ _ => exact .natRec _ _ _ _
      | empty _ => exact .empty
      | emptyRec _ _ => exact .emptyRec _ _
      | unit _ => exact .unit
      | star _ => exact .star
      | unitRec _ _ _ => exact .unitRec _ _ _
      | eq _ _ _ => exact .eqType _ _ _
      | refl _ _ => exact .reflTerm _ _
      | eqRec _ _ _ _ _ _ => exact .eqRec _ _ _ _ _ _
  | convert _ _ ih => exact ih
  | pi _ _ => exact .pi _ _
  | sigma _ _ => exact .sigma _ _
  | lam _ _ => exact .lam _ _
  | app _ _ => exact .app _ _
  | pair _ _ _ => exact .pair _ _ _
  | fst _ => exact .fst _
  | snd _ => exact .snd _
  | succ _ => exact .succ _
  | natRec _ _ _ _ => exact .natRec _ _ _ _
  | empty _ => exact .empty
  | emptyRec _ _ => exact .emptyRec _ _
  | unit _ => exact .unit
  | star _ => exact .star
  | unitRec _ _ _ => exact .unitRec _ _ _
  | eq _ _ _ => exact .eqType _ _ _
  | refl _ _ => exact .reflTerm _ _
  | eqRec _ _ _ _ _ _ => exact .eqRec _ _ _ _ _ _

inductive SubstitutionFragment : CoreTerm → Prop where
  | sort (level : Nat) : SubstitutionFragment (.sort level)
  | var (index : Nat) : SubstitutionFragment (.var index)
  | natTy : SubstitutionFragment .natTy
  | zero : SubstitutionFragment .zero
  | natLit (value : Nat) : SubstitutionFragment (.natLit value)
  | succ {number : CoreTerm} : SubstitutionFragment number →
      SubstitutionFragment (.succ number)
  | app {fn arg : CoreTerm} : SubstitutionFragment fn → SubstitutionFragment arg →
      SubstitutionFragment (.app fn arg)
  | natRec {motive base step target : CoreTerm} :
      SubstitutionFragment motive → SubstitutionFragment base →
      SubstitutionFragment step → SubstitutionFragment target →
      SubstitutionFragment (.natRec motive base step target)
  | empty : SubstitutionFragment .empty
  | emptyRec {motive proof : CoreTerm} : SubstitutionFragment motive →
      SubstitutionFragment proof → SubstitutionFragment (.emptyRec motive proof)
  | unit : SubstitutionFragment .unit
  | star : SubstitutionFragment .star
  | unitRec {motive proof target : CoreTerm} :
      SubstitutionFragment motive → SubstitutionFragment proof →
      SubstitutionFragment target → SubstitutionFragment (.unitRec motive proof target)
  | eq {type left right : CoreTerm} :
      SubstitutionFragment type → SubstitutionFragment left → SubstitutionFragment right →
      SubstitutionFragment (.eq type left right)
  | refl {type value : CoreTerm} :
      SubstitutionFragment type → SubstitutionFragment value →
      SubstitutionFragment (.refl type value)
  | eqRec {type left motive proof value equation : CoreTerm} :
      SubstitutionFragment type → SubstitutionFragment left →
      SubstitutionFragment motive → SubstitutionFragment proof →
      SubstitutionFragment value → SubstitutionFragment equation →
      SubstitutionFragment (.eqRec type left motive proof value equation)

theorem ContextSubstitution.substAt_variable_preserves_typing_convReplacement
    {replacement fresh : CoreTerm} {cutoff index : Nat}
    {source target : List CoreTerm} {ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextScoped target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeConv target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hvariable : HasType source (.var index) ty) :
    HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff (.var index))
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  cases hvariable with
  | var hlookup =>
      by_cases hbefore : index < cutoff
      · have hmap := h.lookupType_before hbefore
        rw [hlookup] at hmap
        simp at hmap
        exact .exact (by simpa [_root_.MiniKernel.substAt, hbefore] using
          (HasType.var hmap.symm))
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
                  have hmap := h.lookupType_after htarget hcutPrior hhome
                  rw [lookupType, hhome] at hmap
                  simp only [Option.map_some] at hmap
                  have hnot : ¬ prior + 1 < cutoff := by omega
                  have hne : prior + 1 ≠ cutoff := by omega
                  exact .exact (by simpa [_root_.MiniKernel.substAt, hnot, hne] using
                    (HasType.var hmap.symm))

theorem ContextSubstitution.substAt_variable_application_preserves_typing_convReplacement
    {replacement fresh domain codomain : CoreTerm} {cutoff fnIndex argIndex : Nat}
    {source target : List CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextScoped target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeConv target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hfn : HasType source (.var fnIndex) (.pi domain codomain))
    (harg : HasType source (.var argIndex) domain) :
    HasTypeConv target
      (_root_.MiniKernel.substAt replacement cutoff
        (.app (.var fnIndex) (.var argIndex)))
      (_root_.MiniKernel.substAt replacement cutoff
        (_root_.MiniKernel.substTop (.var argIndex) codomain)) := by
  have hfn' := h.substAt_variable_preserves_typing_convReplacement
    htarget hfresh hreplacement hfn
  have harg' := h.substAt_variable_preserves_typing_convReplacement
    htarget hfresh hreplacement harg
  have hfnType : HasTypeConv target
      (_root_.MiniKernel.substAt replacement cutoff (.var fnIndex))
      (.pi (_root_.MiniKernel.substAt replacement cutoff domain)
        (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
    simpa only [_root_.MiniKernel.substAt] using hfn'
  have hresult := HasTypeConv.app hfnType harg'
  change HasTypeConv target
    (_root_.MiniKernel.substAt replacement cutoff
      (.app (.var fnIndex) (.var argIndex)))
    (_root_.MiniKernel.substAt replacement cutoff
      (_root_.MiniKernel.substAt (.var argIndex) 0 codomain))
  simp only [_root_.MiniKernel.substAt]
  have hfusion := _root_.MiniKernel.substAt_substAt_fusion
    replacement (.var argIndex) cutoff 0 codomain
  have hfusion' :
      _root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt (.var argIndex) 0 codomain) =
        _root_.MiniKernel.substAt
          (_root_.MiniKernel.substAt replacement cutoff (.var argIndex)) 0
          (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
    simpa using hfusion
  rw [hfusion']
  exact hresult

theorem ContextSubstitution.subst_preserves_typing_fragment
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (hspine : SubstitutionFragment term)
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextScoped target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeConv target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasType source term ty) :
    HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hspine generalizing source target ty replacement fresh cutoff with
  | sort level =>
      cases hterm with
      | sort => exact .exact (HasType.sort target level)
  | var index =>
      cases hterm with
      | var hlookup =>
          exact h.substAt_variable_preserves_typing_convReplacement
            htarget hfresh hreplacement (.var hlookup)
  | natTy =>
      cases hterm with
      | natTy => exact .exact (HasType.natTy target)
  | zero =>
      cases hterm with
      | zero => exact .exact (HasType.zero target)
  | natLit value =>
      cases hterm with
      | natLit => exact .exact (HasType.natLit target value)
  | empty => cases hterm with | empty => exact .exact (HasType.empty target)
  | emptyRec hm hp ihm ihp =>
      cases hterm with
      | emptyRec hm' hp' =>
          exact .emptyRec (ihm h htarget hfresh hreplacement hm')
            (ihp h htarget hfresh hreplacement hp')
  | unit => cases hterm with | unit => exact .exact (HasType.unit target)
  | star => cases hterm with | star => exact .exact (HasType.star target)
  | eq htype hleft hright ihtype ihleft ihright =>
      cases hterm with
      | eq htype' hleft' hright' =>
          exact HasTypeConv.eq
            (ihtype h htarget hfresh hreplacement htype')
            (ihleft h htarget hfresh hreplacement hleft')
            (ihright h htarget hfresh hreplacement hright')
  | refl htype hvalue ihtype ihvalue =>
      cases hterm with
      | refl htype' hvalue' =>
          simpa only [_root_.MiniKernel.substAt] using
            HasTypeConv.refl
              (ihtype h htarget hfresh hreplacement htype')
              (ihvalue h htarget hfresh hreplacement hvalue')
  | @eqRec type left motive proof value equation htypeFragment hleftFragment
      hmotiveFragment hproofFragment hvalueFragment hequationFragment
      ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      cases hterm with
      | @eqRec _ _ _ _ _ _ _ _ motiveLevel htype' hleft' hmotive' hproof' hvalue' hequation' =>
          have htype'' := ihtype h htarget hfresh hreplacement htype'
          have hleft'' := ihleft h htarget hfresh hreplacement hleft'
          have hmotive'' := ihmotive h htarget hfresh hreplacement hmotive'
          have hproof'' := ihproof h htarget hfresh hreplacement hproof'
          have hvalue'' := ihvalue h htarget hfresh hreplacement hvalue'
          have hequation'' := ihequation h htarget hfresh hreplacement hequation'
          have hmotive''' : HasTypeConv target
              (_root_.MiniKernel.substAt replacement cutoff motive)
              (.pi (_root_.MiniKernel.substAt replacement cutoff type)
                (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                    (_root_.MiniKernel.substAt replacement cutoff type))
                  (_root_.MiniKernel.liftBy 1 0
                    (_root_.MiniKernel.substAt replacement cutoff left))
                  (.var 0)) (.sort motiveLevel))) := by
            have hmotive'''' := hmotive''
            change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
              (_root_.MiniKernel.substAt replacement cutoff
                (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
                  (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hmotive''''
            simp only [_root_.MiniKernel.substAt] at hmotive''''
            rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 type
              (Nat.zero_le _)] at hmotive''''
            rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 left
              (Nat.zero_le _)] at hmotive''''
            exact hmotive''''
          simpa only [_root_.MiniKernel.substAt] using
            HasTypeConv.eqRec htype'' hleft'' hmotive''' hproof'' hvalue'' hequation''
  | succ hnumber ih =>
      cases hterm with
      | succ hn =>
          simpa only [_root_.MiniKernel.substAt] using
            HasTypeConv.succ (ih h htarget hfresh hreplacement hn)
  | @app fn arg hfnFragment hargFragment ihfn iharg =>
      cases hterm with
      | app hfn harg =>
          rename_i domain codomain
          have hfn' := ihfn h htarget hfresh hreplacement hfn
          have harg' := iharg h htarget hfresh hreplacement harg
          have hfnType : HasTypeConv target
              (_root_.MiniKernel.substAt replacement cutoff fn)
              (.pi (_root_.MiniKernel.substAt replacement cutoff domain)
                (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
            simpa only [_root_.MiniKernel.substAt] using hfn'
          have hresult := HasTypeConv.app hfnType harg'
          change HasTypeConv target
            (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
            (_root_.MiniKernel.substAt replacement cutoff
              (_root_.MiniKernel.substAt arg 0 codomain))
          simp only [_root_.MiniKernel.substAt]
          have hfusion := _root_.MiniKernel.substAt_substAt_fusion
            replacement arg cutoff 0 codomain
          have hfusion' :
              _root_.MiniKernel.substAt replacement cutoff
                  (_root_.MiniKernel.substAt arg 0 codomain) =
                _root_.MiniKernel.substAt
                  (_root_.MiniKernel.substAt replacement cutoff arg) 0
                  (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
            simpa using hfusion
          rw [hfusion']
          exact hresult
  | @natRec motive base step targetTerm hmFragment hzFragment hsFragment hnFragment
      ihm ihz ihs ihn =>
      cases hterm with
      | natRec hm hz hs hn =>
          rename_i level
          have hm' := ihm h htarget hfresh hreplacement hm
          have hz' := ihz h htarget hfresh hreplacement hz
          have hs' := ihs h htarget hfresh hreplacement hs
          have hn' := ihn h htarget hfresh hreplacement hn
          have hs'' : HasTypeConv target
              (_root_.MiniKernel.substAt replacement cutoff step)
              (.pi .natTy
                (.pi (.app (_root_.MiniKernel.liftBy 1 0
                    (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
                  (.app (_root_.MiniKernel.liftBy 2 0
                    (_root_.MiniKernel.substAt replacement cutoff motive))
                    (.succ (.var 1))))) := by
            have hs''' := hs'
            change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
              (_root_.MiniKernel.substAt replacement cutoff
                (.pi .natTy
                  (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
                    (.app (_root_.MiniKernel.liftBy 2 0 motive)
                      (.succ (.var 1)))))) at hs'''
            simp only [_root_.MiniKernel.substAt] at hs'''
            rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 motive
              (Nat.zero_le _)] at hs'''
            rw [_root_.MiniKernel.substAt_liftBy_commute replacement 2 cutoff 0 motive
              (Nat.zero_le _)] at hs'''
            exact hs'''
          simpa [_root_.MiniKernel.substAt] using
            HasTypeConv.natRec hm' hz' hs'' hn'
  | @unitRec motive proof targetTerm hmFragment hpFragment huFragment
      ihm ihp ihu =>
      cases hterm with
  | unitRec hm hp hu =>
          exact HasTypeConv.unitRec
            (ihm h htarget hfresh hreplacement hm)
            (ihp h htarget hfresh hreplacement hp)
            (ihu h htarget hfresh hreplacement hu)
theorem beta_variable_body_preserves_typing_convReplacement
    {ctx : List CoreTerm} {domain replacement ty : CoreTerm}
    {level index : Nat}
    (hctx : ContextScoped ctx)
    (hdomain : HasType ctx domain (.sort level))
    (hreplacement : HasTypeConv ctx replacement domain)
    (hbody : HasType (domain :: ctx) (.var index) ty) :
    HasTypeConv ctx (_root_.MiniKernel.substTop replacement (.var index))
      (_root_.MiniKernel.substTop replacement ty) := by
  have hdomainScoped := (HasType.scoped hdomain hctx).1
  have hreplacement' : HasTypeConv ctx
      (_root_.MiniKernel.liftBy 0 0 replacement)
      (_root_.MiniKernel.liftBy 0 0 domain) := by
    simpa only [_root_.MiniKernel.liftBy_zero] using hreplacement
  have hsubstituted :=
    ContextSubstitution.substAt_variable_preserves_typing_convReplacement
      (ContextSubstitution.remove ctx) hctx hdomainScoped hreplacement' hbody
  simpa only [_root_.MiniKernel.substTop] using hsubstituted

theorem beta_variable_application_preserves_typing_convReplacement
    {ctx : List CoreTerm} {domain replacement ty target : CoreTerm}
    {level index : Nat}
    (hctx : ContextScoped ctx)
    (hdomain : HasType ctx domain (.sort level))
    (hreplacement : HasTypeConv ctx replacement domain)
    (hbody : HasType (domain :: ctx) (.var index) ty)
    (hstep : HeadStep (.app (.lam domain (.var index)) replacement) target) :
    HasTypeConv ctx target (_root_.MiniKernel.substTop replacement ty) := by
  have htarget : target = _root_.MiniKernel.substTop replacement (.var index) :=
    HeadStep.beta_target_unique hstep
  rw [htarget]
  exact beta_variable_body_preserves_typing_convReplacement
    hctx hdomain hreplacement hbody

theorem beta_application_of_variables_preserves_typing_convReplacement
    {ctx : List CoreTerm} {domain replacement bodyType target : CoreTerm}
    {level fnIndex argIndex : Nat}
    (hctx : ContextScoped ctx)
    (hdomain : HasType ctx domain (.sort level))
    (hreplacement : HasTypeConv ctx replacement domain)
    (hbody : HasType (domain :: ctx)
      (.app (.var fnIndex) (.var argIndex)) bodyType)
    (hstep : HeadStep
      (.app (.lam domain (.app (.var fnIndex) (.var argIndex))) replacement) target) :
    HasTypeConv ctx target (_root_.MiniKernel.substTop replacement bodyType) := by
  cases hbody with
  | app hfn harg =>
      have htarget : target =
          _root_.MiniKernel.substTop replacement
            (.app (.var fnIndex) (.var argIndex)) :=
        HeadStep.beta_target_unique hstep
      rw [htarget]
      have hdomainScoped := (HasType.scoped hdomain hctx).1
      have hreplacement' : HasTypeConv ctx
          (_root_.MiniKernel.liftBy 0 0 replacement)
          (_root_.MiniKernel.liftBy 0 0 domain) := by
        simpa only [_root_.MiniKernel.liftBy_zero] using hreplacement
      have hsubst :=
        ContextSubstitution.substAt_variable_application_preserves_typing_convReplacement
          (ContextSubstitution.remove ctx) hctx hdomainScoped hreplacement' hfn harg
      simpa only [_root_.MiniKernel.substTop] using hsubst

theorem beta_fragment_preserves_typing_convReplacement
    {ctx : List CoreTerm} {domain replacement body bodyType target : CoreTerm}
    {level : Nat}
    (hctx : ContextScoped ctx)
    (hdomain : HasType ctx domain (.sort level))
    (hreplacement : HasTypeConv ctx replacement domain)
    (hspine : SubstitutionFragment body)
    (hbody : HasType (domain :: ctx) body bodyType)
    (hstep : HeadStep (.app (.lam domain body) replacement) target) :
    HasTypeConv ctx target (_root_.MiniKernel.substTop replacement bodyType) := by
  have htarget : target = _root_.MiniKernel.substTop replacement body :=
    HeadStep.beta_target_unique hstep
  rw [htarget]
  have hdomainScoped := (HasType.scoped hdomain hctx).1
  have hreplacement' : HasTypeConv ctx
      (_root_.MiniKernel.liftBy 0 0 replacement)
      (_root_.MiniKernel.liftBy 0 0 domain) := by
    simpa only [_root_.MiniKernel.liftBy_zero] using hreplacement
  have hsubst := ContextSubstitution.subst_preserves_typing_fragment
    hspine (ContextSubstitution.remove ctx) hctx hdomainScoped hreplacement' hbody
  simpa only [_root_.MiniKernel.substTop] using hsubst

theorem beta_application_of_variables_example :
    HasTypeConv [(.pi .natTy .natTy)]
      (.app (.var 0) .zero) .natTy := by
  let functionType : CoreTerm := .pi .natTy .natTy
  have hfunctionType : HasType [] functionType (.sort 1) := by
    apply HasType.pi (i := 1) (j := 1)
    · exact HasType.natTy []
    · exact HasType.natTy [.natTy]
  have hctx : ContextOK [functionType] :=
    ContextOK.extend ContextOK.nil hfunctionType
  have hdomain : HasType [functionType] .natTy (.sort 1) := HasType.natTy _
  have hreplacement : HasTypeConv [functionType] .zero .natTy :=
    .exact (HasType.zero _)
  have hbody : HasType [.natTy, functionType]
      (.app (.var 1) (.var 0)) .natTy := by
    have hfn : HasType [.natTy, functionType] (.var 1) functionType := by
      apply HasType.var
      simp [lookupType, lookupHome, functionType, _root_.MiniKernel.liftBy]
    have harg : HasType [.natTy, functionType] (.var 0) .natTy := by
      apply HasType.var
      simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]
    simpa [functionType, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using
      HasType.app hfn harg
  have hstep : HeadStep
      (.app (.lam .natTy (.app (.var 1) (.var 0))) .zero)
      (.app (.var 0) .zero) := by
    simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero] using
      (HeadStep.beta .natTy (.app (.var 1) (.var 0)) .zero)
  have hresult := beta_application_of_variables_preserves_typing_convReplacement
    hctx.scoped hdomain hreplacement hbody hstep
  simpa [functionType, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using hresult

theorem beta_nested_application_fragment_example :
    HasTypeConv [(.natTy), (.pi .natTy (.pi .natTy .natTy))]
      (.app (.app (.var 1) .zero) (.var 0)) .natTy := by
  let functionType : CoreTerm := .pi .natTy (.pi .natTy .natTy)
  have hfunctionType : HasType [] functionType (.sort 1) := by
    apply HasType.pi (i := 1) (j := 1)
    · exact HasType.natTy []
    · apply HasType.pi (i := 1) (j := 1)
      · exact HasType.natTy [.natTy]
      · exact HasType.natTy [.natTy, .natTy]
  have hfnCtx : ContextOK [functionType] :=
    ContextOK.extend ContextOK.nil hfunctionType
  have hctx : ContextOK [.natTy, functionType] :=
    ContextOK.extend hfnCtx (HasType.natTy [functionType])
  have hdomain : HasType [.natTy, functionType] .natTy (.sort 1) :=
    HasType.natTy _
  have hreplacement : HasTypeConv [.natTy, functionType] .zero .natTy :=
    .exact (HasType.zero _)
  let body : CoreTerm := .app (.app (.var 2) (.var 0)) (.var 1)
  have hfn : HasType [.natTy, .natTy, functionType] (.var 2) functionType := by
    apply HasType.var
    simp [lookupType, lookupHome, functionType, _root_.MiniKernel.liftBy]
  have hx : HasType [.natTy, .natTy, functionType] (.var 0) .natTy := by
    apply HasType.var
    simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]
  have hfx : HasType [.natTy, .natTy, functionType]
      (.app (.var 2) (.var 0)) (.pi .natTy .natTy) := by
    simpa [functionType, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using
      HasType.app hfn hx
  have hy : HasType [.natTy, .natTy, functionType] (.var 1) .natTy := by
    apply HasType.var
    simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]
  have hbody : HasType [.natTy, .natTy, functionType] body .natTy := by
    simpa [body, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using
      HasType.app hfx hy
  have hspine : SubstitutionFragment body := by
    apply SubstitutionFragment.app
    · exact SubstitutionFragment.app
        (SubstitutionFragment.var 2) (SubstitutionFragment.var 0)
    · exact SubstitutionFragment.var 1
  have hstep : HeadStep (.app (.lam .natTy body) .zero)
      (.app (.app (.var 1) .zero) (.var 0)) := by
    simpa [body, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero] using
      (HeadStep.beta .natTy body .zero)
  have hresult := beta_fragment_preserves_typing_convReplacement
    hctx.scoped hdomain hreplacement hspine hbody hstep
  simpa [body, functionType, _root_.MiniKernel.substTop,
    _root_.MiniKernel.substAt] using hresult

theorem beta_variable_older_body_shifts_index_example :
    HasTypeConv [.natTy] (_root_.MiniKernel.substTop .zero (.var 1))
      (_root_.MiniKernel.substTop .zero .natTy) := by
  have hctx : ContextOK [.natTy] :=
    ContextOK.extend ContextOK.nil (HasType.natTy [])
  have hdomain : HasType [.natTy] .natTy (.sort 1) := HasType.natTy _
  have hreplacement : HasTypeConv [.natTy] .zero .natTy :=
    .exact (HasType.zero _)
  have hbody : HasType [.natTy, .natTy] (.var 1) .natTy := by
    apply HasType.var
    simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]
  have hresult := beta_variable_body_preserves_typing_convReplacement
    hctx.scoped hdomain hreplacement hbody
  simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using hresult

theorem beta_variable_converted_argument_example :
    HasTypeConv [] .zero betaRedexReducingToNat := by
  have hzero : HasTypeConv [] .zero .natTy := .exact (HasType.zero [])
  have hconversion : ScopedConv 0 .natTy betaRedexReducingToNat := by
    refine ⟨Conv.symm Conv.betaRedexReducingToNat_conv, ?_, ?_⟩
    · simp [_root_.MiniKernel.Scoped]
    · simp [_root_.MiniKernel.Scoped, betaRedexReducingToNat]
  have hreplacement : HasTypeConv [] .zero betaRedexReducingToNat :=
    .convert hzero hconversion
  have hdomain : HasType [] betaRedexReducingToNat (.sort 1) :=
    betaRedexReducingToNat_is_type
  have hbody : HasType [betaRedexReducingToNat] (.var 0)
      (_root_.MiniKernel.liftBy 1 0 betaRedexReducingToNat) := by
    apply HasType.var
    simp [lookupType, lookupHome]
  have hstep : HeadStep
      (.app (.lam betaRedexReducingToNat (.var 0)) .zero) .zero := by
    simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero] using
      (HeadStep.beta betaRedexReducingToNat (.var 0) .zero)
  have hresult := beta_variable_application_preserves_typing_convReplacement
    ContextScoped.nil hdomain hreplacement hbody hstep
  rw [_root_.MiniKernel.substTop_liftBy_succ .zero 0 betaRedexReducingToNat] at hresult
  simpa only [_root_.MiniKernel.liftBy_zero] using hresult


theorem HasTypeConv.invert_lambda_general {ctx : List CoreTerm}
    {term ty domain body : CoreTerm} (h : HasTypeConv ctx term ty)
    (hterm : term = .lam domain body) :
    ∃ level codomain, HasTypeConv ctx domain (.sort level) ∧
      HasTypeConv (domain :: ctx) body codomain ∧
      Conv (.pi domain codomain) ty := by
  induction h generalizing domain body with
  | exact h =>
      cases hterm
      cases h with
      | lam hdomain hbody => exact ⟨_, _, .exact hdomain, .exact hbody, Conv.refl _⟩
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      obtain ⟨level, codomain, hdomain, hbody, hsource⟩ := ih hterm
      exact ⟨level, codomain, hdomain, hbody, Conv.trans hsource hconv.1⟩
  | app => cases hterm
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
  | pi => cases hterm
  | lam hdomain hbody ihdomain ihbody =>
      cases hterm
      exact ⟨_, _, hdomain, hbody, Conv.refl _⟩

/- Application syntax is invertible through the conversion closure: the
   argument and the function's Pi type are retained, and only the inferred
   result type may differ by conversion. -/
theorem HasTypeConv.invert_application_general {ctx : List CoreTerm}
    {term ty fn arg : CoreTerm} (h : HasTypeConv ctx term ty)
    (hterm : term = .app fn arg) :
    ∃ domain codomain, HasTypeConv ctx fn (.pi domain codomain) ∧
      HasTypeConv ctx arg domain ∧
      Conv (_root_.MiniKernel.substTop arg codomain) ty := by
  induction h generalizing fn arg with
  | exact hExact =>
      cases hterm
      cases hExact with
      | app hfn harg => exact ⟨_, _, .exact hfn, .exact harg, Conv.refl _⟩
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      obtain ⟨domain, codomain, hfn, harg, hsource⟩ := ih hterm
      exact ⟨domain, codomain, hfn, harg, Conv.trans hsource hconv.1⟩
  | pi => cases hterm
  | lam => cases hterm
  | app hfn harg =>
      cases hterm
      exact ⟨_, _, hfn, harg, Conv.refl _⟩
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

/-- Inversion for a conversion-closed typing derivation of a NatRec term.
Conversion can change its result type, but the eliminator premises remain
available and the computed result type is recorded explicitly. -/
theorem HasTypeConv.invert_natRec_general {ctx : List CoreTerm}
    {term ty motive base step target : CoreTerm}
    (h : HasTypeConv ctx term ty)
    (hterm : term = .natRec motive base step target) :
    ∃ level,
      HasTypeConv ctx motive (.pi .natTy (.sort level)) ∧
      HasTypeConv ctx base (.app motive .zero) ∧
      HasTypeConv ctx step (.pi .natTy
        (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
          (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1))))) ∧
      HasTypeConv ctx target .natTy ∧
      Conv (.app motive target) ty := by
  induction h generalizing motive base step target with
  | exact hExact =>
      cases hterm
      cases hExact with
      | natRec hm hz hs hn =>
          exact ⟨_, .exact hm, .exact hz, .exact hs, .exact hn, Conv.refl _⟩
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      obtain ⟨level, hm, hz, hs, hn, hresult⟩ := ih hterm
      exact ⟨level, hm, hz, hs, hn, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec hm hz hs hn =>
      cases hterm
      exact ⟨_, hm, hz, hs, hn, Conv.refl _⟩
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm

theorem HasTypeConv.invert_unitRec_general {ctx : List CoreTerm}
    {term ty motive proof target : CoreTerm}
    (h : HasTypeConv ctx term ty)
    (hterm : term = .unitRec motive proof target) :
    ∃ level, HasTypeConv ctx motive (.pi .unit (.sort level)) ∧
      HasTypeConv ctx proof (.app motive .star) ∧
      HasTypeConv ctx target .unit ∧ Conv (.app motive target) ty := by
  induction h generalizing motive proof target with
  | exact hexact =>
      cases hterm
      cases hexact with
      | unitRec hm hp hu => exact ⟨_, .exact hm, .exact hp, .exact hu, Conv.refl _⟩
  | @convert _ _ sourceType targetType hbase hconv ih =>
      obtain ⟨level, hm, hp, hu, hresult⟩ := ih hterm
      exact ⟨level, hm, hp, hu, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | lam => cases hterm
  | app => cases hterm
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
  | unitRec hm hp hu => cases hterm; exact ⟨_, hm, hp, hu, Conv.refl _⟩
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm

theorem HasTypeConv.invert_succ_general {ctx : List CoreTerm}
    {term ty number : CoreTerm}
    (h : HasTypeConv ctx term ty)
    (hterm : term = .succ number) :
    HasTypeConv ctx number .natTy ∧ Conv .natTy ty := by
  induction h generalizing number with
  | exact hExact =>
      cases hterm
      cases hExact with
      | succ hnumber => exact ⟨.exact hnumber, Conv.refl _⟩
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      obtain ⟨hnumber, hresult⟩ := ih hterm
      exact ⟨hnumber, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ hnumber =>
      cases hterm
      exact ⟨hnumber, Conv.refl _⟩
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec => cases hterm
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm

theorem HasTypeConv.invert_lambda {ctx : List CoreTerm}
    {domain body expectedDomain expectedCodomain : CoreTerm}
    (h : HasTypeConv ctx (.lam domain body) (.pi expectedDomain expectedCodomain)) :
    ∃ level codomain, HasTypeConv ctx domain (.sort level) ∧
      HasTypeConv (domain :: ctx) body codomain ∧
      Conv (.pi domain codomain) (.pi expectedDomain expectedCodomain) := by
  exact h.invert_lambda_general rfl

theorem HasTypeConv.scoped {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeConv ctx term ty) (hctx : ContextScoped ctx) :
    _root_.MiniKernel.Scoped ctx.length term ∧ _root_.MiniKernel.Scoped ctx.length ty := by
  induction h with
  | exact h => exact h.scoped hctx
  | convert hbase hconv ih => exact ⟨(ih hctx).1, hconv.2.2⟩
  | pi hdomain hcodomain ihdomain ihcodomain =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      simpa [_root_.MiniKernel.Scoped] using
        And.intro (And.intro hd.1 hc.1) trivial
  | sigma hdomain hcodomain ihdomain ihcodomain =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      simpa [_root_.MiniKernel.Scoped, List.length] using
        And.intro (And.intro hd.1 hc.1) trivial
  | lam hdomain hbody ihdomain ihbody =>
      have hd := ihdomain hctx
      have hb := ihbody (.cons hctx hd.1)
      simpa [_root_.MiniKernel.Scoped] using
        And.intro (And.intro hd.1 hb.1) (And.intro hd.1 hb.2)
  | @app sourceCtx domain codomain fn arg hfn harg ihfn iharg =>
      have hf := ihfn hctx
      have ha := iharg hctx
      have hdomain : _root_.MiniKernel.Scoped sourceCtx.length domain := by
        simpa [_root_.MiniKernel.Scoped] using hf.2.1
      have hcodomain : _root_.MiniKernel.Scoped (sourceCtx.length + 1) codomain := by
        simpa [_root_.MiniKernel.Scoped] using hf.2.2
      have hresult := _root_.MiniKernel.substTop_preserves_scoped sourceCtx.length arg codomain
        ha.1 (by simpa [_root_.MiniKernel.Scoped] using hcodomain)
      exact ⟨⟨hf.1, ha.1⟩, by simpa [_root_.MiniKernel.substTop] using hresult⟩
  | @pair sourceCtx domain codomain first second i j hdomain hcodomain hfirst hsecond
      ihdomain ihcodomain ihfirst ihsecond =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      have hf := ihfirst hctx
      have hs := ihsecond hctx
      have hcodomainScope : _root_.MiniKernel.Scoped (sourceCtx.length + 1) codomain := by
        simpa [List.length] using hc.1
      simpa [_root_.MiniKernel.Scoped, List.length, hcodomainScope] using
        And.intro (And.intro hd.1 (And.intro hc.1 (And.intro hf.1 hs.1)))
          (And.intro hd.1 hc.1)
  | fst hpair ihpair =>
      have hp := ihpair hctx
      exact ⟨by simpa [_root_.MiniKernel.Scoped] using hp.1,
        by simpa [_root_.MiniKernel.Scoped] using hp.2.1⟩
  | @snd sourceCtx pair domain codomain hpair ihpair =>
      have hp := ihpair hctx
      refine ⟨by simpa [_root_.MiniKernel.Scoped] using hp.1, ?_⟩
      have hfst : _root_.MiniKernel.Scoped sourceCtx.length (.fst pair) := by
        simpa [_root_.MiniKernel.Scoped] using hp.1
      exact _root_.MiniKernel.substTop_preserves_scoped sourceCtx.length
        (.fst pair) _ hfst hp.2.2
  | succ hn ih => exact ⟨by simpa [_root_.MiniKernel.Scoped] using (ih hctx).1,
      by simp [_root_.MiniKernel.Scoped]⟩
  | @natRec sourceCtx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hM := (ihm hctx).1
      have hZ := (ihz hctx).1
      have hS := (ihs hctx).1
      have hN := (ihn hctx).1
      simpa [_root_.MiniKernel.Scoped] using
        And.intro (And.intro hM (And.intro hZ (And.intro hS hN))) (And.intro hM hN)
  | empty _ => simp [_root_.MiniKernel.Scoped]
  | emptyRec hm hp ihm ihp => simp_all [_root_.MiniKernel.Scoped]
  | unit _ => simp [_root_.MiniKernel.Scoped]
  | star _ => simp [_root_.MiniKernel.Scoped]
  | unitRec hm hp hu ihm ihp ihu => simp_all [_root_.MiniKernel.Scoped]
  | eq ht hl hr iht ihl ihr => simp_all [_root_.MiniKernel.Scoped]
  | refl ht hv iht ihv => simp_all [_root_.MiniKernel.Scoped]
  | eqRec ht hl hm hp hv he iht ihl ihm ihp ihv ihe =>
      simp_all [_root_.MiniKernel.Scoped]

theorem HasTypeConv.natRecZero_preserves_typing
    {ctx : List CoreTerm} {motive base step ty : CoreTerm}
    (hctx : ContextScoped ctx)
    (htyping : HasTypeConv ctx (.natRec motive base step .zero) ty) :
    HasTypeConv ctx base ty := by
  obtain ⟨_, _, hbase, _, _, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hsourceScope := (HasTypeConv.scoped hbase hctx).2
  have htargetScope := (HasTypeConv.scoped htyping hctx).2
  exact .convert hbase ⟨hresult, hsourceScope, htargetScope⟩

theorem HasTypeConv.natRecNumeralZero_preserves_typing
    {ctx : List CoreTerm} {motive base step ty : CoreTerm}
    (hctx : ContextScoped ctx)
    (htyping : HasTypeConv ctx (.natRec motive base step (.natLit 0)) ty) :
    HasTypeConv ctx base ty := by
  obtain ⟨_, _, hbase, _, _, hresult⟩ :=
    htyping.invert_natRec_general rfl
  have hzero : Conv (.app motive .zero) (.app motive (.natLit 0)) :=
    .app (.refl motive) (.symm Conv.natLitZero)
  have hsourceScope := (HasTypeConv.scoped hbase hctx).2
  have htargetScope := (HasTypeConv.scoped htyping hctx).2
  exact .convert hbase ⟨hzero.trans hresult, hsourceScope, htargetScope⟩

theorem HasTypeConv.natRecSucc_preserves_typing
    {ctx : List CoreTerm} {motive base step number ty : CoreTerm}
    (hctx : ContextScoped ctx)
    (htyping : HasTypeConv ctx
      (.natRec motive base step (.succ number)) ty) :
    HasTypeConv ctx
      (.app (.app step number) (.natRec motive base step number)) ty := by
  obtain ⟨_, hmotive, hbase, hstep, htarget, hresultType⟩ :=
    htyping.invert_natRec_general rfl
  obtain ⟨hnumber, _⟩ := htarget.invert_succ_general rfl
  have hrecursive := HasTypeConv.natRec hmotive hbase hstep hnumber
  have hcod : _root_.MiniKernel.substAt number 1
      (_root_.MiniKernel.liftBy 2 0 motive) = _root_.MiniKernel.liftBy 1 0 motive := by
    rw [← _root_.MiniKernel.liftBy_comp_after_lift 1 1 1 0 motive (by omega)]
    exact _root_.MiniKernel.substAt_liftBy_one_cancel number 1
      (_root_.MiniKernel.liftBy 1 0 motive)
  have hdom : _root_.MiniKernel.substAt number 0
      (_root_.MiniKernel.liftBy 1 0 motive) = motive :=
    _root_.MiniKernel.substAt_liftBy_one_cancel number 0 motive
  have hstepAtNumber : HasTypeConv ctx (.app step number)
      (.pi (.app motive number)
        (.app (_root_.MiniKernel.liftBy 1 0 motive)
          (.succ (_root_.MiniKernel.liftBy 1 0 number)))) := by
    simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero, hcod, hdom] using
      (HasTypeConv.app hstep hnumber)
  have hresult := HasTypeConv.app hstepAtNumber hrecursive
  have hresult' : HasTypeConv ctx
      (.app (.app step number) (.natRec motive base step number))
      (.app motive (.succ number)) := by
    simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.substTop_liftBy_succ,
      _root_.MiniKernel.substAt_liftBy_one_cancel] using hresult
  have hsourceScope := (HasTypeConv.scoped hresult' hctx).2
  have htargetScope := (HasTypeConv.scoped htyping hctx).2
  exact .convert hresult' ⟨hresultType, hsourceScope, htargetScope⟩

theorem HasTypeConv.natRecNumeralSucc_preserves_typing
    {ctx : List CoreTerm} {motive base step ty : CoreTerm} {number : Nat}
    (hctx : ContextScoped ctx)
    (htyping : HasTypeConv ctx
      (.natRec motive base step (.natLit (number + 1))) ty) :
    HasTypeConv ctx
      (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number))) ty := by
  obtain ⟨_, hmotive, hbase, hstep, _, hresultType⟩ :=
    htyping.invert_natRec_general rfl
  let numeral : CoreTerm := .natLit number
  have hnumber : HasTypeConv ctx numeral .natTy := .exact (.natLit ctx number)
  have hrecursive := HasTypeConv.natRec hmotive hbase hstep hnumber
  have hcod : _root_.MiniKernel.substAt numeral 1
      (_root_.MiniKernel.liftBy 2 0 motive) = _root_.MiniKernel.liftBy 1 0 motive := by
    rw [← _root_.MiniKernel.liftBy_comp_after_lift 1 1 1 0 motive (by omega)]
    exact _root_.MiniKernel.substAt_liftBy_one_cancel numeral 1
      (_root_.MiniKernel.liftBy 1 0 motive)
  have hdom : _root_.MiniKernel.substAt numeral 0
      (_root_.MiniKernel.liftBy 1 0 motive) = motive :=
    _root_.MiniKernel.substAt_liftBy_one_cancel numeral 0 motive
  have hstepAtNumber : HasTypeConv ctx (.app step numeral)
      (.pi (.app motive numeral)
        (.app (_root_.MiniKernel.liftBy 1 0 motive)
          (.succ (_root_.MiniKernel.liftBy 1 0 numeral)))) := by
    simpa [numeral, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero, hcod, hdom] using
      (HasTypeConv.app hstep hnumber)
  have hresult := HasTypeConv.app hstepAtNumber hrecursive
  have hresult' : HasTypeConv ctx
      (.app (.app step numeral) (.natRec motive base step numeral))
      (.app motive (.succ numeral)) := by
    simpa [numeral, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.substTop_liftBy_succ,
      _root_.MiniKernel.substAt_liftBy_one_cancel] using hresult
  have hcompactEq : Conv (.app motive (.succ numeral))
      (.app motive (.natLit (number + 1))) := by
    exact .app (.refl motive) (.symm (Conv.natLitSucc number))
  have hresultType' := hcompactEq.trans hresultType
  have hsourceScope := (HasTypeConv.scoped hresult' hctx).2
  have htargetScope := (HasTypeConv.scoped htyping hctx).2
  exact .convert hresult' ⟨hresultType', hsourceScope, htargetScope⟩

theorem ContextSubstitution.subst_preserves_typing_fragment_conv
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (hfragment : SubstitutionFragment term)
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextScoped target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeConv target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasTypeConv source term ty) :
    HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | exact hexact =>
      exact ContextSubstitution.subst_preserves_typing_fragment
        hfragment h htarget hfresh hreplacement hexact
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      have hresult := ih hfragment h htarget hfresh hreplacement
      have hcut := h.cutoff_le_target
      have hreplacementScoped :
          _root_.MiniKernel.Scoped (target.length - cutoff) replacement := by
        have htypedScoped := (HasTypeConv.scoped hreplacement htarget).1
        have htypedScoped' : _root_.MiniKernel.Scoped
            ((target.length - cutoff) + cutoff)
              (_root_.MiniKernel.liftBy cutoff 0 replacement) := by
          simpa [Nat.sub_add_cancel hcut] using htypedScoped
        exact (_root_.MiniKernel.scoped_liftBy_iff cutoff 0
          (target.length - cutoff) replacement (Nat.zero_le _)).1 htypedScoped'
      have hdepth : (target.length - cutoff) + cutoff + 1 = sourceCtx.length := by
        have hlen := h.length
        omega
      rw [← hdepth] at hconv
      have hconvSub := hconv.substAt hreplacementScoped
      apply HasTypeConv.convert hresult
      simpa [Nat.sub_add_cancel hcut] using hconvSub
  | @app sourceCtx domain codomain fn arg hfn harg ihfn iharg =>
      cases hfragment with
      | app hfnFragment hargFragment =>
          have hfn' := ihfn hfnFragment h htarget hfresh hreplacement
          have harg' := iharg hargFragment h htarget hfresh hreplacement
          have hfnType : HasTypeConv target
              (_root_.MiniKernel.substAt replacement cutoff fn)
              (.pi (_root_.MiniKernel.substAt replacement cutoff domain)
                (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
            simpa only [_root_.MiniKernel.substAt] using hfn'
          have hresult := HasTypeConv.app hfnType harg'
          change HasTypeConv target
            (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
            (_root_.MiniKernel.substAt replacement cutoff
              (_root_.MiniKernel.substAt arg 0 codomain))
          simp only [_root_.MiniKernel.substAt]
          have hfusion := _root_.MiniKernel.substAt_substAt_fusion
            replacement arg cutoff 0 codomain
          have hfusion' :
              _root_.MiniKernel.substAt replacement cutoff
                  (_root_.MiniKernel.substAt arg 0 codomain) =
                _root_.MiniKernel.substAt
                  (_root_.MiniKernel.substAt replacement cutoff arg) 0
                  (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
            simpa using hfusion
          rw [hfusion']
          exact hresult
  | @succ sourceCtx number hn ih =>
      cases hfragment with
      | succ hnumber =>
          simpa only [_root_.MiniKernel.substAt] using
            HasTypeConv.succ (ih hnumber h htarget hfresh hreplacement)
  | @natRec sourceCtx motive base step targetTerm level hm hz hs hn ihm ihz ihs ihn =>
      cases hfragment with
      | natRec hmFragment hzFragment hsFragment hnFragment =>
          have hm' := ihm hmFragment h htarget hfresh hreplacement
          have hz' := ihz hzFragment h htarget hfresh hreplacement
          have hs' := ihs hsFragment h htarget hfresh hreplacement
          have hn' := ihn hnFragment h htarget hfresh hreplacement
          have hs'' : HasTypeConv target
              (_root_.MiniKernel.substAt replacement cutoff step)
              (.pi .natTy
                (.pi (.app (_root_.MiniKernel.liftBy 1 0
                    (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
                  (.app (_root_.MiniKernel.liftBy 2 0
                    (_root_.MiniKernel.substAt replacement cutoff motive))
                    (.succ (.var 1))))) := by
            have hs''' := hs'
            change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
              (_root_.MiniKernel.substAt replacement cutoff
                (.pi .natTy
                  (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
                    (.app (_root_.MiniKernel.liftBy 2 0 motive)
                      (.succ (.var 1)))))) at hs'''
            simp only [_root_.MiniKernel.substAt] at hs'''
            rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 motive
              (Nat.zero_le _)] at hs'''
            rw [_root_.MiniKernel.substAt_liftBy_commute replacement 2 cutoff 0 motive
              (Nat.zero_le _)] at hs'''
            exact hs'''
          simpa [_root_.MiniKernel.substAt] using
            HasTypeConv.natRec hm' hz' hs'' hn'
  | empty => exact .exact (.empty target)
  | emptyRec hm hp ihm ihp =>
      cases hfragment with
      | emptyRec hmFragment hpFragment =>
          exact .emptyRec
            (ihm hmFragment h htarget hfresh hreplacement)
            (ihp hpFragment h htarget hfresh hreplacement)
  | unit => exact .exact (.unit target)
  | star => exact .exact (.star target)
  | @unitRec sourceCtx motive proof targetTerm level hm hp hu ihm ihp ihu =>
      cases hfragment with
      | unitRec hmFragment hpFragment huFragment =>
          exact .unitRec (ihm hmFragment h htarget hfresh hreplacement)
            (ihp hpFragment h htarget hfresh hreplacement)
            (ihu huFragment h htarget hfresh hreplacement)
  | @eq sourceCtx type left right level ht hl hr iht ihl ihr =>
      cases hfragment with
      | eq htFragment hlFragment hrFragment =>
          exact .eq (iht htFragment h htarget hfresh hreplacement)
            (ihl hlFragment h htarget hfresh hreplacement)
            (ihr hrFragment h htarget hfresh hreplacement)
  | @refl sourceCtx type value level ht hv iht ihv =>
      cases hfragment with
      | refl htFragment hvFragment =>
          simpa only [_root_.MiniKernel.substAt] using
            HasTypeConv.refl (iht htFragment h htarget hfresh hreplacement)
              (ihv hvFragment h htarget hfresh hreplacement)
  | @eqRec sourceCtx type left motive proof value equation level motiveLevel
      ht hl hm hp hv he iht ihl ihm ihp ihv ihe =>
      cases hfragment with
      | eqRec htFragment hlFragment hmFragment hpFragment hvFragment heFragment =>
          have ht' := iht htFragment h htarget hfresh hreplacement
          have hl' := ihl hlFragment h htarget hfresh hreplacement
          have hm' := ihm hmFragment h htarget hfresh hreplacement
          have hp' := ihp hpFragment h htarget hfresh hreplacement
          have hv' := ihv hvFragment h htarget hfresh hreplacement
          have he' := ihe heFragment h htarget hfresh hreplacement
          have hm'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
              (.pi (_root_.MiniKernel.substAt replacement cutoff type)
                (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                    (_root_.MiniKernel.substAt replacement cutoff type))
                  (_root_.MiniKernel.liftBy 1 0
                    (_root_.MiniKernel.substAt replacement cutoff left))
                  (.var 0)) (.sort motiveLevel))) := by
            have hm''' := hm'
            change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
              (_root_.MiniKernel.substAt replacement cutoff
                (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
                  (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hm'''
            simp only [_root_.MiniKernel.substAt] at hm'''
            rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 type
              (Nat.zero_le _)] at hm'''
            rw [_root_.MiniKernel.substAt_liftBy_commute replacement 1 cutoff 0 left
              (Nat.zero_le _)] at hm'''
            exact hm'''
          simpa only [_root_.MiniKernel.substAt] using
            HasTypeConv.eqRec ht' hl' hm'' hp' hv' he'
  | pi => cases hfragment
  | lam => cases hfragment
  | sigma => cases hfragment
  | pair => cases hfragment
  | fst => cases hfragment
  | snd => cases hfragment

theorem convertedReplacement_substitution_at_depth_one_example :
    HasTypeConv [.natTy, .natTy]
      (_root_.MiniKernel.substAt .zero 1 (.var 1))
      (_root_.MiniKernel.substAt .zero 1 betaRedexReducingToNat) := by
  have hremove : ContextSubstitution .zero betaRedexReducingToNat 0
      [betaRedexReducingToNat, .natTy] [.natTy] :=
    ContextSubstitution.remove [.natTy]
  have hsub : ContextSubstitution .zero betaRedexReducingToNat 1
      [.natTy, betaRedexReducingToNat, .natTy] [.natTy, .natTy] := by
    change ContextSubstitution .zero betaRedexReducingToNat 1
      [.natTy, betaRedexReducingToNat, .natTy]
      (_root_.MiniKernel.substAt .zero 0 .natTy :: [.natTy])
    exact ContextSubstitution.extend hremove
  have htarget : ContextScoped [.natTy, .natTy] := by
    exact .cons (.cons .nil trivial) trivial
  have hfresh : _root_.MiniKernel.Scoped 1 betaRedexReducingToNat := by
    simp [_root_.MiniKernel.Scoped, betaRedexReducingToNat]
  have hzero : HasTypeConv [.natTy, .natTy] .zero .natTy :=
    .exact (HasType.zero _)
  have hconversion : ScopedConv 2 .natTy betaRedexReducingToNat := by
    refine ⟨Conv.symm Conv.betaRedexReducingToNat_conv, ?_, ?_⟩
    · simp [_root_.MiniKernel.Scoped]
    · simp [_root_.MiniKernel.Scoped, betaRedexReducingToNat]
  have hreplacement : HasTypeConv [.natTy, .natTy]
      (_root_.MiniKernel.liftBy 1 0 .zero)
      (_root_.MiniKernel.liftBy 1 0 betaRedexReducingToNat) := by
    simpa [_root_.MiniKernel.liftBy, betaRedexReducingToNat] using
      HasTypeConv.convert hzero hconversion
  have hvariable : HasType [.natTy, betaRedexReducingToNat, .natTy]
      (.var 1) betaRedexReducingToNat := by
    apply HasType.var
    simp [lookupType, lookupHome, betaRedexReducingToNat, _root_.MiniKernel.liftBy]
  exact ContextSubstitution.subst_preserves_typing_fragment_conv
    (.var 1) hsub htarget hfresh hreplacement (.exact hvariable)


theorem beta_fragment_conv_preserves_typing_convReplacement
    {ctx : List CoreTerm} {domain replacement body bodyType target : CoreTerm}
    {level : Nat}
    (hctx : ContextScoped ctx)
    (hdomain : HasType ctx domain (.sort level))
    (hreplacement : HasTypeConv ctx replacement domain)
    (hfragment : SubstitutionFragment body)
    (hbody : HasTypeConv (domain :: ctx) body bodyType)
    (hstep : HeadStep (.app (.lam domain body) replacement) target) :
    HasTypeConv ctx target (_root_.MiniKernel.substTop replacement bodyType) := by
  have htarget : target = _root_.MiniKernel.substTop replacement body :=
    HeadStep.beta_target_unique hstep
  rw [htarget]
  have hdomainScoped := (HasType.scoped hdomain hctx).1
  have hreplacement' : HasTypeConv ctx
      (_root_.MiniKernel.liftBy 0 0 replacement)
      (_root_.MiniKernel.liftBy 0 0 domain) := by
    simpa only [_root_.MiniKernel.liftBy_zero] using hreplacement
  have hsubst := ContextSubstitution.subst_preserves_typing_fragment_conv
    hfragment (ContextSubstitution.remove ctx) hctx hdomainScoped hreplacement' hbody
  simpa only [_root_.MiniKernel.substTop] using hsubst


/- A context invariant for extensions whose domain formation itself uses
   conversion-closed typing. The exact `ContextOK` invariant remains available
   for the established exact-syntax substitution theorems. -/
inductive ContextOKConv : List CoreTerm → Prop where
  | nil : ContextOKConv []
  | extend {ctx : List CoreTerm} {domain : CoreTerm} {level : Nat} :
      ContextOKConv ctx →
      HasTypeConv ctx domain (.sort level) →
      ContextOKConv (domain :: ctx)

theorem ContextOKConv.scoped {ctx : List CoreTerm} (h : ContextOKConv ctx) :
    ContextScoped ctx := by
  induction h with
  | nil => exact .nil
  | @extend ctx domain level hctx hdomain ih =>
      exact .cons ih (HasTypeConv.scoped hdomain ih).1

/-- Two contexts related by conversion of one declaration and identical
newer declarations. -/
inductive ContextConversion : List CoreTerm → List CoreTerm → Prop where
  | nil : ContextConversion [] []
  | change {ctx : List CoreTerm} {domain domain' : CoreTerm} :
      ScopedConv ctx.length domain domain' →
      ContextConversion (domain :: ctx) (domain' :: ctx)
  | cons {source target : List CoreTerm} {domain : CoreTerm} :
      ContextConversion source target →
      ContextConversion (domain :: source) (domain :: target)

theorem ContextConversion.length_eq {source target : List CoreTerm}
    (h : ContextConversion source target) : source.length = target.length := by
  induction h with
  | nil => rfl
  | change h => rfl
  | cons h ih => simp [ih]

/-- Corresponding variable lookups in converted contexts have convertible
types. This handles the changed declaration itself and variables on either
side of it. -/
theorem ContextConversion.lookupType
    {source target : List CoreTerm} (h : ContextConversion source target)
    (hsource : ContextScoped source) (htarget : ContextScoped target)
    {index : Nat} {ty : CoreTerm}
    (hlookup : _root_.MiniKernel.DependentPi.lookupType source index = some ty) :
    ∃ targetTy, _root_.MiniKernel.DependentPi.lookupType target index = some targetTy ∧
      ScopedConv source.length ty targetTy := by
  induction h generalizing index ty with
  | nil => cases index <;>
      simp [_root_.MiniKernel.DependentPi.lookupType, lookupHome] at hlookup
  | @change ctx domain domain' hdomains =>
      cases index with
      | zero =>
          change some (_root_.MiniKernel.liftBy 1 0 domain) = some ty at hlookup
          injection hlookup with hty
          subst ty
          have hconv := hdomains.liftBy (amount := 1) (cutoff := 0)
            (Nat.zero_le ctx.length)
          exact ⟨_root_.MiniKernel.liftBy 1 0 domain', by
            simp [_root_.MiniKernel.DependentPi.lookupType, lookupHome], hconv⟩
      | succ index =>
          have htargetLookup : _root_.MiniKernel.DependentPi.lookupType
              (domain' :: ctx) (index + 1) = some ty := by
            simpa [_root_.MiniKernel.DependentPi.lookupType, lookupHome] using hlookup
          exact ⟨ty, htargetLookup,
            ⟨Conv.refl ty, lookupType_scoped hsource hlookup,
              by simpa [List.length] using lookupType_scoped htarget htargetLookup⟩⟩
  | @cons source target domain htail ih =>
      cases index with
      | zero =>
          change some (_root_.MiniKernel.liftBy 1 0 domain) = some ty at hlookup
          injection hlookup with hty
          subst ty
          have htargetLookup : _root_.MiniKernel.DependentPi.lookupType
              (domain :: target) 0 = some (_root_.MiniKernel.liftBy 1 0 domain) := by
            simp [_root_.MiniKernel.DependentPi.lookupType, lookupHome]
          have hsourceLookup : _root_.MiniKernel.DependentPi.lookupType
              (domain :: source) 0 = some (_root_.MiniKernel.liftBy 1 0 domain) := by
            simp [_root_.MiniKernel.DependentPi.lookupType, lookupHome]
          have htargetScope := lookupType_scoped htarget htargetLookup
          simp only [List.length_cons] at htargetScope
          rw [← htail.length_eq] at htargetScope
          exact ⟨_, htargetLookup,
            ⟨Conv.refl _, lookupType_scoped hsource hsourceLookup,
              htargetScope⟩⟩
      | succ index =>
          have hsourceTail : ContextScoped source := by
            cases hsource with
            | cons htail _ => exact htail
          have htargetTail : ContextScoped target := by
            cases htarget with
            | cons htail _ => exact htail
          cases hhome : lookupHome source index with
          | none =>
              simp [_root_.MiniKernel.DependentPi.lookupType, lookupHome, hhome]
                at hlookup
          | some home =>
              simp only [_root_.MiniKernel.DependentPi.lookupType,
                lookupHome, hhome] at hlookup
              injection hlookup with hty
              subst ty
              have htailLookup : _root_.MiniKernel.DependentPi.lookupType source index =
                  some (_root_.MiniKernel.liftBy (index + 1) 0 home) := by
                simp [_root_.MiniKernel.DependentPi.lookupType, hhome]
              obtain ⟨targetTy, htargetLookup, htailConv⟩ :=
                ih hsourceTail htargetTail htailLookup
              cases htargetHome : lookupHome target index with
              | none => simp [_root_.MiniKernel.DependentPi.lookupType, htargetHome] at htargetLookup
              | some targetHome =>
                  simp only [_root_.MiniKernel.DependentPi.lookupType,
                    htargetHome] at htargetLookup
                  injection htargetLookup with htargetTy
                  subst targetTy
                  have htargetFull : _root_.MiniKernel.DependentPi.lookupType
                      (domain :: target) (index + 1) =
                      some (_root_.MiniKernel.liftBy (index + 2) 0 targetHome) := by
                    simp [_root_.MiniKernel.DependentPi.lookupType, lookupHome, htargetHome]
                  have hconv := htailConv.liftBy (amount := 1) (cutoff := 0)
                    (Nat.zero_le source.length)
                  refine ⟨_, htargetFull, ?_⟩
                  simpa [_root_.MiniKernel.liftBy_comp, Nat.add_comm,
                    Nat.add_left_comm, Nat.add_assoc] using hconv

/-- Exact typing is preserved when context declarations are changed along a
`ContextConversion`. -/
theorem HasType.contextConversion
    {source target : List CoreTerm} {term ty : CoreTerm}
    (hrel : ContextConversion source target)
    (hsource : ContextOKConv source) (htarget : ContextOKConv target)
    (htyping : HasType source term ty) : HasTypeConv target term ty := by
  induction htyping generalizing target with
  | sort _ level => exact .exact (.sort target level)
  | @var source index ty hlookup =>
      obtain ⟨targetTy, htargetLookup, htypeConv⟩ :=
        hrel.lookupType hsource.scoped htarget.scoped hlookup
      have htargetVariable : HasType target (.var index) targetTy :=
        .var htargetLookup
      have htargetTypeScope : _root_.MiniKernel.Scoped target.length targetTy := by
        simpa [hrel.length_eq] using htypeConv.2.2
      have htypeConv' : ScopedConv target.length targetTy ty := by
        refine ⟨htypeConv.1.symm, htargetTypeScope, ?_⟩
        simpa [hrel.length_eq] using htypeConv.2.1
      exact .convert (.exact htargetVariable) htypeConv'
  | @pi source domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: source) (domain :: target) :=
        .cons hrel
      have hsource' : ContextOKConv (domain :: source) :=
        .extend hsource (.exact hdomain)
      have htarget' : ContextOKConv (domain :: target) :=
        .extend htarget hdomain'
      exact .pi hdomain' (ihcodomain hrel' hsource' htarget')
  | @sigma source domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: source) (domain :: target) :=
        .cons hrel
      have hsource' : ContextOKConv (domain :: source) :=
        .extend hsource (.exact hdomain)
      have htarget' : ContextOKConv (domain :: target) :=
        .extend htarget hdomain'
      exact .sigma hdomain' (ihcodomain hrel' hsource' htarget')
  | @lam source domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: source) (domain :: target) :=
        .cons hrel
      have hsource' : ContextOKConv (domain :: source) :=
        .extend hsource (.exact hdomain)
      have htarget' : ContextOKConv (domain :: target) :=
        .extend htarget hdomain'
      exact .lam hdomain' (ihbody hrel' hsource' htarget')
  | @app source domain codomain fn arg hfn harg ihfn iharg =>
      exact .app (ihfn hrel hsource htarget) (iharg hrel hsource htarget)
  | @pair source domain codomain first second i j hd hc hf hs ihd ihc ihf ihs =>
      have hd' := ihd hrel hsource htarget
      have hrel' : ContextConversion (domain :: source) (domain :: target) := .cons hrel
      have hsource' : ContextOKConv (domain :: source) := .extend hsource (.exact hd)
      have htarget' : ContextOKConv (domain :: target) := .extend htarget hd'
      have hc' := ihc hrel' hsource' htarget'
      have hf' := ihf hrel hsource htarget
      have hs' := ihs hrel hsource htarget
      exact .pair hd' hc' hf' hs'
  | @fst source pair domain codomain hp ihp => exact .fst (ihp hrel hsource htarget)
  | @snd source pair domain codomain hp ihp => exact .snd (ihp hrel hsource htarget)
  | natTy _ => exact .exact (.natTy target)
  | zero _ => exact .exact (.zero target)
  | natLit _ value => exact .exact (.natLit target value)
  | @succ source number hnumber ihnumber =>
      exact .succ (ihnumber hrel hsource htarget)
  | @natRec source motive base step targetTerm level hm hb hs hn ihm ihb ihs ihn =>
      exact .natRec (ihm hrel hsource htarget) (ihb hrel hsource htarget)
        (ihs hrel hsource htarget) (ihn hrel hsource htarget)
  | empty _ => exact .exact (.empty target)
  | emptyRec hm hp ihm ihp => exact .emptyRec (ihm hrel hsource htarget) (ihp hrel hsource htarget)
  | unit _ => exact .exact (.unit target)
  | star _ => exact .exact (.star target)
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

/-- Conversion-closed dependent typing is preserved when context declarations
are changed along a `ContextConversion`. -/
theorem HasTypeConv.contextConversion
    {source target : List CoreTerm} {term ty : CoreTerm}
    (hrel : ContextConversion source target)
    (hsource : ContextOKConv source) (htarget : ContextOKConv target)
    (htyping : HasTypeConv source term ty) : HasTypeConv target term ty := by
  induction htyping generalizing target with
  | exact hexact => exact HasType.contextConversion hrel hsource htarget hexact
  | @convert source term sourceType targetType hbase hconv ih =>
      have hbase' := ih hrel hsource htarget
      have hconv' : ScopedConv target.length sourceType targetType := by
        simpa [hrel.length_eq] using hconv
      exact .convert hbase' hconv'
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKConv (domain :: ctx) := .extend hsource hdomain
      have htarget' : ContextOKConv (domain :: target) := .extend htarget hdomain'
      exact .pi hdomain' (ihcodomain hrel' hsource' htarget')
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKConv (domain :: ctx) := .extend hsource hdomain
      have htarget' : ContextOKConv (domain :: target) := .extend htarget hdomain'
      exact .sigma hdomain' (ihcodomain hrel' hsource' htarget')
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain hrel hsource htarget
      have hrel' : ContextConversion (domain :: ctx) (domain :: target) := .cons hrel
      have hsource' : ContextOKConv (domain :: ctx) := .extend hsource hdomain
      have htarget' : ContextOKConv (domain :: target) := .extend htarget hdomain'
      exact .lam hdomain' (ihbody hrel' hsource' htarget')
  | app hfn harg ihfn iharg =>
      exact .app (ihfn hrel hsource htarget) (iharg hrel hsource htarget)
  | @pair pairCtx domain codomain first second i j hd hc hf hs ihd ihc ihf ihs =>
      have hd' := ihd hrel hsource htarget
      have hrel' : ContextConversion (domain :: pairCtx) (domain :: target) := .cons hrel
      have hsource' : ContextOKConv (domain :: pairCtx) := .extend hsource hd
      have htarget' : ContextOKConv (domain :: target) := .extend htarget hd'
      exact .pair hd' (ihc hrel' hsource' htarget') (ihf hrel hsource htarget)
        (ihs hrel hsource htarget)
  | fst hp ihp => exact .fst (ihp hrel hsource htarget)
  | snd hp ihp => exact .snd (ihp hrel hsource htarget)
  | succ hnumber ihnumber => exact .succ (ihnumber hrel hsource htarget)
  | natRec hmotive hbase hstep htarget ihmotive ihbase ihstep ihtarget =>
      exact .natRec (ihmotive hrel hsource htarget) (ihbase hrel hsource htarget)
        (ihstep hrel hsource htarget) (ihtarget hrel hsource htarget)
  | empty _ => exact .empty target
  | emptyRec hm hp ihm ihp => exact .emptyRec (ihm hrel hsource htarget) (ihp hrel hsource htarget)
  | unit _ => exact .unit target
  | star _ => exact .star target
  | unitRec hm hp hu ihm ihp ihu =>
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

/-- The newest variable keeps its typing when its declared domain is changed
to a convertible domain. This is the variable case needed when transporting a
body derivation across a reduced binder domain. -/
theorem HasTypeConv.variable_under_converted_head
    {ctx : List CoreTerm} {domain domain' : CoreTerm} {level : Nat}
    (hctx : ContextOKConv ctx)
    (hdomain : HasTypeConv ctx domain (.sort level))
    (hdomain' : HasTypeConv ctx domain' (.sort level))
    (hdomains : Conv domain domain') :
    HasTypeConv (domain' :: ctx) (.var 0)
      (_root_.MiniKernel.liftBy 1 0 domain) := by
  have hdomainConv : ScopedConv ctx.length domain' domain := by
    exact ⟨hdomains.symm,
      (HasTypeConv.scoped hdomain' hctx.scoped).1,
      (HasTypeConv.scoped hdomain hctx.scoped).1⟩
  have hdomainConv' : ScopedConv (ctx.length + 1)
      (_root_.MiniKernel.liftBy 1 0 domain')
      (_root_.MiniKernel.liftBy 1 0 domain) :=
    hdomainConv.liftBy (amount := 1) (cutoff := 0) (Nat.zero_le ctx.length)
  have hvariable : HasTypeConv (domain' :: ctx) (.var 0)
      (_root_.MiniKernel.liftBy 1 0 domain') := by
    exact .exact (.var (by simp [lookupType, lookupHome]))
  exact .convert hvariable hdomainConv'

theorem ContextOK.toContextOKConv {ctx : List CoreTerm} (h : ContextOK ctx) :
    ContextOKConv ctx := by
  induction h with
  | nil => exact .nil
  | @extend ctx domain level hctx hdomain ih =>
      exact .extend ih (.exact hdomain)


theorem weaken_insert_convContext {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    {cutoff : Nat} (hctx : ContextOKConv ctx) (hcut : cutoff ≤ ctx.length)
    (htarget : ContextOKConv (insertContextAt cutoff fresh ctx))
    (h : HasType ctx term ty) :
    HasType (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  induction h generalizing cutoff fresh with
  | sort ctx level => exact HasType.sort _ level
  | @var ctx index ty hlookup =>
      by_cases hbefore : index < cutoff
      · have hweak := insertedEarlierVariable_typed (fresh := fresh) hcut hbefore (.var hlookup)
        simpa [_root_.MiniKernel.liftBy, hbefore] using hweak
      · have hafter : cutoff ≤ index := by omega
        have hweak := insertedLaterVariable_typed (fresh := fresh) hctx.scoped hcut hafter (.var hlookup)
        simpa [_root_.MiniKernel.liftBy, hbefore] using hweak
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKConv (domain :: ctx) := .extend hctx (.exact hdomain)
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextOKConv (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget (.exact hdomainTarget)
      have hcodomainTarget := ihcodomain hbodyCtx hbodyCut hbodyTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.sigma (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain))
        (.sort (sigmaLevel i j))
      exact HasType.sigma hdomainTarget hcodomainTarget
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKConv (domain :: ctx) := .extend hctx (.exact hdomain)
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextOKConv (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget (.exact hdomainTarget)
      have hcodomainTarget := ihcodomain hbodyCtx hbodyCut hbodyTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain))
        (.sort (piLevel i j))
      exact HasType.pi hdomainTarget hcodomainTarget
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKConv (domain :: ctx) := .extend hctx (.exact hdomain)
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextOKConv (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget (.exact hdomainTarget)
      have hbodyTargetTyping := ihbody hbodyCtx hbodyCut hbodyTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.lam (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) body))
        (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
          (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain))
      exact HasType.lam hdomainTarget hbodyTargetTyping
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hfnTarget := ihfn hctx hcut htarget
      have hargTarget := iharg hctx hcut htarget
      have hfnTarget' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff fn)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff domain)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        simpa [_root_.MiniKernel.liftBy] using hfnTarget
      have happTarget := HasType.app hfnTarget' hargTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (.app (_root_.MiniKernel.liftBy 1 cutoff fn)
          (_root_.MiniKernel.liftBy 1 cutoff arg))
        (_root_.MiniKernel.liftBy 1 cutoff (_root_.MiniKernel.substTop arg codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact happTarget
  | @pair ctx domain codomain first second i j hdomain hcodomain hfirst hsecond
      ihdomain ihcodomain ihfirst ihsecond =>
      have hdomainTarget := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKConv (domain :: ctx) := .extend hctx (.exact hdomain)
      have hbodyCut : cutoff + 1 ≤ (domain :: ctx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextOKConv (insertContextAt (cutoff + 1) fresh (domain :: ctx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget (.exact hdomainTarget)
      have hcodomainTarget := ihcodomain hbodyCtx hbodyCut hbodyTarget
      have hfirstTarget := ihfirst hctx hcut htarget
      have hsecondTarget := ihsecond hctx hcut htarget
      have hsecondTarget' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.liftBy 1 cutoff first)
            (_root_.MiniKernel.liftBy 1 (cutoff + 1) codomain)) := by
        change HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff second)
          (_root_.MiniKernel.liftBy 1 cutoff
            (_root_.MiniKernel.substTop first codomain)) at hsecondTarget
        rw [_root_.MiniKernel.liftBy_substTop] at hsecondTarget
        exact hsecondTarget
      exact HasType.pair hdomainTarget hcodomainTarget hfirstTarget hsecondTarget'
  | @fst ctx pair domain codomain hpair ihpair =>
      have hpairTarget := ihpair hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasType.fst hpairTarget
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpairTarget := ihpair hctx hcut htarget
      have hsnd := HasType.snd hpairTarget
      change HasType (insertContextAt cutoff fresh ctx)
        (_root_.MiniKernel.liftBy 1 cutoff (.snd pair))
        (_root_.MiniKernel.liftBy 1 cutoff
          (_root_.MiniKernel.substTop (.fst pair) codomain))
      rw [_root_.MiniKernel.liftBy_substTop]
      exact hsnd
  | natTy ctx => exact HasType.natTy _
  | zero ctx => exact HasType.zero _
  | natLit ctx value => exact HasType.natLit _ value
  | succ h ih =>
      have hweak := ih hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasType.succ hweak
  | @natRec ctx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm hctx hcut htarget
      have hz' := ihz hctx hcut htarget
      have hs' := ihs hctx hcut htarget
      have hn' := ihn hctx hcut htarget
      have hs'' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.liftBy 1 cutoff motive)) (.succ (.var 1))))) := by
        have hs'' := hs'
        change HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff step)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi .natTy
              (.pi (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
                (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))) at hs''
        simp only [_root_.MiniKernel.liftBy] at hs''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff motive (Nat.zero_le _)] at hs''
        rw [← _root_.MiniKernel.liftBy_commute 2 1 0 cutoff motive (Nat.zero_le _)] at hs''
        exact hs''
      exact HasType.natRec hm' hz' hs'' hn'

  | empty _ => exact .empty _
  | emptyRec hm hp ihm ihp => exact .emptyRec (ihm hctx hcut htarget) (ihp hctx hcut htarget)
  | unit _ => exact .unit _
  | star _ => exact .star _
  | @unitRec ctx motive proof target level hm hp hu ihm ihp ihu =>
      have hm' := ihm hctx hcut htarget
      have hp' := ihp hctx hcut htarget
      have hu' := ihu hctx hcut htarget
      simpa [_root_.MiniKernel.liftBy] using HasType.unitRec hm' hp' hu'
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.liftBy] using
        HasType.eq (ihtype hctx hcut htarget) (ihleft hctx hcut htarget)
          (ihright hctx hcut htarget)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.liftBy] using
        HasType.refl (ihtype hctx hcut htarget) (ihvalue hctx hcut htarget)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype hctx hcut htarget
      have hleft' := ihleft hctx hcut htarget
      have hmotive' := ihmotive hctx hcut htarget
      have hproof' := ihproof hctx hcut htarget
      have hvalue' := ihvalue hctx hcut htarget
      have hequation' := ihequation hctx hcut htarget
      have hmotive'' : HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (.pi (_root_.MiniKernel.liftBy 1 cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.liftBy 1 cutoff type))
              (_root_.MiniKernel.liftBy 1 0 (_root_.MiniKernel.liftBy 1 cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasType (insertContextAt cutoff fresh ctx)
          (_root_.MiniKernel.liftBy 1 cutoff motive)
          (_root_.MiniKernel.liftBy 1 cutoff
            (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
              (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))) at hmotive'''
        simp only [_root_.MiniKernel.liftBy] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff type (Nat.zero_le _)] at hmotive'''
        rw [← _root_.MiniKernel.liftBy_commute 1 1 0 cutoff left (Nat.zero_le _)] at hmotive'''
        exact hmotive'''
      simpa [_root_.MiniKernel.liftBy] using
        HasType.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'


theorem HasTypeConv.weaken_insert_convContext {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    {cutoff : Nat} (hctx : ContextOKConv ctx) (hcut : cutoff ≤ ctx.length)
    (htarget : ContextOKConv (insertContextAt cutoff fresh ctx))
    (h : HasTypeConv ctx term ty) :
    HasTypeConv (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  induction h generalizing cutoff fresh with
  | exact h => exact .exact (_root_.MiniKernel.DependentPi.weaken_insert_convContext hctx hcut htarget h)
  | @convert sourceCtx sourceTerm sourceType targetType hbase hconv ih =>
      have hbase' := ih hctx hcut htarget
      exact .convert hbase' (by
        simpa [length_insertContextAt sourceCtx cutoff fresh hcut] using
          hconv.liftBy (amount := 1) (cutoff := cutoff) hcut)
  | @pi sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKConv (domain :: sourceCtx) := .extend hctx hdomain
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextOKConv (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hdomain'
      have hcodomain' := ihcodomain hbodyCtx hbodyCut hbodyTarget
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.pi hdomain' hcodomain'
  | @sigma sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKConv (domain :: sourceCtx) := .extend hctx hdomain
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextOKConv (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hdomain'
      have hcodomain' := ihcodomain hbodyCtx hbodyCut hbodyTarget
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.sigma hdomain' hcodomain'
  | @lam sourceCtx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain hctx hcut htarget
      have hbodyCtx : ContextOKConv (domain :: sourceCtx) := .extend hctx hdomain
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextOKConv (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hdomain'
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
      have hbodyCtx : ContextOKConv (domain :: sourceCtx) := .extend hctx hd
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextOKConv (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .extend htarget hd'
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





theorem HasTypeConv.weaken_insert_scoped {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    {cutoff : Nat} (hctx : ContextScoped ctx) (hcut : cutoff ≤ ctx.length)
    (htarget : ContextScoped (insertContextAt cutoff fresh ctx))
    (h : HasTypeConv ctx term ty) :
    HasTypeConv (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) := by
  induction h generalizing cutoff fresh with
  | exact h => exact .exact (_root_.MiniKernel.DependentPi.weaken_insert_scoped hctx hcut htarget h)
  | @convert sourceCtx sourceTerm sourceType targetType hbase hconv ih =>
      have hbase' := ih hctx hcut htarget
      exact .convert hbase' (by
        simpa [length_insertContextAt sourceCtx cutoff fresh hcut] using
          hconv.liftBy (amount := 1) (cutoff := cutoff) hcut)
  | @pi sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hctx hcut htarget
      have hbodyCtx : ContextScoped (domain :: sourceCtx) := .cons hctx (HasTypeConv.scoped hdomain hctx).1
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextScoped (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hcodomain' := ihcodomain hbodyCtx hbodyCut hbodyTarget
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.pi hdomain' hcodomain'
  | @sigma sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain hctx hcut htarget
      have hbodyCtx : ContextScoped (domain :: sourceCtx) := .cons hctx (HasTypeConv.scoped hdomain hctx).1
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextScoped (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hcodomain' := ihcodomain hbodyCtx hbodyCut hbodyTarget
      simpa [_root_.MiniKernel.liftBy] using HasTypeConv.sigma hdomain' hcodomain'
  | @lam sourceCtx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain hctx hcut htarget
      have hbodyCtx : ContextScoped (domain :: sourceCtx) := .cons hctx (HasTypeConv.scoped hdomain hctx).1
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]
        omega
      have hbodyTarget :
          ContextScoped (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .cons htarget (HasTypeConv.scoped hdomain' htarget).1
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
      have hbodyCtx : ContextScoped (domain :: sourceCtx) := .cons hctx (HasTypeConv.scoped hd hctx).1
      have hbodyCut : cutoff + 1 ≤ (domain :: sourceCtx).length := by
        simp only [List.length_cons]; omega
      have hbodyTarget :
          ContextScoped (insertContextAt (cutoff + 1) fresh (domain :: sourceCtx)) := by
        rw [insertContextAt_under_binder]
        exact .cons htarget (HasTypeConv.scoped hd' htarget).1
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




theorem HasTypeConv.weaken_insert {ctx : List CoreTerm} {term ty fresh : CoreTerm}
    {cutoff : Nat} (hctx : ContextOK ctx) (hcut : cutoff ≤ ctx.length)
    (htarget : ContextOK (insertContextAt cutoff fresh ctx))
    (h : HasTypeConv ctx term ty) :
    HasTypeConv (insertContextAt cutoff fresh ctx)
      (_root_.MiniKernel.liftBy 1 cutoff term)
      (_root_.MiniKernel.liftBy 1 cutoff ty) :=
  h.weaken_insert_convContext hctx.toContextOKConv hcut htarget.toContextOKConv


theorem ContextOKConv.insert {ctx : List CoreTerm} {cutoff : Nat}
    {fresh : CoreTerm} {level : Nat} (hctx : ContextOKConv ctx)
    (hcut : cutoff ≤ ctx.length)
    (hfresh : HasTypeConv (ctx.drop cutoff) fresh (.sort level)) :
    ContextOKConv (insertContextAt cutoff fresh ctx) := by
  induction cutoff generalizing ctx fresh level hctx with
  | zero =>
      simpa [insertContextAt] using (ContextOKConv.extend hctx hfresh)
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons domain tail =>
          cases hctx with
          | extend htail hdomain =>
              have htailCut : cutoff ≤ tail.length := by
                simp only [List.length_cons] at hcut
                omega
              have hfreshTail :
                  HasTypeConv (tail.drop cutoff) fresh (.sort level) := by
                simpa using hfresh
              have htargetTail := ih htail htailCut hfreshTail
              have hdomainTarget := HasTypeConv.weaken_insert_convContext
                htail htailCut htargetTail hdomain
              simpa [insertContextAt] using
                (ContextOKConv.extend htargetTail hdomainTarget)

theorem ContextSubstitution.subst_preserves_typing_convContext
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKConv target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasType target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasType source term ty) :
    HasType target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | sort ctx level => exact HasType.sort target level
  | @var ctx index ty hlookup =>
      exact h.substAt_variable_preserves_typing htarget.scoped hfresh
        hreplacement (.var hlookup)
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget (.exact hdomain')
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := _root_.MiniKernel.DependentPi.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasType.sigma hdomain' hcodomain'
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget (.exact hdomain')
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := _root_.MiniKernel.DependentPi.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasType.pi hdomain' hcodomain'
  | @pair ctx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget (.exact hdomain')
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := _root_.MiniKernel.DependentPi.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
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
      have hsecond'' : HasType target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasType target (_root_.MiniKernel.substAt replacement cutoff second)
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
        HasType.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst ctx pair domain codomain hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasType.fst (ihpair h htarget hfresh hreplacement)
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasType.snd hpair'
      change HasType target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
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
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget (.exact hdomain')
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := _root_.MiniKernel.DependentPi.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasType.lam hdomain' hbody'
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasType.app hfn' harg'
      change HasType target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 codomain))
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 codomain) =
          _root_.MiniKernel.substAt (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa using hfusion
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | natTy ctx => exact HasType.natTy target
  | zero ctx => exact HasType.zero target
  | natLit ctx value => exact HasType.natLit target value
  | succ h ih =>
      have hnumber := ih h htarget hfresh hreplacement
      simpa [_root_.MiniKernel.substAt] using HasType.succ hnumber
  | @natRec ctx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasType target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasType target (_root_.MiniKernel.substAt replacement cutoff step)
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
      simpa [_root_.MiniKernel.substAt] using HasType.natRec hm' hz' hs'' hn'
  | empty _ => exact HasType.empty target
  | emptyRec hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using HasType.emptyRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
  | unit _ => exact .unit _
  | star _ => exact .star _
  | @unitRec ctx motive proof target level hm hp hu ihm ihp ihu =>
      have hm' := ihm h htarget hfresh hreplacement
      have hp' := ihp h htarget hfresh hreplacement
      have hu' := ihu h htarget hfresh hreplacement
      simpa [_root_.MiniKernel.substAt] using HasType.unitRec hm' hp' hu'



  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        HasType.eq (ihtype h htarget hfresh hreplacement)
          (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasType.refl (ihtype h htarget hfresh hreplacement)
          (ihvalue h htarget hfresh hreplacement)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasType target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasType target (_root_.MiniKernel.substAt replacement cutoff motive)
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
        HasType.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'





theorem ContextSubstitution.subst_preserves_typing_scoped
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextScoped target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasType target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasType source term ty) :
    HasType target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | sort ctx level => exact HasType.sort target level
  | @var ctx index ty hlookup =>
      exact h.substAt_variable_preserves_typing htarget hfresh
        hreplacement (.var hlookup)
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasType.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := _root_.MiniKernel.DependentPi.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasType.sigma hdomain' hcodomain'
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasType.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := _root_.MiniKernel.DependentPi.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasType.pi hdomain' hcodomain'
  | @pair ctx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasType.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := _root_.MiniKernel.DependentPi.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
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
      have hsecond'' : HasType target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasType target (_root_.MiniKernel.substAt replacement cutoff second)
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
        HasType.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst ctx pair domain codomain hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasType.fst (ihpair h htarget hfresh hreplacement)
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasType.snd hpair'
      change HasType target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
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
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' : HasType target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasType.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := _root_.MiniKernel.DependentPi.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasType
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasType.lam hdomain' hbody'
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasType.app hfn' harg'
      change HasType target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 codomain))
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 codomain) =
          _root_.MiniKernel.substAt (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa using hfusion
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | natTy ctx => exact HasType.natTy target
  | zero ctx => exact HasType.zero target
  | natLit ctx value => exact HasType.natLit target value
  | succ h ih =>
      have hnumber := ih h htarget hfresh hreplacement
      simpa [_root_.MiniKernel.substAt] using HasType.succ hnumber
  | @natRec ctx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasType target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasType target (_root_.MiniKernel.substAt replacement cutoff step)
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
      simpa [_root_.MiniKernel.substAt] using HasType.natRec hm' hz' hs'' hn'
  | empty _ => exact HasType.empty target
  | emptyRec hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using HasType.emptyRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
  | unit _ => exact .unit _
  | star _ => exact .star _
  | @unitRec ctx motive proof target level hm hp hu ihm ihp ihu =>
      have hm' := ihm h htarget hfresh hreplacement
      have hp' := ihp h htarget hfresh hreplacement
      have hu' := ihu h htarget hfresh hreplacement
      simpa [_root_.MiniKernel.substAt] using HasType.unitRec hm' hp' hu'



  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        HasType.eq (ihtype h htarget hfresh hreplacement)
          (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasType.refl (ihtype h htarget hfresh hreplacement)
          (ihvalue h htarget hfresh hreplacement)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasType target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasType target (_root_.MiniKernel.substAt replacement cutoff motive)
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
        HasType.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'




theorem ContextSubstitution.subst_preserves_typing_convContext_convReplacement
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKConv target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeConv target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasType source term ty) :
    HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | sort ctx level => exact .exact (HasType.sort target level)
  | @var ctx index ty hlookup =>
      exact h.substAt_variable_preserves_typing_convReplacement htarget.scoped hfresh
        hreplacement (.var hlookup)
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.sigma hdomain' hcodomain'
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.pi hdomain' hcodomain'
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.lam hdomain' hbody'
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasTypeConv.app hfn' harg'
      change HasTypeConv target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 codomain))
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 codomain) =
          _root_.MiniKernel.substAt (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa using hfusion
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | @pair ctx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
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
      have hsecond'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff second)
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
        HasTypeConv.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst ctx pair domain codomain hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.fst (ihpair h htarget hfresh hreplacement)
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasTypeConv.snd hpair'
      change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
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
  | natTy ctx => exact .exact (HasType.natTy target)
  | zero ctx => exact .exact (HasType.zero target)
  | natLit ctx value => exact .exact (HasType.natLit target value)
  | succ h ih =>
      have hnumber := ih h htarget hfresh hreplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.succ hnumber
  | @natRec ctx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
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
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.natRec hm' hz' hs'' hn'
  | empty _ => exact .exact (HasType.empty target)
  | emptyRec hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.emptyRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
  | unit _ => exact .exact (.unit target)
  | star _ => exact .exact (.star target)
  | @unitRec ctx motive proof target level hm hp hu ihm ihp ihu =>
      exact .unitRec (ihm h htarget hfresh hreplacement)
        (ihp h htarget hfresh hreplacement) (ihu h htarget hfresh hreplacement)
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.eq (ihtype h htarget hfresh hreplacement)
          (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.refl (ihtype h htarget hfresh hreplacement)
          (ihvalue h htarget hfresh hreplacement)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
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
        HasTypeConv.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'







theorem ContextSubstitution.subst_preserves_typing_scoped_convReplacement
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextScoped target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeConv target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasType source term ty) :
    HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | sort ctx level => exact .exact (HasType.sort target level)
  | @var ctx index ty hlookup =>
      exact h.substAt_variable_preserves_typing_convReplacement htarget hfresh
        hreplacement (.var hlookup)
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.sigma hdomain' hcodomain'
  | @pi ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.pi hdomain' hcodomain'
  | @lam ctx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.lam hdomain' hbody'
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasTypeConv.app hfn' harg'
      change HasTypeConv target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 codomain))
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 codomain) =
          _root_.MiniKernel.substAt (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa using hfusion
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | @pair ctx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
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
      have hsecond'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff second)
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
        HasTypeConv.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst ctx pair domain codomain hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.fst (ihpair h htarget hfresh hreplacement)
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasTypeConv.snd hpair'
      change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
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
  | natTy ctx => exact .exact (HasType.natTy target)
  | zero ctx => exact .exact (HasType.zero target)
  | natLit ctx value => exact .exact (HasType.natLit target value)
  | succ h ih =>
      have hnumber := ih h htarget hfresh hreplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.succ hnumber
  | @natRec ctx motive base step target level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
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
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.natRec hm' hz' hs'' hn'
  | empty _ => exact .exact (HasType.empty target)
  | emptyRec hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.emptyRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
  | unit _ => exact .exact (.unit target)
  | star _ => exact .exact (.star target)
  | @unitRec ctx motive proof target level hm hp hu ihm ihp ihu =>
      exact .unitRec (ihm h htarget hfresh hreplacement)
        (ihp h htarget hfresh hreplacement) (ihu h htarget hfresh hreplacement)
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.eq (ihtype h htarget hfresh hreplacement)
          (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.refl (ihtype h htarget hfresh hreplacement)
          (ihvalue h htarget hfresh hreplacement)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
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
        HasTypeConv.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'






theorem ContextSubstitution.subst_preserves_typing_conv
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextOKConv target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeConv target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasTypeConv source term ty) :
    HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | exact hterm =>
      exact h.subst_preserves_typing_convContext_convReplacement htarget hfresh hreplacement hterm
  | @convert sourceCtx sourceTerm sourceType targetType hterm hconv ih =>
      have hresult := ih h htarget hfresh hreplacement
      have hcut := h.cutoff_le_target
      have hreplacementScoped : _root_.MiniKernel.Scoped (target.length - cutoff) replacement := by
        have htypedScoped := (HasTypeConv.scoped hreplacement htarget.scoped).1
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
      apply HasTypeConv.convert hresult
      simpa [Nat.sub_add_cancel hcut] using hconvSub
  | @pi sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv (_root_.MiniKernel.substAt replacement cutoff domain :: target) := .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_convContext
        (cutoff := 0) (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.pi hdomain' hcodomain'
  | @lam sourceCtx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv (_root_.MiniKernel.substAt replacement cutoff domain :: target) := .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_convContext
        (cutoff := 0) (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.lam hdomain' hbody'
  | app hfn harg ihfn iharg =>
      rename_i domain codomain fn arg
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasTypeConv.app hfn' harg'
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 codomain) =
          _root_.MiniKernel.substAt (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa using hfusion
      change HasTypeConv target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 codomain))
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.sigma hdomain' hcodomain'
  | @pair ctx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextOKConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend htarget hdomain'
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_convContext (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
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
      have hsecond'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff second)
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
        HasTypeConv.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst ctx pair domain codomain hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.fst (ihpair h htarget hfresh hreplacement)
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasTypeConv.snd hpair'
      change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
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
  | succ hn ih =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.succ (ih h htarget hfresh hreplacement)
  | @natRec sourceCtx motive base step targetTerm level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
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
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.natRec hm' hz' hs'' hn'

  | empty _ => exact .exact (HasType.empty target)
  | emptyRec hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.emptyRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
  | unit _ => exact .unit target
  | star _ => exact .star target
  | unitRec hm hp hu ihm ihp ihu =>
      exact .unitRec (ihm h htarget hfresh hreplacement)
        (ihp h htarget hfresh hreplacement) (ihu h htarget hfresh hreplacement)
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.eq (ihtype h htarget hfresh hreplacement)
          (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.refl (ihtype h htarget hfresh hreplacement)
          (ihvalue h htarget hfresh hreplacement)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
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
        HasTypeConv.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'








/-- Conversion-closed beta preservation for an application whose function is
a lambda. Pi injectivity aligns the lambda's domain and codomain with the
function type recovered from application inversion; full-syntax substitution
then types the contracted body. -/

theorem ContextSubstitution.subst_preserves_typing_scoped_conv
    {replacement fresh : CoreTerm} {cutoff : Nat}
    {source target : List CoreTerm} {term ty : CoreTerm}
    (h : ContextSubstitution replacement fresh cutoff source target)
    (htarget : ContextScoped target)
    (hfresh : _root_.MiniKernel.Scoped (target.length - cutoff) fresh)
    (hreplacement : HasTypeConv target (_root_.MiniKernel.liftBy cutoff 0 replacement)
      (_root_.MiniKernel.liftBy cutoff 0 fresh))
    (hterm : HasTypeConv source term ty) :
    HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff term)
      (_root_.MiniKernel.substAt replacement cutoff ty) := by
  induction hterm generalizing replacement fresh cutoff target with
  | exact hterm =>
      exact h.subst_preserves_typing_scoped_convReplacement htarget hfresh hreplacement hterm
  | @convert sourceCtx sourceTerm sourceType targetType hterm hconv ih =>
      have hresult := ih h htarget hfresh hreplacement
      have hcut := h.cutoff_le_target
      have hreplacementScoped : _root_.MiniKernel.Scoped (target.length - cutoff) replacement := by
        have htypedScoped := (HasTypeConv.scoped hreplacement htarget).1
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
      apply HasTypeConv.convert hresult
      simpa [Nat.sub_add_cancel hcut] using hconvSub
  | @pi sourceCtx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' := ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped (_root_.MiniKernel.substAt replacement cutoff domain :: target) := .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_scoped
        (cutoff := 0) (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.pi hdomain' hcodomain'
  | @lam sourceCtx domain body codomain i hdomain hbody ihdomain ihbody =>
      have hdomain' := ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped (_root_.MiniKernel.substAt replacement cutoff domain :: target) := .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: sourceCtx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_scoped
        (cutoff := 0) (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hbody' := ihbody hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.lam hdomain' hbody'
  | app hfn harg ihfn iharg =>
      rename_i domain codomain fn arg
      have hfn' := ihfn h htarget hfresh hreplacement
      have harg' := iharg h htarget hfresh hreplacement
      have happ' := HasTypeConv.app hfn' harg'
      have hfusion := _root_.MiniKernel.substAt_substAt_fusion
        replacement arg cutoff 0 codomain
      have hfusion' : _root_.MiniKernel.substAt replacement cutoff
            (_root_.MiniKernel.substAt arg 0 codomain) =
          _root_.MiniKernel.substAt (_root_.MiniKernel.substAt replacement cutoff arg) 0
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain) := by
        simpa using hfusion
      change HasTypeConv target
        (_root_.MiniKernel.substAt replacement cutoff (.app fn arg))
        (_root_.MiniKernel.substAt replacement cutoff
          (_root_.MiniKernel.substAt arg 0 codomain))
      rw [hfusion']
      simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.substTop] using happ'
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using
          ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
          (_root_.MiniKernel.substAt replacement cutoff domain :: target)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 replacement)
          (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
        simpa [insertContextAt, _root_.MiniKernel.liftBy_comp] using hbodyReplacement0
      have hbodyFresh : _root_.MiniKernel.Scoped
          ((domain :: target).length - (cutoff + 1)) fresh := by
        simpa [List.length] using hfresh
      have hcodomain' := ihcodomain hbodyRel hbodyCtx hbodyFresh hbodyReplacement
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.sigma hdomain' hcodomain'
  | @pair ctx domain codomain first second i j
      hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      have hdomain' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff domain)
          (.sort i) := by
        simpa [_root_.MiniKernel.substAt] using ihdomain h htarget hfresh hreplacement
      have hbodyCtx : ContextScoped
          (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .cons htarget (HasTypeConv.scoped hdomain' htarget).1
      have hbodyRel : ContextSubstitution replacement fresh (cutoff + 1)
          (domain :: ctx) (_root_.MiniKernel.substAt replacement cutoff domain :: target) :=
        .extend h
      have hbodyReplacement0 := HasTypeConv.weaken_insert_scoped (cutoff := 0)
        (fresh := _root_.MiniKernel.substAt replacement cutoff domain)
        htarget (Nat.zero_le _) hbodyCtx hreplacement
      have hbodyReplacement : HasTypeConv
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
      have hsecond'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff second)
          (_root_.MiniKernel.substTop
            (_root_.MiniKernel.substAt replacement cutoff first)
            (_root_.MiniKernel.substAt replacement (cutoff + 1) codomain)) := by
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff second)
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
        HasTypeConv.pair hdomain' hcodomain' hfirst' hsecond''
  | @fst ctx pair domain codomain hpair ihpair =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.fst (ihpair h htarget hfresh hreplacement)
  | @snd ctx pair domain codomain hpair ihpair =>
      have hpair' := ihpair h htarget hfresh hreplacement
      have hsnd' := HasTypeConv.snd hpair'
      change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff (.snd pair))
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
  | succ hn ih =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.succ (ih h htarget hfresh hreplacement)
  | @natRec sourceCtx motive base step targetTerm level hm hz hs hn ihm ihz ihs ihn =>
      have hm' := ihm h htarget hfresh hreplacement
      have hz' := ihz h htarget hfresh hreplacement
      have hs' := ihs h htarget hfresh hreplacement
      have hn' := ihn h htarget hfresh hreplacement
      have hs'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
          (.pi .natTy
            (.pi (.app (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.var 0))
              (.app (_root_.MiniKernel.liftBy 2 0
                (_root_.MiniKernel.substAt replacement cutoff motive)) (.succ (.var 1))))) := by
        have hs''' := hs'
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff step)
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
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.natRec hm' hz' hs'' hn'

  | empty _ => exact .exact (HasType.empty target)
  | emptyRec hm hp ihm ihp =>
      simpa [_root_.MiniKernel.substAt] using HasTypeConv.emptyRec
        (ihm h htarget hfresh hreplacement) (ihp h htarget hfresh hreplacement)
  | unit _ => exact .unit target
  | star _ => exact .star target
  | unitRec hm hp hu ihm ihp ihu =>
      exact .unitRec (ihm h htarget hfresh hreplacement)
        (ihp h htarget hfresh hreplacement) (ihu h htarget hfresh hreplacement)
  | @eq ctx type left right level htype hleft hright ihtype ihleft ihright =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.eq (ihtype h htarget hfresh hreplacement)
          (ihleft h htarget hfresh hreplacement)
          (ihright h htarget hfresh hreplacement)
  | @refl ctx type value level htype hvalue ihtype ihvalue =>
      simpa [_root_.MiniKernel.substAt] using
        HasTypeConv.refl (ihtype h htarget hfresh hreplacement)
          (ihvalue h htarget hfresh hreplacement)
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      have htype' := ihtype h htarget hfresh hreplacement
      have hleft' := ihleft h htarget hfresh hreplacement
      have hmotive' := ihmotive h htarget hfresh hreplacement
      have hproof' := ihproof h htarget hfresh hreplacement
      have hvalue' := ihvalue h htarget hfresh hreplacement
      have hequation' := ihequation h htarget hfresh hreplacement
      have hmotive'' : HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
          (.pi (_root_.MiniKernel.substAt replacement cutoff type)
            (.pi (.eq (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff type))
              (_root_.MiniKernel.liftBy 1 0
                (_root_.MiniKernel.substAt replacement cutoff left))
              (.var 0)) (.sort motiveLevel))) := by
        have hmotive''' := hmotive'
        change HasTypeConv target (_root_.MiniKernel.substAt replacement cutoff motive)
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
        HasTypeConv.eqRec htype' hleft' hmotive'' hproof' hvalue' hequation'








/-- Conversion-closed beta preservation for an application whose function is
a lambda. Pi injectivity aligns the lambda's domain and codomain with the
function type recovered from application inversion; full-syntax substitution
then types the contracted body. -/
theorem beta_application_preserves_typing_conv
    {ctx : List CoreTerm} {domain body arg ty : CoreTerm}
    (hctx : ContextOKConv ctx)
    (htyping : HasTypeConv ctx (.app (.lam domain body) arg) ty) :
    HasTypeConv ctx (_root_.MiniKernel.substTop arg body) ty := by
  obtain ⟨functionDomain, functionCodomain, hfunction, hargument, hresult⟩ :=
    htyping.invert_application_general rfl
  obtain ⟨level, bodyCodomain, hdomain, hbody, hfunctionPi⟩ :=
    hfunction.invert_lambda_general rfl
  obtain ⟨hdomainConv, hcodomainConv⟩ := Conv.pi_components hfunctionPi
  have hdomainScope : _root_.MiniKernel.Scoped ctx.length domain :=
    (HasTypeConv.scoped hdomain hctx.scoped).1
  have hfunctionDomainScope : _root_.MiniKernel.Scoped ctx.length functionDomain :=
    (HasTypeConv.scoped hargument hctx.scoped).2
  have hargumentAtLambdaDomain : HasTypeConv ctx arg domain :=
    .convert hargument ⟨Conv.symm hdomainConv,
      hfunctionDomainScope, hdomainScope⟩
  have hreplacement : HasTypeConv ctx
      (_root_.MiniKernel.liftBy 0 0 arg)
      (_root_.MiniKernel.liftBy 0 0 domain) := by
    simpa only [_root_.MiniKernel.liftBy_zero] using hargumentAtLambdaDomain
  have hbodyContext : ContextOKConv (domain :: ctx) :=
    .extend hctx hdomain
  have hbodySubstitution := ContextSubstitution.subst_preserves_typing_conv
    (ContextSubstitution.remove ctx) hctx hdomainScope hreplacement hbody
  have hbodySubstitution' : HasTypeConv ctx
      (_root_.MiniKernel.substTop arg body)
      (_root_.MiniKernel.substTop arg bodyCodomain) := by
    simpa only [_root_.MiniKernel.substTop] using hbodySubstitution
  have hcodomainAfterSubstitution : Conv
      (_root_.MiniKernel.substTop arg bodyCodomain)
      (_root_.MiniKernel.substTop arg functionCodomain) := by
    simpa only [_root_.MiniKernel.substTop] using
      hcodomainConv.substAt arg 0
  have hresultType : Conv
      (_root_.MiniKernel.substTop arg bodyCodomain) ty :=
    hcodomainAfterSubstitution.trans hresult
  have hsourceScope := (HasTypeConv.scoped hbodySubstitution' hctx.scoped).2
  have htargetScope := (HasTypeConv.scoped htyping hctx.scoped).2
  exact .convert hbodySubstitution'
    ⟨hresultType, hsourceScope, htargetScope⟩

theorem HasTypeConv.unitRecTarget_preserves_typing
    {ctx : List CoreTerm} {motive proof target target' ty : CoreTerm}
    (hctx : ContextScoped ctx)
    (htyping : HasTypeConv ctx (.unitRec motive proof target) ty)
    (hstep : CompatibleStep target target')
    (htarget : HasTypeConv ctx target' .unit) :
    HasTypeConv ctx (.unitRec motive proof target') ty := by
  obtain ⟨_, hm, hp, _, hresult⟩ := htyping.invert_unitRec_general rfl
  have hresult' := HasTypeConv.unitRec hm hp htarget
  have hresultType := (Conv.app (.refl _) hstep.toConv.symm).trans hresult
  exact .convert hresult' ⟨hresultType,
    (HasTypeConv.scoped hresult' hctx).2, (HasTypeConv.scoped htyping hctx).2⟩

theorem HasTypeConv.unitRecStar_preserves_typing
    {ctx : List CoreTerm} {motive proof ty : CoreTerm}
    (hctx : ContextScoped ctx)
    (htyping : HasTypeConv ctx (.unitRec motive proof .star) ty) :
    HasTypeConv ctx proof ty := by
  obtain ⟨_, _, hp, _, hresult⟩ := htyping.invert_unitRec_general rfl
  exact .convert hp ⟨hresult, (HasTypeConv.scoped hp hctx).2,
    (HasTypeConv.scoped htyping hctx).2⟩

theorem HasTypeConv.invert_eq_general
    {ctx : List CoreTerm} {term ty type left right : CoreTerm}
    (h : HasTypeConv ctx term ty) (hterm : term = .eq type left right) :
    ∃ level, HasTypeConv ctx type (.sort level) ∧
      HasTypeConv ctx left type ∧ HasTypeConv ctx right type ∧
      Conv (.sort level) ty := by
  induction h generalizing type left right with
  | exact hexact =>
      cases hterm
      cases hexact with
      | eq htype hleft hright =>
          exact ⟨_, .exact htype, .exact hleft, .exact hright, Conv.refl _⟩
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      obtain ⟨level, htype, hleft, hright, hresult⟩ := ih hterm
      exact ⟨level, htype, hleft, hright, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | lam => cases hterm
  | app => cases hterm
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

theorem HasTypeConv.invert_refl_general
    {ctx : List CoreTerm} {term ty type value : CoreTerm}
    (h : HasTypeConv ctx term ty) (hterm : term = .refl type value) :
    ∃ level, HasTypeConv ctx type (.sort level) ∧
      HasTypeConv ctx value type ∧ Conv (.eq type value value) ty := by
  induction h generalizing type value with
  | exact hexact =>
      cases hterm
      cases hexact with
      | refl htype hvalue =>
          exact ⟨_, .exact htype, .exact hvalue, Conv.refl _⟩
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      obtain ⟨level, htype, hvalue, hresult⟩ := ih hterm
      exact ⟨level, htype, hvalue, Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | lam => cases hterm
  | app => cases hterm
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

theorem HasTypeConv.invert_emptyRec_general
    {ctx : List CoreTerm} {term ty motive proof : CoreTerm}
    (h : HasTypeConv ctx term ty) (hterm : term = .emptyRec motive proof) :
    ∃ level, HasTypeConv ctx motive (.sort level) ∧
      HasTypeConv ctx proof .empty ∧ Conv motive ty := by
  induction h generalizing motive proof with
  | exact hexact =>
      cases hterm
      cases hexact with
      | emptyRec hm hp => exact ⟨_, .exact hm, .exact hp, Conv.refl _⟩
  | @convert _ _ sourceType targetType hbase hconv ih =>
      obtain ⟨level, hm, hp, hresult⟩ := ih hterm
      exact ⟨level, hm, hp, hresult.trans hconv.1⟩
  | pi => cases hterm
  | lam => cases hterm
  | app => cases hterm
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd => cases hterm
  | succ => cases hterm
  | natRec => cases hterm
  | empty => cases hterm
  | emptyRec hm hp =>
      cases hterm
      exact ⟨_, hm, hp, Conv.refl _⟩
  | unit => cases hterm
  | star => cases hterm
  | unitRec => cases hterm
  | eq => cases hterm
  | refl => cases hterm
  | eqRec => cases hterm

theorem HasTypeConv.invert_eqRec_general
    {ctx : List CoreTerm} {term ty type left motive proof value equation : CoreTerm}
    (h : HasTypeConv ctx term ty)
    (hterm : term = .eqRec type left motive proof value equation) :
    ∃ level motiveLevel,
      HasTypeConv ctx type (.sort level) ∧ HasTypeConv ctx left type ∧
      HasTypeConv ctx motive (.pi type
        (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel))) ∧
      HasTypeConv ctx proof (.app (.app motive left) (.refl type left)) ∧
      HasTypeConv ctx value type ∧ HasTypeConv ctx equation (.eq type left value) ∧
      Conv (.app (.app motive value) equation) ty := by
  induction h generalizing type left motive proof value equation with
  | exact hexact =>
      cases hterm
      cases hexact with
      | eqRec htype hleft hmotive hproof hvalue hequation =>
          exact ⟨_, _, .exact htype, .exact hleft, .exact hmotive, .exact hproof,
            .exact hvalue, .exact hequation, Conv.refl _⟩
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      obtain ⟨level, motiveLevel, htype, hleft, hmotive, hproof, hvalue,
        hequation, hresult⟩ := ih hterm
      exact ⟨level, motiveLevel, htype, hleft, hmotive, hproof, hvalue, hequation,
        Conv.trans hresult hconv.1⟩
  | pi => cases hterm
  | lam => cases hterm
  | app => cases hterm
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

/-- A conversion-closed derivation for a pair exposes the Sigma annotation and
both components, with a conversion for the resulting Sigma type. -/
theorem HasTypeConv.invert_pair_general
    {ctx : List CoreTerm} {term ty type first second : CoreTerm}
    (h : HasTypeConv ctx term ty) (hterm : term = .pair type first second) :
    ∃ i j domain codomain, type = .sigma domain codomain ∧
      HasTypeConv ctx domain (.sort i) ∧
      HasTypeConv (domain :: ctx) codomain (.sort j) ∧
      HasTypeConv ctx first domain ∧
      HasTypeConv ctx second (_root_.MiniKernel.substTop first codomain) ∧
      Conv (.sigma domain codomain) ty := by
  induction h generalizing type first second with
  | exact hexact =>
      cases hterm
      cases hexact with
      | pair hdomain hcodomain hfirst hsecond =>
          exact ⟨_, _, _, _, rfl, .exact hdomain, .exact hcodomain,
            .exact hfirst, .exact hsecond, Conv.refl _⟩
  | @convert _ _ sourceType targetType hbase hconv ih =>
      obtain ⟨i, j, domain, codomain, htype, hdomain, hcodomain,
        hfirst, hsecond, hresult⟩ := ih hterm
      exact ⟨i, j, domain, codomain, htype, hdomain, hcodomain, hfirst, hsecond,
        Conv.trans hresult hconv.1⟩
  | pair hdomain hcodomain hfirst hsecond =>
      cases hterm
      exact ⟨_, _, _, _, rfl, hdomain, hcodomain, hfirst, hsecond, Conv.refl _⟩
  | _ => cases hterm

theorem HasTypeConv.invert_fst_general
    {ctx : List CoreTerm} {term ty pair : CoreTerm}
    (h : HasTypeConv ctx term ty) (hterm : term = .fst pair) :
    ∃ domain codomain,
      HasTypeConv ctx pair (.sigma domain codomain) ∧ Conv domain ty := by
  induction h generalizing pair with
  | exact hexact =>
      cases hterm
      cases hexact with
      | fst hpair => exact ⟨_, _, .exact hpair, Conv.refl _⟩
  | @convert _ _ sourceType targetType hbase hconv ih =>
      obtain ⟨domain, codomain, hpair, hresult⟩ := ih hterm
      exact ⟨domain, codomain, hpair, Conv.trans hresult hconv.1⟩
  | fst hpair => cases hterm; exact ⟨_, _, hpair, Conv.refl _⟩
  | _ => cases hterm

theorem HasTypeConv.invert_snd_general
    {ctx : List CoreTerm} {term ty pair : CoreTerm}
    (h : HasTypeConv ctx term ty) (hterm : term = .snd pair) :
    ∃ domain codomain,
      HasTypeConv ctx pair (.sigma domain codomain) ∧
      Conv (_root_.MiniKernel.substTop (.fst pair) codomain) ty := by
  induction h generalizing pair with
  | exact hexact =>
      cases hterm
      cases hexact with
      | snd hpair => exact ⟨_, _, .exact hpair, Conv.refl _⟩
  | @convert _ _ sourceType targetType hbase hconv ih =>
      obtain ⟨domain, codomain, hpair, hresult⟩ := ih hterm
      exact ⟨domain, codomain, hpair, Conv.trans hresult hconv.1⟩
  | snd hpair => cases hterm; exact ⟨_, _, hpair, Conv.refl _⟩
  | _ => cases hterm

/-- Head-step preservation for exact derivations in the dependent typing
fragment, with conversion-closed contexts. -/
theorem HasType.headStep_preserves_typing_conv
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKConv ctx) (htyping : HasType ctx source ty)
    (hstep : HeadStep source target) : HasTypeConv ctx target ty := by
  induction htyping generalizing target with
  | sort context level => cases hstep
  | var lookup => cases hstep
  | pi hdomain hcodomain ihdomain ihcodomain => cases hstep
  | lam hdomain hbody ihdomain ihbody => cases hstep
  | app hfn harg ihfn iharg =>
      cases hstep with
      | appFunction hfunction =>
          exact .app (ihfn hctx hfunction) (.exact harg)
      | beta domain body arg =>
          exact beta_application_preserves_typing_conv hctx
            (.exact (.app hfn harg))
  | sigma => cases hstep
  | pair => cases hstep
  | fst hpair ihpair =>
      cases hstep with
      | fstTarget hpairStep => exact .fst (ihpair hctx hpairStep)
      | fstPair type first second =>
          cases hpair with
          | pair hdomain hcodomain hfirst hsecond => exact .exact hfirst
  | @snd ctx pair domain codomain hpair ihpair =>
      have htargetScope := (HasType.scoped (.snd hpair) hctx.scoped).2
      cases hstep with
      | @sndTarget pair pair' hpairStep =>
          have hsnd := HasTypeConv.snd (ihpair hctx hpairStep)
          have htype : Conv
              (_root_.MiniKernel.substTop (.fst pair') codomain)
              (_root_.MiniKernel.substTop (.fst pair) codomain) := by
            simpa only [_root_.MiniKernel.substTop] using
              (Conv.fst (Conv.symm (.step hpairStep))).substAt_replacement
                (term := codomain) 0
          exact .convert hsnd ⟨htype,
            (HasTypeConv.scoped hsnd hctx.scoped).2,
            (HasType.scoped (.snd hpair) hctx.scoped).2⟩
      | sndPair pairType first target =>
          obtain ⟨_, _, pairDomain, pairCodomain, hannotation, hdomain, hcodomain,
            hfirst, htarget, hpairType⟩ :=
            HasTypeConv.invert_pair_general (.exact hpair) rfl
          subst pairType
          obtain ⟨hdomainConv, hcodomainConv⟩ := Conv.sigma_components hpairType
          have hfstConv : Conv first (.fst (.pair (.sigma pairDomain pairCodomain) first target)) :=
            Conv.symm (.step (.fstPair (.sigma pairDomain pairCodomain) first target))
          have htype : Conv
              (_root_.MiniKernel.substTop first pairCodomain)
              (_root_.MiniKernel.substTop
                (.fst (.pair (.sigma pairDomain pairCodomain) first target)) codomain) := by
            have hreplace := hfstConv.substAt_replacement (term := pairCodomain) 0
            have hcodomain := hcodomainConv.substAt
              (.fst (.pair (.sigma pairDomain pairCodomain) first target)) 0
            simpa only [_root_.MiniKernel.substTop] using Conv.trans hreplace hcodomain
          have hbase : HasTypeConv ctx target
              (_root_.MiniKernel.substTop first pairCodomain) := htarget
          exact .convert hbase ⟨htype,
            (HasTypeConv.scoped hbase hctx.scoped).2, htargetScope⟩
  | natTy context => cases hstep
  | zero context => cases hstep
  | natLit context value => cases hstep
  | succ hnumber ihnumber =>
      cases hstep with
      | succ hnumberStep => exact .succ (ihnumber hctx hnumberStep)
  | natRec hmotive hbase hstep htarget ihmotive ihbase ihstep ihtarget =>
      cases hstep with
      | natRecTarget htargetStep =>
          have htarget' := ihtarget hctx htargetStep
          have hresult := HasTypeConv.natRec
            (.exact hmotive) (.exact hbase) (.exact hstep) htarget'
          have hsourceScope :=
            (HasType.scoped (.natRec hmotive hbase hstep htarget) hctx.scoped).2
          have htargetScope := (HasTypeConv.scoped hresult hctx.scoped).2
          exact .convert hresult ⟨
            Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            htargetScope, hsourceScope⟩
      | natRecZero motive base step =>
          exact HasTypeConv.natRecZero_preserves_typing hctx.scoped
            (.exact (.natRec hmotive hbase hstep htarget))
      | natRecSucc motive base step number =>
          exact HasTypeConv.natRecSucc_preserves_typing hctx.scoped
            (.exact (.natRec hmotive hbase hstep htarget))
      | natRecNumeralZero motive base step =>
          exact HasTypeConv.natRecNumeralZero_preserves_typing hctx.scoped
            (.exact (.natRec hmotive hbase hstep htarget))
      | natRecNumeralSucc motive base step number =>
          exact HasTypeConv.natRecNumeralSucc_preserves_typing hctx.scoped
            (.exact (.natRec hmotive hbase hstep htarget))
  | empty _ => cases hstep
  | emptyRec hm hp ihm ihp =>
      cases hstep with
      | emptyRecProof hproof => exact .emptyRec (.exact hm) (ihp hctx hproof)
  | unit context => cases hstep
  | star context => cases hstep
  | unitRec hm hp hu ihm ihp ihu =>
      cases hstep with
      | unitRecTarget htargetStep =>
          have htarget' := ihu hctx htargetStep
          have hresult := HasTypeConv.unitRec (.exact hm) (.exact hp) htarget'
          exact .convert hresult ⟨Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            (HasTypeConv.scoped hresult hctx.scoped).2,
            (HasType.scoped (.unitRec hm hp hu) hctx.scoped).2⟩
      | unitRecStar motive proof => exact .exact hp
  | eq => cases hstep
  | refl => cases hstep
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      cases hstep with
      | @eqRecTarget _ _ _ _ _ _ equation' hequationStep =>
          have hequation' := ihequation hctx hequationStep
          have hresult := HasTypeConv.eqRec (.exact htype) (.exact hleft)
            (.exact hmotive) (.exact hproof) (.exact hvalue) hequation'
          have htypeConv : Conv
              (.app (.app motive value) equation')
              (.app (.app motive value) equation) := by
            exact Conv.app (Conv.app (.refl motive) (.refl value))
              (Conv.symm (.step hequationStep))
          exact .convert hresult ⟨htypeConv,
            (HasTypeConv.scoped hresult hctx.scoped).2,
            (HasType.scoped (.eqRec htype hleft hmotive hproof hvalue hequation)
              hctx.scoped).2⟩
      | eqRecRefl =>
          cases hequation with
          | refl _ _ => exact .exact hproof

/-- Every modeled head computation preserves conversion-closed dependent
typing in a conversion-well-formed context. -/
theorem HasTypeConv.headStep_preserves_typing
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKConv ctx) (htyping : HasTypeConv ctx source ty)
    (hstep : HeadStep source target) : HasTypeConv ctx target ty := by
  induction htyping generalizing target with
  | exact hexact =>
      exact HasType.headStep_preserves_typing_conv hctx hexact hstep
  | convert hbase hconv ih =>
      exact .convert (ih hctx hstep) hconv
  | pi hdomain hcodomain ihdomain ihcodomain => cases hstep
  | lam hdomain hbody ihdomain ihbody => cases hstep
  | app hfn harg ihfn iharg =>
      cases hstep with
      | appFunction hfunction => exact .app (ihfn hctx hfunction) harg
      | beta domain body arg =>
          exact beta_application_preserves_typing_conv hctx (.app hfn harg)
  | sigma => cases hstep
  | pair => cases hstep
  | @fst ctx pair domain codomain hpair ihpair =>
      cases hstep with
      | @fstTarget pair pair' hpairStep => exact .fst (ihpair hctx hpairStep)
      | fstPair pairType first second =>
          obtain ⟨_, _, pairDomain, pairCodomain, hannotation, hdomain, hcodomain,
            hfirst, hsecond, hpairType⟩ :=
            hpair.invert_pair_general rfl
          subst pairType
          obtain ⟨hdomainConv, _⟩ := Conv.sigma_components hpairType
          exact .convert hfirst ⟨hdomainConv,
            (HasTypeConv.scoped hfirst hctx.scoped).2,
            (HasTypeConv.scoped (.fst hpair) hctx.scoped).2⟩
  | @snd ctx pair domain codomain hpair ihpair =>
      cases hstep with
      | @sndTarget pair pair' hpairStep =>
          have hsnd := HasTypeConv.snd (ihpair hctx hpairStep)
          have htype : Conv
              (_root_.MiniKernel.substTop (.fst pair') codomain)
              (_root_.MiniKernel.substTop (.fst pair) codomain) := by
            simpa only [_root_.MiniKernel.substTop] using
              (Conv.fst (Conv.symm (.step hpairStep))).substAt_replacement
                (term := codomain) 0
          exact .convert hsnd ⟨htype,
            (HasTypeConv.scoped hsnd hctx.scoped).2,
            (HasTypeConv.scoped (.snd hpair) hctx.scoped).2⟩
      | sndPair pairType first target =>
          obtain ⟨_, _, pairDomain, pairCodomain, hannotation, hdomain, hcodomain,
            hfirst, htarget, hpairType⟩ :=
            hpair.invert_pair_general rfl
          subst pairType
          obtain ⟨_, hcodomainConv⟩ := Conv.sigma_components hpairType
          have hfstConv : Conv first (.fst (.pair (.sigma pairDomain pairCodomain) first target)) :=
            Conv.symm (.step (.fstPair (.sigma pairDomain pairCodomain) first target))
          have htype : Conv
              (_root_.MiniKernel.substTop first pairCodomain)
              (_root_.MiniKernel.substTop
                (.fst (.pair (.sigma pairDomain pairCodomain) first target)) codomain) := by
            have hreplace := hfstConv.substAt_replacement (term := pairCodomain) 0
            have hcodomain := hcodomainConv.substAt
              (.fst (.pair (.sigma pairDomain pairCodomain) first target)) 0
            simpa only [_root_.MiniKernel.substTop] using Conv.trans hreplace hcodomain
          exact .convert htarget ⟨htype,
            (HasTypeConv.scoped htarget hctx.scoped).2,
            (HasTypeConv.scoped (.snd hpair) hctx.scoped).2⟩
  | succ hnumber ihnumber =>
      cases hstep with
      | succ hnumberStep => exact .succ (ihnumber hctx hnumberStep)
  | natRec hmotive hbase hstep htarget ihmotive ihbase ihstep ihtarget =>
      cases hstep with
      | natRecTarget htargetStep =>
          have htarget' := ihtarget hctx htargetStep
          have hsource := HasTypeConv.natRec hmotive hbase hstep htarget
          have hresult := HasTypeConv.natRec hmotive hbase hstep htarget'
          have hsourceScope := (HasTypeConv.scoped hsource hctx.scoped).2
          have htargetScope := (HasTypeConv.scoped hresult hctx.scoped).2
          exact .convert hresult ⟨
            Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            htargetScope, hsourceScope⟩
      | natRecZero motive base step =>
          exact HasTypeConv.natRecZero_preserves_typing hctx.scoped
            (HasTypeConv.natRec hmotive hbase hstep htarget)
      | natRecSucc motive base step number =>
          exact HasTypeConv.natRecSucc_preserves_typing hctx.scoped
            (HasTypeConv.natRec hmotive hbase hstep htarget)
      | natRecNumeralZero motive base step =>
          exact HasTypeConv.natRecNumeralZero_preserves_typing hctx.scoped
            (HasTypeConv.natRec hmotive hbase hstep htarget)
      | natRecNumeralSucc motive base step number =>
          exact HasTypeConv.natRecNumeralSucc_preserves_typing hctx.scoped
            (HasTypeConv.natRec hmotive hbase hstep htarget)
  | empty _ => cases hstep
  | emptyRec hm hp ihm ihp =>
      cases hstep with
      | emptyRecProof hproof => exact .emptyRec hm (ihp hctx hproof)
  | unit _ => cases hstep
  | star _ => cases hstep
  | unitRec hm hp hu ihm ihp ihu =>
      cases hstep with
      | unitRecTarget htargetStep =>
          have htarget' := ihu hctx htargetStep
          have hresult := HasTypeConv.unitRec hm hp htarget'
          exact .convert hresult ⟨Conv.app (.refl _) (Conv.symm (.step htargetStep)),
            (HasTypeConv.scoped hresult hctx.scoped).2,
            (HasTypeConv.scoped (.unitRec hm hp hu) hctx.scoped).2⟩
      | unitRecStar motive proof => exact hp
  | eq => cases hstep
  | refl => cases hstep
  | @eqRec ctx type left motive proof value equation level motiveLevel
      htype hleft hmotive hproof hvalue hequation ihtype ihleft ihmotive ihproof ihvalue ihequation =>
      cases hstep with
      | @eqRecTarget _ _ _ _ _ _ equation' hequationStep =>
          have hequation' := ihequation hctx hequationStep
          have hresult := HasTypeConv.eqRec htype hleft hmotive hproof hvalue hequation'
          have hresultType : Conv (.app (.app motive value) equation')
              (.app (.app motive value) equation) := by
            exact Conv.app (Conv.app (.refl motive) (.refl value))
              (Conv.symm (.step hequationStep))
          exact .convert hresult ⟨hresultType,
            (HasTypeConv.scoped hresult hctx.scoped).2,
            (HasTypeConv.scoped (.eqRec htype hleft hmotive hproof hvalue hequation)
              hctx.scoped).2⟩
      | @eqRecRefl _ _ _ _ _ reflType reflValue =>
          obtain ⟨_, _, _, heqConv⟩ := hequation.invert_refl_general rfl
          obtain ⟨htypeConv, hleftConv, hvalueConv⟩ := heqConv.eq_components
          have hvalueToLeft := hvalueConv.symm.trans hleftConv
          have hresult := HasTypeConv.eqRec htype hleft hmotive hproof hvalue hequation
          have hproofType : ScopedConv ctx.length
              (.app (.app motive value) (.refl reflType reflValue))
              (.app (.app motive left) (.refl type left)) := by
            refine ⟨Conv.app (Conv.app (.refl motive) hvalueToLeft)
              (Conv.reflTerm htypeConv hleftConv), ?_, ?_⟩
            · exact (HasTypeConv.scoped hresult hctx.scoped).2
            · exact (HasTypeConv.scoped hproof hctx.scoped).2
          exact HasTypeConv.convert hproof ⟨hproofType.1.symm, hproofType.2.2, hproofType.2.1⟩

/-- Conversion-closed dependent typing is preserved across any finite
sequence of modeled head computations. -/
theorem HasTypeConv.headSteps_preserves_typing
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKConv ctx) (htyping : HasTypeConv ctx source ty)
    (hsteps : HeadSteps source target) : HasTypeConv ctx target ty := by
  induction hsteps with
  | refl => exact htyping
  | tail hstep _ ih =>
      exact ih (HasTypeConv.headStep_preserves_typing hctx htyping hstep)

/-- Rebuild an application after a compatible reduction of its function,
provided the reduced function retains the Pi type from application inversion. -/
theorem HasTypeConv.appFunction_preserves_typing
    {ctx : List CoreTerm} {fn fn' arg domain codomain ty : CoreTerm}
    (hfn : HasTypeConv ctx fn' (.pi domain codomain))
    (harg : HasTypeConv ctx arg domain)
    (hresult : ScopedConv ctx.length
      (_root_.MiniKernel.substTop arg codomain) ty) :
    HasTypeConv ctx (.app fn' arg) ty := by
  exact .convert (.app hfn harg) hresult

/-- Rebuild an application after a compatible reduction of its argument.
The result type changes by substituting a convertible replacement into the
function codomain. -/
theorem HasTypeConv.appArgument_preserves_typing
    {ctx : List CoreTerm} {fn arg arg' domain codomain ty : CoreTerm}
    (hctx : ContextScoped ctx)
    (hfn : HasTypeConv ctx fn (.pi domain codomain))
    (hargStep : CompatibleStep arg arg')
    (harg : HasTypeConv ctx arg' domain)
    (hresult : ScopedConv ctx.length
      (_root_.MiniKernel.substTop arg codomain) ty) :
    HasTypeConv ctx (.app fn arg') ty := by
  have happ' : HasTypeConv ctx (.app fn arg')
      (_root_.MiniKernel.substTop arg' codomain) := .app hfn harg
  have hresultShift : Conv (_root_.MiniKernel.substTop arg codomain)
      (_root_.MiniKernel.substTop arg' codomain) := by
    simpa only [_root_.MiniKernel.substTop] using
      (hargStep.toConv.substAt_replacement (term := codomain) 0)
  have hresult' : ScopedConv ctx.length
      (_root_.MiniKernel.substTop arg' codomain) ty := by
    refine ⟨hresultShift.symm.trans hresult.1, ?_, hresult.2.2⟩
    exact (HasTypeConv.scoped happ' hctx).2
  exact .convert happ' hresult'

/-- Concrete regression: reducing a beta-redex argument of the identity
function preserves the application type through dependent result substitution. -/
theorem appArgument_beta_preserves_typing_example :
    HasTypeConv []
      (.app (.lam .natTy (.var 0)) .zero) .natTy := by
  have hfn : HasTypeConv [] (.lam .natTy (.var 0))
      (.pi .natTy .natTy) := by
    exact .exact (HasType.lam (HasType.natTy []) (HasType.var (by
      simp [lookupType, lookupHome, _root_.MiniKernel.liftBy])))
  have harg : HasTypeConv [] .zero .natTy := .exact (.zero [])
  have hstep : CompatibleStep
      (.app (.lam .natTy .zero) .zero) .zero :=
    .head (.beta .natTy .zero .zero)
  have hresult : ScopedConv 0
      (_root_.MiniKernel.substTop
        (.app (.lam .natTy .zero) .zero) .natTy) .natTy := by
    simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using
      (show ScopedConv 0 .natTy .natTy from
        ⟨Conv.refl .natTy, by simp [_root_.MiniKernel.Scoped],
          by simp [_root_.MiniKernel.Scoped]⟩)
  exact HasTypeConv.appArgument_preserves_typing
    ContextScoped.nil hfn hstep harg hresult

theorem HasTypeConv.succ_preserves_typing
    {ctx : List CoreTerm} {number number' : CoreTerm}
    (hnumber : HasTypeConv ctx number' .natTy) :
    HasTypeConv ctx (.succ number') .natTy :=
  .succ hnumber

/-- Rebuild NatRec after a compatible reduction of its scrutinee. -/
theorem HasTypeConv.natRecTarget_preserves_typing
    {ctx : List CoreTerm} {motive base step target target' ty : CoreTerm}
    (hctx : ContextScoped ctx)
    (hrec : HasTypeConv ctx (.natRec motive base step target) ty)
    (htargetStep : CompatibleStep target target')
    (htarget : HasTypeConv ctx target' .natTy) :
    HasTypeConv ctx (.natRec motive base step target') ty := by
  obtain ⟨_, hmotive, hbase, hstep, _, hresultType⟩ :=
    hrec.invert_natRec_general rfl
  have hrec' := HasTypeConv.natRec hmotive hbase hstep htarget
  have hresultType' : Conv (.app motive target') ty :=
    Conv.app (.refl motive) (Conv.symm htargetStep.toConv) |>.trans hresultType
  have hsourceScope := (HasTypeConv.scoped hrec' hctx).2
  have htargetScope := (HasTypeConv.scoped hrec hctx).2
  exact .convert hrec' ⟨hresultType', hsourceScope, htargetScope⟩

/-- Invert conversion-closed typing for a Pi term, retaining the formation
levels and the conversion on its resulting universe. -/
theorem HasTypeConv.invert_pi_general
    {ctx : List CoreTerm} {term ty domain codomain : CoreTerm}
    (h : HasTypeConv ctx term ty) (hterm : term = .pi domain codomain) :
    ∃ i j, HasTypeConv ctx domain (.sort i) ∧
      HasTypeConv (domain :: ctx) codomain (.sort j) ∧
      Conv (.sort (piLevel i j)) ty := by
  induction h generalizing domain codomain with
  | exact hExact =>
      cases hterm
      cases hExact with
      | pi hdomain hcodomain =>
          exact ⟨_, _, .exact hdomain, .exact hcodomain, Conv.refl _⟩
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      obtain ⟨i, j, hdomain, hcodomain, hresult⟩ := ih hterm
      exact ⟨i, j, hdomain, hcodomain, Conv.trans hresult hconv.1⟩
  | pi hdomain hcodomain =>
      cases hterm
      exact ⟨_, _, hdomain, hcodomain, Conv.refl _⟩
  | lam => cases hterm
  | app => cases hterm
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

theorem HasTypeConv.invert_sigma_general
    {ctx : List CoreTerm} {term ty domain codomain : CoreTerm}
    (h : HasTypeConv ctx term ty) (hterm : term = .sigma domain codomain) :
    ∃ i j, HasTypeConv ctx domain (.sort i) ∧
      HasTypeConv (domain :: ctx) codomain (.sort j) ∧
      Conv (.sort (sigmaLevel i j)) ty := by
  induction h generalizing domain codomain with
  | exact hExact =>
      cases hterm
      cases hExact with
      | sigma hdomain hcodomain =>
          exact ⟨_, _, .exact hdomain, .exact hcodomain, Conv.refl _⟩
  | @convert sourceCtx term sourceType targetType hbase hconv ih =>
      obtain ⟨i, j, hdomain, hcodomain, hresult⟩ := ih hterm
      exact ⟨i, j, hdomain, hcodomain, Conv.trans hresult hconv.1⟩
  | sigma hdomain hcodomain =>
      cases hterm
      exact ⟨_, _, hdomain, hcodomain, Conv.refl _⟩
  | lam => cases hterm
  | app => cases hterm
  | pi => cases hterm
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


theorem HasTypeConv.piDomain_preserves_typing
    {ctx : List CoreTerm} {domain domain' codomain ty : CoreTerm}
    (hctx : ContextOKConv ctx)
    (hpi : HasTypeConv ctx (.pi domain codomain) ty)
    (hdomainStep : CompatibleStep domain domain')
    (hdomainPres : ∀ {i}, HasTypeConv ctx domain (.sort i) →
      HasTypeConv ctx domain' (.sort i)) :
    HasTypeConv ctx (.pi domain' codomain) ty := by
  obtain ⟨domainLevel, codomainLevel, hdomain, hcodomain, hresult⟩ :=
    hpi.invert_pi_general rfl
  have hdomain' := hdomainPres hdomain
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hdomainStep.toConv,
      (HasTypeConv.scoped hdomain hctx.scoped).1,
      (HasTypeConv.scoped hdomain' hctx.scoped).1⟩
  have hbodySource : ContextOKConv (domain :: ctx) :=
    .extend hctx hdomain
  have hbodyTarget : ContextOKConv (domain' :: ctx) :=
    .extend hctx hdomain'
  have hbody' := HasTypeConv.contextConversion
    (ContextConversion.change hdomainConv) hbodySource hbodyTarget hcodomain
  have hpi' := HasTypeConv.pi hdomain' hbody'
  have hsourceScope := (HasTypeConv.scoped hpi' hctx.scoped).2
  have htargetScope := (HasTypeConv.scoped hpi hctx.scoped).2
  exact .convert hpi' ⟨hresult, hsourceScope, htargetScope⟩

/-- Compatible reduction of a lambda domain preserves lambda typing, including
the body derivation under the changed binder declaration. -/
theorem HasTypeConv.lamDomain_preserves_typing
    {ctx : List CoreTerm} {domain domain' body ty : CoreTerm}
    (hctx : ContextOKConv ctx)
    (hlambda : HasTypeConv ctx (.lam domain body) ty)
    (hdomainStep : CompatibleStep domain domain')
    (hdomainPres : ∀ {i}, HasTypeConv ctx domain (.sort i) →
      HasTypeConv ctx domain' (.sort i)) :
    HasTypeConv ctx (.lam domain' body) ty := by
  obtain ⟨_, codomain, hdomain, hbody, hfunctionType⟩ :=
    hlambda.invert_lambda_general rfl
  have hdomain' := hdomainPres hdomain
  have hdomainConv : ScopedConv ctx.length domain domain' := by
    exact ⟨hdomainStep.toConv,
      (HasTypeConv.scoped hdomain hctx.scoped).1,
      (HasTypeConv.scoped hdomain' hctx.scoped).1⟩
  have hbodySource : ContextOKConv (domain :: ctx) :=
    .extend hctx hdomain
  have hbodyTarget : ContextOKConv (domain' :: ctx) :=
    .extend hctx hdomain'
  have hbody' := HasTypeConv.contextConversion
    (ContextConversion.change hdomainConv) hbodySource hbodyTarget hbody
  have hlam' := HasTypeConv.lam hdomain' hbody'
  have hresultType : Conv (.pi domain' codomain) ty :=
    (Conv.pi hdomainStep.toConv.symm (.refl codomain)).trans hfunctionType
  have hsourceScope := (HasTypeConv.scoped hlam' hctx.scoped).2
  have htargetScope := (HasTypeConv.scoped hlambda hctx.scoped).2
  exact .convert hlam' ⟨hresultType, hsourceScope, htargetScope⟩

theorem HasTypeConv.invert_natLit_type
    {ctx : List CoreTerm} {term ty : CoreTerm} {number : Nat}
    (htyping : HasTypeConv ctx term ty) (hterm : term = .natLit number) :
    Conv .natTy ty := by
  induction htyping generalizing number with
  | exact hexact =>
      cases hterm
      cases hexact with
      | natLit _ _ => exact Conv.refl _
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact (ih hterm).trans hconv.1
  | pi => cases hterm
  | lam => cases hterm
  | app => cases hterm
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

/-- Conversion-closed dependent typing is preserved by every compatible
one-step reduction supported by this typing fragment. -/
theorem HasTypeConv.compatibleStep_preserves_typing
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKConv ctx) (htyping : HasTypeConv ctx source ty)
    (hstep : CompatibleStep source target) : HasTypeConv ctx target ty := by
  induction hstep generalizing ctx ty hctx with
  | head hhead =>
      exact HasTypeConv.headStep_preserves_typing hctx htyping hhead
  | @appFunction fn fn' arg hfunction ih =>
      obtain ⟨domain, codomain, hfn, harg, hresult⟩ :=
        htyping.invert_application_general rfl
      have hfn' := ih hctx hfn
      have hsource := HasTypeConv.app hfn harg
      have hsourceScope := (HasTypeConv.scoped hsource hctx.scoped).2
      have htargetScope := (HasTypeConv.scoped htyping hctx.scoped).2
      exact HasTypeConv.appFunction_preserves_typing (fn := fn) hfn' harg
        ⟨hresult, hsourceScope, htargetScope⟩
  | @appArgument fn arg arg' hargument ih =>
      obtain ⟨domain, codomain, hfn, harg, hresult⟩ :=
        htyping.invert_application_general rfl
      have harg' := ih hctx harg
      have hsource := HasTypeConv.app hfn harg
      have hsourceScope := (HasTypeConv.scoped hsource hctx.scoped).2
      have htargetScope := (HasTypeConv.scoped htyping hctx.scoped).2
      exact HasTypeConv.appArgument_preserves_typing (fn := fn) hctx.scoped hfn
        hargument harg' ⟨hresult, hsourceScope, htargetScope⟩
  | lamDomain hdomainStep ih =>
      exact HasTypeConv.lamDomain_preserves_typing hctx htyping hdomainStep
        (by intro level hdomain; exact ih hctx hdomain)
  | lamBody hbodyStep ih =>
      obtain ⟨_, codomain, hdomain, hbody, hfunctionType⟩ :=
        htyping.invert_lambda_general rfl
      have hbody' := ih (.extend hctx hdomain) hbody
      have hlam' := HasTypeConv.lam hdomain hbody'
      have hsourceScope := (HasTypeConv.scoped hlam' hctx.scoped).2
      have htargetScope := (HasTypeConv.scoped htyping hctx.scoped).2
      exact .convert hlam' ⟨hfunctionType, hsourceScope, htargetScope⟩
  | piDomain hdomainStep ih =>
      exact HasTypeConv.piDomain_preserves_typing hctx htyping hdomainStep
        (by intro level hdomain; exact ih hctx hdomain)
  | piCodomain hcodomainStep ih =>
      obtain ⟨domainLevel, codomainLevel, hdomain, hcodomain, hresult⟩ :=
        htyping.invert_pi_general rfl
      have hcodomain' := ih (.extend hctx hdomain) hcodomain
      have hpi' := HasTypeConv.pi hdomain hcodomain'
      have hsourceScope := (HasTypeConv.scoped hpi' hctx.scoped).2
      have htargetScope := (HasTypeConv.scoped htyping hctx.scoped).2
      exact .convert hpi' ⟨hresult, hsourceScope, htargetScope⟩
  | @sigmaDomain domain domain' codomain hdomainStep ih =>
      obtain ⟨i, j, hdomain, hcodomain, hresult⟩ :=
        htyping.invert_sigma_general rfl
      have hdomain' := ih hctx hdomain
      have hdomainConv : ScopedConv ctx.length domain domain' := by
        exact ⟨hdomainStep.toConv, (HasTypeConv.scoped hdomain hctx.scoped).1,
          (HasTypeConv.scoped hdomain' hctx.scoped).1⟩
      have hbodySource : ContextOKConv (domain :: ctx) := .extend hctx hdomain
      have hbodyTarget : ContextOKConv (domain' :: ctx) := .extend hctx hdomain'
      have hcodomain' := HasTypeConv.contextConversion
        (ContextConversion.change hdomainConv) hbodySource hbodyTarget hcodomain
      have hsigma' := HasTypeConv.sigma hdomain' hcodomain'
      exact .convert hsigma' ⟨hresult, (HasTypeConv.scoped hsigma' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | @sigmaCodomain domain codomain codomain' hcodomainStep ih =>
      obtain ⟨i, j, hdomain, hcodomain, hresult⟩ :=
        htyping.invert_sigma_general rfl
      have hcodomain' := ih (.extend hctx hdomain) hcodomain
      have hsigma' := HasTypeConv.sigma hdomain hcodomain'
      exact .convert hsigma' ⟨hresult, (HasTypeConv.scoped hsigma' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | @pairFirst pairType first first' second hfirstStep ih =>
      obtain ⟨_, _, domain, codomain, hannotation, hdomain, hcodomain,
        hfirst, hsecond, hresult⟩ := htyping.invert_pair_general rfl
      subst pairType
      have hfirst' := ih hctx hfirst
      have hdomainScope := (HasTypeConv.scoped hdomain hctx.scoped).1
      have hbodyScoped : ContextScoped (domain :: ctx) := .cons hctx.scoped hdomainScope
      have hcodomainScope := (HasTypeConv.scoped hcodomain hbodyScoped).1
      have hfirstScope := (HasTypeConv.scoped hfirst' hctx.scoped).1
      have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
          (_root_.MiniKernel.substTop first' codomain) := by
        exact _root_.MiniKernel.substTop_preserves_scoped ctx.length first' codomain
          hfirstScope hcodomainScope
      have hsecondConv : ScopedConv ctx.length
          (_root_.MiniKernel.substTop first codomain)
          (_root_.MiniKernel.substTop first' codomain) := by
        refine ⟨?_, (HasTypeConv.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
        simpa only [_root_.MiniKernel.substTop] using
          hfirstStep.toConv.substAt_replacement (term := codomain) 0
      have hsecond' := HasTypeConv.convert hsecond hsecondConv
      have hpair' := HasTypeConv.pair hdomain hcodomain hfirst' hsecond'
      exact .convert hpair' ⟨hresult, (HasTypeConv.scoped hpair' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | @pairSecond pairType first second second' hsecondStep ih =>
      obtain ⟨_, _, domain, codomain, hannotation, hdomain, hcodomain,
        hfirst, hsecond, hresult⟩ := htyping.invert_pair_general rfl
      subst pairType
      have hsecond' := ih hctx hsecond
      have hpair' := HasTypeConv.pair hdomain hcodomain hfirst hsecond'
      exact .convert hpair' ⟨hresult, (HasTypeConv.scoped hpair' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | @pairType pairType pairType' first second htypeStep ih =>
      obtain ⟨i, j, domain, codomain, hannotation, hdomain, hcodomain,
        hfirst, hsecond, hresult⟩ := htyping.invert_pair_general rfl
      subst pairType
      obtain ⟨domain', codomain', htargetAnnotation, hdomainConvRaw, hcodomainConv⟩ :=
        htypeStep.sigma_decompose
      subst pairType'
      have hformation : HasTypeConv ctx (.sigma domain' codomain')
          (.sort (sigmaLevel i j)) := by
        exact ih hctx (HasTypeConv.sigma hdomain hcodomain)
      obtain ⟨_, _, hdomainFormation, hcodomainFormation, _⟩ :=
        hformation.invert_sigma_general rfl
      have hdomainConv : ScopedConv ctx.length domain domain' := by
        exact ⟨hdomainConvRaw, (HasTypeConv.scoped hdomain hctx.scoped).1,
          (HasTypeConv.scoped hdomainFormation hctx.scoped).1⟩
      have hfirst' := HasTypeConv.convert hfirst hdomainConv
      have hfirstScope := (HasTypeConv.scoped hfirst hctx.scoped).1
      have hdomainFormationScope := (HasTypeConv.scoped hdomainFormation hctx.scoped).1
      have hbodyTargetScoped : ContextScoped (domain' :: ctx) :=
        .cons hctx.scoped hdomainFormationScope
      have hcodomainScope := (HasTypeConv.scoped hcodomainFormation hbodyTargetScoped).1
      have hsecondTargetScope : _root_.MiniKernel.Scoped ctx.length
          (_root_.MiniKernel.substTop first codomain') := by
        exact _root_.MiniKernel.substTop_preserves_scoped ctx.length first codomain'
          hfirstScope hcodomainScope
      have hsecondConv : ScopedConv ctx.length
          (_root_.MiniKernel.substTop first codomain)
          (_root_.MiniKernel.substTop first codomain') := by
        refine ⟨?_, (HasTypeConv.scoped hsecond hctx.scoped).2, hsecondTargetScope⟩
        simpa only [_root_.MiniKernel.substTop] using hcodomainConv.substAt first 0
      have hsecond' := HasTypeConv.convert hsecond hsecondConv
      have hpair' := HasTypeConv.pair hdomainFormation hcodomainFormation hfirst' hsecond'
      exact .convert hpair' ⟨
        (Conv.sigma hdomainConvRaw hcodomainConv).symm.trans hresult,
        (HasTypeConv.scoped hpair' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | @fst pair pair' hpairStep ih =>
      obtain ⟨domain, codomain, hpair, hresult⟩ := htyping.invert_fst_general rfl
      have hpair' := ih hctx hpair
      have hfst' := HasTypeConv.fst hpair'
      exact .convert hfst' ⟨hresult, (HasTypeConv.scoped hfst' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | @snd pair pair' hpairStep ih =>
      obtain ⟨domain, codomain, hpair, hresult⟩ := htyping.invert_snd_general rfl
      have hpair' := ih hctx hpair
      have hsnd' := HasTypeConv.snd hpair'
      have hresultStep : Conv
          (_root_.MiniKernel.substTop (.fst pair') codomain)
          (_root_.MiniKernel.substTop (.fst pair) codomain) := by
        simpa only [_root_.MiniKernel.substTop] using
          (Conv.fst (Conv.symm hpairStep.toConv)).substAt_replacement
            (term := codomain) 0
      have htypeConv : ScopedConv ctx.length
          (_root_.MiniKernel.substTop (.fst pair') codomain) ty := by
        refine ⟨hresultStep.trans hresult,
          (HasTypeConv.scoped hsnd' hctx.scoped).2,
          (HasTypeConv.scoped htyping hctx.scoped).2⟩
      exact .convert hsnd' htypeConv
  | succ hnumberStep ih =>
      obtain ⟨hnumber, hresult⟩ := htyping.invert_succ_general rfl
      have hnumber' := ih hctx hnumber
      have hsucc' := HasTypeConv.succ hnumber'
      have hsourceScope := (HasTypeConv.scoped hsucc' hctx.scoped).2
      have htargetScope := (HasTypeConv.scoped htyping hctx.scoped).2
      exact .convert hsucc' ⟨hresult, hsourceScope, htargetScope⟩
  | @natRecMotive motive motive' base step target hmotiveStep ih =>
      obtain ⟨level, hmotive, hbase, hstep, htarget, hresult⟩ :=
        htyping.invert_natRec_general rfl
      have hmotive' := ih hctx hmotive
      have hzero : HasTypeConv ctx .zero .natTy := .exact (.zero ctx)
      have hbaseAtNew : HasTypeConv ctx base (.app motive' .zero) := by
        have hbaseType := HasTypeConv.app hmotive' hzero
        have hconv : ScopedConv ctx.length (.app motive .zero)
            (.app motive' .zero) := by
          refine ⟨Conv.app hmotiveStep.toConv (.refl .zero),
            (HasTypeConv.scoped hbase hctx.scoped).2,
            (HasTypeConv.scoped hbaseType hctx.scoped).1⟩
        exact .convert hbase hconv
      have hmotScope := (HasTypeConv.scoped hmotive' hctx.scoped).1
      have hmot1Scope : _root_.MiniKernel.Scoped (ctx.length + 1)
          (_root_.MiniKernel.liftBy 1 0 motive') := by
        have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 motive'
          (by simpa using hmotScope)
        simpa using h
      have hmot2Scope : _root_.MiniKernel.Scoped (ctx.length + 2)
          (_root_.MiniKernel.liftBy 2 0 motive') := by
        have h := _root_.MiniKernel.liftBy_preserves_scoped 2 ctx.length 0 motive'
          (by simpa using hmotScope)
        simpa using h
      have hstepTypeScope : _root_.MiniKernel.Scoped ctx.length
          (.pi .natTy (.pi
            (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
            (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) := by
        simp only [_root_.MiniKernel.Scoped]
        exact ⟨trivial,
          ⟨⟨hmot1Scope, by omega⟩,
            ⟨hmot2Scope, by omega⟩⟩⟩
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
          · exact Conv.app (hmotiveStep.toConv.liftBy 1 0) (.refl _)
          · exact Conv.app (hmotiveStep.toConv.liftBy 2 0) (.refl _)
      have hstepType : ScopedConv ctx.length
          (.pi .natTy (.pi
            (.app (_root_.MiniKernel.liftBy 1 0 motive) (.var 0))
            (.app (_root_.MiniKernel.liftBy 2 0 motive) (.succ (.var 1)))))
          (.pi .natTy (.pi
            (.app (_root_.MiniKernel.liftBy 1 0 motive') (.var 0))
            (.app (_root_.MiniKernel.liftBy 2 0 motive') (.succ (.var 1))))) :=
        ⟨hstepTypeConv, (HasTypeConv.scoped hstep hctx.scoped).2,
          hstepTypeScope⟩
      have hstep' := HasTypeConv.convert hstep hstepType
      have hrec' := HasTypeConv.natRec hmotive' hbaseAtNew hstep' htarget
      have hresultType : Conv (.app motive' target) ty :=
        Conv.app hmotiveStep.toConv.symm (.refl target) |>.trans hresult
      exact .convert hrec' ⟨hresultType,
        (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | natRecBase hbaseStep ih =>
      obtain ⟨_, hmotive, hbase, hstep, htarget, hresult⟩ :=
        htyping.invert_natRec_general rfl
      exact .convert (HasTypeConv.natRec hmotive (ih hctx hbase) hstep htarget)
        ⟨hresult, (HasTypeConv.scoped
          (HasTypeConv.natRec hmotive (ih hctx hbase) hstep htarget) hctx.scoped).2,
          (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | natRecStep hstepStep ih =>
      obtain ⟨_, hmotive, hbase, hstep, htarget, hresult⟩ :=
        htyping.invert_natRec_general rfl
      have hrec' := HasTypeConv.natRec hmotive hbase (ih hctx hstep) htarget
      exact .convert hrec' ⟨hresult,
        (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | natRecTarget htargetStep ih =>
      obtain ⟨_, hmotive, hbase, hstep, htarget, _⟩ :=
        htyping.invert_natRec_general rfl
      exact HasTypeConv.natRecTarget_preserves_typing hctx.scoped htyping
        htargetStep (ih hctx htarget)
  | unitRecMotive hmotiveStep ih =>
      rename_i motive motive' proof target
      obtain ⟨_, hmotive, hproof, htarget, hresult⟩ :=
        htyping.invert_unitRec_general rfl
      have hmotive' := ih hctx hmotive
      have hproofType : ScopedConv ctx.length (.app motive .star)
          (.app motive' .star) := by
        exact ⟨Conv.app hmotiveStep.toConv (.refl _),
          (HasTypeConv.scoped hproof hctx.scoped).2,
          (HasTypeConv.scoped (.app hmotive' (.exact (.star ctx))) hctx.scoped).1⟩
      have hproof' := HasTypeConv.convert hproof hproofType
      have hrec' := HasTypeConv.unitRec hmotive' hproof' htarget
      have hresultType := (Conv.app hmotiveStep.toConv.symm (.refl target)).trans hresult
      exact .convert hrec' ⟨hresultType,
        (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | unitRecProof hproofStep ih =>
      obtain ⟨_, hmotive, hproof, htarget, hresult⟩ :=
        htyping.invert_unitRec_general rfl
      have hrec' := HasTypeConv.unitRec hmotive (ih hctx hproof) htarget
      exact .convert hrec' ⟨hresult,
        (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | unitRecValue htargetStep ih =>
      obtain ⟨_, _, _, htarget, _⟩ := htyping.invert_unitRec_general rfl
      exact HasTypeConv.unitRecTarget_preserves_typing hctx.scoped htyping
        htargetStep (ih hctx htarget)
  | eqType htypeStep ih =>
      rename_i type type' left right
      obtain ⟨level, htype, hleft, hright, hresult⟩ :=
        htyping.invert_eq_general rfl
      have htype' := ih hctx htype
      have htypeConv : ScopedConv ctx.length type type' := by
        exact ⟨htypeStep.toConv, (HasTypeConv.scoped htype hctx.scoped).1,
          (HasTypeConv.scoped htype' hctx.scoped).1⟩
      have hleft' := HasTypeConv.convert hleft htypeConv
      have hright' := HasTypeConv.convert hright htypeConv
      have heq' := HasTypeConv.eq htype' hleft' hright'
      exact .convert heq' ⟨hresult, (HasTypeConv.scoped heq' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | eqLeft hleftStep ih =>
      obtain ⟨_, htype, hleft, hright, hresult⟩ :=
        htyping.invert_eq_general rfl
      have heq' := HasTypeConv.eq htype (ih hctx hleft) hright
      exact .convert heq' ⟨hresult, (HasTypeConv.scoped heq' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | eqRight hrightStep ih =>
      obtain ⟨_, htype, hleft, hright, hresult⟩ :=
        htyping.invert_eq_general rfl
      have heq' := HasTypeConv.eq htype hleft (ih hctx hright)
      exact .convert heq' ⟨hresult, (HasTypeConv.scoped heq' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | reflType htypeStep ih =>
      rename_i type type' value
      obtain ⟨_, htype, hvalue, hresult⟩ :=
        htyping.invert_refl_general rfl
      have htype' := ih hctx htype
      have htypeConv : ScopedConv ctx.length type type' := by
        exact ⟨htypeStep.toConv, (HasTypeConv.scoped htype hctx.scoped).1,
          (HasTypeConv.scoped htype' hctx.scoped).1⟩
      have hvalue' := HasTypeConv.convert hvalue htypeConv
      have hrefl' := HasTypeConv.refl htype' hvalue'
      exact .convert hrefl' ⟨
        (Conv.eq htypeStep.toConv.symm (.refl value) (.refl value)).trans hresult,
        (HasTypeConv.scoped hrefl' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | reflValue hvalueStep ih =>
      obtain ⟨_, htype, hvalue, hresult⟩ :=
        htyping.invert_refl_general rfl
      have hrefl' := HasTypeConv.refl htype (ih hctx hvalue)
      exact .convert hrefl' ⟨
        (Conv.eq (.refl _) hvalueStep.toConv.symm hvalueStep.toConv.symm).trans hresult,
        (HasTypeConv.scoped hrefl' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | eqRecProof hproofStep ih =>
      obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, hresult⟩ :=
        htyping.invert_eqRec_general rfl
      have hrec' := HasTypeConv.eqRec htype hleft hmotive (ih hctx hproof)
        hvalue hequation
      exact .convert hrec' ⟨hresult, (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | eqRecEquation hequationStep ih =>
      obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, hresult⟩ :=
        htyping.invert_eqRec_general rfl
      have hrec' := HasTypeConv.eqRec htype hleft hmotive hproof hvalue
        (ih hctx hequation)
      exact .convert hrec' ⟨
        (Conv.app (Conv.app (.refl _) (.refl _)) hequationStep.toConv.symm).trans hresult,
        (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | @eqRecLeft type left left' motive proof value equation hleftStep ih =>
      obtain ⟨_, motiveLevel, htype, hleft, hmotive, hproof, hvalue, hequation,
        hresult⟩ := htyping.invert_eqRec_general rfl
      have hleft' := ih hctx hleft
      have hleftConv : ScopedConv ctx.length left left' := by
        exact ⟨hleftStep.toConv, (HasTypeConv.scoped hleft hctx.scoped).1,
          (HasTypeConv.scoped hleft' hctx.scoped).1⟩
      let oldMotiveType : CoreTerm := .pi type
        (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel))
      let newMotiveType : CoreTerm := .pi type
        (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
          (_root_.MiniKernel.liftBy 1 0 left') (.var 0)) (.sort motiveLevel))
      have htypeLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
          (_root_.MiniKernel.liftBy 1 0 type) := by
        have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 type
          (HasTypeConv.scoped htype hctx.scoped).1
        simpa using h
      have hleftLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
          (_root_.MiniKernel.liftBy 1 0 left') := by
        have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 left'
          (HasTypeConv.scoped hleft' hctx.scoped).1
        simpa using h
      have hmotiveTypeConv : ScopedConv ctx.length oldMotiveType newMotiveType := by
        refine ⟨Conv.pi (.refl type) (Conv.pi
          (Conv.eq (.refl (_root_.MiniKernel.liftBy 1 0 type))
            (hleftStep.toConv.liftBy 1 0) (.refl (.var 0))) (.refl (.sort motiveLevel))),
          ?_, ?_⟩
        · simpa [oldMotiveType] using (HasTypeConv.scoped hmotive hctx.scoped).2
        · simp [newMotiveType, _root_.MiniKernel.Scoped,
            (HasTypeConv.scoped htype hctx.scoped).1,
            htypeLiftScope, hleftLiftScope]
      have hmotive' := HasTypeConv.convert hmotive hmotiveTypeConv
      have hproofType : ScopedConv ctx.length
          (.app (.app motive left) (.refl type left))
          (.app (.app motive left') (.refl type left')) := by
        refine ⟨Conv.app (Conv.app (.refl motive) hleftStep.toConv)
          (Conv.reflTerm (.refl type) hleftStep.toConv), ?_, ?_⟩
        · exact (HasTypeConv.scoped hproof hctx.scoped).2
        · simp [_root_.MiniKernel.Scoped,
            (HasTypeConv.scoped hmotive' hctx.scoped).1,
            (HasTypeConv.scoped hleft' hctx.scoped).1,
            (HasTypeConv.scoped htype hctx.scoped).1]
      have hproof' := HasTypeConv.convert hproof hproofType
      have hequation' : HasTypeConv ctx equation (.eq type left' value) := by
        exact .convert hequation ⟨Conv.eq (.refl type) hleftStep.toConv (.refl value),
          (HasTypeConv.scoped hequation hctx.scoped).2,
          by simp [_root_.MiniKernel.Scoped,
            (HasTypeConv.scoped htype hctx.scoped).1,
            (HasTypeConv.scoped hleft' hctx.scoped).1,
            (HasTypeConv.scoped hvalue hctx.scoped).1]⟩
      have hrec' := HasTypeConv.eqRec htype hleft' hmotive' hproof' hvalue hequation'
      exact .convert hrec' ⟨hresult, (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | @eqRecType type type' left motive proof value equation htypeStep ih =>
      obtain ⟨_, motiveLevel, htype, hleft, hmotive, hproof, hvalue, hequation,
        hresult⟩ := htyping.invert_eqRec_general rfl
      have htype' := ih hctx htype
      have htypeConv : ScopedConv ctx.length type type' := by
        exact ⟨htypeStep.toConv, (HasTypeConv.scoped htype hctx.scoped).1,
          (HasTypeConv.scoped htype' hctx.scoped).1⟩
      have hleft' := HasTypeConv.convert hleft htypeConv
      have hvalue' := HasTypeConv.convert hvalue htypeConv
      have htypeLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
          (_root_.MiniKernel.liftBy 1 0 type') := by
        have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 type'
          (HasTypeConv.scoped htype' hctx.scoped).1
        simpa using h
      have hleftLiftScope : _root_.MiniKernel.Scoped (ctx.length + 1)
          (_root_.MiniKernel.liftBy 1 0 left) := by
        have h := _root_.MiniKernel.liftBy_preserves_scoped 1 ctx.length 0 left
          (HasTypeConv.scoped hleft' hctx.scoped).1
        simpa using h
      let motiveType' : CoreTerm := .pi type'
        (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type')
          (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel))
      have hmotiveTypeConv : ScopedConv ctx.length
          (.pi type (.pi (.eq (_root_.MiniKernel.liftBy 1 0 type)
            (_root_.MiniKernel.liftBy 1 0 left) (.var 0)) (.sort motiveLevel)))
          motiveType' := by
        refine ⟨Conv.pi htypeStep.toConv (Conv.pi
          (Conv.eq (htypeStep.toConv.liftBy 1 0)
            (.refl (_root_.MiniKernel.liftBy 1 0 left)) (.refl (.var 0)))
          (.refl (.sort motiveLevel))),
          (HasTypeConv.scoped hmotive hctx.scoped).2, ?_⟩
        simp [motiveType', _root_.MiniKernel.Scoped,
          (HasTypeConv.scoped htype' hctx.scoped).1,
          htypeLiftScope, hleftLiftScope]
      have hmotive' := HasTypeConv.convert hmotive hmotiveTypeConv
      have hproofType : ScopedConv ctx.length
          (.app (.app motive left) (.refl type left))
          (.app (.app motive left) (.refl type' left)) := by
        refine ⟨Conv.app (Conv.app (.refl motive) (.refl left))
          (Conv.reflTerm htypeStep.toConv (.refl left)), ?_, ?_⟩
        · exact (HasTypeConv.scoped hproof hctx.scoped).2
        · simp [_root_.MiniKernel.Scoped,
          (HasTypeConv.scoped hmotive' hctx.scoped).1,
          (HasTypeConv.scoped hleft' hctx.scoped).1,
          (HasTypeConv.scoped htype' hctx.scoped).1]
      have hproof' := HasTypeConv.convert hproof hproofType
      have hequation' : HasTypeConv ctx equation (.eq type' left value) := by
        exact .convert hequation ⟨Conv.eq htypeStep.toConv (.refl left) (.refl value),
          (HasTypeConv.scoped hequation hctx.scoped).2,
          by simp [_root_.MiniKernel.Scoped,
            (HasTypeConv.scoped htype' hctx.scoped).1,
            (HasTypeConv.scoped hleft' hctx.scoped).1,
            (HasTypeConv.scoped hvalue' hctx.scoped).1]⟩
      have hrec' := HasTypeConv.eqRec htype' hleft' hmotive' hproof' hvalue' hequation'
      exact .convert hrec' ⟨hresult, (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | eqRecMotive hmotiveStep ih =>
      rename_i type left motive motive' proof value equation
      obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, hresult⟩ :=
        htyping.invert_eqRec_general rfl
      have hmotive' := ih hctx hmotive
      have hproofType : ScopedConv ctx.length
          (.app (.app motive left) (.refl type left))
          (.app (.app motive' left) (.refl type left)) := by
        refine ⟨Conv.app (Conv.app hmotiveStep.toConv (.refl left))
          (.refl (.refl type left)), ?_, ?_⟩
        · exact (HasTypeConv.scoped hproof hctx.scoped).2
        · simp [_root_.MiniKernel.Scoped, (HasTypeConv.scoped hleft hctx.scoped).1,
            (HasTypeConv.scoped htype hctx.scoped).1,
            (HasTypeConv.scoped hmotive' hctx.scoped).1]
      have hproof' := HasTypeConv.convert hproof hproofType
      have hrec' := HasTypeConv.eqRec htype hleft hmotive' hproof' hvalue hequation
      exact .convert hrec' ⟨
        (Conv.app (Conv.app hmotiveStep.toConv.symm (.refl value))
          (.refl equation)).trans hresult,
        (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | @eqRecValue type left motive proof value value' equation hvalueStep ih =>
      obtain ⟨_, _, htype, hleft, hmotive, hproof, hvalue, hequation, hresult⟩ :=
        htyping.invert_eqRec_general rfl
      have hvalue' := ih hctx hvalue
      have hvalueConv : ScopedConv ctx.length value value' := by
        exact ⟨hvalueStep.toConv, (HasTypeConv.scoped hvalue hctx.scoped).1,
          (HasTypeConv.scoped hvalue' hctx.scoped).1⟩
      have hequation' : HasTypeConv ctx equation (.eq type left value') := by
        exact .convert hequation ⟨Conv.eq (.refl _) (.refl _) hvalueStep.toConv,
          (HasTypeConv.scoped hequation hctx.scoped).2,
          by simp [_root_.MiniKernel.Scoped, (HasTypeConv.scoped htype hctx.scoped).1,
            (HasTypeConv.scoped hleft hctx.scoped).1, hvalueConv.2.2]⟩
      have hrec' := HasTypeConv.eqRec htype hleft hmotive hproof hvalue' hequation'
      exact .convert hrec' ⟨
        (Conv.app (Conv.app (.refl _) hvalueStep.toConv.symm) (.refl _)).trans hresult,
        (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | natLitZero =>
      have htypeConv := htyping.invert_natLit_type rfl
      have hzero : HasTypeConv ctx .zero .natTy := .exact (.zero ctx)
      exact .convert hzero ⟨htypeConv, (HasTypeConv.scoped hzero hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | natLitSucc number =>
      have htypeConv := htyping.invert_natLit_type rfl
      have hsucc : HasTypeConv ctx (.succ (.natLit number)) .natTy :=
        .succ (.exact (.natLit ctx number))
      exact .convert hsucc ⟨htypeConv, (HasTypeConv.scoped hsucc hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | emptyRecMotive hmotiveStep ih =>
      obtain ⟨_, hmotive, hproof, hresult⟩ := htyping.invert_emptyRec_general rfl
      have hmotive' := ih hctx hmotive
      have hrec' := HasTypeConv.emptyRec hmotive' hproof
      exact .convert hrec' ⟨hmotiveStep.toConv.symm.trans hresult,
        (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | emptyRecProof hproofStep ih =>
      obtain ⟨_, hmotive, hproof, hresult⟩ := htyping.invert_emptyRec_general rfl
      have hproof' := ih hctx hproof
      have hrec' := HasTypeConv.emptyRec hmotive hproof'
      exact .convert hrec' ⟨hresult,
        (HasTypeConv.scoped hrec' hctx.scoped).2,
        (HasTypeConv.scoped htyping hctx.scoped).2⟩
  | _ => cases htyping.subject_in_typing_fragment



theorem binderSubstitution_under_ContextOKConv_example :
    HasTypeConv []
      (_root_.MiniKernel.substAt .natTy 0 (.lam (.var 0) (.var 0)))
      (_root_.MiniKernel.substAt .natTy 0 (.pi (.var 0) (.var 1))) := by
  have hdomain : HasType [.sort 1] (.var 0) (.sort 1) := by
    apply HasType.var
    simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]
  have hbody : HasType [.var 0, .sort 1] (.var 0) (.var 1) := by
    apply HasType.var
    simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]
  have hterm : HasType [.sort 1] (.lam (.var 0) (.var 0))
      (.pi (.var 0) (.var 1)) := HasType.lam hdomain hbody
  have hreplacement : HasType [] .natTy (.sort 1) := HasType.natTy []
  have hreplacement' : HasType [] (_root_.MiniKernel.liftBy 0 0 .natTy)
      (_root_.MiniKernel.liftBy 0 0 (.sort 1)) := by
    simpa only [_root_.MiniKernel.liftBy_zero] using hreplacement
  exact ContextSubstitution.subst_preserves_typing_conv
    (ContextSubstitution.remove []) ContextOKConv.nil
    (by simp [_root_.MiniKernel.Scoped]) (.exact hreplacement') (.exact hterm)

theorem binderSubstitution_under_ContextOKConv_normalizes :
    HasTypeConv [] (.lam .natTy (.var 0)) (.pi .natTy .natTy) := by
  simpa [_root_.MiniKernel.substAt, _root_.MiniKernel.liftBy]
    using binderSubstitution_under_ContextOKConv_example

theorem value_pi_is_lambda {value domain codomain : CoreTerm}
    (htype : HasType [] value (.pi domain codomain)) (hvalue : Value value) :
    ∃ lambdaDomain body, value = .lam lambdaDomain body := by
  cases hvalue with
  | sort level => cases htype
  | pi valueDomain valueCodomain => cases htype
  | sigma valueDomain valueCodomain => cases htype
  | lam lambdaDomain body => exact ⟨lambdaDomain, body, rfl⟩
  | natTy => cases htype
  | zero => cases htype
  | natLit _ => cases htype
  | succ _ => cases htype
  | empty => cases htype
  | unit => cases htype
  | star => cases htype
  | eqType _ _ _ => cases htype
  | reflTerm _ _ => cases htype
  | pair _ _ _ => cases htype

theorem value_nat_is_constructor {value : CoreTerm}
    (htype : HasType [] value .natTy) (hvalue : Value value) :
    value = .zero ∨ (∃ number, value = .succ number) ∨
      (∃ numeral, value = .natLit numeral) := by
  cases hvalue with
  | sort level => cases htype
  | pi domain codomain => cases htype
  | sigma domain codomain => cases htype
  | lam domain body => cases htype
  | natTy => cases htype
  | zero => exact Or.inl rfl
  | natLit numeral => exact Or.inr (Or.inr ⟨numeral, rfl⟩)
  | succ hnumber => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | empty => cases htype
  | unit => cases htype
  | star => cases htype
  | eqType _ _ _ => cases htype
  | reflTerm _ _ => cases htype
  | pair _ _ _ => cases htype

theorem HasType.value_unit_is_star {ctx : List CoreTerm} {value : CoreTerm}
    (htype : HasType ctx value .unit) (hvalue : Value value) : value = .star := by
  cases hvalue with
  | sort level => cases htype
  | pi domain codomain => cases htype
  | sigma domain codomain => cases htype
  | lam domain body => cases htype
  | natTy => cases htype
  | zero => cases htype
  | natLit number => cases htype
  | succ hnumber => cases htype
  | empty => cases htype
  | unit => cases htype
  | star => rfl
  | eqType _ _ _ => cases htype
  | reflTerm _ _ => cases htype
  | pair _ _ _ => cases htype


theorem CompatibleStep.sort_impossible {level : Nat} {target : CoreTerm}
    (h : CompatibleStep (.sort level) target) : False := by
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.natTy_impossible {target : CoreTerm}
    (h : CompatibleStep .natTy target) : False := by
  cases h with
  | head hstep => cases hstep

theorem CompatibleStep.unit_impossible {target : CoreTerm}
    (h : CompatibleStep .unit target) : False := by
  cases h with
  | head hstep => cases hstep

theorem MultiStep.sort_terminal {level : Nat} {target : CoreTerm}
    (h : MultiStep CompatibleStep (.sort level) target) : target = .sort level := by
  cases h with
  | refl => rfl
  | tail hstep _ => exact False.elim hstep.sort_impossible

theorem MultiStep.natTy_terminal {target : CoreTerm}
    (h : MultiStep CompatibleStep .natTy target) : target = .natTy := by
  cases h with
  | refl => rfl
  | tail hstep _ => exact False.elim hstep.natTy_impossible

theorem MultiStep.unit_terminal {target : CoreTerm}
    (h : MultiStep CompatibleStep .unit target) : target = .unit := by
  cases h with
  | refl => rfl
  | tail hstep _ => exact False.elim hstep.unit_impossible

theorem MultiStep.empty_terminal {target : CoreTerm}
    (h : MultiStep CompatibleStep .empty target) : target = .empty := by
  cases h with
  | refl => rfl
  | tail hstep _ => exact False.elim (CompatibleStep.empty_no_step hstep)

theorem Conv.sort_not_empty {level : Nat}
    (h : Conv (.sort level) .empty) : False := by
  obtain ⟨common, hsort, hempty⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hsortEq := hsort.sort_terminal
  have hemptyEq := hempty.empty_terminal
  rw [hsortEq] at hemptyEq
  cases hemptyEq

theorem Conv.pi_not_empty {domain codomain : CoreTerm}
    (h : Conv (.pi domain codomain) .empty) : False := by
  obtain ⟨common, hpi, hempty⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨domain', codomain', hshape, _, _⟩ := CompatibleSteps.pi_components hpi rfl
  have hemptyEq := hempty.empty_terminal
  have hshapeEmpty : (Term.pi domain' codomain') = .empty := hshape.symm.trans hemptyEq
  cases hshapeEmpty

theorem Conv.natTy_not_empty
    (h : Conv .natTy .empty) : False := by
  obtain ⟨common, hnat, hempty⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hnatEq := hnat.natTy_terminal
  have hemptyEq := hempty.empty_terminal
  rw [hnatEq] at hemptyEq
  cases hemptyEq

theorem Conv.unit_not_empty
    (h : Conv .unit .empty) : False := by
  obtain ⟨common, hunit, hempty⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hunitEq := hunit.unit_terminal
  have hemptyEq := hempty.empty_terminal
  rw [hunitEq] at hemptyEq
  cases hemptyEq

theorem Conv.eq_not_empty {type left right : CoreTerm}
    (h : Conv (.eq type left right) .empty) : False := by
  obtain ⟨common, heq, hempty⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  obtain ⟨type', left', right', hshape, _, _, _⟩ :=
    CompatibleSteps.eq_components heq rfl
  have hemptyEq := hempty.empty_terminal
  have hshapeEmpty : (Term.eq type' left' right') = .empty := hshape.symm.trans hemptyEq
  cases hshapeEmpty

theorem Conv.sort_not_pi {level : Nat} {domain codomain : CoreTerm}
    (h : Conv (.sort level) (.pi domain codomain)) : False := by
  obtain ⟨common, hsort, hpi⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hsortEq : common = .sort level := hsort.sort_terminal
  obtain ⟨commonDomain, commonCodomain, hcommon, _, _⟩ :=
    CompatibleSteps.pi_components hpi rfl
  rw [hsortEq] at hcommon
  cases hcommon

theorem Conv.natTy_not_pi {domain codomain : CoreTerm}
    (h : Conv .natTy (.pi domain codomain)) : False := by
  obtain ⟨common, hnat, hpi⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hnatEq : common = .natTy := hnat.natTy_terminal
  obtain ⟨commonDomain, commonCodomain, hcommon, _, _⟩ :=
    CompatibleSteps.pi_components hpi rfl
  rw [hnatEq] at hcommon
  cases hcommon

theorem Conv.sort_not_natTy {level : Nat}
    (h : Conv (.sort level) .natTy) : False := by
  obtain ⟨common, hsort, hnat⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hsortEq : common = .sort level := hsort.sort_terminal
  have hnatEq : common = .natTy := hnat.natTy_terminal
  rw [hsortEq] at hnatEq
  cases hnatEq

theorem Conv.pi_not_natTy {domain codomain : CoreTerm}
    (h : Conv (.pi domain codomain) .natTy) : False :=
  Conv.natTy_not_pi h.symm

theorem Conv.sort_not_unit {level : Nat} (h : Conv (.sort level) .unit) : False := by
  obtain ⟨common, hsort, hunit⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hsortEq : common = .sort level := hsort.sort_terminal
  have hunitEq : common = .unit := hunit.unit_terminal
  rw [hsortEq] at hunitEq
  cases hunitEq

theorem Conv.natTy_not_unit (h : Conv .natTy .unit) : False := by
  obtain ⟨common, hnat, hunit⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hnatEq : common = .natTy := hnat.natTy_terminal
  have hunitEq : common = .unit := hunit.unit_terminal
  rw [hnatEq] at hunitEq
  cases hunitEq

theorem Conv.pi_not_unit {domain codomain : CoreTerm}
    (h : Conv (.pi domain codomain) .unit) : False := by
  obtain ⟨common, hpi, hunit⟩ :=
    h.toCompatibleConv.joins_when_confluent
      (fun hleft hright => CompatibleStep.multiStep_confluent hleft hright)
  have hunitEq : common = .unit := hunit.unit_terminal
  obtain ⟨commonDomain, commonCodomain, hshape, _, _⟩ :=
    CompatibleSteps.pi_components hpi rfl
  rw [hunitEq] at hshape
  cases hshape

theorem Conv.unit_not_pi {domain codomain : CoreTerm}
    (h : Conv .unit (.pi domain codomain)) : False :=
  Conv.pi_not_unit h.symm

theorem Conv.unit_not_natTy (h : Conv .unit .natTy) : False :=
  Conv.natTy_not_unit h.symm

theorem HasType.value_unit_is_star_conv
    {ctx : List CoreTerm} {value ty : CoreTerm}
    (htype : HasType ctx value ty) (hvalue : Value value)
    (hty : Conv ty .unit) : value = .star := by
  cases hvalue with
  | sort level => cases htype with
      | sort _ _ => exact False.elim (Conv.sort_not_unit hty)
  | pi domain codomain => cases htype with
      | pi _ _ => exact False.elim (Conv.sort_not_unit hty)
  | lam domain body => cases htype with
      | lam _ _ => exact False.elim (Conv.pi_not_unit hty)
  | natTy => cases htype with
      | natTy _ => exact False.elim (Conv.sort_not_unit hty)
  | zero => cases htype with
      | zero _ => exact False.elim (Conv.natTy_not_unit hty)
  | natLit number => cases htype with
      | natLit _ _ => exact False.elim (Conv.natTy_not_unit hty)
  | succ hnumber => cases htype with
      | succ _ => exact False.elim (Conv.natTy_not_unit hty)
  | empty => cases htype with
      | empty _ => exact False.elim (Conv.sort_not_unit hty)
  | unit => cases htype with
      | unit _ => exact False.elim (Conv.sort_not_unit hty)
  | star => cases htype with
      | star _ => rfl
  | eqType _ _ _ => cases htype with
      | eq _ _ _ => exact False.elim (Conv.sort_not_unit hty)
  | reflTerm _ _ => cases htype with
      | refl _ _ => exact False.elim (Conv.eq_not_unit hty)
  | sigma _ _ => cases htype with
      | sigma _ _ => exact False.elim (Conv.sort_not_unit hty)
  | pair _ _ _ => cases htype with
      | pair _ _ _ _ => exact False.elim (Conv.sigma_not_unit hty)

theorem HasTypeConv.value_unit_is_star {ctx : List CoreTerm} {value ty : CoreTerm}
    (htype : HasTypeConv ctx value ty) (hvalue : Value value)
    (hty : Conv ty .unit) : value = .star := by
  induction htype with
  | exact hexact => exact HasType.value_unit_is_star_conv hexact hvalue hty
  | convert hbase hconv ih => exact ih hvalue (Conv.trans hconv.1 hty)
  | pi hdomain hcodomain =>
      cases hvalue with
      | pi _ _ => exact False.elim (Conv.sort_not_unit hty)
  | lam hdomain hbody =>
      cases hvalue with
      | lam _ _ => exact False.elim (Conv.pi_not_unit hty)
  | app => cases hvalue
  | succ hnumber =>
      cases hvalue with
      | succ _ => exact False.elim (Conv.natTy_not_unit hty)
  | natRec => cases hvalue
  | empty _ => cases hvalue with
      | empty => exact False.elim (Conv.sort_not_unit hty)
  | emptyRec => cases hvalue
  | unit _ =>
      cases hvalue with
      | unit => exact False.elim (Conv.sort_not_unit hty)
  | star _ =>
      cases hvalue with
      | star => rfl
  | unitRec => cases hvalue
  | eq htype hleft hright =>
      cases hvalue with
      | eqType _ _ _ => exact False.elim (Conv.sort_not_unit hty)
  | refl htype hvalue =>
      cases hvalue with
      | reflTerm _ _ => exact False.elim (Conv.eq_not_unit hty)
  | sigma _ _ => cases hvalue with
      | sigma _ _ => exact False.elim (Conv.sort_not_unit hty)
  | pair _ _ _ => cases hvalue with
      | pair _ _ _ => exact False.elim (Conv.sigma_not_unit hty)
  | fst _ => cases hvalue
  | snd _ => cases hvalue
  | eqRec => cases hvalue


theorem HasType.value_pi_is_lambda_conv
    {ctx : List CoreTerm} {value ty domain codomain : CoreTerm}
    (htype : HasType ctx value ty) (hvalue : Value value)
    (hty : Conv ty (.pi domain codomain)) :
    ∃ lambdaDomain body, value = .lam lambdaDomain body := by
  cases hvalue with
  | sort level =>
      cases htype with
      | sort _ _ => exact False.elim (Conv.sort_not_pi hty)
  | pi valueDomain valueCodomain =>
      cases htype with
      | pi _ _ => exact False.elim (Conv.sort_not_pi hty)
  | sigma _ _ => cases htype with
      | sigma _ _ => exact False.elim (Conv.sort_not_pi hty)
  | lam lambdaDomain body => exact ⟨lambdaDomain, body, rfl⟩
  | natTy =>
      cases htype with
      | natTy _ => exact False.elim (Conv.sort_not_pi hty)
  | zero =>
      cases htype with
      | zero _ => exact False.elim (Conv.natTy_not_pi hty)
  | natLit numeral =>
      cases htype with
      | natLit _ _ => exact False.elim (Conv.natTy_not_pi hty)
  | succ hnumber =>
      cases htype with
      | succ _ => exact False.elim (Conv.natTy_not_pi hty)
  | empty => cases htype with
      | empty _ => exact False.elim (Conv.sort_not_pi hty)
  | unit => cases htype with
      | unit _ => exact False.elim (Conv.sort_not_pi hty)
  | star => cases htype with
      | star _ => exact False.elim (Conv.unit_not_pi hty)
  | eqType _ _ _ => cases htype with
      | eq _ _ _ => exact False.elim (Conv.sort_not_pi hty)
  | reflTerm _ _ => cases htype with
      | refl _ _ => exact False.elim (Conv.eq_not_pi hty)
  | pair _ _ _ => cases htype with
      | pair _ _ _ _ => exact False.elim (Conv.sigma_not_pi hty)

theorem HasType.value_nat_is_constructor_conv
    {ctx : List CoreTerm} {value ty : CoreTerm} (htype : HasType ctx value ty)
    (hvalue : Value value) (hty : Conv ty .natTy) :
    value = .zero ∨ (∃ number, value = .succ number) ∨
      (∃ numeral, value = .natLit numeral) := by
  cases hvalue with
  | sort level =>
      cases htype with
      | sort _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | pi domain codomain =>
      cases htype with
      | pi _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | sigma domain codomain =>
      cases htype with
      | sigma _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | lam domain body =>
      cases htype with
      | lam _ _ => exact False.elim (Conv.pi_not_natTy hty)
  | natTy =>
      cases htype with
      | natTy _ => exact False.elim (Conv.sort_not_natTy hty)
  | zero =>
      cases htype with
      | zero _ => exact Or.inl rfl
  | natLit numeral =>
      cases htype with
      | natLit _ _ => exact Or.inr (Or.inr ⟨numeral, rfl⟩)
  | succ hnumber =>
      cases htype with
      | succ _ => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | empty => cases htype with
      | empty _ => exact False.elim (Conv.sort_not_natTy hty)
  | unit => cases htype with
      | unit _ => exact False.elim (Conv.sort_not_natTy hty)
  | star => cases htype with
      | star _ => exact False.elim (Conv.unit_not_natTy hty)
  | eqType _ _ _ => cases htype with
      | eq _ _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | reflTerm _ _ => cases htype with
      | refl _ _ => exact False.elim (Conv.eq_not_natTy hty)
  | pair _ _ _ => cases htype with
      | pair _ _ _ _ => exact False.elim (Conv.sigma_not_natTy hty)

theorem HasTypeConv.value_pi_is_lambda
    {ctx : List CoreTerm} {value ty domain codomain : CoreTerm}
    (htype : HasTypeConv ctx value ty) (hvalue : Value value)
    (hty : Conv ty (.pi domain codomain)) :
    ∃ lambdaDomain body, value = .lam lambdaDomain body := by
  induction htype generalizing domain codomain with
  | exact hexact => exact HasType.value_pi_is_lambda_conv hexact hvalue hty
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact ih hvalue (Conv.trans hconv.1 hty)
  | pi hdomain hcodomain =>
      cases hvalue with
      | pi _ _ => exact False.elim (Conv.sort_not_pi hty)
  | sigma hdomain hcodomain =>
      cases hvalue with
      | sigma _ _ => exact False.elim (Conv.sort_not_pi hty)
  | @lam ctx lambdaDomain lambdaBody codomain level hdomain hbody =>
      exact ⟨lambdaDomain, lambdaBody, rfl⟩
  | app => cases hvalue
  | succ =>
      cases hvalue with
      | succ _ => exact False.elim (Conv.natTy_not_pi hty)
  | natRec => cases hvalue
  | empty _ => cases hvalue with
      | empty => exact False.elim (Conv.sort_not_pi hty)
  | emptyRec => cases hvalue
  | unit _ => cases hvalue with
      | unit => exact False.elim (Conv.sort_not_pi hty)
  | star _ => cases hvalue with
      | star => exact False.elim (Conv.unit_not_pi hty)
  | unitRec => cases hvalue
  | eq _ _ _ => cases hvalue with
      | eqType _ _ _ => exact False.elim (Conv.sort_not_pi hty)
  | refl _ _ => cases hvalue with
      | reflTerm _ _ => exact False.elim (Conv.eq_not_pi hty)
  | eqRec => cases hvalue
  | pair _ _ _ => cases hvalue with
      | pair _ _ _ => exact False.elim (Conv.sigma_not_pi hty)
  | fst _ => cases hvalue
  | snd _ => cases hvalue

theorem HasTypeConv.value_nat_is_constructor
    {ctx : List CoreTerm} {value ty : CoreTerm} (htype : HasTypeConv ctx value ty)
    (hvalue : Value value) (hty : Conv ty .natTy) :
    value = .zero ∨ (∃ number, value = .succ number) ∨
      (∃ numeral, value = .natLit numeral) := by
  induction htype with
  | exact hexact => exact HasType.value_nat_is_constructor_conv hexact hvalue hty
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact ih hvalue (Conv.trans hconv.1 hty)
  | pi hdomain hcodomain =>
      cases hvalue with
      | pi _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | sigma hdomain hcodomain =>
      cases hvalue with
      | sigma _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | lam hdomain hbody =>
      cases hvalue with
      | lam _ _ => exact False.elim (Conv.pi_not_natTy hty)
  | app => cases hvalue
  | succ hnumber =>
      cases hvalue with
      | succ hnumberValue => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | natRec => cases hvalue
  | empty _ => cases hvalue with
      | empty => exact False.elim (Conv.sort_not_natTy hty)
  | emptyRec => cases hvalue
  | unit _ => cases hvalue with
      | unit => exact False.elim (Conv.sort_not_natTy hty)
  | star _ => cases hvalue with
      | star => exact False.elim (Conv.unit_not_natTy hty)
  | unitRec => cases hvalue
  | eq _ _ _ => cases hvalue with
      | eqType _ _ _ => exact False.elim (Conv.sort_not_natTy hty)
  | refl _ _ => cases hvalue with
      | reflTerm _ _ => exact False.elim (Conv.eq_not_natTy hty)
  | eqRec => cases hvalue
  | pair _ _ _ => cases hvalue with
      | pair _ _ _ => exact False.elim (Conv.sigma_not_natTy hty)
  | fst _ => cases hvalue
  | snd _ => cases hvalue

theorem Conv.sort_not_eq {level : Nat} {type left right : CoreTerm}
    (h : Conv (.sort level) (.eq type left right)) : False :=
  Conv.eq_not_sort h.symm

theorem Conv.natTy_not_eq {type left right : CoreTerm}
    (h : Conv .natTy (.eq type left right)) : False :=
  Conv.eq_not_natTy h.symm

theorem Conv.unit_not_eq {type left right : CoreTerm}
    (h : Conv .unit (.eq type left right)) : False :=
  Conv.eq_not_unit h.symm

theorem Conv.pi_not_eq {domain codomain type left right : CoreTerm}
    (h : Conv (.pi domain codomain) (.eq type left right)) : False :=
  Conv.eq_not_pi h.symm

theorem HasType.value_eq_is_refl_conv
    {ctx : List CoreTerm} {value ty type left right : CoreTerm}
    (htype : HasType ctx value ty) (hvalue : Value value)
    (hty : Conv ty (.eq type left right)) :
    ∃ reflType reflValue, value = .refl reflType reflValue := by
  cases hvalue with
  | sort level => cases htype with
      | sort _ _ => exact False.elim (Conv.sort_not_eq hty)
  | pi _ _ => cases htype with
      | pi _ _ => exact False.elim (Conv.sort_not_eq hty)
  | lam _ _ => cases htype with
      | lam _ _ => exact False.elim (Conv.pi_not_eq hty)
  | sigma _ _ => cases htype with
      | sigma _ _ => exact False.elim (Conv.sort_not_eq hty)
  | natTy => cases htype with
      | natTy _ => exact False.elim (Conv.sort_not_eq hty)
  | zero => cases htype with
      | zero _ => exact False.elim (Conv.natTy_not_eq hty)
  | natLit _ => cases htype with
      | natLit _ _ => exact False.elim (Conv.natTy_not_eq hty)
  | succ _ => cases htype with
      | succ _ => exact False.elim (Conv.natTy_not_eq hty)
  | empty => cases htype with
      | empty _ => exact False.elim (Conv.sort_not_eq hty)
  | unit => cases htype with
      | unit _ => exact False.elim (Conv.sort_not_eq hty)
  | star => cases htype with
      | star _ => exact False.elim (Conv.unit_not_eq hty)
  | eqType _ _ _ => cases htype with
      | eq _ _ _ => exact False.elim (Conv.sort_not_eq hty)
  | reflTerm reflType reflValue =>
      exact ⟨reflType, reflValue, rfl⟩
  | pair _ _ _ => cases htype with
      | pair _ _ _ _ => exact False.elim (Conv.sigma_not_eq hty)

theorem HasTypeConv.value_eq_is_refl
    {ctx : List CoreTerm} {value ty type left right : CoreTerm}
    (htype : HasTypeConv ctx value ty) (hvalue : Value value)
    (hty : Conv ty (.eq type left right)) :
    ∃ reflType reflValue, value = .refl reflType reflValue := by
  induction htype generalizing type left right with
  | exact hexact => exact HasType.value_eq_is_refl_conv hexact hvalue hty
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact ih hvalue (Conv.trans hconv.1 hty)
  | pi hdomain hcodomain => cases hvalue with
      | pi _ _ => exact False.elim (Conv.sort_not_eq hty)
  | sigma hdomain hcodomain =>
      cases hvalue with
      | sigma _ _ => exact False.elim (Conv.sort_not_eq hty)
  | lam hdomain hbody => cases hvalue with
      | lam _ _ => exact False.elim (Conv.pi_not_eq hty)
  | app => cases hvalue
  | succ hnumber => cases hvalue with
      | succ _ => exact False.elim (Conv.natTy_not_eq hty)
  | natRec => cases hvalue
  | empty _ => cases hvalue with
      | empty => exact False.elim (Conv.sort_not_eq hty)
  | emptyRec => cases hvalue
  | unit _ => cases hvalue with
      | unit => exact False.elim (Conv.sort_not_eq hty)
  | star _ => cases hvalue with
      | star => exact False.elim (Conv.unit_not_eq hty)
  | unitRec => cases hvalue
  | eq _ _ _ => cases hvalue with
      | eqType _ _ _ => exact False.elim (Conv.sort_not_eq hty)
  | refl _ _ => cases hvalue with
      | reflTerm _ _ => exact ⟨_, _, rfl⟩
  | eqRec => cases hvalue
  | pair _ _ _ => cases hvalue with
      | pair _ _ _ => exact False.elim (Conv.sigma_not_eq hty)
  | fst _ => cases hvalue
  | snd _ => cases hvalue

theorem Value.no_app {fn arg : CoreTerm} : ¬ Value (.app fn arg) := by
  intro h
  cases h

theorem Value.no_natRec {motive base step target : CoreTerm} :
    ¬ Value (.natRec motive base step target) := by
  intro h
  cases h

theorem Value.no_unitRec {motive proof target : CoreTerm} :
    ¬ Value (.unitRec motive proof target) := by
  intro h
  cases h

theorem Value.no_eqRec {type left motive proof value equation : CoreTerm} :
    ¬ Value (.eqRec type left motive proof value equation) := by
  intro h
  cases h

theorem Value.no_emptyRec {motive proof : CoreTerm} :
    ¬ Value (.emptyRec motive proof) := by
  intro h
  cases h

theorem HasType.closed_empty_absurd {ctx : List CoreTerm} {term ty : CoreTerm}
    (hctx : ctx = []) (htype : HasType ctx term ty) (hvalue : Value term)
    (hty : Conv ty .empty) : False := by
  cases hvalue with
  | sort _ => cases htype with
      | sort _ => exact Conv.sort_not_empty hty
  | pi _ _ => cases htype with
      | pi _ _ => exact Conv.sort_not_empty hty
  | sigma _ _ => cases htype with
      | sigma _ _ => exact Conv.sort_not_empty hty
  | lam _ _ => cases htype with
      | lam _ _ => exact Conv.pi_not_empty hty
  | natTy => cases htype with
      | natTy _ => exact Conv.sort_not_empty hty
  | zero => cases htype with
      | zero _ => exact Conv.natTy_not_empty hty
  | natLit _ => cases htype with
      | natLit _ _ => exact Conv.natTy_not_empty hty
  | succ _ => cases htype with
      | succ _ => exact Conv.natTy_not_empty hty
  | empty => cases htype with
      | empty _ => exact Conv.sort_not_empty hty
  | unit => cases htype with
      | unit _ => exact Conv.sort_not_empty hty
  | star => cases htype with
      | star _ => exact Conv.unit_not_empty hty
  | eqType _ _ _ => cases htype with
      | eq _ _ _ => exact Conv.sort_not_empty hty
  | reflTerm _ _ => cases htype with
      | refl _ _ => exact Conv.eq_not_empty hty
  | pair _ _ _ => cases htype with
      | pair _ _ _ _ => exact Conv.sigma_not_empty hty
  all_goals contradiction

theorem HasTypeConv.closed_empty_absurd {ctx : List CoreTerm} {term ty : CoreTerm}
    (hctx : ctx = []) (htype : HasTypeConv ctx term ty) (hvalue : Value term)
    (hty : Conv ty .empty) : False := by
  revert hctx hvalue hty
  induction htype with
  | exact hexact =>
      intro hctx hvalue hty
      exact HasType.closed_empty_absurd hctx hexact hvalue hty
  | @convert _ _ sourceType targetType hbase hconv ih =>
      intro hctx hvalue hty
      exact ih hctx hvalue (Conv.trans hconv.1 hty)
  | pi _ _ => intro _ hvalue hty; cases hvalue with
      | pi _ _ => exact Conv.sort_not_empty hty
  | sigma _ _ => intro _ hvalue hty; cases hvalue with
      | sigma _ _ => exact Conv.sort_not_empty hty
  | lam _ _ => intro _ hvalue hty; cases hvalue with
      | lam _ _ => exact Conv.pi_not_empty hty
  | app => intro _ hvalue _; exact Value.no_app hvalue
  | succ _ => intro _ hvalue hty; cases hvalue with
      | succ _ => exact Conv.natTy_not_empty hty
  | natRec => intro _ hvalue _; exact Value.no_natRec hvalue
  | empty _ => intro _ hvalue hty; cases hvalue with
      | empty => exact Conv.sort_not_empty hty
  | emptyRec _ _ => intro _ hvalue _; exact Value.no_emptyRec hvalue
  | unit _ => intro _ hvalue hty; cases hvalue with
      | unit => exact Conv.sort_not_empty hty
  | star _ => intro _ hvalue hty; cases hvalue with
      | star => exact Conv.unit_not_empty hty
  | unitRec => intro _ hvalue _; exact Value.no_unitRec hvalue
  | eq _ _ _ => intro _ hvalue hty; cases hvalue with
      | eqType _ _ _ => exact Conv.sort_not_empty hty
  | refl _ _ => intro _ hvalue hty; cases hvalue with
      | reflTerm _ _ => exact Conv.eq_not_empty hty
  | pair _ _ _ => intro _ hvalue hty; cases hvalue with
      | pair _ _ _ => exact Conv.sigma_not_empty hty
  | fst => intro _ hvalue _; cases hvalue
  | snd => intro _ hvalue _; cases hvalue
  | eqRec => intro _ hvalue _; exact Value.no_eqRec hvalue

theorem HasType.value_sigma_is_pair_conv
    {ctx : List CoreTerm} {value ty domain codomain : CoreTerm}
    (htype : HasType ctx value ty) (hvalue : Value value)
    (hty : Conv ty (.sigma domain codomain)) :
    ∃ type first second, value = .pair type first second := by
  cases hvalue with
  | sort _ => cases htype with
      | sort _ => exact False.elim (Conv.sort_not_sigma hty)
  | pi _ _ => cases htype with
      | pi _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | sigma _ _ => cases htype with
      | sigma _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | lam _ _ => cases htype with
      | lam _ _ => exact False.elim (Conv.pi_not_sigma hty)
  | natTy => cases htype with
      | natTy _ => exact False.elim (Conv.sort_not_sigma hty)
  | zero => cases htype with
      | zero _ => exact False.elim (Conv.natTy_not_sigma hty)
  | natLit _ => cases htype with
      | natLit _ _ => exact False.elim (Conv.natTy_not_sigma hty)
  | succ _ => cases htype with
      | succ _ => exact False.elim (Conv.natTy_not_sigma hty)
  | empty => cases htype with
      | empty _ => exact False.elim (Conv.sort_not_sigma hty)
  | unit => cases htype with
      | unit _ => exact False.elim (Conv.sort_not_sigma hty)
  | star => cases htype with
      | star _ => exact False.elim (Conv.unitType_not_sigma hty)
  | eqType _ _ _ => cases htype with
      | eq _ _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | reflTerm _ _ => cases htype with
      | refl _ _ => exact False.elim (Conv.eq_not_sigma hty)
  | pair type first second =>
      cases htype with
      | pair _ _ _ _ => exact ⟨_, _, _, rfl⟩

theorem HasTypeConv.value_sigma_is_pair
    {ctx : List CoreTerm} {value ty domain codomain : CoreTerm}
    (htype : HasTypeConv ctx value ty) (hvalue : Value value)
    (hty : Conv ty (.sigma domain codomain)) :
    ∃ type first second, value = .pair type first second := by
  induction htype generalizing domain codomain with
  | exact hexact => exact HasType.value_sigma_is_pair_conv hexact hvalue hty
  | @convert _ _ sourceType targetType hbase hconv ih =>
      exact ih hvalue (Conv.trans hconv.1 hty)
  | pi => cases hvalue with
      | pi _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | lam => cases hvalue with
      | lam _ _ => exact False.elim (Conv.pi_not_sigma hty)
  | sigma => cases hvalue with
      | sigma _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | pair => cases hvalue with
      | pair _ _ _ => exact ⟨_, _, _, rfl⟩
  | app => cases hvalue
  | fst => cases hvalue
  | snd => cases hvalue
  | succ => cases hvalue with
      | succ _ => exact False.elim (Conv.natTy_not_sigma hty)
  | natRec => cases hvalue
  | empty _ => cases hvalue with
      | empty => exact False.elim (Conv.sort_not_sigma hty)
  | emptyRec => cases hvalue
  | unit _ => cases hvalue with
      | unit => exact False.elim (Conv.sort_not_sigma hty)
  | star _ => cases hvalue with
      | star => exact False.elim (Conv.unitType_not_sigma hty)
  | unitRec => cases hvalue
  | eq _ _ _ => cases hvalue with
      | eqType _ _ _ => exact False.elim (Conv.sort_not_sigma hty)
  | refl _ _ => cases hvalue with
      | reflTerm _ _ => exact False.elim (Conv.eq_not_sigma hty)
  | eqRec => cases hvalue


theorem progress_when_empty {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasType ctx term ty) : ctx = [] →
    Value term ∨ ∃ next, HeadStep term next := by
  induction h with
  | sort ctx level => intro _; exact Or.inl (.sort level)
  | var hlookup =>
      intro hctx
      rw [hctx] at hlookup
      simp [lookupType, lookupHome] at hlookup
  | pi hdomain hcodomain ihdomain ihcodomain =>
      intro _
      exact Or.inl (.pi _ _)
  | lam hdomain hbody ihdomain ihbody =>
      intro _
      exact Or.inl (.lam _ _)
  | app hfn harg ihfn iharg =>
      rename_i ctx0 domain codomain fn arg
      intro hctx
      have hfnClosed := hfn
      rw [hctx] at hfnClosed
      cases ihfn hctx with
      | inl hvalue =>
          obtain ⟨lambdaDomain, body, heq⟩ := value_pi_is_lambda hfnClosed hvalue
          have hbeta : HeadStep (.app fn arg)
              (_root_.MiniKernel.substTop arg body) := by
            rw [heq]
            exact HeadStep.beta lambdaDomain body arg
          exact Or.inr ⟨_, hbeta⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, HeadStep.appFunction hnext⟩
  | sigma hdomain hcodomain ihdomain ihcodomain =>
      intro _
      exact Or.inl (.sigma _ _)
  | pair hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      intro _
      exact Or.inl (.pair _ _ _)
  | @fst ctx pair domain codomain hpair ihpair =>
      intro hctx
      cases ihpair hctx with
      | inl hvalue =>
          have hpairClosed : HasType [] pair (.sigma domain codomain) := by
            simpa [hctx] using hpair
          obtain ⟨pairType, first, second, heq⟩ :=
            HasType.value_sigma_is_pair_conv hpairClosed hvalue (Conv.refl _)
          rw [heq]
          exact Or.inr ⟨first, HeadStep.fstPair pairType first second⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, HeadStep.fstTarget hnext⟩
  | @snd ctx pair domain codomain hpair ihpair =>
      intro hctx
      cases ihpair hctx with
      | inl hvalue =>
          have hpairClosed : HasType [] pair (.sigma domain codomain) := by
            simpa [hctx] using hpair
          obtain ⟨pairType, first, second, heq⟩ :=
            HasType.value_sigma_is_pair_conv hpairClosed hvalue (Conv.refl _)
          rw [heq]
          exact Or.inr ⟨second, HeadStep.sndPair pairType first second⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, HeadStep.sndTarget hnext⟩
  | natTy ctx => intro _; exact Or.inl .natTy
  | zero ctx => intro _; exact Or.inl .zero
  | natLit ctx value => intro _; exact Or.inl (.natLit value)
  | succ hn ih =>
      intro hctx
      cases ih hctx with
      | inl hvalue => exact Or.inl (.succ hvalue)
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨.succ next, HeadStep.succ hnext⟩
  | natRec hm hz hs hn ihm ihz ihs ihn =>
      intro hctx
      have hnClosed := hn
      rw [hctx] at hnClosed
      cases ihn hctx with
      | inl hvalue =>
          obtain hzero | ⟨number, hsucc⟩ | ⟨numeral, hnum⟩ :=
            value_nat_is_constructor hnClosed hvalue
          · rw [hzero]
            exact Or.inr ⟨_, HeadStep.natRecZero _ _ _⟩
          · rw [hsucc]
            exact Or.inr ⟨_, HeadStep.natRecSucc _ _ _ _⟩
          · cases numeral with
            | zero =>
                rw [hnum]
                exact Or.inr ⟨_, HeadStep.natRecNumeralZero _ _ _⟩
            | succ numeral =>
                rw [hnum]
                exact Or.inr ⟨_, HeadStep.natRecNumeralSucc _ _ _ _⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, HeadStep.natRecTarget hnext⟩
  | empty ctx => intro _; exact Or.inl .empty
  | emptyRec hm hp ihm ihp =>
      rename_i motive proof level
      intro hctx
      have hproofClosed : HasType [] proof .empty := by simpa [hctx] using hp
      cases ihp hctx with
      | inl hvalue => exact False.elim (HasType.closed_empty_absurd rfl hproofClosed hvalue (Conv.refl _))
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨.emptyRec motive next, HeadStep.emptyRecProof hnext⟩
  | unit ctx => intro _; exact Or.inl .unit
  | star ctx => intro _; exact Or.inl .star
  | unitRec hm hp hu ihm ihp ihu =>
      rename_i motive proof target level
      intro hctx
      have huClosed : HasType [] target .unit := by
        simpa [hctx] using hu
      cases ihu hctx with
      | inl hvalue =>
          have hstar := HasType.value_unit_is_star huClosed hvalue
          rw [hstar]
          exact Or.inr ⟨_, HeadStep.unitRecStar _ _⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, HeadStep.unitRecTarget hnext⟩
  | eq htype hleft hright => intro _; exact Or.inl (.eqType _ _ _)
  | refl htype hvalue => intro _; exact Or.inl (.reflTerm _ _)
  | eqRec htype hleft hmotive hproof hvalue hequation ihType ihLeft ihMotive ihProof ihValue ihEquation =>
      intro hctx
      rename_i type left motive proof value equation level motiveLevel
      have hequationClosed : HasType [] equation (.eq type left value) := by
        simpa [hctx] using hequation
      cases ihEquation hctx with
      | inl hequationValue =>
          obtain ⟨reflType, reflValue, hequationShape⟩ :=
            HasType.value_eq_is_refl_conv hequationClosed hequationValue (Conv.refl _)
          rw [hequationShape]
          exact Or.inr ⟨proof, HeadStep.eqRecRefl type left motive proof value reflType reflValue⟩
      | inr hequationStep =>
          obtain ⟨next, hnext⟩ := hequationStep
          exact Or.inr ⟨_, HeadStep.eqRecTarget hnext⟩

theorem closed_progress {term ty : CoreTerm} (h : HasType [] term ty) :
    Value term ∨ ∃ next, HeadStep term next := progress_when_empty h rfl

theorem HasTypeConv.progress_when_empty {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeConv ctx term ty) : ctx = [] →
    Value term ∨ ∃ next, HeadStep term next := by
  induction h with
  | exact hexact => exact _root_.MiniKernel.DependentPi.progress_when_empty hexact
  | convert hbase hconv ih => intro hctx; exact ih hctx
  | pi hdomain hcodomain => intro _; exact Or.inl (.pi _ _)
  | lam hdomain hbody => intro _; exact Or.inl (.lam _ _)
  | sigma hdomain hcodomain => intro _; exact Or.inl (.sigma _ _)
  | pair hdomain hcodomain hfirst hsecond => intro _; exact Or.inl (.pair _ _ _)
  | fst hpair ihpair =>
      intro hctx
      cases ihpair hctx with
      | inl hvalue =>
          obtain ⟨pairType, first, second, heq⟩ :=
            HasTypeConv.value_sigma_is_pair hpair hvalue (Conv.refl _)
          rw [heq]
          exact Or.inr ⟨first, .fstPair pairType first second⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, .fstTarget hnext⟩
  | snd hpair ihpair =>
      intro hctx
      cases ihpair hctx with
      | inl hvalue =>
          obtain ⟨pairType, first, second, heq⟩ :=
            HasTypeConv.value_sigma_is_pair hpair hvalue (Conv.refl _)
          rw [heq]
          exact Or.inr ⟨second, .sndPair pairType first second⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, .sndTarget hnext⟩
  | @app ctx domain codomain fn arg hfn harg ihfn iharg =>
      intro hctx
      cases ihfn hctx with
      | inl hvalue =>
          obtain ⟨lambdaDomain, body, hfunctionEq⟩ :=
            HasTypeConv.value_pi_is_lambda hfn hvalue (Conv.refl _)
          have hbeta : HeadStep (.app fn arg)
              (_root_.MiniKernel.substTop arg body) := by
            rw [hfunctionEq]
            exact .beta lambdaDomain body arg
          exact Or.inr ⟨_, hbeta⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, .appFunction hnext⟩
  | succ hnumber ihnumber =>
      intro hctx
      cases ihnumber hctx with
      | inl hvalue => exact Or.inl (.succ hvalue)
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, .succ hnext⟩
  | natRec hmotive hbase hstep htarget ihmotive ihbase ihstep ihtarget =>
      intro hctx
      cases ihtarget hctx with
      | inl hvalue =>
          obtain hzero | ⟨number, hsucc⟩ | ⟨numeral, hnum⟩ :=
            HasTypeConv.value_nat_is_constructor htarget hvalue (Conv.refl _)
          · rw [hzero]
            exact Or.inr ⟨_, .natRecZero _ _ _⟩
          · rw [hsucc]
            exact Or.inr ⟨_, .natRecSucc _ _ _ _⟩
          · cases numeral with
            | zero =>
                rw [hnum]
                exact Or.inr ⟨_, .natRecNumeralZero _ _ _⟩
            | succ numeral =>
                rw [hnum]
                exact Or.inr ⟨_, .natRecNumeralSucc _ _ _ _⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, .natRecTarget hnext⟩
  | empty _ => intro _; exact Or.inl .empty
  | emptyRec hm hp ihm ihp =>
      rename_i motive proof level
      intro hctx
      obtain ⟨_, hmotive, hproof, _⟩ :=
        (HasTypeConv.emptyRec hm hp).invert_emptyRec_general rfl
      have hproofClosed : HasTypeConv [] proof .empty := by simpa [hctx] using hproof
      cases ihp hctx with
      | inl hvalue =>
          exact False.elim
            (HasTypeConv.closed_empty_absurd rfl hproofClosed hvalue (Conv.refl _))
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨.emptyRec motive next, .emptyRecProof hnext⟩
  | unit _ => intro _; exact Or.inl .unit
  | star _ => intro _; exact Or.inl .star
  | unitRec hm hp hu ihm ihp ihu =>
      rename_i motive proof target level
      intro hctx
      obtain ⟨_, _, _, htarget, _⟩ := (HasTypeConv.unitRec hm hp hu).invert_unitRec_general rfl
      cases ihu hctx with
      | inl hvalue =>
          have hstar := HasTypeConv.value_unit_is_star htarget hvalue (Conv.refl _)
          rw [hstar]
          exact Or.inr ⟨_, .unitRecStar _ _⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, .unitRecTarget hnext⟩
  | eq htype hleft hright => intro _; exact Or.inl (.eqType _ _ _)
  | refl htype hvalue => intro _; exact Or.inl (.reflTerm _ _)
  | eqRec htype hleft hmotive hproof hvalue hequation ihType ihLeft ihMotive ihProof ihValue ihEquation =>
      intro hctx
      rename_i type left motive proof value equation level motiveLevel
      have hequationTyping := (HasTypeConv.eqRec htype hleft hmotive hproof hvalue hequation).invert_eqRec_general rfl
      obtain ⟨_, _, _, _, _, _, _, hequationClosed, _⟩ := hequationTyping
      cases ihEquation hctx with
      | inl hequationValue =>
          obtain ⟨reflType, reflValue, hequationShape⟩ :=
            HasTypeConv.value_eq_is_refl hequationClosed hequationValue (Conv.refl _)
          rw [hequationShape]
          exact Or.inr ⟨proof, .eqRecRefl type left motive proof value reflType reflValue⟩
      | inr hequationStep =>
          obtain ⟨next, hnext⟩ := hequationStep
          exact Or.inr ⟨_, .eqRecTarget hnext⟩

theorem HasTypeConv.closed_progress {term ty : CoreTerm}
    (h : HasTypeConv [] term ty) :
    Value term ∨ ∃ next, HeadStep term next :=
  HasTypeConv.progress_when_empty h rfl

theorem substTop_variable_preserves_typing {ctx : List CoreTerm}
    {domain replacement : CoreTerm} {index : Nat} {ty : CoreTerm}
    (hreplacement : HasType ctx replacement domain)
    (hvariable : HasType (domain :: ctx) (.var index) ty) :
    HasType ctx (_root_.MiniKernel.substTop replacement (.var index))
      (_root_.MiniKernel.substTop replacement ty) := by
  cases hvariable with
  | var hlookup =>
      cases index with
      | zero =>
          simp [lookupType, lookupHome] at hlookup
          subst ty
          have hcancel :
              _root_.MiniKernel.substTop replacement (_root_.MiniKernel.liftBy 1 0 domain) =
                domain := by
            simpa [liftBy_zero] using
              (_root_.MiniKernel.substTop_liftBy_succ replacement 0 domain)
          rw [hcancel]
          simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
            _root_.MiniKernel.liftBy_zero] using
            hreplacement
      | succ index =>
          cases hhome : lookupHome ctx index with
          | none => simp [lookupType, lookupHome, hhome] at hlookup
          | some home =>
              simp [lookupType, lookupHome, hhome] at hlookup
              subst ty
              have hcancel :
                  _root_.MiniKernel.substTop replacement
                      (_root_.MiniKernel.liftBy (index + 2) 0 home) =
                    _root_.MiniKernel.liftBy (index + 1) 0 home := by
                simpa [Nat.add_assoc] using
                  (_root_.MiniKernel.substTop_liftBy_succ replacement (index + 1) home)
              apply HasType.var
              rw [hcancel]
              simp [lookupType, hhome]

theorem beta_variable_body_preserves_type {ctx : List CoreTerm}
    {domain arg bodyType : CoreTerm} {index level : Nat}
    (hdomain : HasType ctx domain (.sort level))
    (harg : HasType ctx arg domain)
    (hbody : HasType (domain :: ctx) (.var index) bodyType) :
    HasType ctx (.app (.lam domain (.var index)) arg)
        (_root_.MiniKernel.substTop arg bodyType) ∧
      HeadStep (.app (.lam domain (.var index)) arg)
        (_root_.MiniKernel.substTop arg (.var index)) ∧
      HasType ctx (_root_.MiniKernel.substTop arg (.var index))
        (_root_.MiniKernel.substTop arg bodyType) := by
  refine ⟨HasType.app (HasType.lam hdomain hbody) harg,
    HeadStep.beta domain _ arg, ?_⟩
  exact substTop_variable_preserves_typing harg hbody

theorem beta_sort_body_preserves_type {ctx : List CoreTerm}
    {domain arg : CoreTerm} {domainLevel bodyLevel : Nat}
    (hdomain : HasType ctx domain (.sort domainLevel))
    (harg : HasType ctx arg domain) :
    HasType ctx (.app (.lam domain (.sort bodyLevel)) arg) (.sort (bodyLevel + 1)) ∧
      HeadStep (.app (.lam domain (.sort bodyLevel)) arg) (.sort bodyLevel) ∧
      HasType ctx (.sort bodyLevel) (.sort (bodyLevel + 1)) := by
  have hbody : HasType (domain :: ctx) (.sort bodyLevel) (.sort (bodyLevel + 1)) :=
    HasType.sort (domain :: ctx) bodyLevel
  refine ⟨HasType.app (HasType.lam hdomain hbody) harg, ?_, HasType.sort ctx bodyLevel⟩
  exact HeadStep.beta domain (.sort bodyLevel) arg

theorem contextOK_sort (level : Nat) :
    ContextOK [(.sort level)] := by
  apply ContextOK.extend ContextOK.nil
  exact HasType.sort [] level

theorem contextOK_dependentIdentityBody :
    ContextOK [(.var 0), (.sort 1)] := by
  apply ContextOK.extend (level := 1) (contextOK_sort 1)
  apply HasType.var
  simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]

/- A context of assumptions for an arbitrary Nat motive, its zero case, and
   its dependent successor case. This checks that NatRec's binder indices are
   usable in a genuinely dependent step type. -/
def assumedNatMotiveType : CoreTerm := .pi .natTy (.sort 1)
def assumedNatBaseType : CoreTerm := .app (.var 0) .zero
def assumedNatStepType : CoreTerm :=
  .pi .natTy
    (.pi (.app (_root_.MiniKernel.liftBy 1 0 (.var 1)) (.var 0))
      (.app (_root_.MiniKernel.liftBy 2 0 (.var 1)) (.succ (.var 1))))

theorem assumedNatRecContext_ok :
    ContextOK [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType] := by
  have hMotiveType : HasType [] assumedNatMotiveType (.sort 2) := by
    apply HasType.pi (i := 1) (j := 2)
    · exact HasType.natTy []
    · exact HasType.sort [.natTy] 1
  have hMotiveCtx : ContextOK [assumedNatMotiveType] :=
    ContextOK.extend ContextOK.nil hMotiveType
  have hBaseType : HasType [assumedNatMotiveType] assumedNatBaseType (.sort 1) := by
    have hMotive : HasType [assumedNatMotiveType] (.var 0)
        (.pi .natTy (.sort 1)) := by
      apply HasType.var
      simp [lookupType, lookupHome, assumedNatMotiveType, _root_.MiniKernel.liftBy]
    have hzero := HasType.zero [assumedNatMotiveType]
    simpa [assumedNatBaseType, _root_.MiniKernel.substTop,
      _root_.MiniKernel.substAt] using HasType.app hMotive hzero
  have hBaseCtx : ContextOK [assumedNatBaseType, assumedNatMotiveType] :=
    ContextOK.extend hMotiveCtx hBaseType
  have hStepType :
      HasType [assumedNatBaseType, assumedNatMotiveType] assumedNatStepType (.sort 1) := by
    change HasType [assumedNatBaseType, assumedNatMotiveType]
      (.pi .natTy
        (.pi (.app (_root_.MiniKernel.liftBy 1 0 (.var 1)) (.var 0))
          (.app (_root_.MiniKernel.liftBy 2 0 (.var 1)) (.succ (.var 1))))) (.sort 1)
    apply HasType.pi (i := 1) (j := 1)
    · exact HasType.natTy [assumedNatBaseType, assumedNatMotiveType]
    · apply HasType.pi (i := 1) (j := 1)
      · have hMotive : HasType [.natTy, assumedNatBaseType,
            assumedNatMotiveType] (_root_.MiniKernel.liftBy 1 0 (.var 1))
            (.pi .natTy (.sort 1)) := by
          apply HasType.var
          simp [lookupType, lookupHome, assumedNatMotiveType, _root_.MiniKernel.liftBy]
        have hnumber : HasType [.natTy, assumedNatBaseType,
            assumedNatMotiveType] (.var 0) .natTy := by
          apply HasType.var
          simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]
        simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using
          HasType.app hMotive hnumber
      · have hMotive : HasType
            [(.app (_root_.MiniKernel.liftBy 1 0 (.var 1)) (.var 0)),
              .natTy, assumedNatBaseType, assumedNatMotiveType]
            (_root_.MiniKernel.liftBy 2 0 (.var 1)) (.pi .natTy (.sort 1)) := by
          apply HasType.var
          simp [lookupType, lookupHome, assumedNatMotiveType, _root_.MiniKernel.liftBy]
        have hnumber : HasType
            [(.app (_root_.MiniKernel.liftBy 1 0 (.var 1)) (.var 0)),
              .natTy, assumedNatBaseType, assumedNatMotiveType]
            (.succ (.var 1)) .natTy := by
          apply HasType.succ
          apply HasType.var
          simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]
        simpa [_root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using
          HasType.app hMotive hnumber
  exact ContextOK.extend hBaseCtx hStepType

theorem assumedNatRec_typed_at {target : CoreTerm}
    (hTarget : HasType [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
      target .natTy) :
    HasType [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
      (.natRec (.var 2) (.var 1) (.var 0) target) (.app (.var 2) target) := by
  apply HasType.natRec (level := 1)
  · apply HasType.var
    simp [lookupType, lookupHome, assumedNatMotiveType, _root_.MiniKernel.liftBy]
  · apply HasType.var
    simp [lookupType, lookupHome, assumedNatBaseType, _root_.MiniKernel.liftBy]
  · apply HasType.var
    simp [lookupType, lookupHome, assumedNatStepType, _root_.MiniKernel.liftBy]
  · exact hTarget

theorem assumedNatRec_typed :
    HasType [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
      (.natRec (.var 2) (.var 1) (.var 0) .zero) (.app (.var 2) .zero) :=
  assumedNatRec_typed_at (HasType.zero _)

theorem beta_natRec_body_preserves_typing_convReplacement :
    HasTypeConv [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
      (.natRec (.var 2) (.var 1) (.var 0) .zero) (.app (.var 2) .zero) := by
  let ctx : List CoreTerm :=
    [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
  have hctx : ContextOK ctx := assumedNatRecContext_ok
  have hdomain : HasType ctx .natTy (.sort 1) := HasType.natTy _
  have htargetCtx : ContextOK (.natTy :: ctx) := by
    exact ContextOK.insert (cutoff := 0) hctx (by simp [ctx]) (HasType.natTy ctx)
  have hbaseBody : HasType ctx
      (.natRec (.var 2) (.var 1) (.var 0) .zero) (.app (.var 2) .zero) :=
    by simpa [ctx] using assumedNatRec_typed
  have hbodyLifted := weaken_insert (cutoff := 0) (fresh := .natTy)
    hctx (by simp [ctx]) htargetCtx hbaseBody
  let body : CoreTerm := .natRec (.var 3) (.var 2) (.var 1) .zero
  have hbody : HasType (.natTy :: ctx) body (.app (.var 3) .zero) := by
    simpa [body, ctx, insertContextAt, _root_.MiniKernel.liftBy] using hbodyLifted
  have hreplacement : HasTypeConv ctx .zero .natTy :=
    .exact (HasType.zero ctx)
  have hfragment : SubstitutionFragment body := by
    apply SubstitutionFragment.natRec
    · exact .var 3
    · exact .var 2
    · exact .var 1
    · exact .zero
  have hstep : HeadStep (.app (.lam .natTy body) .zero)
      (.natRec (.var 2) (.var 1) (.var 0) .zero) := by
    simpa [body, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using
      (HeadStep.beta .natTy body .zero)
  have hresult := beta_fragment_preserves_typing_convReplacement
    hctx.scoped hdomain hreplacement hfragment hbody hstep
  simpa [body, ctx, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt] using hresult

theorem beta_natRec_body_converted_replacement_example :
    HasTypeConv [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
      (.natRec (.var 2) (.var 1) (.var 0) .zero) (.app (.var 2) .zero) := by
  let ctx : List CoreTerm :=
    [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
  let body : CoreTerm := .natRec (.var 3) (.var 2) (.var 1) (.var 0)
  have hctx : ContextOK ctx := assumedNatRecContext_ok
  have hdomain : HasType ctx betaRedexReducingToNat (.sort 1) := by
    have hfn : HasType ctx (.lam .natTy .natTy) (.pi .natTy (.sort 1)) :=
      HasType.lam (HasType.natTy ctx) (HasType.natTy (.natTy :: ctx))
    simpa [ctx, betaRedexReducingToNat, _root_.MiniKernel.substTop,
      _root_.MiniKernel.substAt] using HasType.app hfn (HasType.zero ctx)
  have hbodyCtx : ContextOK (betaRedexReducingToNat :: ctx) :=
    ContextOK.extend hctx hdomain
  have hMotive : HasType (betaRedexReducingToNat :: ctx) (.var 3)
      (.pi .natTy (.sort 1)) := by
    apply HasType.var
    simp [ctx, lookupType, lookupHome, assumedNatMotiveType,
      _root_.MiniKernel.liftBy]
  have hBase : HasType (betaRedexReducingToNat :: ctx) (.var 2)
      (.app (.var 3) .zero) := by
    apply HasType.var
    simp [ctx, lookupType, lookupHome, assumedNatBaseType,
      _root_.MiniKernel.liftBy]
  have hStep : HasType (betaRedexReducingToNat :: ctx) (.var 1)
      (.pi .natTy
        (.pi (.app (_root_.MiniKernel.liftBy 1 0 (.var 3)) (.var 0))
          (.app (_root_.MiniKernel.liftBy 2 0 (.var 3)) (.succ (.var 1))))) := by
    apply HasType.var
    simp [ctx, lookupType, lookupHome, assumedNatStepType,
      _root_.MiniKernel.liftBy]
  have hTargetExact : HasType (betaRedexReducingToNat :: ctx) (.var 0)
      (_root_.MiniKernel.liftBy 1 0 betaRedexReducingToNat) := by
    apply HasType.var
    simp [lookupType, lookupHome]
  have hTargetConv : HasTypeConv (betaRedexReducingToNat :: ctx) (.var 0) .natTy := by
    have hconversion : Conv
        (_root_.MiniKernel.liftBy 1 0 betaRedexReducingToNat) .natTy := by
      simpa [betaRedexReducingToNat, _root_.MiniKernel.liftBy] using
        (Conv.betaRedexReducingToNat_conv.liftBy 1 0)
    have hleftScope := (HasType.scoped hTargetExact hbodyCtx.scoped).2
    have hrightScope : _root_.MiniKernel.Scoped
        (betaRedexReducingToNat :: ctx).length .natTy := by
      simp [_root_.MiniKernel.Scoped]
    exact .convert (.exact hTargetExact) ⟨hconversion, hleftScope, hrightScope⟩
  have hbody : HasTypeConv (betaRedexReducingToNat :: ctx) body
      (.app (.var 3) (.var 0)) := by
    apply HasTypeConv.natRec (level := 1)
    · exact .exact hMotive
    · exact .exact hBase
    · exact .exact hStep
    · exact hTargetConv
  have hreplacement : HasTypeConv ctx .zero betaRedexReducingToNat := by
    have hzero : HasTypeConv ctx .zero .natTy := .exact (HasType.zero ctx)
    have hconversion : ScopedConv ctx.length .natTy betaRedexReducingToNat := by
      refine ⟨Conv.symm Conv.betaRedexReducingToNat_conv, ?_, ?_⟩
      · simp [_root_.MiniKernel.Scoped]
      · simp [_root_.MiniKernel.Scoped, betaRedexReducingToNat]
    exact .convert hzero hconversion
  have hfragment : SubstitutionFragment body := by
    apply SubstitutionFragment.natRec
    · exact .var 3
    · exact .var 2
    · exact .var 1
    · exact .var 0
  have hstep : HeadStep (.app (.lam betaRedexReducingToNat body) .zero)
      (.natRec (.var 2) (.var 1) (.var 0) .zero) := by
    simpa [body, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
      _root_.MiniKernel.liftBy_zero] using
      (HeadStep.beta betaRedexReducingToNat body .zero)
  have hresult := beta_fragment_conv_preserves_typing_convReplacement
    hctx.scoped hdomain hreplacement hfragment hbody hstep
  simpa [body, ctx, _root_.MiniKernel.substTop, _root_.MiniKernel.substAt,
    _root_.MiniKernel.liftBy_zero] using hresult

theorem insertedVariable_typed (ctx : List CoreTerm) (cutoff : Nat)
    (fresh : CoreTerm) (hcut : cutoff ≤ ctx.length) :
    HasType (insertContextAt cutoff fresh ctx) (.var cutoff)
      (_root_.MiniKernel.liftBy (cutoff + 1) 0 fresh) := by
  apply HasType.var
  exact lookupType_insertContextAt ctx cutoff fresh hcut

/- The computational beta rule for this fragment. -/
inductive Beta : CoreTerm → CoreTerm → Prop where
  | appLam (domain body arg : CoreTerm) :
      Beta (.app (.lam domain body) arg) (_root_.MiniKernel.substTop arg body)

theorem beta_preserves_typing {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOK ctx) (htyping : HasType ctx source ty)
    (hstep : Beta source target) : HasType ctx target ty := by
  cases hstep with
  | appLam domain body arg =>
      cases htyping with
      | app hfn harg =>
          cases hfn with
          | lam hdomain hbody =>
              have hdomainScoped : _root_.MiniKernel.Scoped ctx.length domain :=
                (HasType.scoped hdomain hctx.scoped).1
              have harg' : HasType ctx (_root_.MiniKernel.liftBy 0 0 arg)
                  (_root_.MiniKernel.liftBy 0 0 domain) := by
                rw [_root_.MiniKernel.liftBy_zero 0 arg,
                  _root_.MiniKernel.liftBy_zero 0 domain]
                exact harg
              have hresult := ContextSubstitution.subst_preserves_typing
                (replacement := arg) (fresh := domain) (cutoff := 0)
                (ContextSubstitution.remove ctx) hctx hdomainScoped
                harg' hbody
              simpa [_root_.MiniKernel.substTop] using hresult

theorem exact_headStep_preserves_typing {ctx : List CoreTerm}
    {source target ty : CoreTerm} (hctx : ContextOK ctx)
    (htyping : HasType ctx source ty) (hstep : HeadStep source target) :
    HasTypeConv ctx target ty :=
  HasType.headStep_preserves_typing_conv hctx.toContextOKConv htyping hstep

theorem assumedNatRec_zero_reduction_preserves_typing :
    HasTypeConv [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
      (.var 1) (.app (.var 2) .zero) := by
  exact exact_headStep_preserves_typing assumedNatRecContext_ok assumedNatRec_typed
    (HeadStep.natRecZero (.var 2) (.var 1) (.var 0))

theorem assumedNatRec_compactZero_reduction_preserves_typing :
    HasTypeConv [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
      (.var 1) (.app (.var 2) (.natLit 0)) := by
  exact exact_headStep_preserves_typing assumedNatRecContext_ok
    (assumedNatRec_typed_at (target := .natLit 0)
      (HasType.natLit [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType] 0))
    (HeadStep.natRecNumeralZero (.var 2) (.var 1) (.var 0))

theorem assumedNatRec_succ_reduction_preserves_typing :
    HasTypeConv [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
      (.app (.app (.var 0) .zero)
        (.natRec (.var 2) (.var 1) (.var 0) .zero))
      (.app (.var 2) (.succ .zero)) := by
  exact exact_headStep_preserves_typing assumedNatRecContext_ok
    (assumedNatRec_typed_at (target := .succ .zero)
      (HasType.succ (HasType.zero _)))
    (HeadStep.natRecSucc (.var 2) (.var 1) (.var 0) .zero)

theorem assumedNatRec_compactSucc_reduction_preserves_typing :
    HasTypeConv [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType]
      (.app (.app (.var 0) (.natLit 0))
        (.natRec (.var 2) (.var 1) (.var 0) (.natLit 0)))
      (.app (.var 2) (.natLit 1)) := by
  exact exact_headStep_preserves_typing assumedNatRecContext_ok
    (assumedNatRec_typed_at (target := .natLit 1)
      (HasType.natLit [assumedNatStepType, assumedNatBaseType, assumedNatMotiveType] 1))
    (HeadStep.natRecNumeralSucc (.var 2) (.var 1) (.var 0) 0)

def dependentIdentity : CoreTerm :=
  .lam (.sort 1) (.lam (.var 0) (.var 0))

def dependentIdentityType : CoreTerm :=
  .pi (.sort 1) (.pi (.var 0) (.var 1))

theorem dependentIdentity_typed :
    HasType [] dependentIdentity dependentIdentityType := by
  apply HasType.lam (i := 2)
  · exact HasType.sort [] 1
  · apply HasType.lam (i := 1)
    · apply HasType.var
      simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]
    · apply HasType.var
      simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]

def dependentIdentityAtProp : CoreTerm := .app dependentIdentity (.sort 0)
def dependentIdentityAtPropType : CoreTerm := .pi (.sort 0) (.sort 0)

def natIdentity : CoreTerm := .lam .natTy (.var 0)

def reducibleNatType : CoreTerm := .app (.lam .natTy .natTy) .zero

theorem natType_beta_convertible : ScopedConv 0 .natTy reducibleNatType := by
  refine ⟨?_, ?_, ?_⟩
  · unfold reducibleNatType
    exact Conv.symm (Conv.step (HeadStep.beta .natTy .natTy .zero))
  · simp [_root_.MiniKernel.Scoped]
  · simp [reducibleNatType, _root_.MiniKernel.Scoped]

theorem zero_typed_at_beta_equivalent_nat :
    HasTypeConv [] .zero reducibleNatType :=
  HasTypeConv.convert (.exact (HasType.zero [])) natType_beta_convertible

theorem convertedReplacement_substitution_under_lambda_example :
    HasTypeConv [] (.lam .natTy .zero) (.pi .natTy reducibleNatType) := by
  have hdomain : HasType [reducibleNatType] .natTy (.sort 1) := HasType.natTy _
  have hbody : HasType [.natTy, reducibleNatType] (.var 1)
      (_root_.MiniKernel.liftBy 2 0 reducibleNatType) := by
    apply HasType.var
    simp [lookupType, lookupHome, _root_.MiniKernel.liftBy, reducibleNatType]
  have hterm : HasType [reducibleNatType]
      (.lam .natTy (.var 1)) (.pi .natTy (_root_.MiniKernel.liftBy 2 0 reducibleNatType)) :=
    HasType.lam hdomain hbody
  have hreplacement : HasTypeConv [] (_root_.MiniKernel.liftBy 0 0 .zero)
      (_root_.MiniKernel.liftBy 0 0 reducibleNatType) := by
    simpa only [_root_.MiniKernel.liftBy_zero] using zero_typed_at_beta_equivalent_nat
  have hsubst := ContextSubstitution.subst_preserves_typing_conv
    (ContextSubstitution.remove []) ContextOKConv.nil
    (by simp [_root_.MiniKernel.Scoped, reducibleNatType])
    hreplacement (.exact hterm)
  simpa [reducibleNatType, _root_.MiniKernel.substAt, _root_.MiniKernel.liftBy]
    using hsubst


theorem natIdentity_typed : HasType [] natIdentity (.pi .natTy .natTy) := by
  apply HasType.lam (i := 1)
  · exact HasType.natTy []
  · apply HasType.var
    simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]

theorem dependent_application_substitutes_codomain :
    HasType [] dependentIdentityAtProp dependentIdentityAtPropType := by
  have hprop : HasType [] (.sort 0) (.sort 1) := HasType.sort [] 0
  have happ := HasType.app dependentIdentity_typed hprop
  simpa [dependentIdentityAtProp, dependentIdentityAtPropType,
    dependentIdentity, dependentIdentityType, _root_.MiniKernel.substTop,
    _root_.MiniKernel.substAt, _root_.MiniKernel.liftBy] using happ

theorem dependent_identity_beta_preserves_type :
    Beta dependentIdentityAtProp
      (.lam (.sort 0) (.var 0)) ∧
    HasType [] (.lam (.sort 0) (.var 0)) dependentIdentityAtPropType := by
  constructor
  · rw [dependentIdentityAtProp, dependentIdentity]
    apply Beta.appLam
  · change HasType [] (.lam (.sort 0) (.var 0))
      (.pi (.sort 0) (.sort 0))
    apply HasType.lam (i := 1)
    · exact HasType.sort [] 0
    · apply HasType.var
      simp [lookupType, lookupHome, _root_.MiniKernel.liftBy]

theorem LocallyJoinableTree.local {term : CoreTerm}
    (h : LocallyJoinableTree term) : LocallyJoinableAt term := by
  cases term <;> simp_all [LocallyJoinableTree]

theorem LocallyJoinableTree.app_node {fn arg : CoreTerm}
    (hfn : LocallyJoinableTree fn) (harg : LocallyJoinableTree arg) :
    LocallyJoinableAt (.app fn arg) := by
  cases fn with
  | lam domain body =>
      simp only [LocallyJoinableTree] at hfn harg
      rcases hfn with ⟨_, hdomain, hbody⟩
      exact CompatibleStep.app_lambda_locally_joinable
        hdomain.local hbody.local harg.local
  | _ =>
      simp only [LocallyJoinableTree] at hfn harg
      exact CompatibleStep.app_locally_joinable_of_no_lambda
        (by intro domain body heq; cases heq) hfn.1 harg.local

theorem LocallyJoinableTree.natRec_node
    {motive base step target : CoreTerm}
    (hmotive : LocallyJoinableTree motive) (hbase : LocallyJoinableTree base)
    (hstep : LocallyJoinableTree step) (htarget : LocallyJoinableTree target) :
    LocallyJoinableAt (.natRec motive base step target) := by
  have hsucc : ∀ number, target = .succ number → LocallyJoinableAt number := by
    intro number htargetEq
    subst target
    simp only [LocallyJoinableTree] at htarget
    exact htarget.2.local
  intro left right hleft hright
  exact CompatibleStep.natRec_locally_joinable
    hmotive.local hbase.local hstep.local hsucc htarget.local hleft hright

theorem LocallyJoinableTree.eqRec_node
    {type left motive proof value equation : CoreTerm}
    (htype : LocallyJoinableTree type) (hleft : LocallyJoinableTree left)
    (hmotive : LocallyJoinableTree motive) (hproof : LocallyJoinableTree proof)
    (hvalue : LocallyJoinableTree value) (hequation : LocallyJoinableTree equation) :
    LocallyJoinableAt (.eqRec type left motive proof value equation) := by
  cases equation with
  | refl reflType reflValue =>
      simp only [LocallyJoinableTree] at hequation
      exact CompatibleStep.eqRec_refl_locally_joinable
        htype.local hleft.local hmotive.local hproof.local hvalue.local
        hequation.2.1.local hequation.2.2.local
  | _ =>
    exact CompatibleStep.eqRec_neutral_locally_joinable
      (by intro reflType reflValue heq; cases heq)
      htype.local hleft.local hmotive.local hproof.local hvalue.local hequation.local

theorem LocallyJoinableTree.sumRec_node
    {motive left right target : CoreTerm}
    (hmotive : LocallyJoinableTree motive) (hleft : LocallyJoinableTree left)
    (hright : LocallyJoinableTree right) (htarget : LocallyJoinableTree target) :
    LocallyJoinableAt (.sumRec motive left right target) := by
  cases target with
  | inl type value =>
      simp only [LocallyJoinableTree] at htarget
      exact CompatibleStep.sumRec_inl_locally_joinable
        hmotive.local hleft.local hright.local htarget.2.1.local htarget.2.2.local
  | inr type value =>
      simp only [LocallyJoinableTree] at htarget
      exact CompatibleStep.sumRec_inr_locally_joinable
        hmotive.local hleft.local hright.local htarget.2.1.local htarget.2.2.local
  | _ =>
    exact CompatibleStep.sumRec_neutral_locally_joinable
      (by intro type value heq; cases heq)
      (by intro type value heq; cases heq)
      hmotive.local hleft.local hright.local htarget.local

theorem CompatibleStep.sigmaRecPair_root_overlap
    {sigmaTy motive branch pairTy first second other : CoreTerm}
    (hother : CompatibleStep
      (.sigmaRec sigmaTy motive branch (.pair pairTy first second)) other) :
    ∃ common, MultiStep CompatibleStep (.app (.app branch first) second) common ∧
      MultiStep CompatibleStep other common := by
  cases hother with
  | head hroot =>
      cases hroot with
      | sigmaRecPair => exact ⟨_, .refl _, .refl _⟩
      | sigmaRecTarget htarget => cases htarget
  | sigmaRecSigmaTy hsigma =>
      exact ⟨_root_.MiniKernel.Term.app (_root_.MiniKernel.Term.app branch first) second, .refl _,
        .tail (.head (.sigmaRecPair _ pairTy _ branch first second)) (.refl _)⟩
  | sigmaRecMotive hmotive =>
      exact ⟨_root_.MiniKernel.Term.app (_root_.MiniKernel.Term.app branch first) second, .refl _,
        .tail (.head (.sigmaRecPair sigmaTy pairTy _ branch first second)) (.refl _)⟩
  | sigmaRecBranch hbranch =>
      exact ⟨_root_.MiniKernel.Term.app (_root_.MiniKernel.Term.app _ first) second,
        .tail (.appFunction (.appFunction hbranch)) (.refl _),
        .tail (.head (.sigmaRecPair sigmaTy pairTy motive _ first second)) (.refl _)⟩
  | sigmaRecTarget htarget =>
      cases htarget with
      | head hstep => cases hstep
      | pairType hpairTy =>
          exact ⟨.app (.app branch first) second, .refl _,
            .tail (.head (.sigmaRecPair sigmaTy _ motive branch first second)) (.refl _)⟩
      | pairFirst hfirst =>
          exact ⟨.app (.app branch _) second,
            .tail (.appFunction (.appArgument hfirst)) (.refl _),
            .tail (.head (.sigmaRecPair sigmaTy pairTy motive branch _ second)) (.refl _)⟩
      | pairSecond hsecond =>
          exact ⟨.app (.app branch first) _,
            .tail (.appArgument hsecond) (.refl _),
            .tail (.head (.sigmaRecPair sigmaTy pairTy motive branch first _)) (.refl _)⟩

theorem CompatibleStep.sigmaRecPair_field_pair
    {sigmaTy motive branch pairTy first second result₁ result₂ : CoreTerm}
    (h₁ : CompatibleStep (.sigmaRec sigmaTy motive branch
      (.pair pairTy first second)) result₁)
    (h₂ : CompatibleStep (.sigmaRec sigmaTy motive branch
      (.pair pairTy first second)) result₂)
    (h₁root : result₁ ≠ .app (.app branch first) second)
    (h₂root : result₂ ≠ .app (.app branch first) second)
    (hsigma : LocallyJoinableAt sigmaTy) (hmotive : LocallyJoinableAt motive)
    (hbranch : LocallyJoinableAt branch) (hpairTy : LocallyJoinableAt pairTy)
    (hfirst : LocallyJoinableAt first) (hsecond : LocallyJoinableAt second) :
    ∃ common, MultiStep CompatibleStep result₁ common ∧
      MultiStep CompatibleStep result₂ common := by
  have decompose {result : CoreTerm}
      (h : CompatibleStep (.sigmaRec sigmaTy motive branch
        (.pair pairTy first second)) result)
      (hroot : result ≠ .app (.app branch first) second) :
      (∃ sigmaTy', result = .sigmaRec sigmaTy' motive branch
          (.pair pairTy first second) ∧ CompatibleStep sigmaTy sigmaTy') ∨
      (∃ motive', result = .sigmaRec sigmaTy motive' branch
          (.pair pairTy first second) ∧ CompatibleStep motive motive') ∨
      (∃ branch', result = .sigmaRec sigmaTy motive branch'
          (.pair pairTy first second) ∧ CompatibleStep branch branch') ∨
      (∃ pairTy', result = .sigmaRec sigmaTy motive branch
          (.pair pairTy' first second) ∧ CompatibleStep pairTy pairTy') ∨
      (∃ first', result = .sigmaRec sigmaTy motive branch
          (.pair pairTy first' second) ∧ CompatibleStep first first') ∨
      (∃ second', result = .sigmaRec sigmaTy motive branch
          (.pair pairTy first second') ∧ CompatibleStep second second') := by
    cases h with
    | head hstep =>
        cases hstep with
        | sigmaRecPair => exact False.elim (hroot rfl)
        | sigmaRecTarget htarget => cases htarget
    | sigmaRecSigmaTy hs => exact Or.inl ⟨_, rfl, hs⟩
    | sigmaRecMotive hm => exact Or.inr (Or.inl ⟨_, rfl, hm⟩)
    | sigmaRecBranch hb => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hb⟩))
    | sigmaRecTarget ht =>
        rcases CompatibleStep.pair_components ht with
          ⟨ty', rfl, hty⟩ | ⟨a', rfl, ha⟩ | ⟨b', rfl, hb⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hty⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, ha⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b', rfl, hb⟩))))
  exact CompatibleStep.sixField_pair_joinable_of_decompositions
    (fun s m b t a c => .sigmaRec s m b (.pair t a c))
    (fun h => .sigmaRecSigmaTy h)
    (fun h => .sigmaRecMotive h)
    (fun h => .sigmaRecBranch h)
    (fun h => .sigmaRecTarget (.pairType h))
    (fun h => .sigmaRecTarget (.pairFirst h))
    (fun h => .sigmaRecTarget (.pairSecond h))
    h₁ h₂ (decompose h₁ h₁root) (decompose h₂ h₂root)
    hsigma hmotive hbranch hpairTy hfirst hsecond

theorem CompatibleStep.sigmaRec_neutral_locally_joinable
    {sigmaTy motive branch target : CoreTerm}
    (hnoPair : ∀ pairTy first second, target ≠ .pair pairTy first second)
    (hsigma : LocallyJoinableAt sigmaTy) (hmotive : LocallyJoinableAt motive)
    (hbranch : LocallyJoinableAt branch) (htarget : LocallyJoinableAt target) :
    LocallyJoinableAt (.sigmaRec sigmaTy motive branch target) := by
  have decompose : ∀ {result}, CompatibleStep
      (.sigmaRec sigmaTy motive branch target) result →
      (∃ sigmaTy', result = .sigmaRec sigmaTy' motive branch target ∧
        CompatibleStep sigmaTy sigmaTy') ∨
      (∃ motive', result = .sigmaRec sigmaTy motive' branch target ∧
        CompatibleStep motive motive') ∨
      (∃ branch', result = .sigmaRec sigmaTy motive branch' target ∧
        CompatibleStep branch branch') ∨
      (∃ target', result = .sigmaRec sigmaTy motive branch target' ∧
        CompatibleStep target target') := by
    intro result h
    cases h with
    | head hroot =>
        cases hroot with
        | sigmaRecPair => exact False.elim (hnoPair _ _ _ rfl)
        | sigmaRecTarget ht => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, .head ht⟩))
    | sigmaRecSigmaTy hs => exact Or.inl ⟨_, rfl, hs⟩
    | sigmaRecMotive hm => exact Or.inr (Or.inl ⟨_, rfl, hm⟩)
    | sigmaRecBranch hb => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hb⟩))
    | sigmaRecTarget ht => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, ht⟩))
  intro result₁ result₂ h₁ h₂
  exact CompatibleStep.fourField_locally_joinable_of_decompositions
    (fun s m b t => .sigmaRec s m b t)
    (fun h => .sigmaRecSigmaTy h)
    (fun h => .sigmaRecMotive h)
    (fun h => .sigmaRecBranch h)
    (fun h => .sigmaRecTarget h)
    decompose decompose
    hsigma hmotive hbranch htarget h₁ h₂

theorem LocallyJoinableTree.sigmaRec_node
    {sigmaTy motive branch target : CoreTerm}
    (hsigma : LocallyJoinableTree sigmaTy) (hmotive : LocallyJoinableTree motive)
    (hbranch : LocallyJoinableTree branch) (htarget : LocallyJoinableTree target) :
    LocallyJoinableAt (.sigmaRec sigmaTy motive branch target) := by
  cases target with
  | pair pairTy first second =>
      simp only [LocallyJoinableTree] at htarget
      intro result₁ result₂ h₁ h₂
      by_cases hroot₁ : result₁ = .app (.app branch first) second
      · obtain ⟨common, hrootPath, h₂Path⟩ :=
          CompatibleStep.sigmaRecPair_root_overlap h₂
        exact ⟨common, by simpa [hroot₁] using hrootPath, h₂Path⟩
      · by_cases hroot₂ : result₂ = .app (.app branch first) second
        · obtain ⟨common, hrootPath, h₁Path⟩ :=
            CompatibleStep.sigmaRecPair_root_overlap h₁
          exact ⟨common, h₁Path, by simpa [hroot₂] using hrootPath⟩
        · exact CompatibleStep.sigmaRecPair_field_pair h₁ h₂ hroot₁ hroot₂
            hsigma.local hmotive.local hbranch.local
            htarget.2.1.local htarget.2.2.1.local htarget.2.2.2.local
  | _ =>
      exact CompatibleStep.sigmaRec_neutral_locally_joinable
        (by intro pairTy first second heq; cases heq)
        hsigma.local hmotive.local hbranch.local htarget.local

theorem LocallyJoinableTree.fst_node {pair : CoreTerm}
    (hpair : LocallyJoinableTree pair) : LocallyJoinableAt (.fst pair) := by
  cases pair with
  | pair type first second =>
      simp only [LocallyJoinableTree] at hpair
      exact CompatibleStep.fst_locally_joinable (Or.inr
        ⟨type, first, second, rfl, hpair.2.1.local,
          hpair.2.2.1.local, hpair.2.2.2.local⟩)
  | _ =>
    simp only [LocallyJoinableTree] at hpair
    exact CompatibleStep.fst_locally_joinable (Or.inl
      ⟨hpair.1, by intro type first second heq; cases heq⟩)

theorem LocallyJoinableTree.snd_node {pair : CoreTerm}
    (hpair : LocallyJoinableTree pair) : LocallyJoinableAt (.snd pair) := by
  cases pair with
  | pair type first second =>
      simp only [LocallyJoinableTree] at hpair
      exact CompatibleStep.snd_locally_joinable (Or.inr
        ⟨type, first, second, rfl, hpair.2.1.local,
          hpair.2.2.1.local, hpair.2.2.2.local⟩)
  | _ =>
    simp only [LocallyJoinableTree] at hpair
    exact CompatibleStep.snd_locally_joinable (Or.inl
      ⟨hpair.1, by intro type first second heq; cases heq⟩)

theorem LocallyJoinableTree.all_terms (term : CoreTerm) : LocallyJoinableTree term := by
  induction term with
  | sort level => exact ⟨CompatibleStep.sort_locally_joinable level, trivial⟩
  | var index => exact ⟨CompatibleStep.var_locally_joinable index, trivial⟩
  | const name => exact ⟨CompatibleStep.const_locally_joinable name, trivial⟩
  | app fn arg ihFn ihArg =>
      exact ⟨LocallyJoinableTree.app_node ihFn ihArg, ihFn, ihArg⟩
  | lam domain body ihDomain ihBody =>
      exact ⟨CompatibleStep.lam_locally_joinable ihDomain.local ihBody.local,
        ihDomain, ihBody⟩
  | pi domain codomain ihDomain ihCodomain =>
      exact ⟨CompatibleStep.pi_locally_joinable ihDomain.local ihCodomain.local,
        ihDomain, ihCodomain⟩
  | letE type value body ihType ihValue ihBody =>
      exact ⟨CompatibleStep.let_locally_joinable
        ihType.local ihValue.local ihBody.local, ihType, ihValue, ihBody⟩
  | sigma domain codomain ihDomain ihCodomain =>
      exact ⟨CompatibleStep.sigma_locally_joinable ihDomain.local ihCodomain.local,
        ihDomain, ihCodomain⟩
  | natTy => exact ⟨CompatibleStep.natTy_locally_joinable, trivial⟩
  | zero => exact ⟨CompatibleStep.zero_locally_joinable, trivial⟩
  | natLit number => exact ⟨CompatibleStep.natLit_locally_joinable number, trivial⟩
  | succ number ihNumber =>
      exact ⟨CompatibleStep.succ_locally_joinable ihNumber.local, ihNumber⟩
  | natRec motive base step target ihMotive ihBase ihStep ihTarget =>
      exact ⟨LocallyJoinableTree.natRec_node ihMotive ihBase ihStep ihTarget,
        ihMotive, ihBase, ihStep, ihTarget⟩
  | eq type left right ihType ihLeft ihRight =>
      exact ⟨CompatibleStep.eq_locally_joinable
        ihType.local ihLeft.local ihRight.local, ihType, ihLeft, ihRight⟩
  | refl type value ihType ihValue =>
      exact ⟨CompatibleStep.refl_locally_joinable
        ihType.local ihValue.local, ihType, ihValue⟩
  | eqRec type left motive proof value equation ihType ihLeft ihMotive ihProof ihValue ihEquation =>
      exact ⟨LocallyJoinableTree.eqRec_node
        ihType ihLeft ihMotive ihProof ihValue ihEquation,
        ihType, ihLeft, ihMotive, ihProof, ihValue, ihEquation⟩
  | empty => exact ⟨CompatibleStep.empty_locally_joinable, trivial⟩
  | emptyRec motive proof ihMotive ihProof =>
      exact ⟨CompatibleStep.emptyRec_locally_joinable
        ihMotive.local ihProof.local, ihMotive, ihProof⟩
  | unit => exact ⟨CompatibleStep.unit_locally_joinable, trivial⟩
  | star => exact ⟨CompatibleStep.star_locally_joinable, trivial⟩
  | unitRec motive proof value ihMotive ihProof ihValue =>
      exact ⟨CompatibleStep.unitRec_locally_joinable
        ihMotive.local ihProof.local ihValue.local, ihMotive, ihProof, ihValue⟩
  | pair type first second ihType ihFirst ihSecond =>
      exact ⟨CompatibleStep.pair_locally_joinable
        ihType.local ihFirst.local ihSecond.local, ihType, ihFirst, ihSecond⟩
  | fst pair ihPair =>
      exact ⟨LocallyJoinableTree.fst_node ihPair, ihPair⟩
  | snd pair ihPair =>
      exact ⟨LocallyJoinableTree.snd_node ihPair, ihPair⟩
  | sum left right ihLeft ihRight =>
      exact ⟨CompatibleStep.sum_locally_joinable
        ihLeft.local ihRight.local, ihLeft, ihRight⟩
  | inl type value ihType ihValue =>
      exact ⟨CompatibleStep.inl_locally_joinable
        ihType.local ihValue.local, ihType, ihValue⟩
  | inr type value ihType ihValue =>
      exact ⟨CompatibleStep.inr_locally_joinable
        ihType.local ihValue.local, ihType, ihValue⟩
  | sumRec motive left right target ihMotive ihLeft ihRight ihTarget =>
      exact ⟨LocallyJoinableTree.sumRec_node ihMotive ihLeft ihRight ihTarget,
        ihMotive, ihLeft, ihRight, ihTarget⟩
  | sigmaRec sigmaTy motive branch target ihSigma ihMotive ihBranch ihTarget =>
      exact ⟨LocallyJoinableTree.sigmaRec_node ihSigma ihMotive ihBranch ihTarget,
        ihSigma, ihMotive, ihBranch, ihTarget⟩

theorem CompatibleStep.locallyConfluent {source left right : CoreTerm}
    (hleft : CompatibleStep source left) (hright : CompatibleStep source right) :
    ∃ common, MultiStep CompatibleStep left common ∧
      MultiStep CompatibleStep right common := by
  exact (LocallyJoinableTree.all_terms source).local hleft hright

def CompatibleStep.StronglyNormalizingAt (source : CoreTerm) : Prop :=
  Acc (fun target source => CompatibleStep source target) source

theorem CompatibleStep.confluent_from_stronglyNormalizing
    {source left right : CoreTerm}
    (hstronglyNormalizing : CompatibleStep.StronglyNormalizingAt source)
    (hleft : MultiStep CompatibleStep source left)
    (hright : MultiStep CompatibleStep source right) :
    ∃ common, MultiStep CompatibleStep left common ∧
      MultiStep CompatibleStep right common := by
  exact MultiStep.confluent_from_accessible_and_locallyConfluent
    hstronglyNormalizing CompatibleStep.locallyConfluent hleft hright

/-- Conversion-closed dependent typing is preserved along every finite
compatible-reduction sequence whose source is in the supported fragment. -/
theorem HasTypeConv.compatibleSteps_preserves_typing
    {ctx : List CoreTerm} {source target ty : CoreTerm}
    (hctx : ContextOKConv ctx) (htyping : HasTypeConv ctx source ty)
    (hsteps : MultiStep CompatibleStep source target) :
    HasTypeConv ctx target ty := by
  induction hsteps with
  | refl => exact htyping
  | tail hstep _ ih =>
      exact ih (HasTypeConv.compatibleStep_preserves_typing hctx htyping hstep)

end MiniKernel.DependentPi
