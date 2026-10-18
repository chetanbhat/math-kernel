/-!
Progress and preservation for a simply typed fragment with functions and
constant-motive natural recursion. The syntax uses the same de Bruijn
convention as the executable kernel. This remains a fragment theorem: it does
not yet cover dependent types or all 28 kernel term constructors.
-/

namespace MiniKernel.FunctionFragment

inductive Ty where
  | base : Ty
  | nat : Ty
  | arrow : Ty → Ty → Ty
  deriving DecidableEq, Repr

inductive Expr where
  | var : Nat → Expr
  | lam : Ty → Expr → Expr
  | app : Expr → Expr → Expr
  | zero : Expr
  | succ : Expr → Expr
  | natRec : Ty → Expr → Expr → Expr → Expr
  deriving DecidableEq, Repr

def lift (amount cutoff : Nat) : Expr → Expr
  | .var i => if i < cutoff then .var i else .var (i + amount)
  | .lam a b => .lam a (lift amount (cutoff + 1) b)
  | .app f a => .app (lift amount cutoff f) (lift amount cutoff a)
  | .zero => .zero
  | .succ n => .succ (lift amount cutoff n)
  | .natRec r z s n => .natRec r (lift amount cutoff z) (lift amount cutoff s)
      (lift amount cutoff n)

theorem lift_zero (cutoff : Nat) (e : Expr) : lift 0 cutoff e = e := by
  induction e generalizing cutoff with
  | var i => simp [lift, Nat.add_zero]
  | lam a body ih => simp [lift, ih]
  | app fn arg ihfn iharg => simp [lift, ihfn, iharg]
  | zero => rfl
  | succ n ih => simp [lift, ih]
  | natRec r z s n ihz ihs ihn => simp [lift, ihz, ihs, ihn]

def substAt (replacement : Expr) (target : Nat) : Expr → Expr
  | .var i =>
      if i < target then .var i
      else if i = target then replacement
      else .var (i - 1)
  | .lam a b => .lam a (substAt (lift 1 0 replacement) (target + 1) b)
  | .app f a => .app (substAt replacement target f) (substAt replacement target a)
  | .zero => .zero
  | .succ n => .succ (substAt replacement target n)
  | .natRec r z s n => .natRec r (substAt replacement target z)
      (substAt replacement target s) (substAt replacement target n)

def substTop (replacement body : Expr) : Expr := substAt replacement 0 body

/- The executable kernel's one-pass, depth-carrying substitution. -/
def substKernel (replacement : Expr) (depth : Nat) : Expr → Expr
  | .var i =>
      if i < depth then .var i
      else if i = depth then lift depth 0 replacement
      else .var (i - 1)
  | .lam a body => .lam a (substKernel replacement (depth + 1) body)
  | .app fn arg => .app (substKernel replacement depth fn) (substKernel replacement depth arg)
  | .zero => .zero
  | .succ n => .succ (substKernel replacement depth n)
  | .natRec r z s n => .natRec r (substKernel replacement depth z)
      (substKernel replacement depth s) (substKernel replacement depth n)

theorem lift_comp (outer inner cutoff : Nat) (e : Expr) :
    lift outer cutoff (lift inner cutoff e) = lift (inner + outer) cutoff e := by
  induction e generalizing cutoff with
  | var i =>
      by_cases hi : i < cutoff
      · simp [lift, hi]
      · have hshift : ¬ i + inner < cutoff := by omega
        simp [lift, hi, hshift, Nat.add_assoc]
  | lam a body ih => simp [lift, ih]
  | app fn arg ihfn iharg => simp [lift, ihfn, iharg]
  | zero => rfl
  | succ n ih => simp [lift, ih]
  | natRec r z s n ihz ihs ihn => simp [lift, ihz, ihs, ihn]

theorem substAt_matches_kernel (replacement : Expr) (depth : Nat) (e : Expr) :
    substAt (lift depth 0 replacement) depth e = substKernel replacement depth e := by
  induction e generalizing depth with
  | var i =>
      by_cases hi : i < depth
      · simp [substAt, substKernel, hi]
      · by_cases heq : i = depth
        · simp [substAt, substKernel, heq]
        · simp [substAt, substKernel, hi, heq]
  | lam a body ih =>
      simp only [substAt, substKernel]
      rw [show lift 1 0 (lift depth 0 replacement) = lift (depth + 1) 0 replacement by
        simpa using (lift_comp 1 depth 0 replacement)]
      exact congrArg (Expr.lam a) (ih (depth + 1))
  | app fn arg ihfn iharg =>
      simp only [substAt, substKernel]
      calc
        Expr.app (substAt (lift depth 0 replacement) depth fn)
            (substAt (lift depth 0 replacement) depth arg) =
            Expr.app (substKernel replacement depth fn)
              (substAt (lift depth 0 replacement) depth arg) :=
          congrArg (fun q => Expr.app q (substAt (lift depth 0 replacement) depth arg))
            (ihfn depth)
        _ = Expr.app (substKernel replacement depth fn) (substKernel replacement depth arg) :=
          congrArg (Expr.app (substKernel replacement depth fn)) (iharg depth)
  | zero => rfl
  | succ n ih => simpa [substAt, substKernel] using congrArg Expr.succ (ih depth)
  | natRec r z s n ihz ihs ihn =>
      simp only [substAt, substKernel]
      rw [ihz depth, ihs depth, ihn depth]

theorem substTop_matches_kernel (replacement body : Expr) :
    substTop replacement body = substKernel replacement 0 body := by
  simpa [substTop, lift_zero] using (substAt_matches_kernel replacement 0 body)

def Scoped (depth : Nat) : Expr → Prop
  | .var i => i < depth
  | .lam _ body => Scoped (depth + 1) body
  | .app fn arg => Scoped depth fn ∧ Scoped depth arg
  | .zero => True
  | .succ n => Scoped depth n
  | .natRec _ z s n => Scoped depth z ∧ Scoped depth s ∧ Scoped depth n

def Lookup : List Ty → Nat → Option Ty
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: ctx, i + 1 => Lookup ctx i

def insertCtx : Nat → Ty → List Ty → List Ty
  | 0, fresh, ctx => fresh :: ctx
  | _ + 1, fresh, [] => [fresh]
  | n + 1, fresh, a :: ctx => a :: insertCtx n fresh ctx

theorem lookup_insert_before (ctx : List Ty) (cutoff i : Nat) (fresh : Ty)
    (hcut : cutoff ≤ ctx.length) (hi : i < cutoff) :
    Lookup (insertCtx cutoff fresh ctx) i = Lookup ctx i := by
  induction cutoff generalizing ctx i with
  | zero => omega
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons head tail =>
          cases i with
          | zero => rfl
          | succ i =>
              simp only [List.length_cons] at hcut
              simp only [insertCtx, Lookup]
              exact ih tail i (by omega) (by omega)

theorem lookup_insert_after (ctx : List Ty) (cutoff i : Nat) (fresh : Ty)
    (hcut : cutoff ≤ ctx.length) (hi : cutoff ≤ i) :
    Lookup (insertCtx cutoff fresh ctx) (i + 1) = Lookup ctx i := by
  induction cutoff generalizing ctx i with
  | zero =>
      cases i with
      | zero => rfl
      | succ i => rfl
  | succ cutoff ih =>
      cases ctx with
      | nil => simp at hcut
      | cons head tail =>
          cases i with
          | zero => omega
          | succ i =>
              simp only [List.length_cons] at hcut
              simp only [insertCtx, Lookup]
              exact ih tail i (by omega) (by omega)

theorem lookup_insert_at (ctx : List Ty) (cutoff : Nat) (fresh : Ty)
    (hcut : cutoff ≤ ctx.length) :
    Lookup (insertCtx cutoff fresh ctx) cutoff = some fresh := by
  revert hcut
  induction cutoff generalizing ctx with
  | zero => intro _; rfl
  | succ cutoff ih =>
      intro hcut
      cases ctx with
      | nil => simp at hcut
      | cons head tail =>
          simp only [List.length_cons] at hcut
          simp only [insertCtx, Lookup]
          exact ih tail (by omega)

theorem insertCtx_succ (ctx : List Ty) (cutoff : Nat) (fresh binder : Ty) :
    insertCtx (cutoff + 1) fresh (binder :: ctx) = binder :: insertCtx cutoff fresh ctx := by
  rfl

inductive HasType : List Ty → Expr → Ty → Prop where
  | var {ctx : List Ty} {i : Nat} {a : Ty} :
      Lookup ctx i = some a → HasType ctx (.var i) a
  | lam {ctx : List Ty} {a b : Ty} {body : Expr} :
      HasType (a :: ctx) body b → HasType ctx (.lam a body) (.arrow a b)
  | app {ctx : List Ty} {a b : Ty} {fn arg : Expr} :
      HasType ctx fn (.arrow a b) → HasType ctx arg a → HasType ctx (.app fn arg) b
  | zero {ctx : List Ty} : HasType ctx .zero .nat
  | succ {ctx : List Ty} {n : Expr} : HasType ctx n .nat → HasType ctx (.succ n) .nat
  | natRec {ctx : List Ty} {resultTy : Ty} {base step target : Expr} :
      HasType ctx base resultTy →
      HasType ctx step (.arrow .nat (.arrow resultTy resultTy)) →
      HasType ctx target .nat → HasType ctx (.natRec resultTy base step target) resultTy

theorem lift_preserves_typing {ctx : List Ty} {e : Expr} {a : Ty}
    (h : HasType ctx e a) (cutoff : Nat) (fresh : Ty) (hcut : cutoff ≤ ctx.length) :
    HasType (insertCtx cutoff fresh ctx) (lift 1 cutoff e) a := by
  induction h generalizing cutoff with
  | var lookup =>
      rename_i ctx0 i ty
      by_cases hi : i < cutoff
      · simp [lift, hi]
        exact .var (lookup_insert_before ctx0 cutoff i fresh hcut hi ▸ lookup)
      · have hi' : cutoff ≤ i := Nat.le_of_not_gt hi
        simp [lift, hi]
        exact .var (lookup_insert_after ctx0 cutoff i fresh hcut hi' ▸ lookup)
  | lam bodyTyping ih =>
      simp only [lift]
      apply HasType.lam
      exact ih (cutoff + 1) (by simp [List.length_cons] at hcut ⊢; omega)
  | app fnTyping argTyping ihfn iharg =>
      simp only [lift]
      exact .app (ihfn cutoff hcut) (iharg cutoff hcut)
  | zero => exact .zero
  | succ nTyping ih => exact .succ (ih cutoff hcut)
  | natRec baseTyping stepTyping targetTyping ihBase ihStep ihTarget =>
      exact .natRec (ihBase cutoff hcut) (ihStep cutoff hcut) (ihTarget cutoff hcut)

theorem subst_preserves_typing (ctx : List Ty) (target : Nat) (fresh : Ty)
    (replacement body : Expr) (resultTy : Ty)
    (hcut : target ≤ ctx.length)
    (hreplacement : HasType ctx replacement fresh)
    {sourceCtx : List Ty}
    (hctx : sourceCtx = insertCtx target fresh ctx)
    (hbody : HasType sourceCtx body resultTy) :
    HasType ctx (substAt replacement target body) resultTy := by
  revert hctx
  induction hbody generalizing ctx target replacement with
  | var lookup =>
      rename_i source i ty
      intro hctx
      rw [hctx] at lookup
      by_cases hi : i < target
      · simp [substAt, hi]
        exact .var (lookup_insert_before ctx target i fresh hcut hi ▸ lookup)
      · by_cases heq : i = target
        · simp [substAt, heq]
          subst i
          have hlookup := lookup_insert_at ctx target fresh hcut
          rw [hlookup] at lookup
          injection lookup with hty
          subst ty
          exact hreplacement
        · have hgt : target < i := by omega
          have hpos : 1 ≤ i := by omega
          have hle : target ≤ i - 1 := by omega
          have hlookup : Lookup (insertCtx target fresh ctx) i = Lookup ctx (i - 1) := by
            rw [← Nat.sub_add_cancel hpos]
            exact lookup_insert_after ctx target (i - 1) fresh hcut hle
          simp [substAt, hi, heq]
          exact .var (hlookup ▸ lookup)
  | lam bodyTyping ih =>
      rename_i lambdaArgTy codomain bodyExpr
      intro hctx
      simp only [substAt]
      apply HasType.lam
      have hreplacement' : HasType (lambdaArgTy :: ctx) (lift 1 0 replacement) fresh := by
        exact lift_preserves_typing hreplacement 0 lambdaArgTy (by omega)
      exact ih (lambdaArgTy :: ctx) (target + 1) (lift 1 0 replacement)
        (by simp [List.length_cons] at hcut ⊢; omega) hreplacement'
        (by simpa [insertCtx_succ] using congrArg (List.cons lambdaArgTy) hctx)
  | app fnTyping argTyping ihfn iharg =>
      intro hctx
      exact .app (ihfn ctx target replacement hcut hreplacement hctx)
        (iharg ctx target replacement hcut hreplacement hctx)
  | zero => intro _; exact .zero
  | succ nTyping ih =>
      intro hctx
      exact .succ (ih ctx target replacement hcut hreplacement hctx)
  | natRec baseTyping stepTyping targetTyping ihBase ihStep ihTarget =>
      intro hctx
      exact .natRec (ihBase ctx target replacement hcut hreplacement hctx)
        (ihStep ctx target replacement hcut hreplacement hctx)
        (ihTarget ctx target replacement hcut hreplacement hctx)

inductive Value : Expr → Prop where
  | lam (a : Ty) (body : Expr) : Value (.lam a body)
  | zero : Value .zero
  | succ (n : Expr) : Value (.succ n)

inductive Step : Expr → Expr → Prop where
  | appLeft {fn fn' arg : Expr} : Step fn fn' → Step (.app fn arg) (.app fn' arg)
  | beta (a : Ty) (body arg : Expr) :
      Step (.app (.lam a body) arg) (substTop arg body)
  | natRecTarget {r : Ty} {base step target target' : Expr} :
      Step target target' → Step (.natRec r base step target) (.natRec r base step target')
  | natRecZero (r : Ty) (base step : Expr) :
      Step (.natRec r base step .zero) base
  | natRecSucc (r : Ty) (base step n : Expr) :
      Step (.natRec r base step (.succ n))
        (.app (.app step n) (.natRec r base step n))

theorem preservation {ctx : List Ty} {e e' : Expr} {resultTy : Ty}
    (hTyping : HasType ctx e resultTy) (hStep : Step e e') : HasType ctx e' resultTy := by
  induction hStep generalizing resultTy with
  | appLeft step ih =>
      cases hTyping with
      | app hFn hArg => exact .app (ih hFn) hArg
  | beta a body arg =>
      cases hTyping with
      | app hFn hArg =>
          cases hFn with
          | lam hBody =>
              exact subst_preserves_typing ctx 0 a arg body resultTy (by omega) hArg rfl hBody
  | natRecTarget step ih =>
      cases hTyping with
      | natRec baseTyping stepTyping targetTyping =>
          exact .natRec baseTyping stepTyping (ih targetTyping)
  | natRecZero r base step =>
      cases hTyping with
      | natRec baseTyping stepTyping targetTyping => exact baseTyping
  | natRecSucc r base step n =>
      cases hTyping with
      | natRec baseTyping stepTyping targetTyping =>
          cases targetTyping with
          | succ nTyping =>
              exact .app (.app stepTyping nTyping)
                (.natRec baseTyping stepTyping nTyping)

inductive Neutral : Expr → Prop where
  | var (i : Nat) : Neutral (.var i)
  | app {fn arg : Expr} : Neutral fn → Neutral (.app fn arg)
  | natRec {r : Ty} {base step : Expr} {target : Expr} :
      Neutral target → Neutral (.natRec r base step target)

theorem open_progress {ctx : List Ty} {e : Expr} {a : Ty} (h : HasType ctx e a) :
    Value e ∨ (∃ e', Step e e') ∨ Neutral e := by
  induction h with
  | var _ => exact Or.inr (Or.inr (.var _))
  | lam bodyTyping => exact Or.inl (.lam _ _)
  | app fnTyping _ ih =>
      cases ih with
      | inl value =>
          cases value with
          | lam a body => exact Or.inr (Or.inl ⟨substTop _ _, .beta a _ _⟩)
          | zero => cases fnTyping
          | succ _ => cases fnTyping
      | inr steps =>
          cases steps with
          | inl step =>
              obtain ⟨next, proof⟩ := step
              exact Or.inr (Or.inl ⟨.app next _, .appLeft proof⟩)
          | inr neutral => exact Or.inr (Or.inr (.app neutral))
  | zero => exact Or.inl .zero
  | succ nTyping _ => exact Or.inl (.succ _)
  | natRec baseTyping stepTyping targetTyping ihBase ihStep ihTarget =>
      cases ihTarget with
      | inl value =>
          cases value with
          | zero => exact Or.inr (Or.inl ⟨_, .natRecZero _ _ _⟩)
          | succ n =>
              cases targetTyping with
              | succ nTyping =>
                  exact Or.inr (Or.inl ⟨_, .natRecSucc _ _ _ _⟩)
          | lam _ _ => cases targetTyping
      | inr targetState =>
          cases targetState with
          | inl step =>
              obtain ⟨next, proof⟩ := step
              exact Or.inr (Or.inl ⟨_, .natRecTarget proof⟩)
          | inr neutral => exact Or.inr (Or.inr (.natRec neutral))

theorem neutral_not_closed {e : Expr} (h : Neutral e) (closed : Scoped 0 e) : False := by
  induction h with
  | var i => simp [Scoped] at closed
  | app _ ih => exact ih closed.1
  | natRec _ ih => exact ih closed.2.2

theorem closed_progress {e : Expr} {a : Ty} (h : HasType [] e a)
    (closed : Scoped 0 e) : Value e ∨ ∃ e', Step e e' := by
  rcases open_progress h with value | step | neutral
  · exact Or.inl value
  · exact Or.inr step
  · exact False.elim (neutral_not_closed neutral closed)

/- A typed beta computation is shown end-to-end: the identity redex has type A,
its beta contractum is the argument itself, and that contractum retains A. -/
theorem identity_beta_preserves (a : Ty) (arg : Expr) (harg : HasType [] arg a) :
    HasType [] (.app (.lam a (.var 0)) arg) a ∧
      Step (.app (.lam a (.var 0)) arg) arg ∧ HasType [] arg a := by
  have hvar : HasType [a] (.var 0) a := .var (by simp [Lookup])
  have hid : HasType [] (.lam a (.var 0)) (.arrow a a) := .lam hvar
  have happ : HasType [] (.app (.lam a (.var 0)) arg) a := .app hid harg
  have hstep : Step (.app (.lam a (.var 0)) arg) arg := by
    have hcontract : substTop arg (.var 0) = arg := by
      simp [substTop, substAt]
    simpa only [hcontract] using (Step.beta a (.var 0) arg)
  exact ⟨happ, hstep, harg⟩

end MiniKernel.FunctionFragment
