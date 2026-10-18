import MiniKernel.DependentPi

/-!
Sigma extension of the conversion-closed typing fragment.  Keeping this
extension layered over the verified Pi/Nat/Empty/Unit/identity judgment lets
the new dependent pair rules be audited independently while reusing all
previously proved rules.
-/

namespace MiniKernel.DependentPi

open MiniKernel

inductive HasTypeSigma : List CoreTerm → CoreTerm → CoreTerm → Prop where
  | base {ctx : List CoreTerm} {term ty : CoreTerm} :
      HasTypeConv ctx term ty → HasTypeSigma ctx term ty
  | convert {ctx : List CoreTerm} {term sourceType targetType : CoreTerm} :
      HasTypeSigma ctx term sourceType →
      ScopedConv ctx.length sourceType targetType →
      HasTypeSigma ctx term targetType
  | sigma {ctx : List CoreTerm} {domain codomain : CoreTerm} {i j : Nat} :
      HasTypeSigma ctx domain (.sort i) →
      HasTypeSigma (domain :: ctx) codomain (.sort j) →
      HasTypeSigma ctx (.sigma domain codomain) (.sort (sigmaLevel i j))
  | pair {ctx : List CoreTerm} {domain codomain first second : CoreTerm}
      {i j : Nat} :
      HasTypeSigma ctx domain (.sort i) →
      HasTypeSigma (domain :: ctx) codomain (.sort j) →
      HasTypeSigma ctx first domain →
      HasTypeSigma ctx second (_root_.MiniKernel.substTop first codomain) →
      HasTypeSigma ctx (.pair (.sigma domain codomain) first second)
        (.sigma domain codomain)
  | fst {ctx : List CoreTerm} {pair domain codomain : CoreTerm} :
      HasTypeSigma ctx pair (.sigma domain codomain) →
      HasTypeSigma ctx (.fst pair) domain
  | snd {ctx : List CoreTerm} {pair domain codomain : CoreTerm} :
      HasTypeSigma ctx pair (.sigma domain codomain) →
      HasTypeSigma ctx (.snd pair)
        (_root_.MiniKernel.substTop (.fst pair) codomain)

inductive ContextOKSigma : List CoreTerm → Prop where
  | nil : ContextOKSigma []
  | extend {ctx : List CoreTerm} {domain : CoreTerm} {level : Nat} :
      ContextOKSigma ctx →
      HasTypeSigma ctx domain (.sort level) →
      ContextOKSigma (domain :: ctx)

inductive ValueSigma : CoreTerm → Prop where
  | base {term : CoreTerm} : Value term → ValueSigma term
  | sigma (domain codomain : CoreTerm) : ValueSigma (.sigma domain codomain)
  | pair (type first second : CoreTerm) : ValueSigma (.pair type first second)

theorem HasTypeSigma.scoped {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeSigma ctx term ty) (hctx : ContextScoped ctx) :
    _root_.MiniKernel.Scoped ctx.length term ∧ _root_.MiniKernel.Scoped ctx.length ty := by
  induction h with
  | base h => exact HasTypeConv.scoped h hctx
  | @convert _ _ source target htype hconv ih =>
      exact ⟨(ih hctx).1, hconv.2.2⟩
  | @sigma ctx domain codomain i j hdomain hcodomain ihdomain ihcodomain =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      constructor
      · simpa [_root_.MiniKernel.Scoped, List.length] using ⟨hd.1, hc.1⟩
      · simp [_root_.MiniKernel.Scoped]
  | @pair ctx domain codomain first second i j hdomain hcodomain hfirst hsecond
      ihdomain ihcodomain ihfirst ihsecond =>
      have hd := ihdomain hctx
      have hc := ihcodomain (.cons hctx hd.1)
      have hf := ihfirst hctx
      have hs := ihsecond hctx
      have hcodomainScope : _root_.MiniKernel.Scoped (ctx.length + 1) codomain := by
        simpa [List.length] using hc.1
      exact ⟨by simp [_root_.MiniKernel.Scoped, hd.1, hcodomainScope, hf.1, hs.1],
        by simpa [_root_.MiniKernel.Scoped, List.length] using ⟨hd.1, hc.1⟩⟩
  | @fst ctx pair domain codomain hpair ihpair =>
      have hp := ihpair hctx
      exact ⟨by simpa [_root_.MiniKernel.Scoped] using hp.1,
        by simpa [_root_.MiniKernel.Scoped] using hp.2.1⟩
  | @snd ctx pair domain codomain hpair ihpair =>
      have hp := ihpair hctx
      refine ⟨by simpa [_root_.MiniKernel.Scoped] using hp.1, ?_⟩
      exact _root_.MiniKernel.substTop_preserves_scoped ctx.length
        (.fst pair) codomain hp.1 hp.2.2

theorem ContextOKSigma.scoped {ctx : List CoreTerm} (h : ContextOKSigma ctx) :
    ContextScoped ctx := by
  induction h with
  | nil => exact .nil
  | extend hctx hdomain ih => exact .cons ih (HasTypeSigma.scoped hdomain ih).1

theorem HasTypeSigma.invert_pair
    {ctx : List CoreTerm} {term ty type first second : CoreTerm}
    (h : HasTypeSigma ctx term ty) (hterm : term = .pair type first second) :
    ∃ domain codomain, type = .sigma domain codomain ∧
      HasTypeSigma ctx first domain ∧
      HasTypeSigma ctx second (_root_.MiniKernel.substTop first codomain) ∧
      Conv (.sigma domain codomain) ty := by
  induction h generalizing type first second with
  | base hbase =>
      cases hterm
      obtain ⟨_, _, domain, codomain, hannotation, hdomain, hcodomain,
        hfirst, hsecond, hresult⟩ := hbase.invert_pair_general rfl
      exact ⟨domain, codomain, hannotation, .base hfirst, .base hsecond, hresult⟩
  | @convert ctx term sourceType targetType hbase hconv ih =>
      obtain ⟨domain, codomain, htype, hfirst, hsecond, hsource⟩ := ih hterm
      exact ⟨domain, codomain, htype, hfirst, hsecond,
        Conv.trans hsource hconv.1⟩
  | sigma => cases hterm
  | pair hdomain hcodomain hfirst hsecond =>
      cases hterm
      exact ⟨_, _, rfl, hfirst, hsecond, Conv.refl _⟩
  | fst => cases hterm
  | snd => cases hterm

theorem HasTypeSigma.invert_fst
    {ctx : List CoreTerm} {term ty pair : CoreTerm}
    (h : HasTypeSigma ctx term ty) (hterm : term = .fst pair) :
    ∃ domain codomain, HasTypeSigma ctx pair (.sigma domain codomain) ∧
      Conv domain ty := by
  induction h generalizing pair with
  | base hbase =>
      cases hterm
      obtain ⟨domain, codomain, hpair, hresult⟩ := hbase.invert_fst_general rfl
      exact ⟨domain, codomain, .base hpair, hresult⟩
  | @convert ctx term sourceType targetType hbase hconv ih =>
      obtain ⟨domain, codomain, hpair, hsource⟩ := ih hterm
      exact ⟨domain, codomain, hpair, Conv.trans hsource hconv.1⟩
  | sigma => cases hterm
  | pair => cases hterm
  | fst hpair => cases hterm; exact ⟨_, _, hpair, Conv.refl _⟩
  | snd => cases hterm

theorem HasTypeSigma.invert_snd
    {ctx : List CoreTerm} {term ty pair : CoreTerm}
    (h : HasTypeSigma ctx term ty) (hterm : term = .snd pair) :
    ∃ domain codomain, HasTypeSigma ctx pair (.sigma domain codomain) ∧
      Conv (_root_.MiniKernel.substTop (.fst pair) codomain) ty := by
  induction h generalizing pair with
  | base hbase =>
      cases hterm
      obtain ⟨domain, codomain, hpair, hresult⟩ := hbase.invert_snd_general rfl
      exact ⟨domain, codomain, .base hpair, hresult⟩
  | @convert ctx term sourceType targetType hbase hconv ih =>
      obtain ⟨domain, codomain, hpair, hsource⟩ := ih hterm
      exact ⟨domain, codomain, hpair, Conv.trans hsource hconv.1⟩
  | sigma => cases hterm
  | pair => cases hterm
  | fst => cases hterm
  | snd hpair => cases hterm; exact ⟨_, _, hpair, Conv.refl _⟩

theorem HasTypeSigma.closed_value_sigma_is_pair
    {ctx : List CoreTerm} {term ty domain codomain : CoreTerm}
    (hctx : ctx = []) (h : HasTypeSigma ctx term ty)
    (hvalue : ValueSigma term) (hty : Conv ty (.sigma domain codomain)) :
    ∃ type first second, term = .pair type first second := by
  revert hctx hvalue hty
  induction h generalizing domain codomain with
  | base hbase =>
      intro hctx hvalue hty
      cases hvalue with
      | base hvalue => exact HasTypeConv.value_sigma_is_pair hbase hvalue hty
      | sigma _ _ =>
          exact HasTypeConv.value_sigma_is_pair hbase (.sigma _ _) hty
      | pair _ _ _ =>
          exact HasTypeConv.value_sigma_is_pair hbase (.pair _ _ _) hty
  | @convert ctx term sourceType targetType hbase hconv ih =>
      intro hctx hvalue hty
      exact ih hctx hvalue (Conv.trans hconv.1 hty)
  | sigma hdomain hcodomain =>
      intro _ _ hty
      exact False.elim (Conv.sort_not_sigma hty)
  | pair hdomain hcodomain hfirst hsecond =>
      intro _ _ _
      exact ⟨_, _, _, rfl⟩
  | fst hpair =>
      intro _ hvalue _
      cases hvalue with
      | base hv => cases hv
  | snd hpair =>
      intro _ hvalue _
      cases hvalue with
      | base hv => cases hv

theorem HasTypeSigma.progress_when_empty {ctx : List CoreTerm} {term ty : CoreTerm}
    (h : HasTypeSigma ctx term ty) : ctx = [] →
    ValueSigma term ∨ ∃ next, HeadStep term next := by
  induction h with
  | base hbase =>
      intro hctx
      cases HasTypeConv.progress_when_empty hbase hctx with
      | inl hvalue => exact Or.inl (.base hvalue)
      | inr hstep => exact Or.inr hstep
  | convert htyping hconv ih => exact ih
  | sigma hdomain hcodomain ihdomain ihcodomain =>
      intro _
      exact Or.inl (.sigma _ _)
  | pair hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      intro _
      exact Or.inl (.pair _ _ _)
  | fst hpair ihpair =>
      intro hctx
      cases ihpair hctx with
      | inl hvalue =>
          obtain ⟨type, first, second, heq⟩ :=
            HasTypeSigma.closed_value_sigma_is_pair hctx hpair hvalue (Conv.refl _)
          rw [heq]
          exact Or.inr ⟨first, HeadStep.fstPair type first second⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, HeadStep.fstTarget hnext⟩
  | snd hpair ihpair =>
      intro hctx
      cases ihpair hctx with
      | inl hvalue =>
          obtain ⟨type, first, second, heq⟩ :=
            HasTypeSigma.closed_value_sigma_is_pair hctx hpair hvalue (Conv.refl _)
          rw [heq]
          exact Or.inr ⟨second, HeadStep.sndPair type first second⟩
      | inr hstep =>
          obtain ⟨next, hnext⟩ := hstep
          exact Or.inr ⟨_, HeadStep.sndTarget hnext⟩

theorem HasTypeSigma.closed_progress {term ty : CoreTerm}
    (h : HasTypeSigma [] term ty) :
    ValueSigma term ∨ ∃ next, HeadStep term next :=
  HasTypeSigma.progress_when_empty h rfl

end MiniKernel.DependentPi
