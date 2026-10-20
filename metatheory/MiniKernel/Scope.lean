/-!
An independent, small model of the scope-bearing part of mini-kernel terms.
This file is not generated from Rust/C#: keeping the model separate is
intentional. Constructors mirror the binder behavior documented in
`KERNEL_SPEC.md`.
-/

namespace MiniKernel

inductive Term where
  | sort : Nat → Term
  | var : Nat → Term
  | const : String → Term
  | app : Term → Term → Term
  | lam : Term → Term → Term
  | pi : Term → Term → Term
  | letE : Term → Term → Term → Term
  | sigma : Term → Term → Term
  | sigmaRec : Term → Term → Term → Term → Term
  | natTy : Term
  | zero : Term
  | natLit : Nat → Term
  | succ : Term → Term
  | natRec : Term → Term → Term → Term → Term
  | eq : Term → Term → Term → Term
  | refl : Term → Term → Term
  | eqRec : Term → Term → Term → Term → Term → Term → Term
  | empty : Term
  | emptyRec : Term → Term → Term
  | unit : Term
  | star : Term
  | unitRec : Term → Term → Term → Term
  | pair : Term → Term → Term → Term
  | fst : Term → Term
  | snd : Term → Term
  | sum : Term → Term → Term
  | inl : Term → Term → Term
  | inr : Term → Term → Term
  | sumRec : Term → Term → Term → Term → Term
  deriving DecidableEq, Repr

/- `cutoff` is the number of locally bound variables protected from lifting. -/
def liftBy (amount cutoff : Nat) : Term → Term
  | .sort l => .sort l
  | .var i => if i < cutoff then .var i else .var (i + amount)
  | .const n => .const n
  | .app f a => .app (liftBy amount cutoff f) (liftBy amount cutoff a)
  | .lam a b => .lam (liftBy amount cutoff a) (liftBy amount (cutoff + 1) b)
  | .pi a b => .pi (liftBy amount cutoff a) (liftBy amount (cutoff + 1) b)
  | .letE a v b =>
      .letE (liftBy amount cutoff a) (liftBy amount cutoff v)
        (liftBy amount (cutoff + 1) b)
  | .sigma a b => .sigma (liftBy amount cutoff a) (liftBy amount (cutoff + 1) b)
  | .sigmaRec s m c p => .sigmaRec (liftBy amount cutoff s) (liftBy amount cutoff m)
      (liftBy amount cutoff c) (liftBy amount cutoff p)
  | .natTy => .natTy
  | .zero => .zero
  | .natLit n => .natLit n
  | .succ n => .succ (liftBy amount cutoff n)
  | .natRec m z s n => .natRec (liftBy amount cutoff m) (liftBy amount cutoff z)
      (liftBy amount cutoff s) (liftBy amount cutoff n)
  | .eq a x y => .eq (liftBy amount cutoff a) (liftBy amount cutoff x) (liftBy amount cutoff y)
  | .refl a x => .refl (liftBy amount cutoff a) (liftBy amount cutoff x)
  | .eqRec a l m h x e => .eqRec (liftBy amount cutoff a) (liftBy amount cutoff l)
      (liftBy amount cutoff m) (liftBy amount cutoff h) (liftBy amount cutoff x)
      (liftBy amount cutoff e)
  | .empty => .empty
  | .emptyRec m h => .emptyRec (liftBy amount cutoff m) (liftBy amount cutoff h)
  | .unit => .unit
  | .star => .star
  | .unitRec m h u => .unitRec (liftBy amount cutoff m) (liftBy amount cutoff h)
      (liftBy amount cutoff u)
  | .pair s a b => .pair (liftBy amount cutoff s) (liftBy amount cutoff a)
      (liftBy amount cutoff b)
  | .fst p => .fst (liftBy amount cutoff p)
  | .snd p => .snd (liftBy amount cutoff p)
  | .sum a b => .sum (liftBy amount cutoff a) (liftBy amount cutoff b)
  | .inl s a => .inl (liftBy amount cutoff s) (liftBy amount cutoff a)
  | .inr s b => .inr (liftBy amount cutoff s) (liftBy amount cutoff b)
  | .sumRec m l r s => .sumRec (liftBy amount cutoff m) (liftBy amount cutoff l)
      (liftBy amount cutoff r) (liftBy amount cutoff s)

/- Substitute for the binder immediately outside `depth` nested binders. -/
def substAt (replacement : Term) (depth : Nat) : Term → Term
  | .sort l => .sort l
  | .var i =>
      if i < depth then .var i
      else if i = depth then liftBy depth 0 replacement
      else .var (i - 1)
  | .const n => .const n
  | .app f a => .app (substAt replacement depth f) (substAt replacement depth a)
  | .lam a b => .lam (substAt replacement depth a) (substAt replacement (depth + 1) b)
  | .pi a b => .pi (substAt replacement depth a) (substAt replacement (depth + 1) b)
  | .letE a v b =>
      .letE (substAt replacement depth a) (substAt replacement depth v)
        (substAt replacement (depth + 1) b)
  | .sigma a b => .sigma (substAt replacement depth a) (substAt replacement (depth + 1) b)
  | .sigmaRec s m c p => .sigmaRec (substAt replacement depth s)
      (substAt replacement depth m) (substAt replacement depth c)
      (substAt replacement depth p)
  | .natTy => .natTy
  | .zero => .zero
  | .natLit n => .natLit n
  | .succ n => .succ (substAt replacement depth n)
  | .natRec m z s n => .natRec (substAt replacement depth m) (substAt replacement depth z)
      (substAt replacement depth s) (substAt replacement depth n)
  | .eq a x y => .eq (substAt replacement depth a) (substAt replacement depth x)
      (substAt replacement depth y)
  | .refl a x => .refl (substAt replacement depth a) (substAt replacement depth x)
  | .eqRec a l m h x e => .eqRec (substAt replacement depth a) (substAt replacement depth l)
      (substAt replacement depth m) (substAt replacement depth h)
      (substAt replacement depth x) (substAt replacement depth e)
  | .empty => .empty
  | .emptyRec m h => .emptyRec (substAt replacement depth m) (substAt replacement depth h)
  | .unit => .unit
  | .star => .star
  | .unitRec m h u => .unitRec (substAt replacement depth m) (substAt replacement depth h)
      (substAt replacement depth u)
  | .pair s a b => .pair (substAt replacement depth s) (substAt replacement depth a)
      (substAt replacement depth b)
  | .fst p => .fst (substAt replacement depth p)
  | .snd p => .snd (substAt replacement depth p)
  | .sum a b => .sum (substAt replacement depth a) (substAt replacement depth b)
  | .inl s a => .inl (substAt replacement depth s) (substAt replacement depth a)
  | .inr s b => .inr (substAt replacement depth s) (substAt replacement depth b)
  | .sumRec m l r s => .sumRec (substAt replacement depth m) (substAt replacement depth l)
      (substAt replacement depth r) (substAt replacement depth s)

def substTop (replacement : Term) (body : Term) : Term := substAt replacement 0 body

/- Removing a newly inserted variable after lifting a term restores the term.
   This identity is the key variable case for typing substitution. -/
theorem substAt_liftBy_one_cancel (replacement : Term) (cutoff : Nat) (t : Term) :
    substAt replacement cutoff (liftBy 1 cutoff t) = t := by
  induction t generalizing cutoff with
  | sort l => rfl
  | var i =>
      by_cases hi : i < cutoff
      · simp [liftBy, substAt, hi]
      · have hlt : ¬ i + 1 < cutoff := by omega
        have hne : i + 1 ≠ cutoff := by omega
        simp [liftBy, substAt, hi, hlt, hne]
  | const n => rfl
  | app f a ihf iha => simp [liftBy, substAt, ihf, iha]
  | lam a b iha ihb => simp [liftBy, substAt, iha, ihb]
  | pi a b iha ihb => simp [liftBy, substAt, iha, ihb]
  | letE a v b iha ihv ihb => simp [liftBy, substAt, iha, ihv, ihb]
  | sigma a b iha ihb => simp [liftBy, substAt, iha, ihb]
  | natTy | zero | natLit _ => rfl
  | succ n ih => simp [liftBy, substAt, ih]
  | natRec m z s n ihm ihz ihs ihn =>
      simp [liftBy, substAt, ihm, ihz, ihs, ihn]
  | eq a x y iha ihx ihy => simp [liftBy, substAt, iha, ihx, ihy]
  | refl a x iha ihx => simp [liftBy, substAt, iha, ihx]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp [liftBy, substAt, iha, ihl, ihm, ihh, ihx, ihe]
  | empty => rfl
  | emptyRec m h ihm ihh => simp [liftBy, substAt, ihm, ihh]
  | unit | star => rfl
  | unitRec m h u ihm ihh ihu => simp [liftBy, substAt, ihm, ihh, ihu]
  | pair s a b ihs iha ihb => simp [liftBy, substAt, ihs, iha, ihb]
  | fst p ih => simp [liftBy, substAt, ih]
  | snd p ih => simp [liftBy, substAt, ih]
  | sum a b iha ihb => simp [liftBy, substAt, iha, ihb]
  | inl s a ihs iha => simp [liftBy, substAt, ihs, iha]
  | inr s b ihs ihb => simp [liftBy, substAt, ihs, ihb]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp [liftBy, substAt, ihm, ihl, ihr, ihs]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp [liftBy, substAt, ihs, ihm, ihc, ihp]

/- A term is well scoped when every index refers to a local binder or context
entry. The `depth` parameter counts binders introduced inside the term. -/
def Scoped (contextDepth : Nat) : Term → Prop
  | .sort _ | .const _ | .natTy | .zero | .natLit _ => True
  | .var i => i < contextDepth
  | .app f a => Scoped contextDepth f ∧ Scoped contextDepth a
  | .lam a b | .pi a b => Scoped contextDepth a ∧ Scoped (contextDepth + 1) b
  | .letE a v b =>
      Scoped contextDepth a ∧ Scoped contextDepth v ∧ Scoped (contextDepth + 1) b
  | .sigma a b => Scoped contextDepth a ∧ Scoped (contextDepth + 1) b
  | .sigmaRec s m c p => Scoped contextDepth s ∧ Scoped contextDepth m ∧
      Scoped contextDepth c ∧ Scoped contextDepth p
  | .succ n => Scoped contextDepth n
  | .natRec m z s n => Scoped contextDepth m ∧ Scoped contextDepth z ∧
      Scoped contextDepth s ∧ Scoped contextDepth n
  | .eq a x y => Scoped contextDepth a ∧ Scoped contextDepth x ∧ Scoped contextDepth y
  | .refl a x => Scoped contextDepth a ∧ Scoped contextDepth x
  | .eqRec a l m h x e => Scoped contextDepth a ∧ Scoped contextDepth l ∧
      Scoped contextDepth m ∧ Scoped contextDepth h ∧ Scoped contextDepth x ∧ Scoped contextDepth e
  | .empty => True
  | .emptyRec m h => Scoped contextDepth m ∧ Scoped contextDepth h
  | .unit => True
  | .star => True
  | .unitRec m h u => Scoped contextDepth m ∧ Scoped contextDepth h ∧ Scoped contextDepth u
  | .pair s a b => Scoped contextDepth s ∧ Scoped contextDepth a ∧ Scoped contextDepth b
  | .fst p | .snd p => Scoped contextDepth p
  | .sum a b => Scoped contextDepth a ∧ Scoped contextDepth b
  | .inl s a | .inr s a => Scoped contextDepth s ∧ Scoped contextDepth a
  | .sumRec m l r s => Scoped contextDepth m ∧ Scoped contextDepth l ∧
      Scoped contextDepth r ∧ Scoped contextDepth s

theorem Scoped.mono {smaller larger : Nat} {term : Term}
    (hdepth : smaller ≤ larger) (hscoped : Scoped smaller term) : Scoped larger term := by
  induction term generalizing smaller larger with
  | var index => simp only [Scoped] at hscoped ⊢; omega
  | sort _ | const _ | natTy | zero | natLit _ | empty | unit | star => trivial
  | app f a ihf iha | sum f a ihf iha | inl f a ihf iha | inr f a ihf iha =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨ihf hdepth hscoped.1, iha hdepth hscoped.2⟩
  | lam a b iha ihb | pi a b iha ihb =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨iha hdepth hscoped.1, ihb (Nat.add_le_add_right hdepth 1) hscoped.2⟩
  | letE a v b iha ihv ihb =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨iha hdepth hscoped.1, ihv hdepth hscoped.2.1,
        ihb (Nat.add_le_add_right hdepth 1) hscoped.2.2⟩
  | sigma a b iha ihb =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨iha hdepth hscoped.1, ihb (Nat.add_le_add_right hdepth 1) hscoped.2⟩
  | succ n ih | fst n ih | snd n ih =>
      simp only [Scoped] at hscoped ⊢
      exact ih hdepth hscoped
  | natRec m z s n ihm ihz ihs ihn =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨ihm hdepth hscoped.1, ihz hdepth hscoped.2.1,
        ihs hdepth hscoped.2.2.1, ihn hdepth hscoped.2.2.2⟩
  | eq a x y iha ihx ihy =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨iha hdepth hscoped.1, ihx hdepth hscoped.2.1, ihy hdepth hscoped.2.2⟩
  | refl a x iha ihx =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨iha hdepth hscoped.1, ihx hdepth hscoped.2⟩
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨iha hdepth hscoped.1, ihl hdepth hscoped.2.1,
        ihm hdepth hscoped.2.2.1, ihh hdepth hscoped.2.2.2.1,
        ihx hdepth hscoped.2.2.2.2.1, ihe hdepth hscoped.2.2.2.2.2⟩
  | emptyRec m h ihm ihh =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨ihm hdepth hscoped.1, ihh hdepth hscoped.2⟩
  | unitRec m h u ihm ihh ihu =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨ihm hdepth hscoped.1, ihh hdepth hscoped.2.1, ihu hdepth hscoped.2.2⟩
  | pair s a b ihs iha ihb =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨ihs hdepth hscoped.1, iha hdepth hscoped.2.1, ihb hdepth hscoped.2.2⟩
  | sumRec m l r s ihm ihl ihr ihs =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨ihm hdepth hscoped.1, ihl hdepth hscoped.2.1,
        ihr hdepth hscoped.2.2.1, ihs hdepth hscoped.2.2.2⟩

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp only [Scoped] at hscoped ⊢
      exact ⟨ihs hdepth hscoped.1, ihm hdepth hscoped.2.1,
        ihc hdepth hscoped.2.2.1, ihp hdepth hscoped.2.2.2⟩

theorem scoped_liftBy_iff (amount cutoff depth : Nat) (t : Term)
    (hcut : cutoff ≤ depth) :
    Scoped (depth + amount) (liftBy amount cutoff t) ↔ Scoped depth t := by
  induction t generalizing depth cutoff with
  | sort l => simp [Scoped, liftBy]
  | var i =>
      by_cases hi : i < cutoff
      · have hid : i < depth := by omega
        simp [Scoped, liftBy, hi, hid, show i < depth + amount by omega]
      · simp [Scoped, liftBy, hi]
  | const n => simp [Scoped, liftBy]
  | app f a ihf iha =>
      simp only [Scoped, liftBy, ihf cutoff depth hcut, iha cutoff depth hcut]
  | lam a b iha ihb =>
      simp only [Scoped, liftBy, iha cutoff depth hcut]
      have hlevel : depth + amount + 1 = (depth + 1) + amount := by omega
      rw [hlevel, ihb (cutoff + 1) (depth + 1) (by omega)]
  | pi a b iha ihb =>
      simp only [Scoped, liftBy, iha cutoff depth hcut]
      have hlevel : depth + amount + 1 = (depth + 1) + amount := by omega
      rw [hlevel, ihb (cutoff + 1) (depth + 1) (by omega)]
  | letE a v b iha ihv ihb =>
      simp only [Scoped, liftBy, iha cutoff depth hcut, ihv cutoff depth hcut]
      have hlevel : depth + amount + 1 = (depth + 1) + amount := by omega
      rw [hlevel, ihb (cutoff + 1) (depth + 1) (by omega)]
  | sigma a b iha ihb =>
      simp only [Scoped, liftBy, iha cutoff depth hcut]
      have hlevel : depth + amount + 1 = (depth + 1) + amount := by omega
      rw [hlevel, ihb (cutoff + 1) (depth + 1) (by omega)]
  | natTy | zero | natLit _ | empty | unit | star => simp [Scoped, liftBy]
  | succ n ih => simp only [Scoped, liftBy, ih cutoff depth hcut]
  | natRec m z s n ihm ihz ihs ihn =>
      simp only [Scoped, liftBy, ihm cutoff depth hcut, ihz cutoff depth hcut,
        ihs cutoff depth hcut, ihn cutoff depth hcut]
  | eq a x y iha ihx ihy =>
      simp only [Scoped, liftBy, iha cutoff depth hcut,
        ihx cutoff depth hcut, ihy cutoff depth hcut]
  | refl a x iha ihx =>
      simp only [Scoped, liftBy, iha cutoff depth hcut, ihx cutoff depth hcut]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp only [Scoped, liftBy, iha cutoff depth hcut, ihl cutoff depth hcut,
        ihm cutoff depth hcut, ihh cutoff depth hcut, ihx cutoff depth hcut,
        ihe cutoff depth hcut]
  | emptyRec m h ihm ihh =>
      simp only [Scoped, liftBy, ihm cutoff depth hcut, ihh cutoff depth hcut]
  | unitRec m h u ihm ihh ihu =>
      simp only [Scoped, liftBy, ihm cutoff depth hcut, ihh cutoff depth hcut,
        ihu cutoff depth hcut]
  | pair s a b ihs iha ihb =>
      simp only [Scoped, liftBy, ihs cutoff depth hcut,
        iha cutoff depth hcut, ihb cutoff depth hcut]
  | fst p ih | snd p ih => simp only [Scoped, liftBy, ih cutoff depth hcut]
  | sum a b iha ihb =>
      simp only [Scoped, liftBy, iha cutoff depth hcut, ihb cutoff depth hcut]
  | inl s a ihs iha | inr s a ihs iha =>
      simp only [Scoped, liftBy, ihs cutoff depth hcut, iha cutoff depth hcut]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp only [Scoped, liftBy, ihm cutoff depth hcut, ihl cutoff depth hcut,
        ihr cutoff depth hcut, ihs cutoff depth hcut]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp only [Scoped, liftBy, ihs cutoff depth hcut, ihm cutoff depth hcut,
        ihc cutoff depth hcut, ihp cutoff depth hcut]

theorem liftBy_zero (cutoff : Nat) (t : Term) : liftBy 0 cutoff t = t := by
  induction t generalizing cutoff with
  | sort l => rfl
  | var i => simp [liftBy]
  | const n => rfl
  | app f a ihf iha => simp [liftBy, ihf, iha]
  | lam a b iha ihb => simp [liftBy, iha, ihb]
  | pi a b iha ihb => simp [liftBy, iha, ihb]
  | letE a v b iha ihv ihb => simp [liftBy, iha, ihv, ihb]
  | sigma a b iha ihb => simp [liftBy, iha, ihb]
  | natTy => rfl
  | zero => rfl
  | natLit n => rfl
  | succ n ih => simp [liftBy, ih]
  | natRec m z s n ihm ihz ihs ihn => simp [liftBy, ihm, ihz, ihs, ihn]
  | eq a x y iha ihx ihy => simp [liftBy, iha, ihx, ihy]
  | refl a x iha ihx => simp [liftBy, iha, ihx]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp [liftBy, iha, ihl, ihm, ihh, ihx, ihe]
  | empty | unit | star => rfl
  | emptyRec m h ihm ihh => simp [liftBy, ihm, ihh]
  | unitRec m h u ihm ihh ihu => simp [liftBy, ihm, ihh, ihu]
  | pair s a b ihs iha ihb => simp [liftBy, ihs, iha, ihb]
  | fst p ih | snd p ih => simp [liftBy, ih]
  | sum a b iha ihb => simp [liftBy, iha, ihb]
  | inl s a ihs iha | inr s a ihs iha => simp [liftBy, ihs, iha]
  | sumRec m l r s ihm ihl ihr ihs => simp [liftBy, ihm, ihl, ihr, ihs]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp [liftBy, ihs, ihm, ihc, ihp]

theorem liftBy_comp (outer inner cutoff : Nat) (t : Term) :
    liftBy outer cutoff (liftBy inner cutoff t) =
      liftBy (inner + outer) cutoff t := by
  induction t generalizing cutoff with
  | sort l => rfl
  | var i =>
      by_cases hi : i < cutoff
      · simp [liftBy, hi]
      · have hinner : ¬ i + inner < cutoff := by omega
        simp [liftBy, hi, hinner, Nat.add_assoc]
  | const n => rfl
  | app f a ihf iha => simp [liftBy, ihf, iha]
  | lam a b iha ihb => simp [liftBy, iha, ihb]
  | pi a b iha ihb => simp [liftBy, iha, ihb]
  | letE a v b iha ihv ihb => simp [liftBy, iha, ihv, ihb]
  | sigma a b iha ihb => simp [liftBy, iha, ihb]
  | natTy | zero | natLit _ => rfl
  | succ n ih => simp [liftBy, ih]
  | natRec m z s n ihm ihz ihs ihn =>
      simp [liftBy, ihm, ihz, ihs, ihn]
  | eq a x y iha ihx ihy => simp [liftBy, iha, ihx, ihy]
  | refl a x iha ihx => simp [liftBy, iha, ihx]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp [liftBy, iha, ihl, ihm, ihh, ihx, ihe]
  | empty => rfl
  | emptyRec m h ihm ihh => simp [liftBy, ihm, ihh]
  | unit | star => rfl
  | unitRec m h u ihm ihh ihu => simp [liftBy, ihm, ihh, ihu]
  | pair s a b ihs iha ihb => simp [liftBy, ihs, iha, ihb]
  | fst p ih => simp [liftBy, ih]
  | snd p ih => simp [liftBy, ih]
  | sum a b iha ihb => simp [liftBy, iha, ihb]
  | inl s a ihs iha => simp [liftBy, ihs, iha]
  | inr s b ihs ihb => simp [liftBy, ihs, ihb]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp [liftBy, ihm, ihl, ihr, ihs]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp [liftBy, ihs, ihm, ihc, ihp]

theorem liftBy_one_above_scoped (cutoff depth : Nat) (t : Term)
    (hcut : depth ≤ cutoff) (hscope : Scoped depth t) :
    liftBy 1 cutoff t = t := by
  induction t generalizing cutoff depth with
  | sort l => rfl
  | var i =>
      have hi : i < cutoff := by
        simp only [Scoped] at hscope
        omega
      simp [liftBy, hi]
  | const n => rfl
  | app f a ihf iha =>
      simp only [Scoped] at hscope
      simp [liftBy, ihf cutoff depth hcut hscope.1,
        iha cutoff depth hcut hscope.2]
  | lam a b iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha cutoff depth hcut hscope.1,
        ihb (cutoff + 1) (depth + 1) (by omega) hscope.2]
  | pi a b iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha cutoff depth hcut hscope.1,
        ihb (cutoff + 1) (depth + 1) (by omega) hscope.2]
  | letE a v b iha ihv ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha cutoff depth hcut hscope.1,
        ihv cutoff depth hcut hscope.2.1,
        ihb (cutoff + 1) (depth + 1) (by omega) hscope.2.2]
  | sigma a b iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha cutoff depth hcut hscope.1,
        ihb (cutoff + 1) (depth + 1) (by omega) hscope.2]
  | natTy | zero | natLit _ => rfl
  | succ n ih => simpa [Scoped, liftBy] using ih cutoff depth hcut hscope
  | natRec m z s n ihm ihz ihs ihn =>
      simp only [Scoped] at hscope
      simp [liftBy, ihm cutoff depth hcut hscope.1,
        ihz cutoff depth hcut hscope.2.1,
        ihs cutoff depth hcut hscope.2.2.1,
        ihn cutoff depth hcut hscope.2.2.2]
  | eq a x y iha ihx ihy =>
      simp only [Scoped] at hscope
      simp [liftBy, iha cutoff depth hcut hscope.1,
        ihx cutoff depth hcut hscope.2.1,
        ihy cutoff depth hcut hscope.2.2]
  | refl a x iha ihx =>
      simp only [Scoped] at hscope
      simp [liftBy, iha cutoff depth hcut hscope.1,
        ihx cutoff depth hcut hscope.2]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp only [Scoped] at hscope
      simp [liftBy, iha cutoff depth hcut hscope.1,
        ihl cutoff depth hcut hscope.2.1,
        ihm cutoff depth hcut hscope.2.2.1,
        ihh cutoff depth hcut hscope.2.2.2.1,
        ihx cutoff depth hcut hscope.2.2.2.2.1,
        ihe cutoff depth hcut hscope.2.2.2.2.2]
  | empty => rfl
  | emptyRec m h ihm ihh =>
      simp only [Scoped] at hscope
      simp [liftBy, ihm cutoff depth hcut hscope.1,
        ihh cutoff depth hcut hscope.2]
  | unit | star => rfl
  | unitRec m h u ihm ihh ihu =>
      simp only [Scoped] at hscope
      simp [liftBy, ihm cutoff depth hcut hscope.1,
        ihh cutoff depth hcut hscope.2.1,
        ihu cutoff depth hcut hscope.2.2]
  | pair s a b ihs iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, ihs cutoff depth hcut hscope.1,
        iha cutoff depth hcut hscope.2.1,
        ihb cutoff depth hcut hscope.2.2]
  | fst p ih | snd p ih =>
      simpa [Scoped, liftBy] using ih cutoff depth hcut hscope
  | sum a b iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha cutoff depth hcut hscope.1,
        ihb cutoff depth hcut hscope.2]
  | inl s a ihs iha | inr s a ihs iha =>
      simp only [Scoped] at hscope
      simp [liftBy, ihs cutoff depth hcut hscope.1,
        iha cutoff depth hcut hscope.2]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp only [Scoped] at hscope
      simp [liftBy, ihm cutoff depth hcut hscope.1,
        ihl cutoff depth hcut hscope.2.1,
        ihr cutoff depth hcut hscope.2.2.1,
        ihs cutoff depth hcut hscope.2.2.2]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp only [Scoped] at hscope
      simp [liftBy, ihs cutoff depth hcut hscope.1,
        ihm cutoff depth hcut hscope.2.1,
        ihc cutoff depth hcut hscope.2.2.1,
        ihp cutoff depth hcut hscope.2.2.2]

theorem liftBy_commute (outer inner outerCutoff innerCutoff : Nat) (t : Term)
    (hcut : outerCutoff ≤ innerCutoff) :
    liftBy outer outerCutoff (liftBy inner innerCutoff t) =
      liftBy inner (innerCutoff + outer) (liftBy outer outerCutoff t) := by
  induction t generalizing outerCutoff innerCutoff with
  | sort l => rfl
  | var i =>
      by_cases houter : i < outerCutoff
      · have hinner : i < innerCutoff := by omega
        have hright : i < innerCutoff + outer := by omega
        simp [liftBy, hinner, houter, hright]
      · have houter' : outerCutoff ≤ i := Nat.le_of_not_gt houter
        by_cases hinner : i < innerCutoff
        · have hshift : i + outer < innerCutoff + outer := by omega
          simp [liftBy, hinner, houter, hshift]
        · have hinner' : innerCutoff ≤ i := Nat.le_of_not_gt hinner
          have hshift : innerCutoff + outer ≤ i + outer := by omega
          have hshift' : ¬ i + outer < innerCutoff + outer := by omega
          have hmix : ¬ i + inner < outerCutoff := by omega
          simp [liftBy, hinner, houter, hmix, hshift']
          simp [Nat.add_comm, Nat.add_left_comm]
  | const n => rfl
  | app f a ihf iha => simp [liftBy, ihf, iha, hcut]
  | lam a b iha ihb =>
      simp only [liftBy, iha outerCutoff innerCutoff hcut,
        ihb (outerCutoff + 1) (innerCutoff + 1) (by omega)]
      simp [Nat.add_assoc, Nat.add_comm]
  | pi a b iha ihb =>
      simp only [liftBy, iha outerCutoff innerCutoff hcut,
        ihb (outerCutoff + 1) (innerCutoff + 1) (by omega)]
      simp [Nat.add_assoc, Nat.add_comm]
  | letE a v b iha ihv ihb =>
      simp only [liftBy, iha outerCutoff innerCutoff hcut,
        ihv outerCutoff innerCutoff hcut,
        ihb (outerCutoff + 1) (innerCutoff + 1) (by omega)]
      simp [Nat.add_assoc, Nat.add_comm]
  | sigma a b iha ihb =>
      simp only [liftBy, iha outerCutoff innerCutoff hcut,
        ihb (outerCutoff + 1) (innerCutoff + 1) (by omega)]
      simp [Nat.add_assoc, Nat.add_comm]
  | natTy | zero | natLit _ => rfl
  | succ n ih => simp [liftBy, ih, hcut]
  | natRec m z s n ihm ihz ihs ihn => simp [liftBy, ihm, ihz, ihs, ihn, hcut]
  | eq a x y iha ihx ihy => simp [liftBy, iha, ihx, ihy, hcut]
  | refl a x iha ihx => simp [liftBy, iha, ihx, hcut]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp [liftBy, iha, ihl, ihm, ihh, ihx, ihe, hcut]
  | empty => rfl
  | emptyRec m h ihm ihh => simp [liftBy, ihm, ihh, hcut]
  | unit | star => rfl
  | unitRec m h u ihm ihh ihu => simp [liftBy, ihm, ihh, ihu, hcut]
  | pair s a b ihs iha ihb => simp [liftBy, ihs, iha, ihb, hcut]
  | fst p ih => simp [liftBy, ih, hcut]
  | snd p ih => simp [liftBy, ih, hcut]
  | sum a b iha ihb => simp [liftBy, iha, ihb, hcut]
  | inl s a ihs iha => simp [liftBy, ihs, iha, hcut]
  | inr s b ihs ihb => simp [liftBy, ihs, ihb, hcut]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp [liftBy, ihm, ihl, ihr, ihs, hcut]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp [liftBy, ihs, ihm, ihc, ihp, hcut]

theorem liftBy_comp_after_lift (outer inner cutoff localDepth : Nat) (t : Term)
    (hcut : cutoff ≤ inner) :
    liftBy outer (cutoff + localDepth) (liftBy inner localDepth t) =
      liftBy (inner + outer) localDepth t := by
  induction t generalizing cutoff localDepth with
  | sort l => rfl
  | var i =>
      by_cases hlocal : i < localDepth
      · have houter : i < cutoff + localDepth := by omega
        simp [liftBy, hlocal, houter]
      · have hlocal' : localDepth ≤ i := Nat.le_of_not_gt hlocal
        have hshifted : ¬ i + inner < cutoff + localDepth := by omega
        simp [liftBy, hlocal, hshifted, Nat.add_assoc]
  | const n => rfl
  | app f a ihf iha => simp [liftBy, ihf, iha, hcut]
  | lam a b iha ihb =>
      simp only [liftBy]
      congr 1
      · exact iha cutoff localDepth hcut
      · simpa [Nat.add_assoc] using ihb cutoff (localDepth + 1) hcut
  | pi a b iha ihb =>
      simp only [liftBy]
      congr 1
      · exact iha cutoff localDepth hcut
      · simpa [Nat.add_assoc] using ihb cutoff (localDepth + 1) hcut
  | letE a v b iha ihv ihb =>
      simp only [liftBy]
      congr 1
      · exact iha cutoff localDepth hcut
      · exact ihv cutoff localDepth hcut
      · simpa [Nat.add_assoc] using ihb cutoff (localDepth + 1) hcut
  | sigma a b iha ihb =>
      simp only [liftBy]
      congr 1
      · exact iha cutoff localDepth hcut
      · simpa [Nat.add_assoc] using ihb cutoff (localDepth + 1) hcut
  | natTy | zero | natLit _ | empty | unit | star => rfl
  | succ n ih => simp [liftBy, ih, hcut]
  | natRec m z s n ihm ihz ihs ihn =>
      simp [liftBy, ihm, ihz, ihs, ihn, hcut]
  | eq a x y iha ihx ihy => simp [liftBy, iha, ihx, ihy, hcut]
  | refl a x iha ihx => simp [liftBy, iha, ihx, hcut]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp [liftBy, iha, ihl, ihm, ihh, ihx, ihe, hcut]
  | emptyRec m h ihm ihh => simp [liftBy, ihm, ihh, hcut]
  | unitRec m h u ihm ihh ihu => simp [liftBy, ihm, ihh, ihu, hcut]
  | pair s a b ihs iha ihb => simp [liftBy, ihs, iha, ihb, hcut]
  | fst p ih => simp [liftBy, ih, hcut]
  | snd p ih => simp [liftBy, ih, hcut]
  | sum a b iha ihb => simp [liftBy, iha, ihb, hcut]
  | inl s a ihs iha => simp [liftBy, ihs, iha, hcut]
  | inr s b ihs ihb => simp [liftBy, ihs, ihb, hcut]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp [liftBy, ihm, ihl, ihr, ihs, hcut]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp [liftBy, ihs, ihm, ihc, ihp, hcut]

theorem substAt_liftBy_commute (replacement : Term) (amount depth localDepth : Nat)
    (t : Term) (hcut : localDepth ≤ depth) :
    substAt replacement (depth + amount) (liftBy amount localDepth t) =
      liftBy amount localDepth (substAt replacement depth t) := by
  induction t generalizing depth localDepth with
  | var i =>
      by_cases hlocal : i < localDepth
      · have hdepth : i < depth := by omega
        have hleft : i < depth + amount := by omega
        simp [substAt, liftBy, hlocal, hdepth, hleft]
      · have hlocal' : localDepth ≤ i := Nat.le_of_not_gt hlocal
        by_cases hdepth : i < depth
        · have hshift : i + amount < depth + amount := by omega
          simp [substAt, liftBy, hlocal, hdepth, hshift]
        · by_cases heq : i = depth
          · subst i
            have hcomm := liftBy_comp_after_lift amount depth localDepth 0 replacement hcut
            simpa [substAt, liftBy, hlocal, hdepth] using hcomm.symm
          · have hgt : depth < i := by omega
            have hpred : localDepth ≤ i - 1 := by omega
            have hpredNot : ¬ i - 1 < localDepth := by omega
            have hnotlt : ¬ i + amount < depth + amount := by omega
            have hne : i + amount ≠ depth + amount := by omega
            simp [substAt, liftBy, hlocal, hdepth, heq, hpredNot, hnotlt]
            rw [Nat.sub_add_comm (by omega : 1 ≤ i)]
  | sort l => rfl
  | const n => rfl
  | app f a ihf iha => simp [substAt, liftBy, ihf, iha, hcut]
  | lam a b iha ihb =>
      simp only [substAt, liftBy]
      congr 1
      · exact iha depth localDepth hcut
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ihb (depth + 1) (localDepth + 1) (by omega)
  | pi a b iha ihb =>
      simp only [substAt, liftBy]
      congr 1
      · exact iha depth localDepth hcut
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ihb (depth + 1) (localDepth + 1) (by omega)
  | letE a v b iha ihv ihb =>
      simp only [substAt, liftBy]
      congr 1
      · exact iha depth localDepth hcut
      · exact ihv depth localDepth hcut
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ihb (depth + 1) (localDepth + 1) (by omega)
  | sigma a b iha ihb =>
      simp only [substAt, liftBy]
      congr 1
      · exact iha depth localDepth hcut
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ihb (depth + 1) (localDepth + 1) (by omega)
  | natTy | zero | natLit _ | empty | unit | star => rfl
  | succ n ih => simp [substAt, liftBy, ih, hcut]
  | natRec m z s n ihm ihz ihs ihn =>
      simp [substAt, liftBy, ihm, ihz, ihs, ihn, hcut]
  | eq a x y iha ihx ihy => simp [substAt, liftBy, iha, ihx, ihy, hcut]
  | refl a x iha ihx => simp [substAt, liftBy, iha, ihx, hcut]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp [substAt, liftBy, iha, ihl, ihm, ihh, ihx, ihe, hcut]
  | emptyRec m h ihm ihh => simp [substAt, liftBy, ihm, ihh, hcut]
  | unitRec m h u ihm ihh ihu => simp [substAt, liftBy, ihm, ihh, ihu, hcut]
  | pair s a b ihs iha ihb => simp [substAt, liftBy, ihs, iha, ihb, hcut]
  | fst p ih => simp [substAt, liftBy, ih, hcut]
  | snd p ih => simp [substAt, liftBy, ih, hcut]
  | sum a b iha ihb => simp [substAt, liftBy, iha, ihb, hcut]
  | inl s a ihs iha => simp [substAt, liftBy, ihs, iha, hcut]
  | inr s b ihs ihb => simp [substAt, liftBy, ihs, ihb, hcut]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp [substAt, liftBy, ihm, ihl, ihr, ihs, hcut]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp [substAt, liftBy, ihs, ihm, ihc, ihp, hcut]

theorem substAt_liftBy_above (replacement : Term) (amount depth localDepth : Nat)
    (t : Term) (hlower : localDepth ≤ depth) (hupper : depth < amount + localDepth) :
    substAt replacement depth (liftBy amount localDepth t) =
      liftBy (amount - 1) localDepth t := by
  induction t generalizing depth localDepth with
  | var i =>
      by_cases hlocal : i < localDepth
      · have hdepth : i < depth := by omega
        simp [substAt, liftBy, hlocal, hdepth]
      · have hlocal' : localDepth ≤ i := Nat.le_of_not_gt hlocal
        have htarget : depth < i + amount := by omega
        have hne : i + amount ≠ depth := by omega
        have hpos : 1 ≤ amount := by omega
        have hnotlt : ¬ i + amount < depth := by omega
        simp [substAt, liftBy, hlocal, hnotlt, hne]
        rw [Nat.add_sub_assoc hpos]
  | sort l => rfl
  | const n => rfl
  | app f a ihf iha =>
      simp [substAt, liftBy, ihf depth localDepth hlower hupper,
        iha depth localDepth hlower hupper]
  | lam a b iha ihb =>
      simp only [substAt, liftBy]
      congr 1
      · exact iha depth localDepth hlower hupper
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ihb (depth + 1) (localDepth + 1) (by omega) (by omega)
  | pi a b iha ihb =>
      simp only [substAt, liftBy]
      congr 1
      · exact iha depth localDepth hlower hupper
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ihb (depth + 1) (localDepth + 1) (by omega) (by omega)
  | letE a v b iha ihv ihb =>
      simp only [substAt, liftBy]
      congr 1
      · exact iha depth localDepth hlower hupper
      · exact ihv depth localDepth hlower hupper
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ihb (depth + 1) (localDepth + 1) (by omega) (by omega)
  | sigma a b iha ihb =>
      simp only [substAt, liftBy]
      congr 1
      · exact iha depth localDepth hlower hupper
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ihb (depth + 1) (localDepth + 1) (by omega) (by omega)
  | natTy | zero | natLit _ | empty | unit | star => rfl
  | succ n ih => simp [substAt, liftBy, ih depth localDepth hlower hupper]
  | natRec m z s n ihm ihz ihs ihn =>
      simp [substAt, liftBy, ihm depth localDepth hlower hupper,
        ihz depth localDepth hlower hupper, ihs depth localDepth hlower hupper,
        ihn depth localDepth hlower hupper]
  | eq a x y iha ihx ihy =>
      simp [substAt, liftBy, iha depth localDepth hlower hupper,
        ihx depth localDepth hlower hupper, ihy depth localDepth hlower hupper]
  | refl a x iha ihx =>
      simp [substAt, liftBy, iha depth localDepth hlower hupper,
        ihx depth localDepth hlower hupper]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp [substAt, liftBy, iha depth localDepth hlower hupper,
        ihl depth localDepth hlower hupper, ihm depth localDepth hlower hupper,
        ihh depth localDepth hlower hupper, ihx depth localDepth hlower hupper,
        ihe depth localDepth hlower hupper]
  | emptyRec m h ihm ihh =>
      simp [substAt, liftBy, ihm depth localDepth hlower hupper,
        ihh depth localDepth hlower hupper]
  | unitRec m h u ihm ihh ihu =>
      simp [substAt, liftBy, ihm depth localDepth hlower hupper,
        ihh depth localDepth hlower hupper, ihu depth localDepth hlower hupper]
  | pair s a b ihs iha ihb =>
      simp [substAt, liftBy, ihs depth localDepth hlower hupper,
        iha depth localDepth hlower hupper, ihb depth localDepth hlower hupper]
  | fst p ih => simp [substAt, liftBy, ih depth localDepth hlower hupper]
  | snd p ih => simp [substAt, liftBy, ih depth localDepth hlower hupper]
  | sum a b iha ihb =>
      simp [substAt, liftBy, iha depth localDepth hlower hupper,
        ihb depth localDepth hlower hupper]
  | inl s a ihs iha =>
      simp [substAt, liftBy, ihs depth localDepth hlower hupper,
        iha depth localDepth hlower hupper]
  | inr s b ihs ihb =>
      simp [substAt, liftBy, ihs depth localDepth hlower hupper,
        ihb depth localDepth hlower hupper]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp [substAt, liftBy, ihm depth localDepth hlower hupper,
        ihl depth localDepth hlower hupper, ihr depth localDepth hlower hupper,
        ihs depth localDepth hlower hupper]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp [substAt, liftBy, ihs depth localDepth hlower hupper,
        ihm depth localDepth hlower hupper, ihc depth localDepth hlower hupper,
        ihp depth localDepth hlower hupper]

theorem substAt_substAt_fusion (outer inner : Term) (cutoff depth : Nat) (t : Term) :
    substAt outer (cutoff + depth) (substAt inner depth t) =
      substAt (substAt outer cutoff inner) depth
        (substAt outer (cutoff + depth + 1) t) := by
  induction t generalizing cutoff depth with
  | var i =>
      by_cases hlt : i < depth
      · have h1 : i < cutoff + depth := by omega
        have h2 : i < cutoff + depth + 1 := by omega
        simp [substAt, hlt, h1, h2]
      · by_cases heq : i = depth
        · subst i
          have hcomm := substAt_liftBy_commute outer depth cutoff 0 inner (Nat.zero_le _)
          have htarget : depth < cutoff + depth + 1 := by omega
          simpa [substAt, htarget] using hcomm
        · have hgt : depth < i := by omega
          by_cases hbefore : i < cutoff + depth + 1
          · have hleft : i - 1 < cutoff + depth := by omega
            simp [substAt, hlt, heq, hbefore, hleft]
          · by_cases hat : i = cutoff + depth + 1
            · subst i
              have hlift := substAt_liftBy_above (substAt outer cutoff inner)
                (cutoff + depth + 1) depth 0 outer (by omega) (by omega)
              have htarget : depth < cutoff + depth + 1 := by omega
              have hlift' : substAt (substAt outer cutoff inner) depth
                    (liftBy (cutoff + depth + 1) 0 outer) =
                  liftBy (cutoff + depth) 0 outer := by simpa using hlift
              simp [substAt, hlt, heq, hlift']
            · have hafter : cutoff + depth + 1 < i := by omega
              have hleft : cutoff + depth < i - 1 := by omega
              have hright : depth < i - 1 := by omega
              have hleft' : ¬ i - 1 < cutoff + depth := by omega
              have hne : i ≠ cutoff + depth + 1 := by omega
              simp [substAt, hlt, heq, hbefore, hleft', hne,
                Nat.ne_of_gt hleft, Nat.ne_of_gt hright] <;> omega
  | sort l => rfl
  | const n => rfl
  | app f a ihf iha => simp [substAt, ihf, iha]
  | lam a b iha ihb =>
      simp only [substAt]
      congr 1
      · exact iha cutoff depth
      · simpa [Nat.add_assoc] using ihb cutoff (depth + 1)
  | pi a b iha ihb =>
      simp only [substAt]
      congr 1
      · exact iha cutoff depth
      · simpa [Nat.add_assoc] using ihb cutoff (depth + 1)
  | letE a v b iha ihv ihb =>
      simp only [substAt]
      congr 1
      · exact iha cutoff depth
      · exact ihv cutoff depth
      · simpa [Nat.add_assoc] using ihb cutoff (depth + 1)
  | sigma a b iha ihb =>
      simp only [substAt]
      congr 1
      · exact iha cutoff depth
      · simpa [Nat.add_assoc] using ihb cutoff (depth + 1)
  | natTy | zero | natLit _ | empty | unit | star => rfl
  | succ n ih => simp [substAt, ih]
  | natRec m z s n ihm ihz ihs ihn => simp [substAt, ihm, ihz, ihs, ihn]
  | eq a x y iha ihx ihy => simp [substAt, iha, ihx, ihy]
  | refl a x iha ihx => simp [substAt, iha, ihx]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp [substAt, iha, ihl, ihm, ihh, ihx, ihe]
  | emptyRec m h ihm ihh => simp [substAt, ihm, ihh]
  | unitRec m h u ihm ihh ihu => simp [substAt, ihm, ihh, ihu]
  | pair s a b ihs iha ihb => simp [substAt, ihs, iha, ihb]
  | fst p ih => simp [substAt, ih]
  | snd p ih => simp [substAt, ih]
  | sum a b iha ihb => simp [substAt, iha, ihb]
  | inl s a ihs iha => simp [substAt, ihs, iha]
  | inr s b ihs ihb => simp [substAt, ihs, ihb]
  | sumRec m l r s ihm ihl ihr ihs => simp [substAt, ihm, ihl, ihr, ihs]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp [substAt, ihs, ihm, ihc, ihp]

theorem liftBy_substAt (amount cutoff depth : Nat) (replacement t : Term) :
    liftBy amount (cutoff + depth) (substAt replacement depth t) =
      substAt (liftBy amount cutoff replacement) depth
        (liftBy amount (cutoff + depth + 1) t) := by
  induction t generalizing cutoff depth with
  | var i =>
      by_cases hlt : i < depth
      · have hleft : i < cutoff + depth := by omega
        have hright : i < cutoff + depth + 1 := by omega
        simp [substAt, liftBy, hlt, hleft, hright]
      · by_cases heq : i = depth
        · subst i
          have hcomm := liftBy_commute depth amount 0 cutoff replacement (Nat.zero_le _)
          have hright : depth < cutoff + depth + 1 := by omega
          simp [substAt, liftBy, hlt, hright, hcomm.symm]
        · have hgt : depth < i := by omega
          by_cases hboundary : i < cutoff + depth + 1
          · have hleft : i - 1 < cutoff + depth := by omega
            simp [substAt, liftBy, hlt, heq, hboundary, hleft]
          · have hleft : ¬ i - 1 < cutoff + depth := by omega
            simp [substAt, liftBy, hlt, heq, hboundary, hleft]
            have hi : 1 ≤ i := by omega
            have hnot : ¬ i + amount < depth := by omega
            have hne : i + amount ≠ depth := by omega
            simp [hnot, hne]
            rw [Nat.sub_add_comm hi]
  | sort l => rfl
  | const n => rfl
  | app f a ihf iha => simp [liftBy, substAt, ihf, iha, Nat.add_assoc]
  | lam a b iha ihb =>
      simp only [liftBy, substAt]
      congr 1
      · exact iha cutoff depth
      · simpa [Nat.add_assoc] using ihb cutoff (depth + 1)
  | pi a b iha ihb =>
      simp only [liftBy, substAt]
      congr 1
      · exact iha cutoff depth
      · simpa [Nat.add_assoc] using ihb cutoff (depth + 1)
  | letE a v b iha ihv ihb =>
      simp only [liftBy, substAt]
      congr 1
      · exact iha cutoff depth
      · exact ihv cutoff depth
      · simpa [Nat.add_assoc] using ihb cutoff (depth + 1)
  | sigma a b iha ihb =>
      simp only [liftBy, substAt]
      congr 1
      · exact iha cutoff depth
      · simpa [Nat.add_assoc] using ihb cutoff (depth + 1)
  | natTy | zero | natLit _ | empty | unit | star => rfl
  | succ n ih => simp [liftBy, substAt, ih, Nat.add_assoc]
  | natRec m z s n ihm ihz ihs ihn =>
      simp [liftBy, substAt, ihm, ihz, ihs, ihn, Nat.add_assoc]
  | eq a x y iha ihx ihy => simp [liftBy, substAt, iha, ihx, ihy, Nat.add_assoc]
  | refl a x iha ihx => simp [liftBy, substAt, iha, ihx, Nat.add_assoc]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp [liftBy, substAt, iha, ihl, ihm, ihh, ihx, ihe, Nat.add_assoc]
  | emptyRec m h ihm ihh => simp [liftBy, substAt, ihm, ihh, Nat.add_assoc]
  | unitRec m h u ihm ihh ihu => simp [liftBy, substAt, ihm, ihh, ihu, Nat.add_assoc]
  | pair s a b ihs iha ihb => simp [liftBy, substAt, ihs, iha, ihb, Nat.add_assoc]
  | fst p ih => simp [liftBy, substAt, ih, Nat.add_assoc]
  | snd p ih => simp [liftBy, substAt, ih, Nat.add_assoc]
  | sum a b iha ihb => simp [liftBy, substAt, iha, ihb, Nat.add_assoc]
  | inl s a ihs iha => simp [liftBy, substAt, ihs, iha, Nat.add_assoc]
  | inr s b ihs ihb => simp [liftBy, substAt, ihs, ihb, Nat.add_assoc]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp [liftBy, substAt, ihm, ihl, ihr, ihs, Nat.add_assoc]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp [liftBy, substAt, ihs, ihm, ihc, ihp, Nat.add_assoc]

theorem liftBy_substTop (amount cutoff : Nat) (replacement body : Term) :
    liftBy amount cutoff (substTop replacement body) =
      substTop (liftBy amount cutoff replacement)
        (liftBy amount (cutoff + 1) body) := by
  simpa [substTop] using liftBy_substAt amount cutoff 0 replacement body

theorem substTop_liftBy_succ (replacement : Term) (amount : Nat) (t : Term) :
    substTop replacement (liftBy (amount + 1) 0 t) = liftBy amount 0 t := by
  rw [← liftBy_comp 1 amount 0 t]
  simpa [substTop] using
    (substAt_liftBy_one_cancel replacement 0 (liftBy amount 0 t))


theorem liftBy_preserves_scoped (amount contextDepth cutoff : Nat) (t : Term)
    (h : Scoped (contextDepth + cutoff) t) :
    Scoped (contextDepth + amount + cutoff) (liftBy amount cutoff t) := by
  induction t generalizing contextDepth cutoff with
  | sort l => trivial
  | var i =>
      simp only [Scoped] at h
      by_cases hi : i < cutoff
      · simp [liftBy, hi, Scoped]
        omega
      · simp [liftBy, hi, Scoped]
        omega
  | const n => trivial
  | app f a ihf iha =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨ihf contextDepth cutoff h.1, iha contextDepth cutoff h.2⟩
  | lam a b iha ihb =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨iha contextDepth cutoff h.1, ihb contextDepth (cutoff + 1) h.2⟩
  | pi a b iha ihb =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨iha contextDepth cutoff h.1, ihb contextDepth (cutoff + 1) h.2⟩
  | letE a v b iha ihv ihb =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨iha contextDepth cutoff h.1, ihv contextDepth cutoff h.2.1,
        ihb contextDepth (cutoff + 1) h.2.2⟩
  | sigma a b iha ihb =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨iha contextDepth cutoff h.1, ihb contextDepth (cutoff + 1) h.2⟩
  | natTy | zero | natLit _ => trivial
  | succ n ih => simpa [Scoped, liftBy] using ih contextDepth cutoff h
  | natRec m z s n ihm ihz ihs ihn =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨ihm contextDepth cutoff h.1, ihz contextDepth cutoff h.2.1,
        ihs contextDepth cutoff h.2.2.1, ihn contextDepth cutoff h.2.2.2⟩
  | eq a x y iha ihx ihy =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨iha contextDepth cutoff h.1, ihx contextDepth cutoff h.2.1,
        ihy contextDepth cutoff h.2.2⟩
  | refl a x iha ihx =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨iha contextDepth cutoff h.1, ihx contextDepth cutoff h.2⟩
  | eqRec a l m harg x e iha ihl ihm ihh ihx ihe =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨iha contextDepth cutoff h.1, ihl contextDepth cutoff h.2.1,
        ihm contextDepth cutoff h.2.2.1, ihh contextDepth cutoff h.2.2.2.1,
        ihx contextDepth cutoff h.2.2.2.2.1, ihe contextDepth cutoff h.2.2.2.2.2⟩
  | empty => trivial
  | emptyRec m harg ihm ihh =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨ihm contextDepth cutoff h.1, ihh contextDepth cutoff h.2⟩
  | unit | star => trivial
  | unitRec m harg u ihm ihh ihu =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨ihm contextDepth cutoff h.1, ihh contextDepth cutoff h.2.1,
        ihu contextDepth cutoff h.2.2⟩
  | pair s a b ihs iha ihb =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨ihs contextDepth cutoff h.1, iha contextDepth cutoff h.2.1,
        ihb contextDepth cutoff h.2.2⟩
  | fst p ih | snd p ih =>
      simp only [Scoped, liftBy] at h ⊢
      exact ih contextDepth cutoff h
  | sum a b iha ihb =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨iha contextDepth cutoff h.1, ihb contextDepth cutoff h.2⟩
  | inl s a ihs iha | inr s a ihs iha =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨ihs contextDepth cutoff h.1, iha contextDepth cutoff h.2⟩
  | sumRec m l r s ihm ihl ihr ihs =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨ihm contextDepth cutoff h.1, ihl contextDepth cutoff h.2.1,
        ihr contextDepth cutoff h.2.2.1, ihs contextDepth cutoff h.2.2.2⟩

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp only [Scoped, liftBy] at h ⊢
      exact ⟨ihs contextDepth cutoff h.1, ihm contextDepth cutoff h.2.1,
        ihc contextDepth cutoff h.2.2.1, ihp contextDepth cutoff h.2.2.2⟩

theorem liftBy_one_after_lift_scoped (amount cutoff contextDepth localDepth : Nat) (t : Term)
    (hcut : cutoff ≤ amount) (hscope : Scoped (contextDepth + localDepth) t) :
    liftBy 1 (cutoff + localDepth) (liftBy amount localDepth t) =
      liftBy (amount + 1) localDepth t := by
  induction t generalizing amount cutoff contextDepth localDepth with
  | sort l => rfl
  | var i =>
      simp only [Scoped] at hscope
      by_cases hi : i < localDepth
      · have hsmall' : i < cutoff + localDepth := by omega
        simp [liftBy, hi, hsmall']
      · have hi' : localDepth ≤ i := Nat.le_of_not_gt hi
        have hshift : ¬ i + amount < cutoff + localDepth := by omega
        simp [liftBy, hi, hshift, Nat.add_assoc]
  | const n => rfl
  | app f a ihf iha =>
      simp only [Scoped] at hscope
      simp [liftBy, ihf amount cutoff contextDepth localDepth hcut hscope.1,
        iha amount cutoff contextDepth localDepth hcut hscope.2]
  | lam a b iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha amount cutoff contextDepth localDepth hcut hscope.1,
        ihb amount cutoff contextDepth (localDepth + 1) hcut hscope.2,
        Nat.add_assoc]
  | pi a b iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha amount cutoff contextDepth localDepth hcut hscope.1,
        ihb amount cutoff contextDepth (localDepth + 1) hcut hscope.2,
        Nat.add_assoc]
  | letE a v b iha ihv ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha amount cutoff contextDepth localDepth hcut hscope.1,
        ihv amount cutoff contextDepth localDepth hcut hscope.2.1,
        ihb amount cutoff contextDepth (localDepth + 1) hcut hscope.2.2,
        Nat.add_assoc]
  | sigma a b iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha amount cutoff contextDepth localDepth hcut hscope.1,
        ihb amount cutoff contextDepth (localDepth + 1) hcut hscope.2,
        Nat.add_assoc]
  | natTy | zero | natLit _ => rfl
  | succ n ih => simpa [Scoped, liftBy] using ih amount cutoff contextDepth localDepth hcut hscope
  | natRec m z s n ihm ihz ihs ihn =>
      simp only [Scoped] at hscope
      simp [liftBy, ihm amount cutoff contextDepth localDepth hcut hscope.1,
        ihz amount cutoff contextDepth localDepth hcut hscope.2.1,
        ihs amount cutoff contextDepth localDepth hcut hscope.2.2.1,
        ihn amount cutoff contextDepth localDepth hcut hscope.2.2.2]
  | eq a x y iha ihx ihy =>
      simp only [Scoped] at hscope
      simp [liftBy, iha amount cutoff contextDepth localDepth hcut hscope.1,
        ihx amount cutoff contextDepth localDepth hcut hscope.2.1,
        ihy amount cutoff contextDepth localDepth hcut hscope.2.2]
  | refl a x iha ihx =>
      simp only [Scoped] at hscope
      simp [liftBy, iha amount cutoff contextDepth localDepth hcut hscope.1,
        ihx amount cutoff contextDepth localDepth hcut hscope.2]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp only [Scoped] at hscope
      simp [liftBy, iha amount cutoff contextDepth localDepth hcut hscope.1,
        ihl amount cutoff contextDepth localDepth hcut hscope.2.1,
        ihm amount cutoff contextDepth localDepth hcut hscope.2.2.1,
        ihh amount cutoff contextDepth localDepth hcut hscope.2.2.2.1,
        ihx amount cutoff contextDepth localDepth hcut hscope.2.2.2.2.1,
        ihe amount cutoff contextDepth localDepth hcut hscope.2.2.2.2.2]
  | empty => rfl
  | emptyRec m h ihm ihh =>
      simp only [Scoped] at hscope
      simp [liftBy, ihm amount cutoff contextDepth localDepth hcut hscope.1,
        ihh amount cutoff contextDepth localDepth hcut hscope.2]
  | unit | star => rfl
  | unitRec m h u ihm ihh ihu =>
      simp only [Scoped] at hscope
      simp [liftBy, ihm amount cutoff contextDepth localDepth hcut hscope.1,
        ihh amount cutoff contextDepth localDepth hcut hscope.2.1,
        ihu amount cutoff contextDepth localDepth hcut hscope.2.2]
  | pair s a b ihs iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, ihs amount cutoff contextDepth localDepth hcut hscope.1,
        iha amount cutoff contextDepth localDepth hcut hscope.2.1,
        ihb amount cutoff contextDepth localDepth hcut hscope.2.2]
  | fst p ih | snd p ih =>
      simpa [Scoped, liftBy] using ih amount cutoff contextDepth localDepth hcut hscope
  | sum a b iha ihb =>
      simp only [Scoped] at hscope
      simp [liftBy, iha amount cutoff contextDepth localDepth hcut hscope.1,
        ihb amount cutoff contextDepth localDepth hcut hscope.2]
  | inl s a ihs iha | inr s a ihs iha =>
      simp only [Scoped] at hscope
      simp [liftBy, ihs amount cutoff contextDepth localDepth hcut hscope.1,
        iha amount cutoff contextDepth localDepth hcut hscope.2]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp only [Scoped] at hscope
      simp [liftBy, ihm amount cutoff contextDepth localDepth hcut hscope.1,
        ihl amount cutoff contextDepth localDepth hcut hscope.2.1,
        ihr amount cutoff contextDepth localDepth hcut hscope.2.2.1,
        ihs amount cutoff contextDepth localDepth hcut hscope.2.2.2]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp only [Scoped] at hscope
      simp [liftBy, ihs amount cutoff contextDepth localDepth hcut hscope.1,
        ihm amount cutoff contextDepth localDepth hcut hscope.2.1,
        ihc amount cutoff contextDepth localDepth hcut hscope.2.2.1,
        ihp amount cutoff contextDepth localDepth hcut hscope.2.2.2]

theorem substAt_eq_of_scoped (replacement : Term) (contextDepth depth : Nat)
    (body : Term) (hscope : Scoped contextDepth body) (hdepth : contextDepth ≤ depth) :
    substAt replacement depth body = body := by
  induction body generalizing contextDepth depth with
  | sort _ | const _ | natTy | zero | natLit _ | empty | unit | star => rfl
  | var i =>
      simp only [Scoped] at hscope
      have hlt : i < depth := Nat.lt_of_lt_of_le hscope hdepth
      simp [substAt, hlt]
  | app f a ihf iha =>
      simp only [Scoped] at hscope
      simp [substAt, ihf contextDepth depth hscope.1 hdepth,
        iha contextDepth depth hscope.2 hdepth]
  | lam a b iha ihb | pi a b iha ihb =>
      simp only [Scoped] at hscope
      have hbody : contextDepth + 1 ≤ depth + 1 := Nat.add_le_add_right hdepth 1
      simp [substAt, iha contextDepth depth hscope.1 hdepth,
        ihb (contextDepth + 1) (depth + 1) hscope.2 hbody]
  | letE a v b iha ihv ihb =>
      simp only [Scoped] at hscope
      have hbody : contextDepth + 1 ≤ depth + 1 := Nat.add_le_add_right hdepth 1
      simp [substAt, iha contextDepth depth hscope.1 hdepth,
        ihv contextDepth depth hscope.2.1 hdepth,
        ihb (contextDepth + 1) (depth + 1) hscope.2.2 hbody]
  | sigma a b iha ihb =>
      simp only [Scoped] at hscope
      have hbody : contextDepth + 1 ≤ depth + 1 := Nat.add_le_add_right hdepth 1
      simp [substAt, iha contextDepth depth hscope.1 hdepth,
        ihb (contextDepth + 1) (depth + 1) hscope.2 hbody]
  | succ n ih =>
      simp only [Scoped] at hscope
      simp [substAt, ih contextDepth depth hscope hdepth]
  | natRec m z s n ihm ihz ihs ihn =>
      simp only [Scoped] at hscope
      simp [substAt, ihm contextDepth depth hscope.1 hdepth,
        ihz contextDepth depth hscope.2.1 hdepth,
        ihs contextDepth depth hscope.2.2.1 hdepth,
        ihn contextDepth depth hscope.2.2.2 hdepth]
  | eq a x y iha ihx ihy =>
      simp only [Scoped] at hscope
      simp [substAt, iha contextDepth depth hscope.1 hdepth,
        ihx contextDepth depth hscope.2.1 hdepth,
        ihy contextDepth depth hscope.2.2 hdepth]
  | refl a x iha ihx =>
      simp only [Scoped] at hscope
      simp [substAt, iha contextDepth depth hscope.1 hdepth,
        ihx contextDepth depth hscope.2 hdepth]
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp only [Scoped] at hscope
      simp [substAt, iha contextDepth depth hscope.1 hdepth,
        ihl contextDepth depth hscope.2.1 hdepth,
        ihm contextDepth depth hscope.2.2.1 hdepth,
        ihh contextDepth depth hscope.2.2.2.1 hdepth,
        ihx contextDepth depth hscope.2.2.2.2.1 hdepth,
        ihe contextDepth depth hscope.2.2.2.2.2 hdepth]
  | emptyRec m h ihm ihh =>
      simp only [Scoped] at hscope
      simp [substAt, ihm contextDepth depth hscope.1 hdepth,
        ihh contextDepth depth hscope.2 hdepth]
  | unitRec m h u ihm ihh ihu =>
      simp only [Scoped] at hscope
      simp [substAt, ihm contextDepth depth hscope.1 hdepth,
        ihh contextDepth depth hscope.2.1 hdepth,
        ihu contextDepth depth hscope.2.2 hdepth]
  | pair s a b ihs iha ihb =>
      simp only [Scoped] at hscope
      simp [substAt, ihs contextDepth depth hscope.1 hdepth,
        iha contextDepth depth hscope.2.1 hdepth,
        ihb contextDepth depth hscope.2.2 hdepth]
  | fst p ih | snd p ih =>
      simp only [Scoped] at hscope
      simp [substAt, ih contextDepth depth hscope hdepth]
  | sum a b iha ihb =>
      simp only [Scoped] at hscope
      simp [substAt, iha contextDepth depth hscope.1 hdepth,
        ihb contextDepth depth hscope.2 hdepth]
  | inl s a ihs iha | inr s a ihs iha =>
      simp only [Scoped] at hscope
      simp [substAt, ihs contextDepth depth hscope.1 hdepth,
        iha contextDepth depth hscope.2 hdepth]
  | sumRec m l r s ihm ihl ihr ihs =>
      simp only [Scoped] at hscope
      simp [substAt, ihm contextDepth depth hscope.1 hdepth,
        ihl contextDepth depth hscope.2.1 hdepth,
        ihr contextDepth depth hscope.2.2.1 hdepth,
        ihs contextDepth depth hscope.2.2.2 hdepth]

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp only [Scoped] at hscope
      simp [substAt, ihs contextDepth depth hscope.1 hdepth,
        ihm contextDepth depth hscope.2.1 hdepth,
        ihc contextDepth depth hscope.2.2.1 hdepth,
        ihp contextDepth depth hscope.2.2.2 hdepth]

theorem substAt_preserves_scoped (contextDepth depth : Nat) (replacement body : Term)
    (hr : Scoped contextDepth replacement)
    (hb : Scoped (contextDepth + depth + 1) body) :
    Scoped (contextDepth + depth) (substAt replacement depth body) := by
  induction body generalizing contextDepth depth with
  | sort l => trivial
  | var i =>
      simp only [Scoped] at hb ⊢
      simp only [substAt]
      by_cases hlt : i < depth
      · simp [hlt]
        exact Nat.lt_of_lt_of_le hlt (Nat.le_add_left depth contextDepth)
      · by_cases heq : i = depth
        · simp [heq]
          exact liftBy_preserves_scoped depth contextDepth 0 replacement hr
        · simp [hlt, heq]
          have hpos : 1 ≤ i := by omega
          change i - 1 < contextDepth + depth
          rw [Nat.sub_lt_iff_lt_add hpos]
          omega
  | const n => trivial
  | app f a ihf iha =>
      simp only [Scoped] at hb ⊢
      exact ⟨ihf contextDepth depth hr hb.1, iha contextDepth depth hr hb.2⟩
  | lam a b iha ihb =>
      simp only [Scoped] at hb ⊢
      exact ⟨iha contextDepth depth hr hb.1,
        ihb contextDepth (depth + 1) hr (by simpa [Nat.add_assoc] using hb.2)⟩
  | pi a b iha ihb =>
      simp only [Scoped] at hb ⊢
      exact ⟨iha contextDepth depth hr hb.1,
        ihb contextDepth (depth + 1) hr (by simpa [Nat.add_assoc] using hb.2)⟩
  | letE a v b iha ihv ihb =>
      simp only [Scoped] at hb ⊢
      exact ⟨iha contextDepth depth hr hb.1,
        ihv contextDepth depth hr hb.2.1,
        ihb contextDepth (depth + 1) hr (by simpa [Nat.add_assoc] using hb.2.2)⟩
  | sigma a b iha ihb =>
      simp only [Scoped] at hb ⊢
      exact ⟨iha contextDepth depth hr hb.1,
        ihb contextDepth (depth + 1) hr (by simpa [Nat.add_assoc] using hb.2)⟩
  | natTy | zero | natLit _ => trivial
  | succ n ih =>
      simp only [Scoped] at hb ⊢
      exact ih contextDepth depth hr hb
  | natRec m z s n ihm ihz ihs ihn =>
      simp only [Scoped] at hb ⊢
      exact ⟨ihm contextDepth depth hr hb.1, ihz contextDepth depth hr hb.2.1,
        ihs contextDepth depth hr hb.2.2.1, ihn contextDepth depth hr hb.2.2.2⟩
  | eq a x y iha ihx ihy =>
      simp only [Scoped] at hb ⊢
      exact ⟨iha contextDepth depth hr hb.1,
        ihx contextDepth depth hr hb.2.1, ihy contextDepth depth hr hb.2.2⟩
  | refl a x iha ihx =>
      simp only [Scoped] at hb ⊢
      exact ⟨iha contextDepth depth hr hb.1, ihx contextDepth depth hr hb.2⟩
  | eqRec a l m h x e iha ihl ihm ihh ihx ihe =>
      simp only [Scoped] at hb ⊢
      exact ⟨iha contextDepth depth hr hb.1, ihl contextDepth depth hr hb.2.1,
        ihm contextDepth depth hr hb.2.2.1, ihh contextDepth depth hr hb.2.2.2.1,
        ihx contextDepth depth hr hb.2.2.2.2.1, ihe contextDepth depth hr hb.2.2.2.2.2⟩
  | empty => trivial
  | emptyRec m h ihm ihh =>
      simp only [Scoped] at hb ⊢
      exact ⟨ihm contextDepth depth hr hb.1, ihh contextDepth depth hr hb.2⟩
  | unit | star => trivial
  | unitRec m h u ihm ihh ihu =>
      simp only [Scoped] at hb ⊢
      exact ⟨ihm contextDepth depth hr hb.1, ihh contextDepth depth hr hb.2.1,
        ihu contextDepth depth hr hb.2.2⟩
  | pair s a b ihs iha ihb =>
      simp only [Scoped] at hb ⊢
      exact ⟨ihs contextDepth depth hr hb.1, iha contextDepth depth hr hb.2.1,
        ihb contextDepth depth hr hb.2.2⟩
  | fst p ih | snd p ih =>
      simp only [Scoped] at hb ⊢
      exact ih contextDepth depth hr hb
  | sum a b iha ihb =>
      simp only [Scoped] at hb ⊢
      exact ⟨iha contextDepth depth hr hb.1, ihb contextDepth depth hr hb.2⟩
  | inl s a ihs iha | inr s a ihs iha =>
      simp only [Scoped] at hb ⊢
      exact ⟨ihs contextDepth depth hr hb.1, iha contextDepth depth hr hb.2⟩
  | sumRec m l r s ihm ihl ihr ihs =>
      simp only [Scoped] at hb ⊢
      exact ⟨ihm contextDepth depth hr hb.1, ihl contextDepth depth hr hb.2.1,
        ihr contextDepth depth hr hb.2.2.1, ihs contextDepth depth hr hb.2.2.2⟩

  | sigmaRec s m c p ihs ihm ihc ihp =>
      simp only [Scoped] at hb ⊢
      exact ⟨ihs contextDepth depth hr hb.1, ihm contextDepth depth hr hb.2.1,
        ihc contextDepth depth hr hb.2.2.1, ihp contextDepth depth hr hb.2.2.2⟩

theorem substTop_preserves_scoped (contextDepth : Nat) (replacement body : Term)
    (hr : Scoped contextDepth replacement) (hb : Scoped (contextDepth + 1) body) :
    Scoped contextDepth (substTop replacement body) := by
  simpa [substTop] using substAt_preserves_scoped contextDepth 0 replacement body hr hb

end MiniKernel
