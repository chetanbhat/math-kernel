import MiniKernel.Scope
import MiniKernel.Sum

/-!
A formal bridge for the executable term representation and its de Bruijn
operations. `RustTerm` retains binder-name hints and uses natural numbers for
machine-index fields; `erase` forgets hints and embeds those numbers into
Lean's unbounded `Nat`. Bounds and error behavior for fixed-width arithmetic
are handled separately from these mathematical operation equations.
-/

namespace MiniKernel.PortCorrespondence

open MiniKernel
open MiniKernel.DependentPi

inductive RustTerm where
  | sort : Nat → RustTerm
  | bound : Nat → RustTerm
  | const : String → RustTerm
  | app : RustTerm → RustTerm → RustTerm
  | lam : String → RustTerm → RustTerm → RustTerm
  | pi : String → RustTerm → RustTerm → RustTerm
  | letE : String → RustTerm → RustTerm → RustTerm → RustTerm
  | sigmaRec : RustTerm → RustTerm → RustTerm → RustTerm → RustTerm
  | natTy : RustTerm
  | zero : RustTerm
  | succ : RustTerm → RustTerm
  | natLit : Nat → RustTerm
  | natRec : RustTerm → RustTerm → RustTerm → RustTerm → RustTerm
  | eq : RustTerm → RustTerm → RustTerm → RustTerm
  | refl : RustTerm → RustTerm → RustTerm
  | eqRec : RustTerm → RustTerm → RustTerm → RustTerm → RustTerm → RustTerm → RustTerm
  | empty : RustTerm
  | emptyRec : RustTerm → RustTerm → RustTerm
  | unit : RustTerm
  | star : RustTerm
  | unitRec : RustTerm → RustTerm → RustTerm → RustTerm
  | sigma : RustTerm → RustTerm → RustTerm
  | pair : RustTerm → RustTerm → RustTerm → RustTerm
  | fst : RustTerm → RustTerm
  | snd : RustTerm → RustTerm
  | sum : RustTerm → RustTerm → RustTerm
  | inl : RustTerm → RustTerm → RustTerm
  | inr : RustTerm → RustTerm → RustTerm
  | sumRec : RustTerm → RustTerm → RustTerm → RustTerm → RustTerm
  deriving DecidableEq, Repr

/-- Erasure maps executable binder hints away and embeds machine integers in
Lean's unbounded natural-number fields. -/
def erase : RustTerm → MiniKernel.Term
  | .sort level => .sort level
  | .bound index => .var index
  | .const name => .const name
  | .app fn arg => .app (erase fn) (erase arg)
  | .lam _ domain body => .lam (erase domain) (erase body)
  | .pi _ domain codomain => .pi (erase domain) (erase codomain)
  | .letE _ ty value body => .letE (erase ty) (erase value) (erase body)
  | .sigmaRec sigmaTy motive branch target =>
      .sigmaRec (erase sigmaTy) (erase motive) (erase branch) (erase target)
  | .natTy => .natTy
  | .zero => .zero
  | .succ number => .succ (erase number)
  | .natLit number => .natLit number
  | .natRec motive base step target =>
      .natRec (erase motive) (erase base) (erase step) (erase target)
  | .eq ty left right => .eq (erase ty) (erase left) (erase right)
  | .refl ty value => .refl (erase ty) (erase value)
  | .eqRec ty left motive base target proof =>
      .eqRec (erase ty) (erase left) (erase motive) (erase base)
        (erase target) (erase proof)
  | .empty => .empty
  | .emptyRec motive proof => .emptyRec (erase motive) (erase proof)
  | .unit => .unit
  | .star => .star
  | .unitRec motive base target => .unitRec (erase motive) (erase base) (erase target)
  | .sigma domain codomain => .sigma (erase domain) (erase codomain)
  | .pair sigmaTy first second => .pair (erase sigmaTy) (erase first) (erase second)
  | .fst pair => .fst (erase pair)
  | .snd pair => .snd (erase pair)
  | .sum left right => .sum (erase left) (erase right)
  | .inl sumTy value => .inl (erase sumTy) (erase value)
  | .inr sumTy value => .inr (erase sumTy) (erase value)
  | .sumRec motive leftCase rightCase target =>
      .sumRec (erase motive) (erase leftCase) (erase rightCase) (erase target)

/-- Reify a Lean term as an executable-shaped Rust term. Binder hints are
chosen canonically; they disappear under erasure and have no semantic role. -/
def reify : MiniKernel.Term → RustTerm
  | .sort level => .sort level
  | .var index => .bound index
  | .const name => .const name
  | .app fn arg => .app (reify fn) (reify arg)
  | .lam domain body => .lam "" (reify domain) (reify body)
  | .pi domain codomain => .pi "" (reify domain) (reify codomain)
  | .letE ty value body => .letE "" (reify ty) (reify value) (reify body)
  | .sigma first second => .sigma (reify first) (reify second)
  | .sigmaRec sigmaTy motive branch target =>
      .sigmaRec (reify sigmaTy) (reify motive) (reify branch) (reify target)
  | .natTy => .natTy
  | .zero => .zero
  | .natLit number => .natLit number
  | .succ number => .succ (reify number)
  | .natRec motive base step target =>
      .natRec (reify motive) (reify base) (reify step) (reify target)
  | .eq ty left right => .eq (reify ty) (reify left) (reify right)
  | .refl ty value => .refl (reify ty) (reify value)
  | .eqRec ty left motive proof value equation =>
      .eqRec (reify ty) (reify left) (reify motive) (reify proof)
        (reify value) (reify equation)
  | .empty => .empty
  | .emptyRec motive proof => .emptyRec (reify motive) (reify proof)
  | .unit => .unit
  | .star => .star
  | .unitRec motive proof target => .unitRec (reify motive) (reify proof) (reify target)
  | .pair sigmaType first second => .pair (reify sigmaType) (reify first) (reify second)
  | .fst pair => .fst (reify pair)
  | .snd pair => .snd (reify pair)
  | .sum left right => .sum (reify left) (reify right)
  | .inl sumType value => .inl (reify sumType) (reify value)
  | .inr sumType value => .inr (reify sumType) (reify value)
  | .sumRec motive leftCase rightCase target =>
      .sumRec (reify motive) (reify leftCase) (reify rightCase) (reify target)

@[simp] theorem erase_reify (term : MiniKernel.Term) : erase (reify term) = term := by
  induction term <;> simp [reify, erase, *]

/-- Declaration shapes shared by the executable kernels. -/
inductive PortDeclaration (Term : Type) where
  | axiom : Term → PortDeclaration Term
  | defn : Term → Term → PortDeclaration Term
  deriving DecidableEq, Repr

abbrev RustDeclaration := PortDeclaration RustTerm
abbrev LeanDeclaration := PortDeclaration MiniKernel.Term
abbrev RustEnvironment := List (String × RustDeclaration)
abbrev LeanEnvironment := List (String × LeanDeclaration)

def eraseDeclaration : RustDeclaration → LeanDeclaration
  | .axiom ty => .axiom (erase ty)
  | .defn ty value => .defn (erase ty) (erase value)

def mapDeclarationTerms {α β : Type} (mapTerm : α → β) :
    PortDeclaration α → PortDeclaration β
  | .axiom ty => .axiom (mapTerm ty)
  | .defn ty value => .defn (mapTerm ty) (mapTerm value)

def mapEnvironmentTerms {α β : Type} (mapTerm : α → β)
    (environment : List (String × PortDeclaration α)) :
    List (String × PortDeclaration β) :=
  environment.map fun (name, declaration) =>
    (name, mapDeclarationTerms mapTerm declaration)

theorem mapEnvironmentTerms_comp {α β γ : Type} (outer : β → γ) (inner : α → β)
    (environment : List (String × PortDeclaration α)) :
    mapEnvironmentTerms outer (mapEnvironmentTerms inner environment) =
      mapEnvironmentTerms (outer ∘ inner) environment := by
  unfold mapEnvironmentTerms
  rw [List.map_map]
  congr 1
  funext entry
  cases entry with
  | mk name declaration => cases declaration <;> rfl

theorem mapEnvironmentTerms_id {α : Type}
    (environment : List (String × PortDeclaration α)) :
    mapEnvironmentTerms id environment = environment := by
  induction environment with
  | nil => rfl
  | cons head tail ih =>
      cases head with
      | mk name declaration =>
          change (name, mapDeclarationTerms id declaration) ::
            mapEnvironmentTerms id tail = (name, declaration) :: tail
          rw [ih]
          cases declaration <;> rfl

/-- Erase terms in an insertion-ordered environment without changing names or
declaration order. -/
def eraseEnvironment (environment : RustEnvironment) : LeanEnvironment :=
  environment.map fun (name, declaration) => (name, eraseDeclaration declaration)

theorem eraseEnvironment_eq_mapEnvironmentTerms (environment : RustEnvironment) :
    eraseEnvironment environment = mapEnvironmentTerms erase environment := by
  unfold eraseEnvironment mapEnvironmentTerms
  congr 1
  funext entry
  cases entry with
  | mk name declaration => cases declaration <;> rfl

def reifyDeclaration : LeanDeclaration → RustDeclaration
  | .axiom ty => .axiom (reify ty)
  | .defn ty value => .defn (reify ty) (reify value)

def reifyEnvironment (environment : LeanEnvironment) : RustEnvironment :=
  mapEnvironmentTerms reify environment

@[simp] theorem erase_reifyDeclaration (declaration : LeanDeclaration) :
    eraseDeclaration (reifyDeclaration declaration) = declaration := by
  cases declaration <;> simp [eraseDeclaration, reifyDeclaration]

@[simp] theorem erase_reifyEnvironment (environment : LeanEnvironment) :
    eraseEnvironment (reifyEnvironment environment) = environment := by
  rw [eraseEnvironment_eq_mapEnvironmentTerms, reifyEnvironment,
    mapEnvironmentTerms_comp]
  have hcompose : erase ∘ reify = id := by
    funext term
    exact erase_reify term
  rw [hcompose, mapEnvironmentTerms_id]

/-- Fold declarations from oldest to newest, so a later entry shadows an
earlier match just as reverse iteration does in both executable ports. -/
def lookupDeclaration {Term : Type} (environment : List (String × PortDeclaration Term))
    (key : String) : Option (PortDeclaration Term) :=
  environment.foldl
    (fun found entry => if entry.1 = key then some entry.2 else found) none

/-- The type carried by either global declaration form. -/
def declarationType {Term : Type} : PortDeclaration Term → Term
  | .axiom ty => ty
  | .defn ty _ => ty

def declarationValue {Term : Type} : PortDeclaration Term → Option Term
  | .axiom _ => none
  | .defn _ value => some value

/-- A global typing context lists newest declarations first, matching de
Bruijn lookup. Declaration types are stored in their declaration-time prefix;
`lookupType` later lifts them across newer declarations. -/
def globalTypingContext (environment : RustEnvironment) : List MiniKernel.Term :=
  environment.foldl (fun context entry => erase (declarationType entry.2) :: context) []

/-- Resolve a global name to its de Bruijn index and declaration, searching
newest-first by folding chronological declarations and incrementing older
indices whenever a newer declaration is added. -/
def lookupIndexedDeclaration (environment : RustEnvironment) (key : String) :
    Option (Nat × RustDeclaration) :=
  environment.foldl
    (fun found entry =>
      if entry.1 = key then some (0, entry.2)
      else found.map fun (index, declaration) => (index + 1, declaration)) none

/-- Replace global names by their de Bruijn indices in the declaration
environment, offsetting each global index by the number of local binders in
scope. Unknown names remain constants so validation cannot silently invent a
declaration for them. -/
def resolveGlobalNames (environment : RustEnvironment) (depth : Nat) :
    RustTerm → RustTerm
  | .sort level => .sort level
  | .bound index => .bound index
  | .const name =>
      match lookupIndexedDeclaration environment name with
      | some (index, _) => .bound (index + depth)
      | none => .const name
  | .app fn arg => .app (resolveGlobalNames environment depth fn)
      (resolveGlobalNames environment depth arg)
  | .lam name domain body => .lam name
      (resolveGlobalNames environment depth domain)
      (resolveGlobalNames environment (depth + 1) body)
  | .pi name domain codomain => .pi name
      (resolveGlobalNames environment depth domain)
      (resolveGlobalNames environment (depth + 1) codomain)
  | .letE name ty value body => .letE name
      (resolveGlobalNames environment depth ty)
      (resolveGlobalNames environment depth value)
      (resolveGlobalNames environment (depth + 1) body)
  | .natTy => .natTy
  | .zero => .zero
  | .succ number => .succ (resolveGlobalNames environment depth number)
  | .natLit number => .natLit number
  | .natRec motive base step target => .natRec
      (resolveGlobalNames environment depth motive)
      (resolveGlobalNames environment depth base)
      (resolveGlobalNames environment depth step)
      (resolveGlobalNames environment depth target)
  | .eq ty left right => .eq (resolveGlobalNames environment depth ty)
      (resolveGlobalNames environment depth left)
      (resolveGlobalNames environment depth right)
  | .refl ty value => .refl (resolveGlobalNames environment depth ty)
      (resolveGlobalNames environment depth value)
  | .eqRec ty left motive proof value equation => .eqRec
      (resolveGlobalNames environment depth ty)
      (resolveGlobalNames environment depth left)
      (resolveGlobalNames environment depth motive)
      (resolveGlobalNames environment depth proof)
      (resolveGlobalNames environment depth value)
      (resolveGlobalNames environment depth equation)
  | .empty => .empty
  | .emptyRec motive proof => .emptyRec (resolveGlobalNames environment depth motive)
      (resolveGlobalNames environment depth proof)
  | .unit => .unit
  | .star => .star
  | .unitRec motive proof target => .unitRec
      (resolveGlobalNames environment depth motive)
      (resolveGlobalNames environment depth proof)
      (resolveGlobalNames environment depth target)
  | .sigma domain codomain => .sigma
      (resolveGlobalNames environment depth domain)
      (resolveGlobalNames environment (depth + 1) codomain)
  | .sigmaRec sigmaTy motive branch target => .sigmaRec
      (resolveGlobalNames environment depth sigmaTy)
      (resolveGlobalNames environment depth motive)
      (resolveGlobalNames environment depth branch)
      (resolveGlobalNames environment depth target)
  | .pair sigmaTy first second => .pair
      (resolveGlobalNames environment depth sigmaTy)
      (resolveGlobalNames environment depth first)
      (resolveGlobalNames environment depth second)
  | .fst pair => .fst (resolveGlobalNames environment depth pair)
  | .snd pair => .snd (resolveGlobalNames environment depth pair)
  | .sum left right => .sum (resolveGlobalNames environment depth left)
      (resolveGlobalNames environment depth right)
  | .inl sumTy value => .inl (resolveGlobalNames environment depth sumTy)
      (resolveGlobalNames environment depth value)
  | .inr sumTy value => .inr (resolveGlobalNames environment depth sumTy)
      (resolveGlobalNames environment depth value)
  | .sumRec motive left right target => .sumRec
      (resolveGlobalNames environment depth motive)
      (resolveGlobalNames environment depth left)
      (resolveGlobalNames environment depth right)
      (resolveGlobalNames environment depth target)

theorem resolveGlobalNames_constant (environment : RustEnvironment)
    (depth : Nat) (name : String) :
    resolveGlobalNames environment depth (.const name) =
      match lookupIndexedDeclaration environment name with
      | some (index, _) => .bound (index + depth)
      | none => .const name := by
  rfl

theorem resolveGlobalNames_nil (depth : Nat) (term : RustTerm) :
    resolveGlobalNames [] depth term = term := by
  induction term generalizing depth <;>
    simp [resolveGlobalNames, lookupIndexedDeclaration, *]

def resolveDeclaration (environment : RustEnvironment) : RustDeclaration → RustDeclaration
  | .axiom ty => .axiom (resolveGlobalNames environment 0 ty)
  | .defn ty value => .defn
      (resolveGlobalNames environment 0 ty)
      (resolveGlobalNames environment 0 value)


theorem lookupIndexedDeclaration_declaration
    (environment : RustEnvironment) (key : String) :
    (lookupIndexedDeclaration environment key).map Prod.snd =
      lookupDeclaration environment key := by
  have foldProjection : ∀ (entries : RustEnvironment)
      (initial : Option (Nat × RustDeclaration)),
      (entries.foldl
        (fun found entry =>
          if entry.1 = key then some (0, entry.2)
          else found.map fun (index, declaration) => (index + 1, declaration)) initial).map
            Prod.snd =
        entries.foldl
          (fun found entry => if entry.1 = key then some entry.2 else found)
          (initial.map Prod.snd) := by
    intro entries
    induction entries with
    | nil => intro initial; rfl
    | cons entry entries ih =>
      intro initial
      cases entry with
      | mk name declaration =>
        by_cases hname : name = key
        · simp [List.foldl_cons, hname, ih]
        · cases hinitial : initial with
          | none => simp [List.foldl_cons, hname, ih]
          | some old =>
            cases old with
            | mk index oldDeclaration =>
              simp [List.foldl_cons, hname, ih]
  simpa [lookupIndexedDeclaration, lookupDeclaration] using
    foldProjection environment none

theorem lookupIndexedDeclaration_append_singleton
    (environment : RustEnvironment) (name key : String)
    (declaration : RustDeclaration) :
    lookupIndexedDeclaration (environment ++ [(name, declaration)]) key =
      if name = key then some (0, declaration)
      else (lookupIndexedDeclaration environment key).map
        fun (index, oldDeclaration) => (index + 1, oldDeclaration) := by
  simp [lookupIndexedDeclaration, List.foldl_append]

theorem lookupIndexedDeclaration_append_fresh_shifts_old
    (environment : RustEnvironment) (name key : String)
    (declaration : RustDeclaration) (hname : name ≠ key)
    (index : Nat) (oldDeclaration : RustDeclaration)
    (hlookup : lookupIndexedDeclaration environment key = some (index, oldDeclaration)) :
    lookupIndexedDeclaration (environment ++ [(name, declaration)]) key =
      some (index + 1, oldDeclaration) := by
  rw [lookupIndexedDeclaration_append_singleton]
  simp [hname, hlookup]

/-- Appending any list of declarations with names absent from the source
environment shifts an existing indexed declaration by the list length. -/
theorem lookupIndexedDeclaration_append_freshList_shifts
    (environment suffix : RustEnvironment) (key : String) (index : Nat)
    (declaration : RustDeclaration)
    (hfresh : ∀ entry, entry ∈ suffix → entry.1 ≠ key)
    (hlookup : lookupIndexedDeclaration environment key = some (index, declaration)) :
    lookupIndexedDeclaration (environment ++ suffix) key =
      some (index + suffix.length, declaration) := by
  induction suffix generalizing environment index with
  | nil => simpa using hlookup
  | cons entry suffix ih =>
      have hfirst := lookupIndexedDeclaration_append_fresh_shifts_old
        environment entry.1 key entry.2 (hfresh entry (by simp))
        index declaration hlookup
      have htail := ih (environment := environment ++ [entry]) (index := index + 1)
        (by
          intro next hnext
          exact hfresh next (by simp [hnext])) hfirst
      have htail' : lookupIndexedDeclaration (environment ++ entry :: suffix) key =
          some ((index + 1) + suffix.length, declaration) := by
        simpa [List.append_assoc] using htail
      rw [htail']
      congr 1
      simp [List.length_cons]
      omega

theorem lookupIndexedDeclaration_index_lt_environment_length
    (environment : RustEnvironment) (key : String) (index : Nat)
    (declaration : RustDeclaration)
    (hlookup : lookupIndexedDeclaration environment key = some (index, declaration)) :
    index < environment.length := by
  let step := fun (found : Option (Nat × RustDeclaration))
      (entry : String × RustDeclaration) =>
        if entry.1 = key then some (0, entry.2)
        else found.map fun (oldIndex, oldDeclaration) =>
          (oldIndex + 1, oldDeclaration)
  have someBound : ∀ (entries : RustEnvironment) (initialIndex : Nat)
      (initialDeclaration : RustDeclaration) (resultIndex : Nat)
      (resultDeclaration : RustDeclaration),
      entries.foldl step (some (initialIndex, initialDeclaration)) =
        some (resultIndex, resultDeclaration) →
      resultIndex < entries.length + initialIndex + 1 := by
    intro entries
    induction entries with
    | nil =>
        intro initialIndex initialDeclaration resultIndex resultDeclaration h
        simp only [List.foldl_nil] at h
        injection h with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, _⟩
        omega
    | cons head tail ih =>
        intro initialIndex initialDeclaration resultIndex resultDeclaration h
        by_cases hname : head.1 = key
        · have htail : tail.foldl step (some (0, head.2)) =
              some (resultIndex, resultDeclaration) := by
            simpa [List.foldl_cons, step, hname] using h
          have hb := ih 0 head.2 resultIndex resultDeclaration htail
          simp only [List.length_cons]
          omega
        · have htail : tail.foldl step
              (some (initialIndex + 1, initialDeclaration)) =
              some (resultIndex, resultDeclaration) := by
            simpa [List.foldl_cons, step, hname] using h
          have hb := ih (initialIndex + 1) initialDeclaration
            resultIndex resultDeclaration htail
          simp only [List.length_cons]
          omega
  have noneBound : ∀ (entries : RustEnvironment) (resultIndex : Nat)
      (resultDeclaration : RustDeclaration),
      entries.foldl step none = some (resultIndex, resultDeclaration) →
      resultIndex < entries.length := by
    intro entries
    induction entries with
    | nil =>
        intro resultIndex resultDeclaration h
        simp [List.foldl_nil] at h
    | cons head tail ih =>
        intro resultIndex resultDeclaration h
        by_cases hname : head.1 = key
        · have htail : tail.foldl step (some (0, head.2)) =
              some (resultIndex, resultDeclaration) := by
            simpa [List.foldl_cons, step, hname] using h
          have hb := someBound tail 0 head.2 resultIndex resultDeclaration htail
          simp only [List.length_cons]
          omega
        · have htail : tail.foldl step none =
              some (resultIndex, resultDeclaration) := by
            simpa [List.foldl_cons, step, hname] using h
          have hb := ih resultIndex resultDeclaration htail
          simp only [List.length_cons]
          omega
  exact noneBound environment index declaration (by
    simpa [lookupIndexedDeclaration, step] using hlookup)

/-- Name resolution preserves scoping, placing resolved globals after the
local variables and before any enclosing context. A known global index is
bounded by `lookupIndexedDeclaration_index_lt_environment_length`; unknown
names remain constants and therefore introduce no dangling variable. -/
theorem resolveGlobalNames_scoped
    (environment : RustEnvironment) (depth : Nat) (term : RustTerm)
    (hscoped : MiniKernel.Scoped depth (erase term)) :
    MiniKernel.Scoped (depth + environment.length)
      (erase (resolveGlobalNames environment depth term)) := by
  induction term generalizing depth with
  | const name =>
      cases hlookup : lookupIndexedDeclaration environment name with
      | none =>
          simpa [resolveGlobalNames, erase, MiniKernel.Scoped, hlookup]
            using hscoped
      | some found =>
          cases found with
          | mk index declaration =>
              have hbound := lookupIndexedDeclaration_index_lt_environment_length
                environment name index declaration hlookup
              simp [resolveGlobalNames, erase, MiniKernel.Scoped, hlookup]
              omega
  | bound index =>
      simp_all [resolveGlobalNames, erase, MiniKernel.Scoped]
      omega
  | lam name domain body ihDomain ihBody =>
      simp only [resolveGlobalNames, erase, MiniKernel.Scoped]
      refine ⟨ihDomain depth hscoped.1, ?_⟩
      have hbody := ihBody (depth + 1) hscoped.2
      have hdepth : (depth + 1) + environment.length =
          depth + environment.length + 1 := by omega
      rw [hdepth] at hbody
      exact hbody
  | pi name domain codomain ihDomain ihCodomain =>
      simp only [resolveGlobalNames, erase, MiniKernel.Scoped]
      refine ⟨ihDomain depth hscoped.1, ?_⟩
      have hbody := ihCodomain (depth + 1) hscoped.2
      have hdepth : (depth + 1) + environment.length =
          depth + environment.length + 1 := by omega
      rw [hdepth] at hbody
      exact hbody
  | letE name ty value body ihType ihValue ihBody =>
      simp only [resolveGlobalNames, erase, MiniKernel.Scoped]
      refine ⟨ihType depth hscoped.1, ihValue depth hscoped.2.1, ?_⟩
      have hbody := ihBody (depth + 1) hscoped.2.2
      have hdepth : (depth + 1) + environment.length =
          depth + environment.length + 1 := by omega
      rw [hdepth] at hbody
      exact hbody
  | sigma domain codomain ihDomain ihCodomain =>
      simp only [resolveGlobalNames, erase, MiniKernel.Scoped]
      refine ⟨ihDomain depth hscoped.1, ?_⟩
      have hbody := ihCodomain (depth + 1) hscoped.2
      have hdepth : (depth + 1) + environment.length =
          depth + environment.length + 1 := by omega
      rw [hdepth] at hbody
      exact hbody
  | _ =>
      simp_all [resolveGlobalNames, erase, MiniKernel.Scoped]

def AllGlobalNamesDeclared (environment : RustEnvironment) : RustTerm → Prop
  | .sort _ | .bound _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => True
  | .const name => lookupIndexedDeclaration environment name ≠ none
  | .app fn arg => AllGlobalNamesDeclared environment fn ∧ AllGlobalNamesDeclared environment arg
  | .lam _ domain body | .pi _ domain body =>
      AllGlobalNamesDeclared environment domain ∧ AllGlobalNamesDeclared environment body
  | .letE _ ty value body => AllGlobalNamesDeclared environment ty ∧
      AllGlobalNamesDeclared environment value ∧ AllGlobalNamesDeclared environment body
  | .succ number => AllGlobalNamesDeclared environment number
  | .natRec motive base step target => AllGlobalNamesDeclared environment motive ∧
      AllGlobalNamesDeclared environment base ∧ AllGlobalNamesDeclared environment step ∧
      AllGlobalNamesDeclared environment target
  | .eq ty left right => AllGlobalNamesDeclared environment ty ∧
      AllGlobalNamesDeclared environment left ∧ AllGlobalNamesDeclared environment right
  | .refl ty value => AllGlobalNamesDeclared environment ty ∧
      AllGlobalNamesDeclared environment value
  | .eqRec ty left motive proof value equation =>
      AllGlobalNamesDeclared environment ty ∧ AllGlobalNamesDeclared environment left ∧
      AllGlobalNamesDeclared environment motive ∧ AllGlobalNamesDeclared environment proof ∧
      AllGlobalNamesDeclared environment value ∧ AllGlobalNamesDeclared environment equation
  | .emptyRec motive proof =>
      AllGlobalNamesDeclared environment motive ∧ AllGlobalNamesDeclared environment proof
  | .unitRec motive proof target => AllGlobalNamesDeclared environment motive ∧
      AllGlobalNamesDeclared environment proof ∧ AllGlobalNamesDeclared environment target
  | .sigma domain codomain =>
      AllGlobalNamesDeclared environment domain ∧ AllGlobalNamesDeclared environment codomain
  | .pair sigmaTy first second => AllGlobalNamesDeclared environment sigmaTy ∧
      AllGlobalNamesDeclared environment first ∧ AllGlobalNamesDeclared environment second
  | .fst pair | .snd pair => AllGlobalNamesDeclared environment pair
  | .sum left right =>
      AllGlobalNamesDeclared environment left ∧ AllGlobalNamesDeclared environment right
  | .inl sumTy value | .inr sumTy value =>
      AllGlobalNamesDeclared environment sumTy ∧ AllGlobalNamesDeclared environment value
  | .sumRec motive left right target => AllGlobalNamesDeclared environment motive ∧
      AllGlobalNamesDeclared environment left ∧ AllGlobalNamesDeclared environment right ∧
      AllGlobalNamesDeclared environment target
  | .sigmaRec sigmaTy motive branch target =>
      AllGlobalNamesDeclared environment sigmaTy ∧
        AllGlobalNamesDeclared environment motive ∧
        AllGlobalNamesDeclared environment branch ∧
        AllGlobalNamesDeclared environment target

/-- If globally resolved syntax is typable, every constant occurrence in the
Rust-shaped source must have resolved to a declaration. Unknown names remain
constant nodes, which the declarative typing rules cannot type. -/
theorem constantFree_resolved_implies_all_names_declared
    (environment : RustEnvironment) (depth : Nat) (term : RustTerm)
    (hfree : MiniKernel.DependentPi.ConstantFree
      (erase (resolveGlobalNames environment depth term))) :
    AllGlobalNamesDeclared environment term := by
  induction term generalizing depth with
  | sort _ | bound _ | natTy | zero | natLit _ | empty | unit | star =>
      simp [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree]
  | const name =>
      by_cases hlookup : lookupIndexedDeclaration environment name = none
      · simp [AllGlobalNamesDeclared, resolveGlobalNames, erase,
          MiniKernel.DependentPi.ConstantFree, hlookup] at hfree
      · exact hlookup
  | app fn arg ihfn iharg =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihfn depth hfree.1, iharg depth hfree.2⟩
  | lam name domain body ihDomain ihBody =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihDomain depth hfree.1, ihBody (depth + 1) hfree.2⟩
  | pi name domain codomain ihDomain ihCodomain =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihDomain depth hfree.1, ihCodomain (depth + 1) hfree.2⟩
  | letE name ty value body ihType ihValue ihBody =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihType depth hfree.1, ihValue depth hfree.2.1,
        ihBody (depth + 1) hfree.2.2⟩
  | sigmaRec sigmaTy motive branch target ihSigma ihMotive ihBranch ihTarget =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihSigma depth hfree.1, ihMotive depth hfree.2.1,
        ihBranch depth hfree.2.2.1, ihTarget depth hfree.2.2.2⟩
  | succ number ih =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ih depth hfree
  | natRec motive base step target ihMotive ihBase ihStep ihTarget =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihMotive depth hfree.1, ihBase depth hfree.2.1,
        ihStep depth hfree.2.2.1, ihTarget depth hfree.2.2.2⟩
  | eq ty left right ihType ihLeft ihRight =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihType depth hfree.1, ihLeft depth hfree.2.1,
        ihRight depth hfree.2.2⟩
  | refl ty value ihType ihValue =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihType depth hfree.1, ihValue depth hfree.2⟩
  | eqRec ty left motive proof value equation ihType ihLeft ihMotive ihProof ihValue ihEquation =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihType depth hfree.1, ihLeft depth hfree.2.1,
        ihMotive depth hfree.2.2.1, ihProof depth hfree.2.2.2.1,
        ihValue depth hfree.2.2.2.2.1, ihEquation depth hfree.2.2.2.2.2⟩
  | emptyRec motive proof ihMotive ihProof =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihMotive depth hfree.1, ihProof depth hfree.2⟩
  | unitRec motive proof target ihMotive ihProof ihTarget =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihMotive depth hfree.1, ihProof depth hfree.2.1,
        ihTarget depth hfree.2.2⟩
  | sigma domain codomain ihDomain ihCodomain =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihDomain depth hfree.1, ihCodomain (depth + 1) hfree.2⟩
  | pair sigmaTy first second ihSigma ihFirst ihSecond =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihSigma depth hfree.1, ihFirst depth hfree.2.1,
        ihSecond depth hfree.2.2⟩
  | fst pair ih | snd pair ih =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ih depth hfree
  | sum left right ihLeft ihRight =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihLeft depth hfree.1, ihRight depth hfree.2⟩
  | inl sumTy value ihSum ihValue | inr sumTy value ihSum ihValue =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihSum depth hfree.1, ihValue depth hfree.2⟩
  | sumRec motive left right target ihMotive ihLeft ihRight ihTarget =>
      simp only [AllGlobalNamesDeclared, resolveGlobalNames, erase,
        MiniKernel.DependentPi.ConstantFree] at hfree ⊢
      exact ⟨ihMotive depth hfree.1, ihLeft depth hfree.2.1,
        ihRight depth hfree.2.2.1, ihTarget depth hfree.2.2.2⟩


theorem lookupIndexedDeclaration_home_type (environment : RustEnvironment)
    (key : String) (index : Nat) (declaration : RustDeclaration)
    (hlookup : lookupIndexedDeclaration environment key = some (index, declaration)) :
    MiniKernel.DependentPi.lookupHome (globalTypingContext environment) index =
      some (erase (declarationType declaration)) := by
  let invariant := fun (context : List MiniKernel.Term)
      (found : Option (Nat × RustDeclaration)) =>
    ∀ index declaration, found = some (index, declaration) →
      MiniKernel.DependentPi.lookupHome context index = some (erase (declarationType declaration))
  have foldInvariant : ∀ (entries : RustEnvironment) (context : List MiniKernel.Term)
      (found : Option (Nat × RustDeclaration)), invariant context found →
      invariant
        (entries.foldl (fun context entry => erase (declarationType entry.2) :: context) context)
        (entries.foldl
          (fun found entry =>
            if entry.1 = key then some (0, entry.2)
            else found.map fun (index, declaration) => (index + 1, declaration)) found) := by
    intro entries
    induction entries with
    | nil => intro context found h; exact h
    | cons entry entries ih =>
        intro context found h
        cases entry with
        | mk name declaration =>
          by_cases hname : name = key
          · subst name
            have hstep : invariant (erase (declarationType declaration) :: context)
                (some (0, declaration)) := by
              intro index' declaration' heq
              cases index' with
              | zero =>
                simp only [Option.some.injEq, Prod.mk.injEq] at heq
                rcases heq with ⟨_, rfl⟩
                rfl
              | succ index' => simp at heq
            simpa [List.foldl_cons] using ih _ _ hstep
          · have hstep : invariant (erase (declarationType declaration) :: context)
                (found.map fun (index, oldDeclaration) => (index + 1, oldDeclaration)) := by
              intro index' declaration' heq
              cases hfound : found with
              | none => simp [hfound] at heq
              | some old =>
                rw [hfound] at heq
                cases old with
                | mk oldIndex oldDeclaration =>
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
                  rcases heq with ⟨hindex, rfl⟩
                  subst index'
                  rw [MiniKernel.DependentPi.lookupHome]
                  exact h oldIndex oldDeclaration hfound
            simpa [List.foldl_cons, hname] using ih _ _ hstep
  have hfinal := foldInvariant environment [] none (by
    intro i d hnone
    simp at hnone)
  exact hfinal index declaration hlookup

/-- A name's declaration type, when viewed in the reversed global context,
is lifted across exactly the newer global declarations. -/
theorem lookupIndexedDeclaration_type
    (environment : RustEnvironment) (key : String) (index : Nat)
    (declaration : RustDeclaration)
    (hlookup : lookupIndexedDeclaration environment key = some (index, declaration)) :
    MiniKernel.DependentPi.lookupType (globalTypingContext environment) index =
      some (MiniKernel.liftBy (index + 1) 0 (erase (declarationType declaration))) := by
  have hhome := lookupIndexedDeclaration_home_type environment key index declaration hlookup
  simp [MiniKernel.DependentPi.lookupType, hhome]

/-- Appending a fresh global moves an older name out by one position and
weakens its looked-up type by exactly one de Bruijn lift. -/
theorem lookupIndexedDeclaration_type_weakened_by_append
    (environment : RustEnvironment) (name key : String)
    (newDeclaration oldDeclaration : RustDeclaration) (index : Nat)
    (hname : name ≠ key)
    (hlookup : lookupIndexedDeclaration environment key = some (index, oldDeclaration)) :
    MiniKernel.DependentPi.lookupType
        (globalTypingContext (environment ++ [(name, newDeclaration)])) (index + 1) =
      some (MiniKernel.liftBy 1 0
        (MiniKernel.liftBy (index + 1) 0 (erase (declarationType oldDeclaration)))) := by
  have hnew := lookupIndexedDeclaration_append_fresh_shifts_old
    environment name key newDeclaration hname index oldDeclaration hlookup
  calc
    MiniKernel.DependentPi.lookupType
        (globalTypingContext (environment ++ [(name, newDeclaration)])) (index + 1) =
      some (MiniKernel.liftBy ((index + 1) + 1) 0
        (erase (declarationType oldDeclaration))) :=
          lookupIndexedDeclaration_type _ _ _ _ hnew
    _ = some (MiniKernel.liftBy 1 0
        (MiniKernel.liftBy (index + 1) 0 (erase (declarationType oldDeclaration)))) := by
      simp [MiniKernel.liftBy_comp]

theorem erase_lookupDeclaration (environment : RustEnvironment) (key : String) :
    (lookupDeclaration environment key).map eraseDeclaration =
      lookupDeclaration (eraseEnvironment environment) key := by
  have foldCommutes : ∀ (entries : RustEnvironment) (initial : Option RustDeclaration),
      (entries.foldl
        (fun found entry => if entry.1 = key then some entry.2 else found) initial).map
          eraseDeclaration =
        (entries.map fun (name, declaration) => (name, eraseDeclaration declaration)).foldl
          (fun found entry => if entry.1 = key then some entry.2 else found)
          (initial.map eraseDeclaration) := by
    intro entries
    induction entries with
    | nil => intro initial; rfl
    | cons entry entries ih =>
        intro initial
        cases entry with
        | mk name declaration =>
            by_cases hname : name = key <;>
              simp [List.foldl_cons, List.map_cons, hname, ih]
  exact foldCommutes environment none

theorem lookupDeclaration_mapEnvironmentTerms {α β : Type}
    (environment : List (String × PortDeclaration α)) (key : String)
    (mapTerm : α → β) :
    (lookupDeclaration environment key).map (mapDeclarationTerms mapTerm) =
      lookupDeclaration (mapEnvironmentTerms mapTerm environment) key := by
  have foldCommutes : ∀ (entries : List (String × PortDeclaration α))
      (initial : Option (PortDeclaration α)),
      (entries.foldl
        (fun found entry => if entry.1 = key then some entry.2 else found) initial).map
          (mapDeclarationTerms mapTerm) =
        (mapEnvironmentTerms mapTerm entries).foldl
          (fun found entry => if entry.1 = key then some entry.2 else found)
          (initial.map (mapDeclarationTerms mapTerm)) := by
    intro entries
    induction entries with
    | nil => intro initial; rfl
    | cons entry entries ih =>
        intro initial
        cases entry with
        | mk name declaration =>
            by_cases hname : name = key <;>
              simp [mapEnvironmentTerms, mapDeclarationTerms,
                List.foldl_cons, List.map_cons, hname, ih]
  exact foldCommutes environment none

theorem lookupDeclaration_append_singleton
    {Term : Type} (environment : List (String × PortDeclaration Term))
    (name key : String) (declaration : PortDeclaration Term) :
    lookupDeclaration (environment ++ [(name, declaration)]) key =
      if name = key then some declaration else lookupDeclaration environment key := by
  simp [lookupDeclaration, List.foldl_append]

theorem lookupDeclaration_none_iff_forall_ne
    {Term : Type} (environment : List (String × PortDeclaration Term)) (key : String) :
    lookupDeclaration environment key = none ↔
      ∀ entry ∈ environment, entry.1 ≠ key := by
  unfold lookupDeclaration
  generalize hstate : (none : Option (PortDeclaration Term)) = initial
  have foldLemma : ∀ (entries : List (String × PortDeclaration Term))
      (state : Option (PortDeclaration Term)),
      entries.foldl
          (fun found entry => if entry.1 = key then some entry.2 else found) state = none ↔
        state = none ∧ ∀ entry ∈ entries, entry.1 ≠ key := by
    intro entries
    induction entries with
    | nil => intro state; simp
    | cons head tail ih =>
        intro state
        change (tail.foldl
          (fun found entry => if entry.1 = key then some entry.2 else found)
          (if head.1 = key then some head.2 else state)) = none ↔ _
        by_cases hhead : head.1 = key
        · simp [hhead, ih]
        · simp [hhead, ih]
  simpa [hstate] using foldLemma environment initial

/-- The duplicate-name gate and append portion of environment insertion.
Declaration typing validation remains a separate obligation. -/
def insertDeclaration (environment : RustEnvironment) (name : String)
    (declaration : RustDeclaration) : Option RustEnvironment :=
  if lookupDeclaration environment name = none then
    some (environment ++ [(name, declaration)])
  else none

theorem insertDeclaration_lookup_newest (environment : RustEnvironment)
    (name : String) (declaration : RustDeclaration) :
    lookupDeclaration (environment ++ [(name, declaration)]) name = some declaration := by
  rw [lookupDeclaration_append_singleton]
  simp

theorem insertDeclaration_fresh_succeeds (environment : RustEnvironment)
    (name : String) (declaration : RustDeclaration)
    (hfresh : lookupDeclaration environment name = none) :
    insertDeclaration environment name declaration =
      some (environment ++ [(name, declaration)]) := by
  simp [insertDeclaration, hfresh]

theorem insertDeclaration_duplicate_rejected (environment : RustEnvironment)
    (name : String) (declaration : RustDeclaration) (existing : RustDeclaration)
    (hduplicate : lookupDeclaration environment name = some existing) :
    insertDeclaration environment name declaration = none := by
  simp [insertDeclaration, hduplicate]

/-- Transactional declaration insertion: the validator's successful result is
an explicit input, duplicate checking is performed against the old state, and
the declaration is appended only after validation succeeds. This models the
commit boundary; it does not assert that the executable validator implements
Lean typing. -/
def insertValidatedDeclaration (environment : RustEnvironment) (name : String)
    (declaration : RustDeclaration) (validationSucceeded : Bool) :
    Option RustEnvironment :=
  if lookupDeclaration environment name = none && validationSucceeded then
    some (environment ++ [(name, declaration)])
  else none

theorem insertValidatedDeclaration_succeeds (environment : RustEnvironment)
    (name : String) (declaration : RustDeclaration)
    (validationSucceeded : Bool)
    (hfresh : lookupDeclaration environment name = none)
    (hvalid : validationSucceeded = true) :
    insertValidatedDeclaration environment name declaration validationSucceeded =
      some (environment ++ [(name, declaration)]) := by
  simp [insertValidatedDeclaration, hfresh, hvalid]

theorem insertValidatedDeclaration_invalid_is_atomic (environment : RustEnvironment)
    (name : String) (declaration : RustDeclaration)
    (validationSucceeded : Bool)
    (hinvalid : validationSucceeded = false) :
    insertValidatedDeclaration environment name declaration validationSucceeded = none := by
  simp [insertValidatedDeclaration, hinvalid]

theorem insertValidatedDeclaration_duplicate_rejected (environment : RustEnvironment)
    (name : String) (declaration : RustDeclaration) (existing : RustDeclaration)
    (validationSucceeded : Bool)
    (hduplicate : lookupDeclaration environment name = some existing) :
    insertValidatedDeclaration environment name declaration validationSucceeded = none := by
  simp [insertValidatedDeclaration, hduplicate]

/-- One global delta lookup: definitions unfold to their stored value, while
axioms and missing names have no delta step. -/
def deltaValue {Term : Type} (environment : List (String × PortDeclaration Term))
    (name : String) : Option Term :=
  match lookupDeclaration environment name with
  | some (.defn _ value) => some value
  | _ => none

theorem deltaValue_mapEnvironmentTerms {α β : Type} (mapTerm : α → β)
    (environment : List (String × PortDeclaration α)) (name : String) :
    deltaValue (mapEnvironmentTerms mapTerm environment) name =
      (deltaValue environment name).map mapTerm := by
  unfold deltaValue
  rw [← lookupDeclaration_mapEnvironmentTerms environment name mapTerm]
  cases lookupDeclaration environment name with
  | none => rfl
  | some declaration => cases declaration <;> rfl

/-- Constant unfolding commutes with erasure of the global environment. -/
theorem erase_deltaValue (environment : RustEnvironment) (name : String) :
    (deltaValue environment name).map erase =
      deltaValue (eraseEnvironment environment) name := by
  unfold deltaValue
  have hlookup := erase_lookupDeclaration environment name
  cases hsource : lookupDeclaration environment name with
  | none =>
      rw [← hlookup]
      simp [hsource]
  | some declaration =>
      rw [← hlookup]
      cases declaration <;> simp [hsource, eraseDeclaration]

/-- A successful Rust-shaped constant delta step yields the corresponding
Lean term after erasure. -/
theorem erased_constant_delta {environment : RustEnvironment} {name : String}
    {value : RustTerm} (hdelta : deltaValue environment name = some value) :
    deltaValue (eraseEnvironment environment) name = some (erase value) := by
  have hcommute := erase_deltaValue environment name
  rw [hdelta] at hcommute
  exact hcommute.symm

theorem deltaValue_axiom_stuck {environment : RustEnvironment} {name : String}
    {ty : RustTerm}
    (haxiom : lookupDeclaration environment name = some (.axiom ty)) :
    deltaValue environment name = none := by
  simp [deltaValue, haxiom]

/-- The executable `map_vars` traversal: children retain depth, while the
bodies of Lam/Pi/Let and the Sigma codomain increase it by one. -/
def mapVars (term : RustTerm) (var : Nat → Nat → RustTerm) (depth : Nat) : RustTerm :=
  match term with
  | .sort level => .sort level
  | .bound index => var index depth
  | .const name => .const name
  | .app fn arg => .app (mapVars fn var depth) (mapVars arg var depth)
  | .lam name domain body => .lam name (mapVars domain var depth) (mapVars body var (depth + 1))
  | .pi name domain codomain => .pi name (mapVars domain var depth) (mapVars codomain var (depth + 1))
  | .letE name ty value body =>
      .letE name (mapVars ty var depth) (mapVars value var depth) (mapVars body var (depth + 1))
  | .natTy => .natTy
  | .zero => .zero
  | .succ number => .succ (mapVars number var depth)
  | .natLit number => .natLit number
  | .natRec motive base step target =>
      .natRec (mapVars motive var depth) (mapVars base var depth)
        (mapVars step var depth) (mapVars target var depth)
  | .eq ty left right => .eq (mapVars ty var depth) (mapVars left var depth) (mapVars right var depth)
  | .refl ty value => .refl (mapVars ty var depth) (mapVars value var depth)
  | .eqRec ty left motive base target proof =>
      .eqRec (mapVars ty var depth) (mapVars left var depth) (mapVars motive var depth)
        (mapVars base var depth) (mapVars target var depth) (mapVars proof var depth)
  | .empty => .empty
  | .emptyRec motive proof => .emptyRec (mapVars motive var depth) (mapVars proof var depth)
  | .unit => .unit
  | .star => .star
  | .unitRec motive base target =>
      .unitRec (mapVars motive var depth) (mapVars base var depth) (mapVars target var depth)
  | .sigma domain codomain => .sigma (mapVars domain var depth) (mapVars codomain var (depth + 1))
  | .sigmaRec sigmaTy motive branch target =>
      .sigmaRec (mapVars sigmaTy var depth) (mapVars motive var depth)
        (mapVars branch var depth) (mapVars target var depth)
  | .pair sigmaTy first second =>
      .pair (mapVars sigmaTy var depth) (mapVars first var depth) (mapVars second var depth)
  | .fst pair => .fst (mapVars pair var depth)
  | .snd pair => .snd (mapVars pair var depth)
  | .sum left right => .sum (mapVars left var depth) (mapVars right var depth)
  | .inl sumTy value => .inl (mapVars sumTy var depth) (mapVars value var depth)
  | .inr sumTy value => .inr (mapVars sumTy var depth) (mapVars value var depth)
  | .sumRec motive leftCase rightCase target =>
      .sumRec (mapVars motive var depth) (mapVars leftCase var depth)
        (mapVars rightCase var depth) (mapVars target var depth)

/-- Mathematical positive lifting, corresponding to Rust `shift` and C#
`Shift` when the fixed-width index arithmetic does not overflow. -/
def lift (term : RustTerm) (cutoff amount : Nat) : RustTerm :=
  mapVars term (fun index depth =>
    if index < depth then .bound index else .bound (index + amount)) cutoff

/-- Lifting a term closed at the cutoff leaves it unchanged. This is used to
transport resolution from a closed declaration body into a surrounding local
runtime context. -/
theorem lift_scoped_identity (term : RustTerm) (cutoff amount : Nat)
    (hscoped : MiniKernel.Scoped cutoff (erase term)) :
    lift term cutoff amount = term := by
  induction term generalizing cutoff with
  | bound index =>
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp [lift, mapVars, hscoped]
  | _ =>
      simp_all [erase, MiniKernel.Scoped, lift, mapVars]

theorem lift_comp (term : RustTerm) (cutoff inner outer : Nat) :
    lift (lift term cutoff inner) cutoff outer =
      lift term cutoff (inner + outer) := by
  induction term generalizing cutoff with
  | bound index =>
      by_cases h : index < cutoff <;>
        simp [lift, mapVars, h, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] <;> omega
  | _ =>
      simp_all [lift, mapVars, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Raising a named term under a new outer binder before resolving globals is
the same as resolving under that binder and lifting the resulting indices.
This is the basic scope-commutation law needed to translate checker premises
under lambdas, Pi types, and lets. -/
theorem resolveGlobalNames_lift (environment : RustEnvironment)
    (depth cutoff amount : Nat) (hcutoff : cutoff ≤ depth) (term : RustTerm) :
    resolveGlobalNames environment (depth + amount) (lift term cutoff amount) =
      lift (resolveGlobalNames environment depth term) cutoff amount := by
  induction term generalizing depth cutoff with
  | lam name domain body ihDomain ihBody =>
      simp only [resolveGlobalNames, lift, mapVars]
      congr 1
      all_goals first
      | exact ihDomain depth cutoff hcutoff
      | simpa [lift, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ihBody (depth + 1) (cutoff + 1) (by omega)
  | pi name domain codomain ihDomain ihCodomain =>
      simp only [resolveGlobalNames, lift, mapVars]
      congr 1
      all_goals first
      | exact ihDomain depth cutoff hcutoff
      | simpa [lift, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ihCodomain (depth + 1) (cutoff + 1) (by omega)
  | letE name ty value body ihTy ihValue ihBody =>
      simp only [resolveGlobalNames, lift, mapVars]
      congr 1
      all_goals first
      | exact ihTy depth cutoff hcutoff
      | exact ihValue depth cutoff hcutoff
      | simpa [lift, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ihBody (depth + 1) (cutoff + 1) (by omega)
  | sigma domain codomain ihDomain ihCodomain =>
      simp only [resolveGlobalNames, lift, mapVars]
      congr 1
      all_goals first
      | exact ihDomain depth cutoff hcutoff
      | simpa [lift, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ihCodomain (depth + 1) (cutoff + 1) (by omega)
  | bound index =>
      by_cases h : index < cutoff <;>
        simp [resolveGlobalNames, lift, mapVars, h] <;> omega
  | const name =>
      cases hlookup : lookupIndexedDeclaration environment name <;>
        simp [resolveGlobalNames, lift, mapVars, hlookup, hcutoff, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] <;> omega
  | _ => simp_all [resolveGlobalNames, lift, mapVars, Nat.add_assoc, Nat.add_comm]

/-- Resolving a closed source term after appending declarations whose names
were absent from its original environment is exactly the corresponding
 de Bruijn lift of its old resolution. -/
theorem resolveGlobalNames_append_fresh
    (environment suffix : RustEnvironment) (depth : Nat) (term : RustTerm)
    (hscoped : MiniKernel.Scoped depth (erase term))
    (hnames : AllGlobalNamesDeclared environment term)
    (hfresh : ∀ entry, entry ∈ suffix →
      lookupIndexedDeclaration environment entry.1 = none) :
    resolveGlobalNames (environment ++ suffix) depth term =
      lift (resolveGlobalNames environment depth term) depth suffix.length := by
  induction term generalizing depth with
  | bound index =>
      simp only [resolveGlobalNames, lift, mapVars]
      have hlt : index < depth := by simpa [erase, MiniKernel.Scoped] using hscoped
      simp [hlt]
  | const name =>
      have hlookup : lookupIndexedDeclaration environment name ≠ none := by
        simpa [AllGlobalNamesDeclared] using hnames
      cases hindex : lookupIndexedDeclaration environment name with
      | none => exact (hlookup hindex).elim
      | some found =>
          rcases found with ⟨index, declaration⟩
          have hnameFresh : ∀ entry, entry ∈ suffix → entry.1 ≠ name := by
            intro entry hmem heq
            have hnone := hfresh entry hmem
            rw [heq] at hnone
            rw [hindex] at hnone
            cases hnone
          have hshift := lookupIndexedDeclaration_append_freshList_shifts
            environment suffix name index declaration hnameFresh hindex
          simp [resolveGlobalNames, hindex, hshift, lift, mapVars,
            Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          omega
  | app fn arg ihFn ihArg =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihFn depth hscoped.1 hnames.1
      | exact ihArg depth hscoped.2 hnames.2
  | lam name domain body ihDomain ihBody =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihDomain depth hscoped.1 hnames.1
      | exact ihBody (depth + 1) hscoped.2 hnames.2
  | pi name domain codomain ihDomain ihCodomain =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihDomain depth hscoped.1 hnames.1
      | exact ihCodomain (depth + 1) hscoped.2 hnames.2
  | letE name ty value body ihTy ihValue ihBody =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihTy depth hscoped.1 hnames.1
      | exact ihValue depth hscoped.2.1 hnames.2.1
      | exact ihBody (depth + 1) hscoped.2.2 hnames.2.2
  | sigmaRec sigmaTy motive branch target ihSigma ihMotive ihBranch ihTarget =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihSigma depth hscoped.1 hnames.1
      | exact ihMotive depth hscoped.2.1 hnames.2.1
      | exact ihBranch depth hscoped.2.2.1 hnames.2.2.1
      | exact ihTarget depth hscoped.2.2.2 hnames.2.2.2
  | sort level => simp [resolveGlobalNames, lift, mapVars]
  | natTy => simp [resolveGlobalNames, lift, mapVars]
  | zero => simp [resolveGlobalNames, lift, mapVars]
  | natLit number => simp [resolveGlobalNames, lift, mapVars]
  | empty => simp [resolveGlobalNames, lift, mapVars]
  | unit => simp [resolveGlobalNames, lift, mapVars]
  | star => simp [resolveGlobalNames, lift, mapVars]
  | succ number ih =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      exact ih depth hscoped hnames
  | natRec motive base step target ihMotive ihBase ihStep ihTarget =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihMotive depth hscoped.1 hnames.1
      | exact ihBase depth hscoped.2.1 hnames.2.1
      | exact ihStep depth hscoped.2.2.1 hnames.2.2.1
      | exact ihTarget depth hscoped.2.2.2 hnames.2.2.2
  | eq ty left right ihTy ihLeft ihRight =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihTy depth hscoped.1 hnames.1
      | exact ihLeft depth hscoped.2.1 hnames.2.1
      | exact ihRight depth hscoped.2.2 hnames.2.2
  | refl ty value ihTy ihValue =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihTy depth hscoped.1 hnames.1
      | exact ihValue depth hscoped.2 hnames.2
  | eqRec ty left motive proof value equation ihTy ihLeft ihMotive ihProof ihValue ihEquation =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihTy depth hscoped.1 hnames.1
      | exact ihLeft depth hscoped.2.1 hnames.2.1
      | exact ihMotive depth hscoped.2.2.1 hnames.2.2.1
      | exact ihProof depth hscoped.2.2.2.1 hnames.2.2.2.1
      | exact ihValue depth hscoped.2.2.2.2.1 hnames.2.2.2.2.1
      | exact ihEquation depth hscoped.2.2.2.2.2 hnames.2.2.2.2.2
  | emptyRec motive proof ihMotive ihProof =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihMotive depth hscoped.1 hnames.1
      | exact ihProof depth hscoped.2 hnames.2
  | unitRec motive proof target ihMotive ihProof ihTarget =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihMotive depth hscoped.1 hnames.1
      | exact ihProof depth hscoped.2.1 hnames.2.1
      | exact ihTarget depth hscoped.2.2 hnames.2.2
  | sigma domain codomain ihDomain ihCodomain =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihDomain depth hscoped.1 hnames.1
      | exact ihCodomain (depth + 1) hscoped.2 hnames.2
  | pair sigmaTy first second ihSigma ihFirst ihSecond =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihSigma depth hscoped.1 hnames.1
      | exact ihFirst depth hscoped.2.1 hnames.2.1
      | exact ihSecond depth hscoped.2.2 hnames.2.2
  | fst pair ih | snd pair ih =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      exact ih depth hscoped hnames
  | sum left right ihLeft ihRight =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihLeft depth hscoped.1 hnames.1
      | exact ihRight depth hscoped.2 hnames.2
  | inl sumTy value ihSum ihValue | inr sumTy value ihSum ihValue =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihSum depth hscoped.1 hnames.1
      | exact ihValue depth hscoped.2 hnames.2
  | sumRec motive left right target ihMotive ihLeft ihRight ihTarget =>
      simp only [resolveGlobalNames, lift, mapVars]
      simp only [erase, MiniKernel.Scoped] at hscoped
      simp only [AllGlobalNamesDeclared] at hnames
      congr 1
      all_goals first
      | exact ihMotive depth hscoped.1 hnames.1
      | exact ihLeft depth hscoped.2.1 hnames.2.1
      | exact ihRight depth hscoped.2.2.1 hnames.2.2.1
      | exact ihTarget depth hscoped.2.2.2 hnames.2.2.2

/-- Scalar model of the positive branch of Rust `checked_add_signed` and
C# `AddIndex`. `maxIndex` abstracts over `usize`/`int` limits; callers must
also establish that `amount` is representable by Rust's `isize`. -/
def checkedLiftIndex (maxIndex index cutoff amount : Nat) : Option Nat :=
  if index < cutoff then some index
  else if index + amount ≤ maxIndex then some (index + amount)
  else none

/-- Bounded signed shifting of one variable occurrence, covering both
positive lifting and the negative shift used by general substitution. The
`maxIndex` parameter abstracts over the executable port's `usize` or `int`
limit; `delta` is already a representable Rust `isize` or C# `int`. Locals
are untouched, while free indices must remain above the binder cutoff and
inside the machine index range. -/
def checkedShiftIndex (maxIndex index cutoff : Nat) (delta : Int) : Option Nat :=
  if index < cutoff then some index
  else
    let shifted := (index : Int) + delta
    if (cutoff : Int) ≤ shifted ∧ shifted ≤ (maxIndex : Int) then
      some shifted.toNat
    else none

/-- Successful signed shifting agrees with the mathematical shifted index;
the lower bound is exactly the executable capture guard. -/
theorem checkedShiftIndex_spec {maxIndex index cutoff : Nat} {delta : Int} :
    checkedShiftIndex maxIndex index cutoff delta =
      if index < cutoff then some index else
        let shifted := (index : Int) + delta
        if (cutoff : Int) ≤ shifted ∧ shifted ≤ (maxIndex : Int) then
          some shifted.toNat else none := by
  simp [checkedShiftIndex]

theorem checkedShiftIndex_success_value {maxIndex index cutoff result : Nat}
    {delta : Int}
    (hok : checkedShiftIndex maxIndex index cutoff delta = some result) :
    result = if index < cutoff then index else ((index : Int) + delta).toNat := by
  by_cases hlocal : index < cutoff
  · simp [checkedShiftIndex, hlocal] at hok
    cases hok
    simp [hlocal]
  · simp [checkedShiftIndex, hlocal] at hok
    rcases hok with ⟨_hlower, _hupper, rfl⟩
    simp [hlocal]

/-- Positive signed shifting is exactly the bounded lift operation used by
`checkedLift`; the two models cannot disagree on the upward-shift case. -/
theorem checkedShiftIndex_positive_eq_checkedLiftIndex
    {maxIndex index cutoff amount : Nat} :
    checkedShiftIndex maxIndex index cutoff (Int.ofNat amount) =
      checkedLiftIndex maxIndex index cutoff amount := by
  by_cases hlocal : index < cutoff
  · simp [checkedShiftIndex, checkedLiftIndex, hlocal]
  · have hcutNat : cutoff ≤ index + amount :=
      Nat.le_trans (Nat.le_of_not_gt hlocal) (Nat.le_add_right index amount)
    have hcut : (cutoff : Int) ≤ (index : Int) + amount := by exact_mod_cast hcutNat
    simp [checkedShiftIndex, checkedLiftIndex, hlocal, hcut]
    norm_cast

/-- Fixed-width universe successor. `maxLevel` abstracts over Rust `u64` and
C# `ulong`; Lean itself stores the mathematical successor as an unbounded Nat. -/
def checkedUniverseSucc (maxLevel level : Nat) : Option Nat :=
  if level < maxLevel then some (level + 1) else none

theorem checkedUniverseSucc_spec {maxLevel level : Nat} :
    checkedUniverseSucc maxLevel level =
      if level + 1 ≤ maxLevel then some (level + 1) else none := by
  by_cases h : level < maxLevel <;> simp [checkedUniverseSucc, h] <;> omega

/-- Rust `lift` first converts its `usize` depth to `isize`, then shifts each
free index. This model makes both bounds explicit; `maxDepth` abstracts over
the target's signed pointer-width maximum. -/
def checkedRustLiftIndex (maxIndex maxDepth index cutoff amount : Nat) : Option Nat :=
  if amount ≤ maxDepth then checkedLiftIndex maxIndex index cutoff amount else none

/-- A representable input index is unchanged when it denotes a local binder. -/
theorem checkedLiftIndex_local {maxIndex index cutoff amount : Nat}
    (_hindex : index ≤ maxIndex) (hlocal : index < cutoff) :
    checkedLiftIndex maxIndex index cutoff amount = some index := by
  simp [checkedLiftIndex, hlocal]

/-- At a free variable, bounded lifting succeeds exactly when the resulting
index remains in range, and returns the same index as mathematical lifting. -/
theorem checkedLiftIndex_free {maxIndex index cutoff amount : Nat}
    (hfree : ¬ index < cutoff) :
    checkedLiftIndex maxIndex index cutoff amount =
      if index + amount ≤ maxIndex then some (index + amount) else none := by
  simp [checkedLiftIndex, hfree]

/-- Successful bounded index lifting agrees with the unbounded result. -/
theorem checkedLiftIndex_success_value {maxIndex index cutoff amount result : Nat}
    (hok : checkedLiftIndex maxIndex index cutoff amount = some result) :
    result = if index < cutoff then index else index + amount := by
  by_cases hlocal : index < cutoff
  · simp [checkedLiftIndex, hlocal] at hok
    cases hok
    simp [hlocal]
  · simp [checkedLiftIndex, hlocal] at hok
    rcases hok with ⟨_, rfl⟩
    simp [hlocal]

/-- The scalar Rust lift model succeeds on a local index exactly when its
depth converts to `isize` and its original index is representable. For a free
index, both the depth conversion and shifted result must fit their bounds. -/
theorem checkedRustLiftIndex_spec {maxIndex maxDepth index cutoff amount : Nat} :
    checkedRustLiftIndex maxIndex maxDepth index cutoff amount =
      if amount ≤ maxDepth then
        if index < cutoff then
          some index
        else if index + amount ≤ maxIndex then some (index + amount) else none
      else none := by
  by_cases hdepth : amount ≤ maxDepth
  · by_cases hlocal : index < cutoff
    · simp [checkedRustLiftIndex, checkedLiftIndex, hdepth, hlocal]
    · simp [checkedRustLiftIndex, checkedLiftIndex, hdepth, hlocal]
  · simp [checkedRustLiftIndex, hdepth]

/-- Collect the indices that occur as bound variables. Binder structure is
irrelevant here because lifting has already accounted for binder depth. -/
def boundIndices : RustTerm → List Nat
  | .sort _ | .const _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => []
  | .bound index => [index]
  | .app fn arg | .pi _ fn arg | .sigma fn arg | .sum fn arg
  | .inl fn arg | .inr fn arg =>
      boundIndices fn ++ boundIndices arg
  | .fst pair | .snd pair | .succ pair => boundIndices pair
  | .lam _ domain body => boundIndices domain ++ boundIndices body
  | .letE _ ty value body => boundIndices ty ++ boundIndices value ++ boundIndices body
  | .natRec motive base step target =>
      boundIndices motive ++ boundIndices base ++ boundIndices step ++ boundIndices target
  | .eq ty left right => boundIndices ty ++ boundIndices left ++ boundIndices right
  | .refl ty value => boundIndices ty ++ boundIndices value
  | .eqRec ty left motive base target proof =>
      boundIndices ty ++ boundIndices left ++ boundIndices motive ++ boundIndices base ++
        boundIndices target ++ boundIndices proof
  | .emptyRec motive proof => boundIndices motive ++ boundIndices proof
  | .unitRec motive base target => boundIndices motive ++ boundIndices base ++ boundIndices target
  | .pair sigmaTy first second => boundIndices sigmaTy ++ boundIndices first ++ boundIndices second
  | .sumRec motive leftCase rightCase target =>
      boundIndices motive ++ boundIndices leftCase ++ boundIndices rightCase ++ boundIndices target
  | .sigmaRec sigmaTy motive branch target =>
      boundIndices sigmaTy ++ boundIndices motive ++ boundIndices branch ++ boundIndices target

private def maxList : List Nat → Nat
  | [] => 0
  | head :: tail => Nat.max head (maxList tail)

/-- Maximum number of simultaneously introduced binders on any traversal path.
This captures the `checked_add(1)` used by Rust's recursive walker and the
`AddIndex(depth, 1)` used by C#. -/
def maxBinderDepth : RustTerm → Nat
  | .sort _ | .bound _ | .const _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => 0
  | .app fn arg => maxList [maxBinderDepth fn, maxBinderDepth arg]
  | .lam _ domain body => maxList [maxBinderDepth domain, maxBinderDepth body + 1]
  | .pi _ domain body => maxList [maxBinderDepth domain, maxBinderDepth body + 1]
  | .letE _ ty value body => maxList [maxBinderDepth ty, maxBinderDepth value, maxBinderDepth body + 1]
  | .succ number | .fst number | .snd number => maxBinderDepth number
  | .natRec motive base step target => maxList [maxBinderDepth motive, maxBinderDepth base, maxBinderDepth step, maxBinderDepth target]
  | .eq ty left right => maxList [maxBinderDepth ty, maxBinderDepth left, maxBinderDepth right]
  | .refl ty value => maxList [maxBinderDepth ty, maxBinderDepth value]
  | .eqRec ty left motive base target proof => maxList [maxBinderDepth ty, maxBinderDepth left, maxBinderDepth motive, maxBinderDepth base, maxBinderDepth target, maxBinderDepth proof]
  | .emptyRec motive proof => maxList [maxBinderDepth motive, maxBinderDepth proof]
  | .unitRec motive base target => maxList [maxBinderDepth motive, maxBinderDepth base, maxBinderDepth target]
  | .sigma domain codomain => maxList [maxBinderDepth domain, maxBinderDepth codomain + 1]
  | .sigmaRec sigmaTy motive branch target =>
      maxList [maxBinderDepth sigmaTy, maxBinderDepth motive,
        maxBinderDepth branch, maxBinderDepth target]
  | .pair sigmaTy first second => maxList [maxBinderDepth sigmaTy, maxBinderDepth first, maxBinderDepth second]
  | .sum left right => maxList [maxBinderDepth left, maxBinderDepth right]
  | .inl sumTy value => maxList [maxBinderDepth sumTy, maxBinderDepth value]
  | .inr sumTy value => maxList [maxBinderDepth sumTy, maxBinderDepth value]
  | .sumRec motive leftCase rightCase target => maxList [maxBinderDepth motive, maxBinderDepth leftCase, maxBinderDepth rightCase, maxBinderDepth target]

/-- Remaining-depth safety condition for the `mapVars` walk. Ordinary
children retain the budget; exactly the binder-bearing fields consume one
unit before descending. -/
def mapVarsDepthSafe (remaining : Nat) : RustTerm → Prop
  | .sort _ | .bound _ | .const _ | .natTy | .zero | .natLit _ | .empty | .unit | .star =>
      True
  | .app fn arg => mapVarsDepthSafe remaining fn ∧ mapVarsDepthSafe remaining arg
  | .lam _ domain body | .pi _ domain body | .sigma domain body =>
      mapVarsDepthSafe remaining domain ∧ remaining > 0 ∧
        mapVarsDepthSafe (remaining - 1) body
  | .letE _ ty value body =>
      mapVarsDepthSafe remaining ty ∧ mapVarsDepthSafe remaining value ∧
        remaining > 0 ∧ mapVarsDepthSafe (remaining - 1) body
  | .succ number | .fst number | .snd number => mapVarsDepthSafe remaining number
  | .natRec motive base step target =>
      mapVarsDepthSafe remaining motive ∧ mapVarsDepthSafe remaining base ∧
        mapVarsDepthSafe remaining step ∧ mapVarsDepthSafe remaining target
  | .eq ty left right =>
      mapVarsDepthSafe remaining ty ∧ mapVarsDepthSafe remaining left ∧
        mapVarsDepthSafe remaining right
  | .refl ty value =>
      mapVarsDepthSafe remaining ty ∧ mapVarsDepthSafe remaining value
  | .eqRec ty left motive base target proof =>
      mapVarsDepthSafe remaining ty ∧ mapVarsDepthSafe remaining left ∧
        mapVarsDepthSafe remaining motive ∧ mapVarsDepthSafe remaining base ∧
        mapVarsDepthSafe remaining target ∧ mapVarsDepthSafe remaining proof
  | .emptyRec motive proof =>
      mapVarsDepthSafe remaining motive ∧ mapVarsDepthSafe remaining proof
  | .unitRec motive base target =>
      mapVarsDepthSafe remaining motive ∧ mapVarsDepthSafe remaining base ∧
        mapVarsDepthSafe remaining target
  | .pair sigmaTy first second =>
      mapVarsDepthSafe remaining sigmaTy ∧ mapVarsDepthSafe remaining first ∧
        mapVarsDepthSafe remaining second
  | .sigmaRec sigmaTy motive branch target =>
      mapVarsDepthSafe remaining sigmaTy ∧ mapVarsDepthSafe remaining motive ∧
        mapVarsDepthSafe remaining branch ∧ mapVarsDepthSafe remaining target
  | .sum left right | .inl left right | .inr left right =>
      mapVarsDepthSafe remaining left ∧ mapVarsDepthSafe remaining right
  | .sumRec motive leftCase rightCase target =>
      mapVarsDepthSafe remaining motive ∧ mapVarsDepthSafe remaining leftCase ∧
        mapVarsDepthSafe remaining rightCase ∧ mapVarsDepthSafe remaining target

/-- Option-returning traversal model for the recursive binder-depth checks
performed by Rust `map_vars` and C# `MapVars`. It keeps the variable callback
mathematical so fixed-width index behavior remains in `checkedShiftIndex`. -/
def depthCheckedMapVars (remaining depth : Nat) (var : Nat → Nat → RustTerm) :
    RustTerm → Option RustTerm
  | .sort level => some (.sort level)
  | .bound index => some (var index depth)
  | .const name => some (.const name)
  | .app fn arg => do
      let fn' ← depthCheckedMapVars remaining depth var fn
      let arg' ← depthCheckedMapVars remaining depth var arg
      pure (.app fn' arg')
  | .lam name domain body => do
      let domain' ← depthCheckedMapVars remaining depth var domain
      if remaining == 0 then none else do
        let body' ← depthCheckedMapVars (remaining - 1) (depth + 1) var body
        pure (.lam name domain' body')
  | .pi name domain codomain => do
      let domain' ← depthCheckedMapVars remaining depth var domain
      if remaining == 0 then none else do
        let codomain' ← depthCheckedMapVars (remaining - 1) (depth + 1) var codomain
        pure (.pi name domain' codomain')
  | .letE name ty value body => do
      let ty' ← depthCheckedMapVars remaining depth var ty
      let value' ← depthCheckedMapVars remaining depth var value
      if remaining == 0 then none else do
        let body' ← depthCheckedMapVars (remaining - 1) (depth + 1) var body
        pure (.letE name ty' value' body')
  | .natTy => some .natTy
  | .zero => some .zero
  | .succ number => do
      let number' ← depthCheckedMapVars remaining depth var number
      pure (.succ number')
  | .natLit number => some (.natLit number)
  | .natRec motive base step target => do
      let motive' ← depthCheckedMapVars remaining depth var motive
      let base' ← depthCheckedMapVars remaining depth var base
      let step' ← depthCheckedMapVars remaining depth var step
      let target' ← depthCheckedMapVars remaining depth var target
      pure (.natRec motive' base' step' target')
  | .eq ty left right => do
      let ty' ← depthCheckedMapVars remaining depth var ty
      let left' ← depthCheckedMapVars remaining depth var left
      let right' ← depthCheckedMapVars remaining depth var right
      pure (.eq ty' left' right')
  | .refl ty value => do
      let ty' ← depthCheckedMapVars remaining depth var ty
      let value' ← depthCheckedMapVars remaining depth var value
      pure (.refl ty' value')
  | .eqRec ty left motive base target proof => do
      let ty' ← depthCheckedMapVars remaining depth var ty
      let left' ← depthCheckedMapVars remaining depth var left
      let motive' ← depthCheckedMapVars remaining depth var motive
      let base' ← depthCheckedMapVars remaining depth var base
      let target' ← depthCheckedMapVars remaining depth var target
      let proof' ← depthCheckedMapVars remaining depth var proof
      pure (.eqRec ty' left' motive' base' target' proof')
  | .empty => some .empty
  | .emptyRec motive proof => do
      let motive' ← depthCheckedMapVars remaining depth var motive
      let proof' ← depthCheckedMapVars remaining depth var proof
      pure (.emptyRec motive' proof')
  | .unit => some .unit
  | .star => some .star
  | .unitRec motive base target => do
      let motive' ← depthCheckedMapVars remaining depth var motive
      let base' ← depthCheckedMapVars remaining depth var base
      let target' ← depthCheckedMapVars remaining depth var target
      pure (.unitRec motive' base' target')
  | .sigma domain codomain => do
      let domain' ← depthCheckedMapVars remaining depth var domain
      if remaining == 0 then none else do
        let codomain' ← depthCheckedMapVars (remaining - 1) (depth + 1) var codomain
        pure (.sigma domain' codomain')
  | .sigmaRec sigmaTy motive branch target => do
      let sigmaTy' ← depthCheckedMapVars remaining depth var sigmaTy
      let motive' ← depthCheckedMapVars remaining depth var motive
      let branch' ← depthCheckedMapVars remaining depth var branch
      let target' ← depthCheckedMapVars remaining depth var target
      pure (.sigmaRec sigmaTy' motive' branch' target')
  | .pair sigmaTy first second => do
      let sigmaTy' ← depthCheckedMapVars remaining depth var sigmaTy
      let first' ← depthCheckedMapVars remaining depth var first
      let second' ← depthCheckedMapVars remaining depth var second
      pure (.pair sigmaTy' first' second')
  | .fst pair => do
      let pair' ← depthCheckedMapVars remaining depth var pair
      pure (.fst pair')
  | .snd pair => do
      let pair' ← depthCheckedMapVars remaining depth var pair
      pure (.snd pair')
  | .sum left right => do
      let left' ← depthCheckedMapVars remaining depth var left
      let right' ← depthCheckedMapVars remaining depth var right
      pure (.sum left' right')
  | .inl sumTy value => do
      let sumTy' ← depthCheckedMapVars remaining depth var sumTy
      let value' ← depthCheckedMapVars remaining depth var value
      pure (.inl sumTy' value')
  | .inr sumTy value => do
      let sumTy' ← depthCheckedMapVars remaining depth var sumTy
      let value' ← depthCheckedMapVars remaining depth var value
      pure (.inr sumTy' value')
  | .sumRec motive leftCase rightCase target => do
      let motive' ← depthCheckedMapVars remaining depth var motive
      let leftCase' ← depthCheckedMapVars remaining depth var leftCase
      let rightCase' ← depthCheckedMapVars remaining depth var rightCase
      let target' ← depthCheckedMapVars remaining depth var target
      pure (.sumRec motive' leftCase' rightCase' target')

theorem depthCheckedMapVars_sound {remaining depth : Nat} {var : Nat → Nat → RustTerm}
    {term : RustTerm} (hsafe : mapVarsDepthSafe remaining term) :
    depthCheckedMapVars remaining depth var term = some (mapVars term var depth) := by
  induction term generalizing remaining depth <;>
    simp_all [depthCheckedMapVars, mapVarsDepthSafe, mapVars] <;> omega

private theorem exists_eq_some_iff_isSome {α : Type} {option : Option α} :
    (∃ value, option = some value) ↔ option.isSome = true := by
  cases option <;> simp

theorem depthCheckedMapVars_isSome_iff {remaining depth : Nat}
    {var : Nat → Nat → RustTerm} {term : RustTerm} :
    (depthCheckedMapVars remaining depth var term).isSome = true ↔
      mapVarsDepthSafe remaining term := by
  induction term generalizing remaining depth with
  | lam name domain body ihDomain ihBody =>
      by_cases hzero : remaining = 0
      · simp [depthCheckedMapVars, mapVarsDepthSafe, hzero]
      · have hpos : 0 < remaining := Nat.pos_of_ne_zero hzero
        simp [depthCheckedMapVars, mapVarsDepthSafe, hzero, hpos,
          ihDomain, ihBody, Option.isSome_bind, Option.any_eq_true,
          exists_eq_some_iff_isSome]
  | pi name domain codomain ihDomain ihCodomain =>
      by_cases hzero : remaining = 0
      · simp [depthCheckedMapVars, mapVarsDepthSafe, hzero]
      · have hpos : 0 < remaining := Nat.pos_of_ne_zero hzero
        simp [depthCheckedMapVars, mapVarsDepthSafe, hzero, hpos,
          ihDomain, ihCodomain, Option.isSome_bind, Option.any_eq_true,
          exists_eq_some_iff_isSome]
  | letE name ty value body ihTy ihValue ihBody =>
      by_cases hzero : remaining = 0
      · simp [depthCheckedMapVars, mapVarsDepthSafe, hzero]
      · have hpos : 0 < remaining := Nat.pos_of_ne_zero hzero
        simp [depthCheckedMapVars, mapVarsDepthSafe, hzero, hpos,
          ihTy, ihValue, ihBody, Option.isSome_bind, Option.any_eq_true,
          exists_eq_some_iff_isSome]
  | sigma domain codomain ihDomain ihCodomain =>
      by_cases hzero : remaining = 0
      · simp [depthCheckedMapVars, mapVarsDepthSafe, hzero]
      · have hpos : 0 < remaining := Nat.pos_of_ne_zero hzero
        simp [depthCheckedMapVars, mapVarsDepthSafe, hzero, hpos,
          ihDomain, ihCodomain, Option.isSome_bind, Option.any_eq_true,
          exists_eq_some_iff_isSome]
  | _ =>
      simp_all [depthCheckedMapVars, mapVarsDepthSafe,
        Option.isSome_bind, Option.any_eq_true, exists_eq_some_iff_isSome]

private theorem binder_budget_succ_iff (remaining depth : Nat) :
    (remaining > 0 ∧ depth ≤ remaining - 1) ↔ depth + 1 ≤ remaining := by
  omega

theorem mapVarsDepthSafe_iff_maxBinderDepth {term : RustTerm} {remaining : Nat} :
    mapVarsDepthSafe remaining term ↔ maxBinderDepth term ≤ remaining := by
  induction term generalizing remaining <;>
    simp_all [mapVarsDepthSafe, maxBinderDepth, maxList, Nat.max_le,
      binder_budget_succ_iff] <;> omega

theorem mapVarsDepthSafe_iff_absolute_bound (term : RustTerm)
    (maxDepth cutoff : Nat) :
    cutoff ≤ maxDepth ∧ mapVarsDepthSafe (maxDepth - cutoff) term ↔
      cutoff + maxBinderDepth term ≤ maxDepth := by
  rw [mapVarsDepthSafe_iff_maxBinderDepth]
  omega

theorem depthCheckedMapVars_lift {maxDepth cutoff amount : Nat} (term : RustTerm)
    (hfit : cutoff + maxBinderDepth term ≤ maxDepth) :
    depthCheckedMapVars (maxDepth - cutoff) cutoff
      (fun index depth => if index < depth then .bound index else .bound (index + amount))
      term = some (lift term cutoff amount) := by
  have hsafe : mapVarsDepthSafe (maxDepth - cutoff) term :=
    ((mapVarsDepthSafe_iff_absolute_bound term maxDepth cutoff).2 hfit).2
  simpa [lift] using depthCheckedMapVars_sound hsafe

theorem maxBinderDepth_lam_body_le (name : String) (domain body : RustTerm) :
    maxBinderDepth body + 1 ≤ maxBinderDepth (.lam name domain body) := by
  simp [maxBinderDepth, maxList]
  exact Nat.le_max_right _ _

theorem maxBinderDepth_pi_body_le (name : String) (domain body : RustTerm) :
    maxBinderDepth body + 1 ≤ maxBinderDepth (.pi name domain body) := by
  simp [maxBinderDepth, maxList]
  exact Nat.le_max_right _ _

theorem maxBinderDepth_let_body_le (name : String) (ty value body : RustTerm) :
    maxBinderDepth body + 1 ≤ maxBinderDepth (.letE name ty value body) := by
  simp [maxBinderDepth, maxList]
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem maxBinderDepth_sigma_codomain_le (domain codomain : RustTerm) :
    maxBinderDepth codomain + 1 ≤ maxBinderDepth (.sigma domain codomain) := by
  simp [maxBinderDepth, maxList]
  exact Nat.le_max_right _ _

theorem maxBinderDepth_lam_body_fits {maxDepth depth : Nat}
    (name : String) (domain body : RustTerm)
    (hfit : depth + maxBinderDepth (.lam name domain body) ≤ maxDepth) :
    depth + 1 + maxBinderDepth body ≤ maxDepth := by
  have hbody := maxBinderDepth_lam_body_le name domain body
  omega

theorem maxBinderDepth_pi_body_fits {maxDepth depth : Nat}
    (name : String) (domain body : RustTerm)
    (hfit : depth + maxBinderDepth (.pi name domain body) ≤ maxDepth) :
    depth + 1 + maxBinderDepth body ≤ maxDepth := by
  have hbody := maxBinderDepth_pi_body_le name domain body
  omega

theorem maxBinderDepth_let_body_fits {maxDepth depth : Nat}
    (name : String) (ty value body : RustTerm)
    (hfit : depth + maxBinderDepth (.letE name ty value body) ≤ maxDepth) :
    depth + 1 + maxBinderDepth body ≤ maxDepth := by
  have hbody := maxBinderDepth_let_body_le name ty value body
  omega

theorem maxBinderDepth_sigma_codomain_fits {maxDepth depth : Nat}
    (domain codomain : RustTerm)
    (hfit : depth + maxBinderDepth (.sigma domain codomain) ≤ maxDepth) :
    depth + 1 + maxBinderDepth codomain ≤ maxDepth := by
  have hcodomain := maxBinderDepth_sigma_codomain_le domain codomain
  omega

/-- Greatest bound-variable index in a term, with zero as the empty default. -/
def maxBoundIndex (term : RustTerm) : Nat := maxList (boundIndices term)

/-- Per-occurrence index safety for the recursive shift callback. At each
bound node it checks the mathematical result that Rust `checked_add_signed`
and C# `AddIndex` must accept, using the traversal's current binder depth. -/
def mapVarsIndexSafe (maxIndex amount depth : Nat) : RustTerm → Prop
  | .sort _ | .const _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => True
  | .bound index => if index < depth then index ≤ maxIndex else index + amount ≤ maxIndex
  | .app fn arg => mapVarsIndexSafe maxIndex amount depth fn ∧ mapVarsIndexSafe maxIndex amount depth arg
  | .lam _ domain body | .pi _ domain body | .sigma domain body =>
      mapVarsIndexSafe maxIndex amount depth domain ∧
        mapVarsIndexSafe maxIndex amount (depth + 1) body
  | .letE _ ty value body =>
      mapVarsIndexSafe maxIndex amount depth ty ∧
        mapVarsIndexSafe maxIndex amount depth value ∧
        mapVarsIndexSafe maxIndex amount (depth + 1) body
  | .succ number | .fst number | .snd number => mapVarsIndexSafe maxIndex amount depth number
  | .natRec motive base step target =>
      mapVarsIndexSafe maxIndex amount depth motive ∧
        mapVarsIndexSafe maxIndex amount depth base ∧
        mapVarsIndexSafe maxIndex amount depth step ∧
        mapVarsIndexSafe maxIndex amount depth target
  | .eq ty left right =>
      mapVarsIndexSafe maxIndex amount depth ty ∧
        mapVarsIndexSafe maxIndex amount depth left ∧
        mapVarsIndexSafe maxIndex amount depth right
  | .refl ty value =>
      mapVarsIndexSafe maxIndex amount depth ty ∧
        mapVarsIndexSafe maxIndex amount depth value
  | .eqRec ty left motive base target proof =>
      mapVarsIndexSafe maxIndex amount depth ty ∧
        mapVarsIndexSafe maxIndex amount depth left ∧
        mapVarsIndexSafe maxIndex amount depth motive ∧
        mapVarsIndexSafe maxIndex amount depth base ∧
        mapVarsIndexSafe maxIndex amount depth target ∧
        mapVarsIndexSafe maxIndex amount depth proof
  | .emptyRec motive proof =>
      mapVarsIndexSafe maxIndex amount depth motive ∧
        mapVarsIndexSafe maxIndex amount depth proof
  | .unitRec motive base target =>
      mapVarsIndexSafe maxIndex amount depth motive ∧
        mapVarsIndexSafe maxIndex amount depth base ∧
        mapVarsIndexSafe maxIndex amount depth target
  | .pair sigmaTy first second =>
      mapVarsIndexSafe maxIndex amount depth sigmaTy ∧
        mapVarsIndexSafe maxIndex amount depth first ∧
        mapVarsIndexSafe maxIndex amount depth second
  | .sigmaRec sigmaTy motive branch target =>
      mapVarsIndexSafe maxIndex amount depth sigmaTy ∧
        mapVarsIndexSafe maxIndex amount depth motive ∧
        mapVarsIndexSafe maxIndex amount depth branch ∧
        mapVarsIndexSafe maxIndex amount depth target
  | .sum left right | .inl left right | .inr left right =>
      mapVarsIndexSafe maxIndex amount depth left ∧
        mapVarsIndexSafe maxIndex amount depth right
  | .sumRec motive leftCase rightCase target =>
      mapVarsIndexSafe maxIndex amount depth motive ∧
        mapVarsIndexSafe maxIndex amount depth leftCase ∧
        mapVarsIndexSafe maxIndex amount depth rightCase ∧
        mapVarsIndexSafe maxIndex amount depth target

/-- Recursive executable-style check for every variable callback. It uses the
same scalar checked-index operation as the ports and follows their field and
binder traversal order. -/
def shiftIndicesCheck (maxIndex amount depth : Nat) : RustTerm → Bool
  | .sort _ | .const _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => true
  | .bound index => decide (index ≤ maxIndex) && (checkedLiftIndex maxIndex index depth amount).isSome
  | .app fn arg => shiftIndicesCheck maxIndex amount depth fn && shiftIndicesCheck maxIndex amount depth arg
  | .lam _ domain body =>
      shiftIndicesCheck maxIndex amount depth domain &&
        shiftIndicesCheck maxIndex amount (depth + 1) body
  | .pi _ domain body =>
      shiftIndicesCheck maxIndex amount depth domain &&
        shiftIndicesCheck maxIndex amount (depth + 1) body
  | .sigma domain codomain =>
      shiftIndicesCheck maxIndex amount depth domain &&
        shiftIndicesCheck maxIndex amount (depth + 1) codomain
  | .sigmaRec sigmaTy motive branch target =>
      shiftIndicesCheck maxIndex amount depth sigmaTy &&
        shiftIndicesCheck maxIndex amount depth motive &&
        shiftIndicesCheck maxIndex amount depth branch &&
        shiftIndicesCheck maxIndex amount depth target
  | .letE _ ty value body =>
      shiftIndicesCheck maxIndex amount depth ty &&
        shiftIndicesCheck maxIndex amount depth value &&
        shiftIndicesCheck maxIndex amount (depth + 1) body
  | .succ number => shiftIndicesCheck maxIndex amount depth number
  | .fst pair => shiftIndicesCheck maxIndex amount depth pair
  | .snd pair => shiftIndicesCheck maxIndex amount depth pair
  | .natRec motive base step target =>
      shiftIndicesCheck maxIndex amount depth motive &&
        shiftIndicesCheck maxIndex amount depth base &&
        shiftIndicesCheck maxIndex amount depth step &&
        shiftIndicesCheck maxIndex amount depth target
  | .eq ty left right =>
      shiftIndicesCheck maxIndex amount depth ty &&
        shiftIndicesCheck maxIndex amount depth left &&
        shiftIndicesCheck maxIndex amount depth right
  | .refl ty value =>
      shiftIndicesCheck maxIndex amount depth ty && shiftIndicesCheck maxIndex amount depth value
  | .eqRec ty left motive base target proof =>
      shiftIndicesCheck maxIndex amount depth ty &&
        shiftIndicesCheck maxIndex amount depth left &&
        shiftIndicesCheck maxIndex amount depth motive &&
        shiftIndicesCheck maxIndex amount depth base &&
        shiftIndicesCheck maxIndex amount depth target &&
        shiftIndicesCheck maxIndex amount depth proof
  | .emptyRec motive proof =>
      shiftIndicesCheck maxIndex amount depth motive &&
        shiftIndicesCheck maxIndex amount depth proof
  | .unitRec motive base target =>
      shiftIndicesCheck maxIndex amount depth motive &&
        shiftIndicesCheck maxIndex amount depth base &&
        shiftIndicesCheck maxIndex amount depth target
  | .pair sigmaTy first second =>
      shiftIndicesCheck maxIndex amount depth sigmaTy &&
        shiftIndicesCheck maxIndex amount depth first &&
        shiftIndicesCheck maxIndex amount depth second
  | .sum left right =>
      shiftIndicesCheck maxIndex amount depth left && shiftIndicesCheck maxIndex amount depth right
  | .inl sumTy value =>
      shiftIndicesCheck maxIndex amount depth sumTy && shiftIndicesCheck maxIndex amount depth value
  | .inr sumTy value =>
      shiftIndicesCheck maxIndex amount depth sumTy && shiftIndicesCheck maxIndex amount depth value
  | .sumRec motive leftCase rightCase target =>
      shiftIndicesCheck maxIndex amount depth motive &&
        shiftIndicesCheck maxIndex amount depth leftCase &&
        shiftIndicesCheck maxIndex amount depth rightCase &&
        shiftIndicesCheck maxIndex amount depth target

theorem shiftIndicesCheck_iff_indexSafe {maxIndex amount depth : Nat}
    {term : RustTerm} :
    shiftIndicesCheck maxIndex amount depth term = true ↔
      mapVarsIndexSafe maxIndex amount depth term := by
  induction term generalizing depth with
  | bound index =>
      by_cases hlocal : index < depth <;>
        simp [shiftIndicesCheck, mapVarsIndexSafe, checkedLiftIndex, hlocal] <;> omega
  | _ => simp_all [shiftIndicesCheck, mapVarsIndexSafe, checkedLiftIndex, and_assoc]


/-- Signed-shift safety at every bound-variable callback, including capture
avoidance and the fixed-width output bound. The signed amount is assumed to be
representable by the target port's shift parameter. -/
def mapVarsSignedIndexSafe (maxIndex depth : Nat) (delta : Int) : RustTerm → Prop
  | .sort _ | .const _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => True
  | .bound index => if index < depth then True else
      (depth : Int) ≤ (index : Int) + delta ∧ (index : Int) + delta ≤ (maxIndex : Int)
  | .app fn arg => mapVarsSignedIndexSafe maxIndex depth delta fn ∧ mapVarsSignedIndexSafe maxIndex depth delta arg
  | .lam _ domain body | .pi _ domain body | .sigma domain body =>
      mapVarsSignedIndexSafe maxIndex depth delta domain ∧
        mapVarsSignedIndexSafe maxIndex (depth + 1) delta body
  | .letE _ ty value body =>
      mapVarsSignedIndexSafe maxIndex depth delta ty ∧
        mapVarsSignedIndexSafe maxIndex depth delta value ∧
        mapVarsSignedIndexSafe maxIndex (depth + 1) delta body
  | .succ number | .fst number | .snd number => mapVarsSignedIndexSafe maxIndex depth delta number
  | .natRec motive base step target =>
      mapVarsSignedIndexSafe maxIndex depth delta motive ∧
        mapVarsSignedIndexSafe maxIndex depth delta base ∧
        mapVarsSignedIndexSafe maxIndex depth delta step ∧
        mapVarsSignedIndexSafe maxIndex depth delta target
  | .eq ty left right =>
      mapVarsSignedIndexSafe maxIndex depth delta ty ∧
        mapVarsSignedIndexSafe maxIndex depth delta left ∧
        mapVarsSignedIndexSafe maxIndex depth delta right
  | .refl ty value =>
      mapVarsSignedIndexSafe maxIndex depth delta ty ∧
        mapVarsSignedIndexSafe maxIndex depth delta value
  | .eqRec ty left motive base target proof =>
      mapVarsSignedIndexSafe maxIndex depth delta ty ∧
        mapVarsSignedIndexSafe maxIndex depth delta left ∧
        mapVarsSignedIndexSafe maxIndex depth delta motive ∧
        mapVarsSignedIndexSafe maxIndex depth delta base ∧
        mapVarsSignedIndexSafe maxIndex depth delta target ∧
        mapVarsSignedIndexSafe maxIndex depth delta proof
  | .emptyRec motive proof =>
      mapVarsSignedIndexSafe maxIndex depth delta motive ∧
        mapVarsSignedIndexSafe maxIndex depth delta proof
  | .unitRec motive base target =>
      mapVarsSignedIndexSafe maxIndex depth delta motive ∧
        mapVarsSignedIndexSafe maxIndex depth delta base ∧
        mapVarsSignedIndexSafe maxIndex depth delta target
  | .pair sigmaTy first second =>
      mapVarsSignedIndexSafe maxIndex depth delta sigmaTy ∧
        mapVarsSignedIndexSafe maxIndex depth delta first ∧
        mapVarsSignedIndexSafe maxIndex depth delta second
  | .sigmaRec sigmaTy motive branch target =>
      mapVarsSignedIndexSafe maxIndex depth delta sigmaTy ∧
        mapVarsSignedIndexSafe maxIndex depth delta motive ∧
        mapVarsSignedIndexSafe maxIndex depth delta branch ∧
        mapVarsSignedIndexSafe maxIndex depth delta target
  | .sum left right | .inl left right | .inr left right =>
      mapVarsSignedIndexSafe maxIndex depth delta left ∧
        mapVarsSignedIndexSafe maxIndex depth delta right
  | .sumRec motive leftCase rightCase target =>
      mapVarsSignedIndexSafe maxIndex depth delta motive ∧
        mapVarsSignedIndexSafe maxIndex depth delta leftCase ∧
        mapVarsSignedIndexSafe maxIndex depth delta rightCase ∧
        mapVarsSignedIndexSafe maxIndex depth delta target


/-- Executable Boolean safety check for the signed shift callback, following
Rust/C# field order and binder-depth changes. -/
def signedShiftIndicesCheck (maxIndex depth : Nat) (delta : Int) : RustTerm → Bool
  | .sort _ | .const _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => true
  | .bound index => (checkedShiftIndex maxIndex index depth delta).isSome
  | .app fn arg => signedShiftIndicesCheck maxIndex depth delta fn &&
      signedShiftIndicesCheck maxIndex depth delta arg
  | .lam _ domain body => signedShiftIndicesCheck maxIndex depth delta domain &&
      signedShiftIndicesCheck maxIndex (depth + 1) delta body
  | .pi _ domain codomain => signedShiftIndicesCheck maxIndex depth delta domain &&
      signedShiftIndicesCheck maxIndex (depth + 1) delta codomain
  | .letE _ ty value body => signedShiftIndicesCheck maxIndex depth delta ty &&
      signedShiftIndicesCheck maxIndex depth delta value &&
      signedShiftIndicesCheck maxIndex (depth + 1) delta body
  | .succ number => signedShiftIndicesCheck maxIndex depth delta number
  | .natRec motive base step target =>
      signedShiftIndicesCheck maxIndex depth delta motive &&
      signedShiftIndicesCheck maxIndex depth delta base &&
      signedShiftIndicesCheck maxIndex depth delta step &&
      signedShiftIndicesCheck maxIndex depth delta target
  | .eq ty left right => signedShiftIndicesCheck maxIndex depth delta ty &&
      signedShiftIndicesCheck maxIndex depth delta left &&
      signedShiftIndicesCheck maxIndex depth delta right
  | .refl ty value => signedShiftIndicesCheck maxIndex depth delta ty &&
      signedShiftIndicesCheck maxIndex depth delta value
  | .eqRec ty left motive base target proof =>
      signedShiftIndicesCheck maxIndex depth delta ty &&
      signedShiftIndicesCheck maxIndex depth delta left &&
      signedShiftIndicesCheck maxIndex depth delta motive &&
      signedShiftIndicesCheck maxIndex depth delta base &&
      signedShiftIndicesCheck maxIndex depth delta target &&
      signedShiftIndicesCheck maxIndex depth delta proof
  | .emptyRec motive proof => signedShiftIndicesCheck maxIndex depth delta motive &&
      signedShiftIndicesCheck maxIndex depth delta proof
  | .unitRec motive base target => signedShiftIndicesCheck maxIndex depth delta motive &&
      signedShiftIndicesCheck maxIndex depth delta base &&
      signedShiftIndicesCheck maxIndex depth delta target
  | .sigma domain codomain => signedShiftIndicesCheck maxIndex depth delta domain &&
      signedShiftIndicesCheck maxIndex (depth + 1) delta codomain
  | .sigmaRec sigmaTy motive branch target =>
      signedShiftIndicesCheck maxIndex depth delta sigmaTy &&
        signedShiftIndicesCheck maxIndex depth delta motive &&
        signedShiftIndicesCheck maxIndex depth delta branch &&
        signedShiftIndicesCheck maxIndex depth delta target
  | .pair sigmaTy first second => signedShiftIndicesCheck maxIndex depth delta sigmaTy &&
      signedShiftIndicesCheck maxIndex depth delta first &&
      signedShiftIndicesCheck maxIndex depth delta second
  | .fst pair => signedShiftIndicesCheck maxIndex depth delta pair
  | .snd pair => signedShiftIndicesCheck maxIndex depth delta pair
  | .sum left right => signedShiftIndicesCheck maxIndex depth delta left &&
      signedShiftIndicesCheck maxIndex depth delta right
  | .inl sumTy value => signedShiftIndicesCheck maxIndex depth delta sumTy &&
      signedShiftIndicesCheck maxIndex depth delta value
  | .inr sumTy value => signedShiftIndicesCheck maxIndex depth delta sumTy &&
      signedShiftIndicesCheck maxIndex depth delta value
  | .sumRec motive leftCase rightCase target =>
      signedShiftIndicesCheck maxIndex depth delta motive &&
      signedShiftIndicesCheck maxIndex depth delta leftCase &&
      signedShiftIndicesCheck maxIndex depth delta rightCase &&
      signedShiftIndicesCheck maxIndex depth delta target

theorem signedShiftIndicesCheck_iff_indexSafe {maxIndex depth : Nat}
    {delta : Int} {term : RustTerm} :
    signedShiftIndicesCheck maxIndex depth delta term = true ↔
      mapVarsSignedIndexSafe maxIndex depth delta term := by
  induction term generalizing depth with
  | bound index =>
      by_cases hlocal : index < depth <;>
        simp [signedShiftIndicesCheck, mapVarsSignedIndexSafe,
          checkedShiftIndex, hlocal]
  | _ =>
      simp_all [signedShiftIndicesCheck, mapVarsSignedIndexSafe,
        checkedShiftIndex, and_assoc]

/-- Option-returning model for the recursive implementation of signed shift.
The recursion budget abstracts over the port's checked binder-depth increments;
`mapVarsSignedIndexSafe` models the variable callback's checked arithmetic. -/
def checkedSignedShiftMapVars (maxIndex remaining cutoff : Nat) (delta : Int)
    (term : RustTerm) : Option RustTerm :=
  if signedShiftIndicesCheck maxIndex cutoff delta term then
    depthCheckedMapVars remaining cutoff
      (fun index depth =>
        if index < depth then .bound index
        else .bound ((index : Int) + delta).toNat) term
  else none

theorem checkedSignedShiftMapVars_sound {maxIndex remaining cutoff : Nat}
    {delta : Int} {term : RustTerm}
    (hindex : mapVarsSignedIndexSafe maxIndex cutoff delta term)
    (hdepth : mapVarsDepthSafe remaining term) :
    checkedSignedShiftMapVars maxIndex remaining cutoff delta term =
      some (mapVars term
        (fun index depth =>
          if index < depth then .bound index
          else .bound ((index : Int) + delta).toNat) cutoff) := by
  have hcheck := (signedShiftIndicesCheck_iff_indexSafe).2 hindex
  simp [checkedSignedShiftMapVars, hcheck, depthCheckedMapVars_sound hdepth]

theorem checkedSignedShiftMapVars_isSome_iff {maxIndex remaining cutoff : Nat}
    {delta : Int} {term : RustTerm} :
    (checkedSignedShiftMapVars maxIndex remaining cutoff delta term).isSome = true ↔
      signedShiftIndicesCheck maxIndex cutoff delta term = true ∧
        mapVarsDepthSafe remaining term := by
  by_cases hcheck : signedShiftIndicesCheck maxIndex cutoff delta term = true
  · simp [checkedSignedShiftMapVars, hcheck, depthCheckedMapVars_isSome_iff]
  · simp [checkedSignedShiftMapVars, hcheck]

theorem checkedSignedShiftMapVars_positive_lift {maxIndex remaining depth : Nat}
    {term : RustTerm}
    (hindex : mapVarsSignedIndexSafe maxIndex 0 (Int.ofNat depth) term)
    (hdepth : mapVarsDepthSafe remaining term) :
    checkedSignedShiftMapVars maxIndex remaining 0 (Int.ofNat depth) term =
      some (lift term 0 depth) := by
  rw [checkedSignedShiftMapVars_sound hindex hdepth]
  congr 1


theorem checkedSignedShiftMapVars_nested_decrement :
    checkedSignedShiftMapVars 100 10 0 (-1)
      (.lam "x" .natTy (.bound 2)) = some (.lam "x" .natTy (.bound 1)) := by
  decide

theorem checkedSignedShiftMapVars_rejects_capture :
    checkedSignedShiftMapVars 100 10 0 (-1)
      (.lam "x" .natTy (.bound 1)) = none := by
  decide

@[simp] private theorem forall_mem_append_iff {α : Type} (left right : List α)
    (property : α → Prop) :
    (∀ item ∈ left ++ right, property item) ↔
      (∀ item ∈ left, property item) ∧ (∀ item ∈ right, property item) := by
  constructor
  · intro h
    exact ⟨fun item hitem => h item (by simp [hitem]),
      fun item hitem => h item (by simp [hitem])⟩
  · rintro ⟨hleft, hright⟩ item hitem
    simp only [List.mem_append] at hitem
    rcases hitem with hitem | hitem
    · exact hleft item hitem
    · exact hright item hitem

@[simp] private theorem forall_imp_or_iff {α : Type} (left right : α → Prop)
    (property : α → Prop) :
    (∀ item, left item → property item) ∧ (∀ item, right item → property item) ↔
      ∀ item, left item ∨ right item → property item := by
  constructor
  · rintro ⟨hleft, hright⟩ item (hitem | hitem)
    · exact hleft item hitem
    · exact hright item hitem
  · intro h
    exact ⟨fun item hitem => h item (Or.inl hitem),
      fun item hitem => h item (Or.inr hitem)⟩

theorem mapVarsIndexSafe_iff_outputBounds {maxIndex amount depth : Nat}
    {term : RustTerm} :
    mapVarsIndexSafe maxIndex amount depth term ↔
      ∀ index ∈ boundIndices (lift term depth amount), index ≤ maxIndex := by
  induction term generalizing depth with
  | bound index =>
      by_cases h : index < depth <;>
        simp [mapVarsIndexSafe, boundIndices, lift, mapVars, h]
  | _ => simp_all [mapVarsIndexSafe, boundIndices, lift, mapVars]

/-- Combined option-returning shift model. It rejects a term if any recursive
variable callback would exceed the machine index bound, then executes the
depth-checked traversal using the corresponding mathematical shift callback. -/
def checkedShiftMapVars (maxIndex remaining depth amount : Nat) (term : RustTerm) :
    Option RustTerm :=
  if shiftIndicesCheck maxIndex amount depth term then
    depthCheckedMapVars remaining depth
      (fun index currentDepth =>
        if index < currentDepth then .bound index else .bound (index + amount)) term
  else none

theorem checkedShiftMapVars_sound {maxIndex remaining depth amount : Nat}
    {term : RustTerm} (hindex : mapVarsIndexSafe maxIndex amount depth term)
    (hdepth : mapVarsDepthSafe remaining term) :
    checkedShiftMapVars maxIndex remaining depth amount term =
      some (mapVars term
        (fun index currentDepth =>
          if index < currentDepth then .bound index else .bound (index + amount)) depth) := by
  have hcheck := (shiftIndicesCheck_iff_indexSafe).2 hindex
  simp [checkedShiftMapVars, hcheck, depthCheckedMapVars_sound hdepth]

theorem checkedShiftMapVars_lift {maxIndex maxDepth cutoff amount : Nat}
    {term : RustTerm} (hindex : mapVarsIndexSafe maxIndex amount cutoff term)
    (hdepth : mapVarsDepthSafe (maxDepth - cutoff) term) :
    checkedShiftMapVars maxIndex (maxDepth - cutoff) cutoff amount term =
      some (lift term cutoff amount) := by
  simpa [lift] using checkedShiftMapVars_sound hindex hdepth

private theorem mem_le_fold_max (indices : List Nat) (index : Nat)
    (hmem : index ∈ indices) : index ≤ maxList indices := by
  induction indices with
  | nil => simp at hmem
  | cons head tail ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · subst head
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih htail) (Nat.le_max_right _ _)

private theorem fold_max_le_of_forall_mem (indices : List Nat) (bound : Nat)
    (hfit : ∀ index ∈ indices, index ≤ bound) :
    maxList indices ≤ bound := by
  induction indices with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
      have hhead : head ≤ bound := hfit head (by simp)
      have htail : ∀ index ∈ tail, index ≤ bound := by
        intro index hmem
        exact hfit index (by simp [hmem])
      exact Nat.max_le.mpr ⟨hhead, ih htail⟩

/-- The maximum-index check is exactly the pointwise bound required by the
recursive variable callback: it succeeds iff every occurrence fits. -/
theorem maxBoundIndex_le_iff_forall {term : RustTerm} {maxIndex : Nat} :
    maxBoundIndex term ≤ maxIndex ↔
      ∀ index ∈ boundIndices term, index ≤ maxIndex := by
  constructor
  · intro h index hmem
    exact Nat.le_trans (mem_le_fold_max _ _ hmem) h
  · intro h
    exact fold_max_le_of_forall_mem _ _ h

theorem mapVarsIndexSafe_iff_maxBoundIndex {maxIndex amount depth : Nat}
    {term : RustTerm} :
    mapVarsIndexSafe maxIndex amount depth term ↔
      maxBoundIndex (lift term depth amount) ≤ maxIndex := by
  rw [mapVarsIndexSafe_iff_outputBounds, maxBoundIndex_le_iff_forall]

/-- A positive signed-shift check plus representable inputs gives the ordinary
index bound for the resulting positive lift. -/
theorem mapVarsIndexSafe_of_positive_signed {maxIndex amount depth : Nat}
    {term : RustTerm}
    (hsource : maxBoundIndex term ≤ maxIndex)
    (hsigned : mapVarsSignedIndexSafe maxIndex depth (Int.ofNat amount) term) :
    mapVarsIndexSafe maxIndex amount depth term := by
  induction term generalizing depth <;>
    simp_all [mapVarsIndexSafe, mapVarsSignedIndexSafe, maxBoundIndex_le_iff_forall,
      boundIndices] <;> omega

theorem checkedShiftMapVars_lift_of_callbackSafety
    {maxIndex maxDepth cutoff amount : Nat} {term : RustTerm}
    (hindex : mapVarsIndexSafe maxIndex amount cutoff term)
    (hdepth : mapVarsDepthSafe (maxDepth - cutoff) term) :
    checkedShiftMapVars maxIndex (maxDepth - cutoff) cutoff amount term =
      some (lift term cutoff amount) := by
  exact checkedShiftMapVars_lift hindex hdepth

/-- Whole-term checked lifting specification. It separately bounds all
resulting indices, recursive binder-depth increments, and Rust's signed shift
amount. -/
def checkedLift (maxIndex maxDepth maxShift : Nat) (term : RustTerm) (cutoff amount : Nat) :
    Option RustTerm :=
  if amount ≤ maxShift ∧ cutoff + maxBinderDepth term ≤ maxDepth ∧
      maxBoundIndex (lift term cutoff amount) ≤ maxIndex then
    some (lift term cutoff amount)
  else none

/-- The checked-lift specification succeeds exactly when signed shift amount,
recursive binder depth, and all output index bounds fit. -/
theorem checkedLift_success_iff {maxIndex maxDepth maxShift cutoff amount : Nat}
    (term : RustTerm) :
    (∃ result, checkedLift maxIndex maxDepth maxShift term cutoff amount = some result) ↔
      amount ≤ maxShift ∧ cutoff + maxBinderDepth term ≤ maxDepth ∧
        maxBoundIndex (lift term cutoff amount) ≤ maxIndex := by
  simp [checkedLift]

/-- Pointwise form of whole-term success: every output bound-variable visit
must pass the scalar machine-index bound. -/
theorem checkedLift_success_occurrences_iff {maxIndex maxDepth maxShift cutoff amount : Nat}
    (term : RustTerm) :
    (∃ result, checkedLift maxIndex maxDepth maxShift term cutoff amount = some result) ↔
      amount ≤ maxShift ∧ cutoff + maxBinderDepth term ≤ maxDepth ∧
        ∀ index ∈ boundIndices (lift term cutoff amount), index ≤ maxIndex := by
  rw [checkedLift_success_iff, maxBoundIndex_le_iff_forall]

/-- Whole-term lifting succeeds exactly when every recursive traversal visit
fits the remaining depth budget, the shift amount is representable, and every
output variable index fits the target machine range. -/
theorem checkedLift_success_recursive_iff {maxIndex maxDepth maxShift cutoff amount : Nat}
    (term : RustTerm) :
    (∃ result, checkedLift maxIndex maxDepth maxShift term cutoff amount = some result) ↔
      amount ≤ maxShift ∧ cutoff ≤ maxDepth ∧
        mapVarsDepthSafe (maxDepth - cutoff) term ∧
        (∀ index ∈ boundIndices (lift term cutoff amount), index ≤ maxIndex) := by
  rw [checkedLift_success_occurrences_iff]
  constructor
  · rintro ⟨hamount, hdepth, hindices⟩
    have hsafe := (mapVarsDepthSafe_iff_absolute_bound term maxDepth cutoff).2 hdepth
    exact ⟨hamount, hsafe.1, hsafe.2, hindices⟩
  · rintro ⟨hamount, hcutoff, hsafe, hindices⟩
    have hdepth := (mapVarsDepthSafe_iff_absolute_bound term maxDepth cutoff).1
      ⟨hcutoff, hsafe⟩
    exact ⟨hamount, hdepth, hindices⟩

/-- Equivalent callback-wise formulation of checked-lift success: the depth
budget is safe at every recursive visit, and every variable callback's shifted
index fits its machine bound. -/
theorem checkedLift_success_callbackSafety_iff
    {maxIndex maxDepth maxShift cutoff amount : Nat} (term : RustTerm) :
    (∃ result, checkedLift maxIndex maxDepth maxShift term cutoff amount = some result) ↔
      amount ≤ maxShift ∧ cutoff ≤ maxDepth ∧
        mapVarsDepthSafe (maxDepth - cutoff) term ∧
        mapVarsIndexSafe maxIndex amount cutoff term := by
  rw [checkedLift_success_recursive_iff]
  rw [mapVarsIndexSafe_iff_outputBounds]

theorem checkedLift_success_runs_checkedShiftMapVars
    {maxIndex maxDepth maxShift cutoff amount : Nat} {term result : RustTerm}
    (hsuccess : checkedLift maxIndex maxDepth maxShift term cutoff amount = some result) :
    checkedShiftMapVars maxIndex (maxDepth - cutoff) cutoff amount term =
        some (lift term cutoff amount) ∧ result = lift term cutoff amount := by
  have hguards := (checkedLift_success_callbackSafety_iff term).1 ⟨result, hsuccess⟩
  rcases hguards with ⟨_, _, hdepth, hindex⟩
  have hspec := (checkedLift_success_iff term).1 ⟨result, hsuccess⟩
  have hresult : lift term cutoff amount = result := by
    simpa [checkedLift, hspec.1, hspec.2.1, hspec.2.2] using hsuccess
  exact ⟨checkedShiftMapVars_lift_of_callbackSafety hindex hdepth, hresult.symm⟩

theorem checkedLift_success_runs_depthCheckedMapVars
    {maxIndex maxDepth maxShift cutoff amount : Nat} {term result : RustTerm}
    (hsuccess : checkedLift maxIndex maxDepth maxShift term cutoff amount = some result) :
    depthCheckedMapVars (maxDepth - cutoff) cutoff
      (fun index depth => if index < depth then .bound index else .bound (index + amount))
      term = some (lift term cutoff amount) ∧ result = lift term cutoff amount := by
  by_cases hconditions : amount ≤ maxShift ∧ cutoff + maxBinderDepth term ≤ maxDepth ∧
      maxBoundIndex (lift term cutoff amount) ≤ maxIndex
  · have hresult : lift term cutoff amount = result := by
      simpa [checkedLift, hconditions] using hsuccess
    subst result
    exact ⟨depthCheckedMapVars_lift term hconditions.2.1, rfl⟩
  · simp [checkedLift, hconditions] at hsuccess

theorem erase_lift (term : RustTerm) (cutoff amount : Nat) :
    erase (lift term cutoff amount) = MiniKernel.liftBy amount cutoff (erase term) := by
  induction term generalizing cutoff with
  | sort level => rfl
  | bound index =>
      by_cases h : index < cutoff <;> simp [lift, mapVars, erase, MiniKernel.liftBy, h]
  | const name => rfl
  | app fn arg ihfn iharg =>
      change MiniKernel.Term.app (erase (lift fn cutoff amount)) (erase (lift arg cutoff amount)) =
        MiniKernel.Term.app (MiniKernel.liftBy amount cutoff (erase fn))
          (MiniKernel.liftBy amount cutoff (erase arg))
      rw [ihfn cutoff, iharg cutoff]
  | lam name domain body ihdomain ihbody =>
      change MiniKernel.Term.lam (erase (lift domain cutoff amount))
        (erase (lift body (cutoff + 1) amount)) =
        MiniKernel.Term.lam (MiniKernel.liftBy amount cutoff (erase domain))
          (MiniKernel.liftBy amount (cutoff + 1) (erase body))
      rw [ihdomain cutoff, ihbody (cutoff + 1)]
  | pi name domain codomain ihdomain ihcodomain =>
      change MiniKernel.Term.pi (erase (lift domain cutoff amount))
        (erase (lift codomain (cutoff + 1) amount)) =
        MiniKernel.Term.pi (MiniKernel.liftBy amount cutoff (erase domain))
          (MiniKernel.liftBy amount (cutoff + 1) (erase codomain))
      rw [ihdomain cutoff, ihcodomain (cutoff + 1)]
  | letE name ty value body ihty ihvalue ihbody =>
      change MiniKernel.Term.letE (erase (lift ty cutoff amount)) (erase (lift value cutoff amount))
        (erase (lift body (cutoff + 1) amount)) =
        MiniKernel.Term.letE (MiniKernel.liftBy amount cutoff (erase ty))
          (MiniKernel.liftBy amount cutoff (erase value))
          (MiniKernel.liftBy amount (cutoff + 1) (erase body))
      rw [ihty cutoff, ihvalue cutoff, ihbody (cutoff + 1)]
  | natTy => rfl
  | zero => rfl
  | succ number ih =>
      change MiniKernel.Term.succ (erase (lift number cutoff amount)) =
        MiniKernel.Term.succ (MiniKernel.liftBy amount cutoff (erase number))
      rw [ih cutoff]
  | natLit number => rfl
  | natRec motive base step target ihm ihb ihs iht =>
      change MiniKernel.Term.natRec (erase (lift motive cutoff amount)) (erase (lift base cutoff amount))
        (erase (lift step cutoff amount)) (erase (lift target cutoff amount)) =
        MiniKernel.Term.natRec (MiniKernel.liftBy amount cutoff (erase motive))
          (MiniKernel.liftBy amount cutoff (erase base))
          (MiniKernel.liftBy amount cutoff (erase step))
          (MiniKernel.liftBy amount cutoff (erase target))
      rw [ihm cutoff, ihb cutoff, ihs cutoff, iht cutoff]
  | eq ty left right iht ihl ihr =>
      change MiniKernel.Term.eq (erase (lift ty cutoff amount)) (erase (lift left cutoff amount))
        (erase (lift right cutoff amount)) =
        MiniKernel.Term.eq (MiniKernel.liftBy amount cutoff (erase ty))
          (MiniKernel.liftBy amount cutoff (erase left))
          (MiniKernel.liftBy amount cutoff (erase right))
      rw [iht cutoff, ihl cutoff, ihr cutoff]
  | refl ty value iht ihv =>
      change MiniKernel.Term.refl (erase (lift ty cutoff amount)) (erase (lift value cutoff amount)) =
        MiniKernel.Term.refl (MiniKernel.liftBy amount cutoff (erase ty))
          (MiniKernel.liftBy amount cutoff (erase value))
      rw [iht cutoff, ihv cutoff]
  | eqRec ty left motive base target proof iht ihl ihm ihb ihtarget ihp =>
      change MiniKernel.Term.eqRec (erase (lift ty cutoff amount)) (erase (lift left cutoff amount))
        (erase (lift motive cutoff amount)) (erase (lift base cutoff amount))
        (erase (lift target cutoff amount)) (erase (lift proof cutoff amount)) =
        MiniKernel.Term.eqRec (MiniKernel.liftBy amount cutoff (erase ty))
          (MiniKernel.liftBy amount cutoff (erase left))
          (MiniKernel.liftBy amount cutoff (erase motive))
          (MiniKernel.liftBy amount cutoff (erase base))
          (MiniKernel.liftBy amount cutoff (erase target))
          (MiniKernel.liftBy amount cutoff (erase proof))
      rw [iht cutoff, ihl cutoff, ihm cutoff, ihb cutoff, ihtarget cutoff, ihp cutoff]
  | empty => rfl
  | emptyRec motive proof ihm ihp =>
      change MiniKernel.Term.emptyRec (erase (lift motive cutoff amount)) (erase (lift proof cutoff amount)) =
        MiniKernel.Term.emptyRec (MiniKernel.liftBy amount cutoff (erase motive))
          (MiniKernel.liftBy amount cutoff (erase proof))
      rw [ihm cutoff, ihp cutoff]
  | unit => rfl
  | star => rfl
  | unitRec motive base target ihm ihb iht =>
      change MiniKernel.Term.unitRec (erase (lift motive cutoff amount)) (erase (lift base cutoff amount))
        (erase (lift target cutoff amount)) =
        MiniKernel.Term.unitRec (MiniKernel.liftBy amount cutoff (erase motive))
          (MiniKernel.liftBy amount cutoff (erase base))
          (MiniKernel.liftBy amount cutoff (erase target))
      rw [ihm cutoff, ihb cutoff, iht cutoff]
  | sigma domain codomain ihd ihc =>
      change MiniKernel.Term.sigma (erase (lift domain cutoff amount))
        (erase (lift codomain (cutoff + 1) amount)) =
        MiniKernel.Term.sigma (MiniKernel.liftBy amount cutoff (erase domain))
          (MiniKernel.liftBy amount (cutoff + 1) (erase codomain))
      rw [ihd cutoff, ihc (cutoff + 1)]
  | sigmaRec sigmaTy motive branch target ihSigma ihMotive ihBranch ihTarget =>
      change MiniKernel.Term.sigmaRec (erase (lift sigmaTy cutoff amount))
        (erase (lift motive cutoff amount)) (erase (lift branch cutoff amount))
        (erase (lift target cutoff amount)) =
        MiniKernel.Term.sigmaRec (MiniKernel.liftBy amount cutoff (erase sigmaTy))
          (MiniKernel.liftBy amount cutoff (erase motive))
          (MiniKernel.liftBy amount cutoff (erase branch))
          (MiniKernel.liftBy amount cutoff (erase target))
      rw [ihSigma cutoff, ihMotive cutoff, ihBranch cutoff, ihTarget cutoff]
  | pair sigmaTy first second ihs ihf ihsec =>
      change MiniKernel.Term.pair (erase (lift sigmaTy cutoff amount)) (erase (lift first cutoff amount))
        (erase (lift second cutoff amount)) =
        MiniKernel.Term.pair (MiniKernel.liftBy amount cutoff (erase sigmaTy))
          (MiniKernel.liftBy amount cutoff (erase first))
          (MiniKernel.liftBy amount cutoff (erase second))
      rw [ihs cutoff, ihf cutoff, ihsec cutoff]
  | fst pair ih =>
      change MiniKernel.Term.fst (erase (lift pair cutoff amount)) =
        MiniKernel.Term.fst (MiniKernel.liftBy amount cutoff (erase pair))
      rw [ih cutoff]
  | snd pair ih =>
      change MiniKernel.Term.snd (erase (lift pair cutoff amount)) =
        MiniKernel.Term.snd (MiniKernel.liftBy amount cutoff (erase pair))
      rw [ih cutoff]
  | sum left right ihl ihr =>
      change MiniKernel.Term.sum (erase (lift left cutoff amount)) (erase (lift right cutoff amount)) =
        MiniKernel.Term.sum (MiniKernel.liftBy amount cutoff (erase left))
          (MiniKernel.liftBy amount cutoff (erase right))
      rw [ihl cutoff, ihr cutoff]
  | inl sumTy value ihs ihv =>
      change MiniKernel.Term.inl (erase (lift sumTy cutoff amount)) (erase (lift value cutoff amount)) =
        MiniKernel.Term.inl (MiniKernel.liftBy amount cutoff (erase sumTy))
          (MiniKernel.liftBy amount cutoff (erase value))
      rw [ihs cutoff, ihv cutoff]
  | inr sumTy value ihs ihv =>
      change MiniKernel.Term.inr (erase (lift sumTy cutoff amount)) (erase (lift value cutoff amount)) =
        MiniKernel.Term.inr (MiniKernel.liftBy amount cutoff (erase sumTy))
          (MiniKernel.liftBy amount cutoff (erase value))
      rw [ihs cutoff, ihv cutoff]
  | sumRec motive leftCase rightCase target ihm ihl ihr iht =>
      change MiniKernel.Term.sumRec (erase (lift motive cutoff amount)) (erase (lift leftCase cutoff amount))
        (erase (lift rightCase cutoff amount)) (erase (lift target cutoff amount)) =
        MiniKernel.Term.sumRec (MiniKernel.liftBy amount cutoff (erase motive))
          (MiniKernel.liftBy amount cutoff (erase leftCase))
          (MiniKernel.liftBy amount cutoff (erase rightCase))
          (MiniKernel.liftBy amount cutoff (erase target))
      rw [ihm cutoff, ihl cutoff, ihr cutoff, iht cutoff]

/-- Context entries in the Rust kernel store each variable's type in the
scope where that entry was introduced. The list is innermost-first. -/
abbrev RustContext := List RustTerm

/-- A successful bounded universe increment gives the erased Sort rule with
the same successor level used by the Lean metatheory. -/
theorem erased_sort_rule_of_checked_success (context : RustContext)
    (maxLevel level next : Nat)
    (hok : checkedUniverseSucc maxLevel level = some next) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase (.sort level)) (.sort next) := by
  simp only [checkedUniverseSucc] at hok
  split at hok
  · cases hok
    exact MiniKernel.DependentPi.HasTypeConv.exact
      (MiniKernel.DependentPi.HasType.sort _ level)
  · contradiction

/-- Shape of one executable context entry. Types support variable typing;
optional values are used by Rust WHNF for let-bound variables. -/
structure RustContextEntry where
  ty : RustTerm
  value : Option RustTerm
  deriving DecidableEq, Repr

abbrev RustRuntimeContext := List RustContextEntry

/-- Executable-shaped runtime context containing assumptions only. -/
abbrev assumptionRuntimeContext (context : RustContext) : RustRuntimeContext :=
  context.map (fun ty => ({ ty := ty, value := none } : RustContextEntry))

def runtimeEntryOfDeclaration (declaration : RustDeclaration) : RustContextEntry :=
  ⟨declarationType declaration, declarationValue declaration⟩

/-- Convert each global declaration to a context entry whose terms refer to
older globals by de Bruijn index. The fold tracks the declaration prefix so
each entry is resolved in the environment where the executable validator
checks it. -/
def resolvedRuntimeContext (environment : RustEnvironment) : RustRuntimeContext :=
  let step := fun (state : RustEnvironment × RustRuntimeContext)
      (entry : String × RustDeclaration) =>
    (state.1 ++ [entry],
      runtimeEntryOfDeclaration (resolveDeclaration state.1 entry.2) :: state.2)
  (environment.foldl step ([], [])).2

theorem resolvedRuntimeContext_append_singleton
    (environment : RustEnvironment) (name : String) (declaration : RustDeclaration) :
    resolvedRuntimeContext (environment ++ [(name, declaration)]) =
      runtimeEntryOfDeclaration (resolveDeclaration environment declaration) ::
        resolvedRuntimeContext environment := by
  let step := fun (state : RustEnvironment × RustRuntimeContext)
      (entry : String × RustDeclaration) =>
    (state.1 ++ [entry],
      runtimeEntryOfDeclaration (resolveDeclaration state.1 entry.2) :: state.2)
  have foldPrefix : ∀ (entries : RustEnvironment) (state : RustEnvironment × RustRuntimeContext),
      (entries.foldl step state).1 = state.1 ++ entries := by
    intro entries
    induction entries with
    | nil => intro state; simp
    | cons entry entries ih =>
        intro state
        simp only [List.foldl_cons]
        rw [ih (step state entry)]
        simp [step, List.append_assoc]
  have hprefix : (environment.foldl step ([], [])).1 = environment := by
    simpa using foldPrefix environment ([], [])
  simp [resolvedRuntimeContext, List.foldl_append, step, hprefix]

theorem resolvedRuntimeContext_length (environment : RustEnvironment) :
    (resolvedRuntimeContext environment).length = environment.length := by
  let step := fun (state : RustEnvironment × RustRuntimeContext)
      (entry : String × RustDeclaration) =>
    (state.1 ++ [entry],
      runtimeEntryOfDeclaration (resolveDeclaration state.1 entry.2) :: state.2)
  have hlength : ∀ (entries : RustEnvironment)
      (state : RustEnvironment × RustRuntimeContext),
      (entries.foldl step state).2.length = state.2.length + entries.length := by
    intro entries
    induction entries with
    | nil => intro state; simp
    | cons head tail ih =>
        intro state
        simp only [List.foldl_cons]
        rw [ih (step state head)]
        simp [step, List.length_cons, Nat.add_assoc]
        omega
  simpa [resolvedRuntimeContext] using hlength environment ([], [])

/-- View the insertion-ordered global environment as a newest-first runtime
context. Definition values remain stored at their declaration-time scope. -/
def runtimeEnvironmentContext (environment : RustEnvironment) : RustRuntimeContext :=
  environment.foldl
    (fun context entry =>
      ⟨entry.2 |> declarationType, declarationValue entry.2⟩ :: context) []

def contextTypes (context : RustRuntimeContext) : RustContext :=
  context.map RustContextEntry.ty

def lookupRuntimeValue : RustRuntimeContext → Nat → Option RustTerm
  | [], _ => none
  | entry :: _, 0 => entry.value
  | _ :: context, index + 1 => lookupRuntimeValue context index

/-- Resolve global names in each local runtime entry at the depth where that
entry was created. Newest entries are stored at depth zero; older entries are
resolved beneath all entries newer than them. -/
def resolveLocalRuntimeContext (environment : RustEnvironment) :
    RustRuntimeContext → RustRuntimeContext
  | [] => []
  | entry :: older =>
      { ty := resolveGlobalNames environment older.length entry.ty
        value := entry.value.map (resolveGlobalNames environment older.length) } ::
        resolveLocalRuntimeContext environment older

theorem length_resolveLocalRuntimeContext (environment : RustEnvironment)
    (context : RustRuntimeContext) :
    (resolveLocalRuntimeContext environment context).length = context.length := by
  induction context with
  | nil => rfl
  | cons entry older ih => simp [resolveLocalRuntimeContext, ih]

theorem resolveLocalRuntimeContext_nil (context : RustRuntimeContext) :
    resolveLocalRuntimeContext [] context = context := by
  induction context with
  | nil => rfl
  | cons entry older ih =>
      cases entry with
      | mk ty value =>
          cases value with
          | none => simp [resolveLocalRuntimeContext,
              resolveGlobalNames_nil, ih]
          | some value =>
              simp [resolveLocalRuntimeContext, resolveGlobalNames_nil, ih]

/-- A successful value lookup is always within the local runtime prefix. -/
theorem lookupRuntimeValue_some_lt_length
    (context : RustRuntimeContext) (index : Nat) (value : RustTerm)
    (hlookup : lookupRuntimeValue context index = some value) :
    index < context.length := by
  induction context generalizing index with
  | nil => simp [lookupRuntimeValue] at hlookup
  | cons entry older ih =>
      cases index with
      | zero => simp
      | succ index =>
          have htail : lookupRuntimeValue older index = some value := hlookup
          have := ih index htail
          simp only [List.length_cons]
          omega

/-- Appending global entries does not change a lookup in the local prefix. -/
theorem lookupRuntimeValue_append_prefix
    (locals globals : RustRuntimeContext) (index : Nat) (value : RustTerm)
    (hindex : index < locals.length)
    (hlookup : lookupRuntimeValue locals index = some value) :
    lookupRuntimeValue (locals ++ globals) index = some value := by
  induction locals generalizing index with
  | nil => simp at hindex
  | cons entry older ih =>
      cases index with
      | zero => simpa [lookupRuntimeValue] using hlookup
      | succ index =>
          apply ih index (by simpa using hindex)
          exact hlookup

/-- A lookup in an appended global suffix moves past every local prefix
entry, preserving its stored value. -/
theorem lookupRuntimeValue_append_suffix
    (locals globals : RustRuntimeContext) (index : Nat) (value : RustTerm)
    (hlookup : lookupRuntimeValue globals index = some value) :
    lookupRuntimeValue (locals ++ globals) (locals.length + index) = some value := by
  induction locals with
  | nil => simpa using hlookup
  | cons entry older ih =>
      have htail := ih
      simpa [List.length_cons, lookupRuntimeValue, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using htail

/-- A local stored value remains at the same runtime index after resolving
the context, with global names interpreted at that value's home depth. -/
theorem lookupResolvedLocalRuntimeValue (environment : RustEnvironment)
    (context : RustRuntimeContext) (index : Nat) (value : RustTerm)
    (hlookup : lookupRuntimeValue context index = some value) :
    lookupRuntimeValue (resolveLocalRuntimeContext environment context) index =
      some (resolveGlobalNames environment (context.length - (index + 1)) value) := by
  induction context generalizing index with
  | nil => simp [lookupRuntimeValue] at hlookup
  | cons entry older ih =>
      cases index with
      | zero =>
          simp only [lookupRuntimeValue] at hlookup
          simp [resolveLocalRuntimeContext, lookupRuntimeValue, hlookup]
      | succ index =>
          have hlookup' : lookupRuntimeValue older index = some value := hlookup
          have ih' := ih index hlookup'
          simpa [resolveLocalRuntimeContext, lookupRuntimeValue,
            List.length_cons, Nat.add_sub_cancel_left] using ih'

/-- Resolving a local lookup remains valid when the resolved global runtime
context is appended after the local entries. -/
theorem lookupResolvedLocalRuntimeValue_inCombinedContext
    (environment : RustEnvironment) (locals globals : RustRuntimeContext)
    (index : Nat) (value : RustTerm)
    (hlookup : lookupRuntimeValue locals index = some value) :
    lookupRuntimeValue
      (resolveLocalRuntimeContext environment locals ++ globals) index =
      some (resolveGlobalNames environment (locals.length - (index + 1)) value) := by
  apply lookupRuntimeValue_append_prefix
    (locals := resolveLocalRuntimeContext environment locals)
    (globals := globals) (index := index)
    (value := resolveGlobalNames environment (locals.length - (index + 1)) value)
  · rw [length_resolveLocalRuntimeContext]
    exact lookupRuntimeValue_some_lt_length locals index value hlookup
  · exact lookupResolvedLocalRuntimeValue environment locals index value hlookup

theorem lookupIndexedDeclaration_runtimeValue (environment : RustEnvironment)
    (key : String) (index : Nat) (declaration : RustDeclaration)
    (hlookup : lookupIndexedDeclaration environment key = some (index, declaration)) :
    lookupRuntimeValue (runtimeEnvironmentContext environment) index =
      declarationValue declaration := by
  let invariant := fun (context : RustRuntimeContext)
      (found : Option (Nat × RustDeclaration)) =>
    ∀ index declaration, found = some (index, declaration) →
      lookupRuntimeValue context index = declarationValue declaration
  have foldInvariant : ∀ (entries : RustEnvironment) (context : RustRuntimeContext)
      (found : Option (Nat × RustDeclaration)), invariant context found →
      invariant
        (entries.foldl
          (fun context entry =>
            ⟨entry.2 |> declarationType, declarationValue entry.2⟩ :: context) context)
        (entries.foldl
          (fun found entry =>
            if entry.1 = key then some (0, entry.2)
            else found.map fun (index, declaration) => (index + 1, declaration)) found) := by
    intro entries
    induction entries with
    | nil => intro context found h; exact h
    | cons entry entries ih =>
      intro context found h
      cases entry with
      | mk name declaration =>
        by_cases hname : name = key
        · subst name
          have hstep : invariant
              (⟨declarationType declaration, declarationValue declaration⟩ :: context)
              (some (0, declaration)) := by
            intro index' declaration' heq
            cases index' with
            | zero =>
                simp only [Option.some.injEq, Prod.mk.injEq] at heq
                rcases heq with ⟨_, rfl⟩
                simp [lookupRuntimeValue]
            | succ index' => simp at heq
          simpa [List.foldl_cons] using ih _ _ hstep
        · have hstep : invariant
              (⟨declarationType declaration, declarationValue declaration⟩ :: context)
              (found.map fun (index, oldDeclaration) => (index + 1, oldDeclaration)) := by
            intro index' declaration' heq
            cases hfound : found with
            | none => simp [hfound] at heq
            | some old =>
              rw [hfound] at heq
              cases old with
              | mk oldIndex oldDeclaration =>
                  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
                  rcases heq with ⟨hindex, rfl⟩
                  subst index'
                  rw [lookupRuntimeValue]
                  exact h oldIndex oldDeclaration hfound
          simpa [List.foldl_cons, hname] using ih _ _ hstep
  have hfinal := foldInvariant environment [] none (by
    intro i d hnone
    simp at hnone)
  exact hfinal index declaration hlookup

def lookupHome : RustContext → Nat → Option RustTerm
  | [], _ => none
  | ty :: _, 0 => some ty
  | _ :: context, index + 1 => lookupHome context index

/-- Looking up a stored Rust type lifts it across the entries between its
home scope and the current context, exactly as `Ctx::bound_entry` consumers do.
This models the type component; let-bound values are a separate bridge. -/
def lookupType (context : RustContext) (index : Nat) : Option RustTerm :=
  (lookupHome context index).map (fun ty => lift ty 0 (index + 1))

def lookupRuntimeType (context : RustRuntimeContext) (index : Nat) : Option RustTerm :=
  lookupType (contextTypes context) index

/-- Rust WHNF lifts a stored let value out of its home scope before reducing
the variable. This models the value selected by that lookup; normalization
afterward depends on the global environment and is not modeled here. -/
def liftedRuntimeValue (context : RustRuntimeContext) (index : Nat) : Option RustTerm :=
  (lookupRuntimeValue context index).map (fun value => lift value 0 (index + 1))

theorem erase_lookupHome (context : RustContext) (index : Nat) :
    (lookupHome context index).map erase =
      MiniKernel.DependentPi.lookupHome (context.map erase) index := by
  induction context generalizing index with
  | nil => cases index <;> rfl
  | cons ty context ih =>
      cases index with
      | zero => rfl
      | succ index => exact ih index

/-- Rust-shaped type lookup commutes with erasure into the Lean dependent
typing context. This is the context-side equation needed by the variable rule.
-/
theorem erase_lookupType (context : RustContext) (index : Nat) :
    (lookupType context index).map erase =
      MiniKernel.DependentPi.lookupType (context.map erase) index := by
  unfold lookupType MiniKernel.DependentPi.lookupType
  rw [Option.map_map, ← erase_lookupHome]
  cases lookupHome context index with
  | none => rfl
  | some ty => simp [erase_lift]

/-- The executable variable-lookup premise transports to Lean's declarative
variable typing rule under context erasure. -/
theorem erased_variable_typing (context : RustContext) (index : Nat) (ty : RustTerm)
    (hlookup : lookupType context index = some ty) :
    MiniKernel.DependentPi.HasType (context.map erase) (.var index) (erase ty) := by
  have herased := erase_lookupType context index
  rw [hlookup] at herased
  exact MiniKernel.DependentPi.HasType.var (by simpa using herased.symm)

/-- Runtime-context type lookup erases to Lean lookup after projecting the
`ty` field from each executable context entry. Optional let values do not
change this typing lookup. -/
theorem erase_lookupRuntimeType (context : RustRuntimeContext) (index : Nat) :
    (lookupRuntimeType context index).map erase =
      MiniKernel.DependentPi.lookupType
        (context.map fun entry => erase entry.ty) index := by
  simpa [lookupRuntimeType, contextTypes, Function.comp_def] using
    erase_lookupType (context.map RustContextEntry.ty) index

theorem lookupType_cons_succ {context : List MiniKernel.Term}
    (head : MiniKernel.Term) (index : Nat) {ty : MiniKernel.Term}
    (hlookup : MiniKernel.DependentPi.lookupType context index = some ty) :
    MiniKernel.DependentPi.lookupType (head :: context) (index + 1) =
      some (MiniKernel.liftBy 1 0 ty) := by
  unfold MiniKernel.DependentPi.lookupType at hlookup ⊢
  cases hhome : MiniKernel.DependentPi.lookupHome context index with
  | none => simp [hhome] at hlookup
  | some home =>
      simp only [hhome, Option.map_some] at hlookup
      injection hlookup with hty
      subst ty
      simp only [MiniKernel.DependentPi.lookupHome, hhome, Option.map_some]
      rw [MiniKernel.liftBy_comp 1 (index + 1) 0 home]

/-- Conversion-wrapped variable typing still exposes the lookup that supplied
its source type. -/
theorem HasTypeConv.variable_lookup_general {context : List MiniKernel.Term}
    {term : MiniKernel.Term} {index : Nat} {ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeConv context term ty)
    (hterm : term = .var index) :
    ∃ sourceType, MiniKernel.DependentPi.lookupType context index = some sourceType ∧
      MiniKernel.DependentPi.Conv sourceType ty := by
  induction htyping generalizing index with
  | exact hexact =>
      cases hterm
      cases hexact with
      | var hlookup => exact ⟨_, hlookup, MiniKernel.DependentPi.Conv.refl _⟩
  | convert hbase hconv ih =>
      obtain ⟨sourceType, hlookup, hsourceConv⟩ := ih hterm
      exact ⟨sourceType, hlookup,
        MiniKernel.DependentPi.Conv.trans hsourceConv hconv.1⟩
  | _ => cases hterm

/-- Sum-extended typing of a variable still exposes the lookup that supplied
its source type, even after any number of conversion wrappers. -/
theorem HasTypeSum.variable_lookup_general {context : List MiniKernel.Term}
    {term : MiniKernel.Term} {index : Nat} {ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum context term ty)
    (hterm : term = .var index) :
    ∃ sourceType, MiniKernel.DependentPi.lookupType context index = some sourceType ∧
      MiniKernel.DependentPi.Conv sourceType ty := by
  induction htyping generalizing index with
  | base hbase => exact HasTypeConv.variable_lookup_general hbase hterm
  | convert hbase hconv ih =>
      obtain ⟨sourceType, hlookup, hsourceConv⟩ := ih hterm
      exact ⟨sourceType, hlookup,
        MiniKernel.DependentPi.Conv.trans hsourceConv hconv.1⟩
  | _ => cases hterm

/-- The let-value selected by Rust's context lookup erases to Lean's
mathematical lift by the same number of intervening context entries. -/
theorem erase_liftedRuntimeValue (context : RustRuntimeContext) (index : Nat) :
    (liftedRuntimeValue context index).map erase =
      (lookupRuntimeValue context index).map
        (fun value => MiniKernel.liftBy (index + 1) 0 (erase value)) := by
  cases hvalue : lookupRuntimeValue context index with
  | none => simp [liftedRuntimeValue, hvalue]
  | some value => simp [liftedRuntimeValue, hvalue, erase_lift]

/-- The operational meaning of Rust's let-bound variable lookup. This is kept
separate from ordinary head reduction because its target depends on the local
runtime context rather than only on the term syntax. -/
inductive RustContextValueStep (context : RustRuntimeContext) : RustTerm → RustTerm → Prop where
  | value (index : Nat) (stored : RustTerm)
      (lookup : lookupRuntimeValue context index = some stored) :
      RustContextValueStep context (.bound index)
        (lift stored 0 (index + 1))

/-- A local runtime-value step is preserved by resolving global names in the
local context. The value is resolved at the scope in which it is stored, and
the evaluator's ordinary lifting then carries that value to the current
scope. -/
theorem RustContextValueStep.resolveLocalNames
    {environment : RustEnvironment} {context : RustRuntimeContext}
    {index : Nat} {stored : RustTerm}
    (hlookup : lookupRuntimeValue context index = some stored) :
    RustContextValueStep (resolveLocalRuntimeContext environment context)
      (.bound index)
      (lift (resolveGlobalNames environment
        (context.length - (index + 1)) stored) 0 (index + 1)) := by
  apply RustContextValueStep.value
  exact lookupResolvedLocalRuntimeValue environment context index stored hlookup

theorem RustContextValueStep.resolveLocalNames_inCombinedContext
    {environment : RustEnvironment} {locals globals : RustRuntimeContext}
    {index : Nat} {stored : RustTerm}
    (hlookup : lookupRuntimeValue locals index = some stored) :
    RustContextValueStep (resolveLocalRuntimeContext environment locals ++ globals)
      (.bound index)
      (lift (resolveGlobalNames environment
        (locals.length - (index + 1)) stored) 0 (index + 1)) := by
  apply RustContextValueStep.value
  exact lookupResolvedLocalRuntimeValue_inCombinedContext
    environment locals globals index stored hlookup

/-- A local let-value step commutes with global-name resolution when the
runtime context consists of the resolved local prefix followed by globals. -/
theorem RustContextValueStep.resolveGlobalNames_underLocals
    {environment : RustEnvironment} {locals globals : RustRuntimeContext}
    {index : Nat} {target : RustTerm}
    (hstep : RustContextValueStep locals (.bound index) target) :
    RustContextValueStep
      (resolveLocalRuntimeContext environment locals ++ globals)
      (.bound index) (resolveGlobalNames environment locals.length target) := by
  cases hstep with
  | value index stored hlookup =>
      have hlt := lookupRuntimeValue_some_lt_length locals index stored hlookup
      have hbound : index + 1 ≤ locals.length := by omega
      let home := locals.length - (index + 1)
      have hhome : home + (index + 1) = locals.length := by
        simp [home, Nat.sub_add_cancel hbound]
      have hlookup' := lookupResolvedLocalRuntimeValue_inCombinedContext
        environment locals globals index stored hlookup
      have htarget : resolveGlobalNames environment locals.length
          (lift stored 0 (index + 1)) =
        lift (resolveGlobalNames environment home stored) 0 (index + 1) := by
        rw [← hhome]
        exact resolveGlobalNames_lift environment home 0 (index + 1)
          (Nat.zero_le _) stored
      rw [htarget]
      exact RustContextValueStep.value index
        (resolveGlobalNames environment home stored) hlookup'

/-- Option-valued specification of the executable let-bound variable branch
of WHNF: select the stored value and lift it out of its home scope. -/
def rustContextValueContract (context : RustRuntimeContext) :
    RustTerm → Option RustTerm
  | .bound index => liftedRuntimeValue context index
  | _ => none

/-- The option-valued context branch agrees exactly with the relational
context-value step, including the lifted output. -/
theorem RustContextValueStep.iff_rustContextValueContract
    {context : RustRuntimeContext} {source target : RustTerm} :
    RustContextValueStep context source target ↔
      rustContextValueContract context source = some target := by
  constructor
  · intro h
    cases h with
    | value index stored hlookup =>
        simp [rustContextValueContract, liftedRuntimeValue, hlookup]
  · intro h
    cases source with
    | bound index =>
        cases hlookup : lookupRuntimeValue context index with
        | none => simp [rustContextValueContract, liftedRuntimeValue, hlookup] at h
        | some stored =>
            simp [rustContextValueContract, liftedRuntimeValue, hlookup] at h
            cases h
            exact .value index stored hlookup
    | _ => simp [rustContextValueContract] at h

/-- Lean-side relation for context-dependent let-value unfolding after term
erasure. It records the same lifted stored value without conflating it with a
syntax-only `HeadStep`. -/
inductive LeanContextValueStep : MiniKernel.Term → MiniKernel.Term → Prop where
  | value (index : Nat) (stored : MiniKernel.Term) :
      LeanContextValueStep (.var index)
        (MiniKernel.liftBy (index + 1) 0 stored)

/-- Exact Lean erasure of local-value unfolding. Unlike the historical
context-free relation above, this relation carries the executable lookup
premise, so its target cannot be chosen independently of the runtime context. -/
inductive LeanContextValueStepIn (context : RustRuntimeContext) :
    MiniKernel.Term → MiniKernel.Term → Prop where
  | value (index : Nat) (stored : RustTerm)
      (lookup : lookupRuntimeValue context index = some stored) :
      LeanContextValueStepIn context (.var index)
        (MiniKernel.liftBy (index + 1) 0 (erase stored))

/-- Erasing a Rust local-value step preserves its concrete lookup witness. -/
theorem erase_contextValueStepIn {context : RustRuntimeContext}
    {source target : RustTerm} (h : RustContextValueStep context source target) :
    LeanContextValueStepIn context (erase source) (erase target) := by
  cases h with
  | value index stored hlookup =>
      rw [erase_lift]
      exact .value index stored hlookup

/-- The context-indexed Lean rule is exact: every such step has a Rust
context-value witness whose erasure has the same source and target. -/
theorem RustContextValueStep.of_LeanContextValueStepIn
    {context : RustRuntimeContext} {source target : MiniKernel.Term}
    (h : LeanContextValueStepIn context source target) :
    ∃ rustTarget, RustContextValueStep context (reify source) rustTarget ∧
      erase (reify source) = source ∧ erase rustTarget = target := by
  cases h with
  | value index stored hlookup =>
      refine ⟨lift stored 0 (index + 1), ?_, ?_, ?_⟩
      · exact .value index stored hlookup
      · simp [erase_reify]
      · simp [erase_lift, erase_reify]

/-- Context-value unfolding commutes with erasure, including the required
lifting across all newer local binders. -/
theorem erase_contextValueStep {context : RustRuntimeContext} {source target : RustTerm}
    (h : RustContextValueStep context source target) :
    LeanContextValueStep (erase source) (erase target) := by
  cases h with
  | value index stored hlookup =>
      change LeanContextValueStep (.var index) (erase (lift stored 0 (index + 1)))
      simpa [erase_lift] using LeanContextValueStep.value index (erase stored)

/-- Erasure of any successful option-valued local WHNF branch is the
Lean-side context-value unfolding step. -/
theorem erase_rustContextValueContract {context : RustRuntimeContext}
    {source target : RustTerm}
    (h : rustContextValueContract context source = some target) :
    LeanContextValueStep (erase source) (erase target) :=
  erase_contextValueStep (RustContextValueStep.iff_rustContextValueContract.mpr h)

/-- A runtime context's successful variable type lookup transports through
the Lean variable rule. -/
theorem erased_runtime_variable_typing (context : RustRuntimeContext)
    (index : Nat) (ty : RustTerm)
    (hlookup : lookupRuntimeType context index = some ty) :
    MiniKernel.DependentPi.HasType
      (context.map fun entry => erase entry.ty) (.var index) (erase ty) := by
  have herased := erase_lookupRuntimeType context index
  rw [hlookup] at herased
  exact MiniKernel.DependentPi.HasType.var (by simpa using herased.symm)

/-- Prepending local binders shifts an older global lookup by their count and
lifts its stored type across exactly those binders. -/
theorem lookupType_append_shift (localPrefix context : List MiniKernel.Term)
    (index : Nat) (ty : MiniKernel.Term)
    (hlookup : MiniKernel.DependentPi.lookupType context index = some ty) :
    MiniKernel.DependentPi.lookupType (localPrefix ++ context) (index + localPrefix.length) =
      some (MiniKernel.liftBy localPrefix.length 0 ty) := by
  induction localPrefix generalizing index ty with
  | nil => simpa [MiniKernel.liftBy_zero] using hlookup
  | cons head localPrefix ih =>
      have htail := ih index ty hlookup
      calc
        MiniKernel.DependentPi.lookupType ((head :: localPrefix) ++ context)
            (index + (head :: localPrefix).length) =
          some (MiniKernel.liftBy 1 0 (MiniKernel.liftBy localPrefix.length 0 ty)) := by
            simpa [Nat.add_assoc] using
              lookupType_cons_succ head (index + localPrefix.length) htail
        _ = some (MiniKernel.liftBy (head :: localPrefix).length 0 ty) := by
            simp [MiniKernel.liftBy_comp]

/-- A resolved global constant has the declaration's type in the global
context extended by any local binders. This is the variable-rule bridge that
lets certified declarations contribute ordinary typing derivations. -/
theorem erased_resolved_global_constant_typing
    (environment : RustEnvironment) (locals : List MiniKernel.Term)
    (name : String) (index : Nat) (declaration : RustDeclaration)
    (hlookup : lookupIndexedDeclaration environment name = some (index, declaration)) :
    MiniKernel.DependentPi.HasTypeSum (locals ++ globalTypingContext environment)
      (erase (resolveGlobalNames environment locals.length (.const name)))
      (MiniKernel.liftBy (index + locals.length + 1) 0
        (erase (declarationType declaration))) := by
  have hbase := lookupIndexedDeclaration_type environment name index declaration hlookup
  have hlocal := lookupType_append_shift locals (globalTypingContext environment)
    index (MiniKernel.liftBy (index + 1) 0 (erase (declarationType declaration))) hbase
  have htypeEq : MiniKernel.liftBy locals.length 0
      (MiniKernel.liftBy (index + 1) 0 (erase (declarationType declaration))) =
      MiniKernel.liftBy (index + locals.length + 1) 0
        (erase (declarationType declaration)) := by
    rw [MiniKernel.liftBy_comp]
    congr 1 <;> omega
  rw [resolveGlobalNames_constant, hlookup]
  simp only [erase]
  rw [← htypeEq]
  exact MiniKernel.DependentPi.HasTypeSum.base
    (MiniKernel.DependentPi.HasTypeConv.exact
      (MiniKernel.DependentPi.HasType.var hlocal))


/-- Pushing a Rust runtime context entry preserves typing of every older
variable at its incremented de Bruijn index, with the expected lifted type. -/
theorem erased_runtime_older_variable_typing (context : RustRuntimeContext)
    (entry : RustContextEntry) (index : Nat) (ty : RustTerm)
    (hlookup : lookupRuntimeType context index = some ty) :
    MiniKernel.DependentPi.HasType
      ((entry :: context).map fun item => erase item.ty)
      (.var (index + 1))
      (MiniKernel.liftBy 1 0 (erase ty)) := by
  have htyping := erased_runtime_variable_typing context index ty hlookup
  simpa [List.map_cons] using
    MiniKernel.DependentPi.insertedOlderVariable_typed htyping

def eraseRuntimeContextTypes (context : RustRuntimeContext) : List MiniKernel.Term :=
  context.map fun item => erase item.ty

theorem erase_contextTypes (context : RustRuntimeContext) :
    (contextTypes context).map erase = eraseRuntimeContextTypes context := by
  cases context with
  | nil => rfl
  | cons entry older =>
      simp [contextTypes, eraseRuntimeContextTypes]

theorem erase_resolvedAssumptionRuntimeContext (context : RustContext) :
    eraseRuntimeContextTypes
      (resolveLocalRuntimeContext [] (assumptionRuntimeContext context) ++
        resolvedRuntimeContext []) = context.map erase := by
  simp [resolveLocalRuntimeContext_nil, resolvedRuntimeContext,
    assumptionRuntimeContext, eraseRuntimeContextTypes]

/- A runtime let context has two views: erasure keeps every declaration as an
   assumption, while instantiation substitutes stored values and keeps only
   assumptions. Process declarations from newest to oldest. `cutoff` counts
   assumptions already kept; a stored value is lifted across that prefix
   before substituting its declaration. -/
def instantiateRuntimeTermAux : RustRuntimeContext → Nat → MiniKernel.Term → MiniKernel.Term
  | [], _, term => term
  | entry :: older, cutoff, term =>
      match entry.value with
      | none => instantiateRuntimeTermAux older (cutoff + 1) term
      | some value =>
          instantiateRuntimeTermAux older cutoff
            (MiniKernel.substAt (erase value) cutoff term)

def instantiateRuntimeTerm (context : RustRuntimeContext) (term : MiniKernel.Term) :
    MiniKernel.Term :=
  instantiateRuntimeTermAux context 0 term

/-- Pushing a fresh assumption for a recursive binder-body comparison is
exactly the same as instantiating the body one binder deeper. -/
theorem instantiateRuntimeTerm_cons_none (context : RustRuntimeContext)
    (ty : RustTerm) (term : MiniKernel.Term) :
    instantiateRuntimeTerm ({ ty := ty, value := none } :: context) term =
      instantiateRuntimeTermAux context 1 term := by
  rfl

/-- Runtime instantiation respects the binder depth in a dependent Pi: its
domain is instantiated at the current cutoff, and its codomain beneath the
Pi binder is instantiated one level deeper. -/
theorem instantiateRuntimeTermAux_pi (context : RustRuntimeContext) (cutoff : Nat)
    (domain codomain : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.pi domain codomain) =
      .pi (instantiateRuntimeTermAux context cutoff domain)
        (instantiateRuntimeTermAux context (cutoff + 1) codomain) := by
  induction context generalizing cutoff domain codomain with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

/-- Runtime instantiation respects the dependent codomain cutoff of Sigma. -/
theorem instantiateRuntimeTermAux_sigma (context : RustRuntimeContext) (cutoff : Nat)
    (domain codomain : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.sigma domain codomain) =
      .sigma (instantiateRuntimeTermAux context cutoff domain)
        (instantiateRuntimeTermAux context (cutoff + 1) codomain) := by
  induction context generalizing cutoff domain codomain with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

/-- Runtime instantiation respects lambda binder depth: the domain uses the
current cutoff and the body is instantiated beneath the lambda binder. -/
theorem instantiateRuntimeTermAux_lam (context : RustRuntimeContext) (cutoff : Nat)
    (domain body : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.lam domain body) =
      .lam (instantiateRuntimeTermAux context cutoff domain)
        (instantiateRuntimeTermAux context (cutoff + 1) body) := by
  induction context generalizing cutoff domain body with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

/-- Runtime instantiation preserves successor structure. -/
theorem instantiateRuntimeTermAux_succ (context : RustRuntimeContext) (cutoff : Nat)
    (number : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.succ number) =
      .succ (instantiateRuntimeTermAux context cutoff number) := by
  induction context generalizing cutoff number with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

/-- Runtime local definitions cannot change a term scoped above the current
context cutoff. -/
theorem instantiateRuntimeTermAux_of_scoped
    (context : RustRuntimeContext) (cutoff : Nat) (term : MiniKernel.Term)
    (hscope : MiniKernel.Scoped cutoff term) :
    instantiateRuntimeTermAux context cutoff term = term := by
  induction context generalizing cutoff term with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value with
      | none =>
          have hweakened := MiniKernel.Scoped.mono (Nat.le_succ cutoff) hscope
          simpa [instantiateRuntimeTermAux, hvalue] using ih (cutoff + 1) term hweakened
      | some value =>
          have hsubst := MiniKernel.substAt_eq_of_scoped (erase value)
            cutoff cutoff term hscope (Nat.le_refl _)
          simpa [instantiateRuntimeTermAux, hvalue, hsubst] using ih cutoff term hscope

theorem instantiateRuntimeTerm_of_scoped_zero
    (context : RustRuntimeContext) (term : MiniKernel.Term)
    (hscope : MiniKernel.Scoped 0 term) :
    instantiateRuntimeTerm context term = term := by
  exact instantiateRuntimeTermAux_of_scoped context 0 term hscope

theorem instantiateRuntimeTermAux_app (context : RustRuntimeContext) (cutoff : Nat)
    (fn arg : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.app fn arg) =
      .app (instantiateRuntimeTermAux context cutoff fn)
        (instantiateRuntimeTermAux context cutoff arg) := by
  induction context generalizing cutoff fn arg with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

/-- Runtime instantiation preserves the two fields of a Sum type. -/
theorem instantiateRuntimeTermAux_sum (context : RustRuntimeContext) (cutoff : Nat)
    (left right : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.sum left right) =
      .sum (instantiateRuntimeTermAux context cutoff left)
        (instantiateRuntimeTermAux context cutoff right) := by
  induction context generalizing cutoff left right with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

/-- Runtime instantiation preserves the type and endpoints of an equality. -/
theorem instantiateRuntimeTermAux_eq (context : RustRuntimeContext) (cutoff : Nat)
    (type left right : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.eq type left right) =
      .eq (instantiateRuntimeTermAux context cutoff type)
        (instantiateRuntimeTermAux context cutoff left)
        (instantiateRuntimeTermAux context cutoff right) := by
  induction context generalizing cutoff type left right with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

/-- Runtime instantiation preserves the annotation and value of reflexivity. -/
theorem instantiateRuntimeTermAux_refl (context : RustRuntimeContext) (cutoff : Nat)
    (type value : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.refl type value) =
      .refl (instantiateRuntimeTermAux context cutoff type)
        (instantiateRuntimeTermAux context cutoff value) := by
  induction context generalizing cutoff type value with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

/-- Runtime instantiation preserves the annotation and both components of a
dependent pair. -/
theorem instantiateRuntimeTermAux_pair (context : RustRuntimeContext) (cutoff : Nat)
    (sigma first second : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.pair sigma first second) =
      .pair (instantiateRuntimeTermAux context cutoff sigma)
        (instantiateRuntimeTermAux context cutoff first)
        (instantiateRuntimeTermAux context cutoff second) := by
  induction context generalizing cutoff sigma first second with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_inl (context : RustRuntimeContext) (cutoff : Nat)
    (sumType value : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.inl sumType value) =
      .inl (instantiateRuntimeTermAux context cutoff sumType)
        (instantiateRuntimeTermAux context cutoff value) := by
  induction context generalizing cutoff sumType value with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_inr (context : RustRuntimeContext) (cutoff : Nat)
    (sumType value : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.inr sumType value) =
      .inr (instantiateRuntimeTermAux context cutoff sumType)
        (instantiateRuntimeTermAux context cutoff value) := by
  induction context generalizing cutoff sumType value with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_fst (context : RustRuntimeContext) (cutoff : Nat)
    (pair : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.fst pair) =
      .fst (instantiateRuntimeTermAux context cutoff pair) := by
  induction context generalizing cutoff pair with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_snd (context : RustRuntimeContext) (cutoff : Nat)
    (pair : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.snd pair) =
      .snd (instantiateRuntimeTermAux context cutoff pair) := by
  induction context generalizing cutoff pair with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_natRec (context : RustRuntimeContext) (cutoff : Nat)
    (motive base step target : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.natRec motive base step target) =
      .natRec (instantiateRuntimeTermAux context cutoff motive)
        (instantiateRuntimeTermAux context cutoff base)
        (instantiateRuntimeTermAux context cutoff step)
        (instantiateRuntimeTermAux context cutoff target) := by
  induction context generalizing cutoff motive base step target with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_eqRec (context : RustRuntimeContext) (cutoff : Nat)
    (ty left motive proof value equation : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff
        (.eqRec ty left motive proof value equation) =
      .eqRec (instantiateRuntimeTermAux context cutoff ty)
        (instantiateRuntimeTermAux context cutoff left)
        (instantiateRuntimeTermAux context cutoff motive)
        (instantiateRuntimeTermAux context cutoff proof)
        (instantiateRuntimeTermAux context cutoff value)
        (instantiateRuntimeTermAux context cutoff equation) := by
  induction context generalizing cutoff ty left motive proof value equation with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_sumRec (context : RustRuntimeContext) (cutoff : Nat)
    (motive left right target : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.sumRec motive left right target) =
      .sumRec (instantiateRuntimeTermAux context cutoff motive)
        (instantiateRuntimeTermAux context cutoff left)
        (instantiateRuntimeTermAux context cutoff right)
        (instantiateRuntimeTermAux context cutoff target) := by
  induction context generalizing cutoff motive left right target with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_sigmaRec (context : RustRuntimeContext) (cutoff : Nat)
    (sigmaTy motive branch target : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.sigmaRec sigmaTy motive branch target) =
      .sigmaRec (instantiateRuntimeTermAux context cutoff sigmaTy)
        (instantiateRuntimeTermAux context cutoff motive)
        (instantiateRuntimeTermAux context cutoff branch)
        (instantiateRuntimeTermAux context cutoff target) := by
  induction context generalizing cutoff sigmaTy motive branch target with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_unitRec (context : RustRuntimeContext) (cutoff : Nat)
    (motive proof target : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.unitRec motive proof target) =
      .unitRec (instantiateRuntimeTermAux context cutoff motive)
        (instantiateRuntimeTermAux context cutoff proof)
        (instantiateRuntimeTermAux context cutoff target) := by
  induction context generalizing cutoff motive proof target with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

theorem instantiateRuntimeTermAux_emptyRec (context : RustRuntimeContext) (cutoff : Nat)
    (motive proof : MiniKernel.Term) :
    instantiateRuntimeTermAux context cutoff (.emptyRec motive proof) =
      .emptyRec (instantiateRuntimeTermAux context cutoff motive)
        (instantiateRuntimeTermAux context cutoff proof) := by
  induction context generalizing cutoff motive proof with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, MiniKernel.substAt, ih]

/- Apply the same sequence of definition substitutions to a typing context.
   `substContextAt` removes a let's own type and substitutes through the
   newer declarations that depend on it. -/
def instantiateRuntimeTypesAux : RustRuntimeContext → Nat → List MiniKernel.Term →
    List MiniKernel.Term
  | [], _, types => types
  | entry :: older, cutoff, types =>
      match entry.value with
      | none => instantiateRuntimeTypesAux older (cutoff + 1) types
      | some value =>
          instantiateRuntimeTypesAux older cutoff
            (MiniKernel.DependentPi.substContextAt
              (erase value) cutoff types)

/- Declaration types are formed in the older context. Applying the context's
   substitutions to its erased type list therefore gives the instantiated
   context while retaining assumptions. -/
def instantiatedRuntimeContext (context : RustRuntimeContext) : List MiniKernel.Term :=
  instantiateRuntimeTypesAux context 0 (eraseRuntimeContextTypes context)

/-- Adding one fresh assumption to the left of a runtime context increases
the instantiated typing-context depth by exactly one, even when older entries
are local definitions. -/
theorem instantiateRuntimeTypesAux_length_insert
    (context : RustRuntimeContext) (cutoff : Nat)
    (types : List MiniKernel.Term) (fresh : MiniKernel.Term) :
    (instantiateRuntimeTypesAux context (cutoff + 1) (fresh :: types)).length =
      (instantiateRuntimeTypesAux context cutoff types).length + 1 := by
  induction context generalizing cutoff types fresh with
  | nil => simp [instantiateRuntimeTypesAux]
  | cons entry older ih =>
      cases hvalue : entry.value with
      | none =>
          simpa [instantiateRuntimeTypesAux, hvalue] using
            ih (cutoff + 1) types fresh
      | some value =>
          simpa [instantiateRuntimeTypesAux, hvalue,
            MiniKernel.DependentPi.substContextAt] using
            ih cutoff
              (MiniKernel.DependentPi.substContextAt
                (erase value) cutoff types)
              (MiniKernel.substAt (erase value) cutoff fresh)

/-- The context seen by a binder-body recursive comparison has the expected
scope depth after instantiation of any older runtime lets. -/
theorem instantiatedRuntimeContext_cons_none_length
    (context : RustRuntimeContext) (ty : RustTerm) :
    (instantiatedRuntimeContext ({ ty := ty, value := none } :: context)).length =
      (instantiatedRuntimeContext context).length + 1 := by
  simpa [instantiatedRuntimeContext, eraseRuntimeContextTypes,
    instantiateRuntimeTypesAux] using
    instantiateRuntimeTypesAux_length_insert context 0
      (eraseRuntimeContextTypes context) (erase ty)

/- Environment-aware reduction after local-definition instantiation uses the
same declaration names and applies the term instantiator to definition types
and bodies. -/
def instantiateLeanEnvironment (context : RustRuntimeContext)
    (environment : LeanEnvironment) : LeanEnvironment :=
  mapEnvironmentTerms (instantiateRuntimeTerm context) environment

/-- A locally closed global environment is unchanged by local-definition
instantiation. -/
theorem instantiateLeanEnvironment_of_scoped
    (context : RustRuntimeContext) (environment : LeanEnvironment)
    (haxiom : ∀ name ty, (name, .axiom ty) ∈ environment → MiniKernel.Scoped 0 ty)
    (hdefinition : ∀ name ty value, (name, .defn ty value) ∈ environment →
      MiniKernel.Scoped 0 ty ∧ MiniKernel.Scoped 0 value) :
    instantiateLeanEnvironment context environment = environment := by
  induction environment with
  | nil => rfl
  | cons head tail ih =>
      cases head with
      | mk name declaration =>
          have htailAxiom : ∀ globalName ty,
              (globalName, .axiom ty) ∈ tail → MiniKernel.Scoped 0 ty := by
            intro globalName ty hmem
            exact haxiom globalName ty (by simp [hmem])
          have htailDefinition : ∀ globalName ty value,
              (globalName, .defn ty value) ∈ tail →
                MiniKernel.Scoped 0 ty ∧ MiniKernel.Scoped 0 value := by
            intro globalName ty value hmem
            exact hdefinition globalName ty value (by simp [hmem])
          cases declaration with
          | «axiom» ty =>
              have hty := haxiom name ty (by simp)
              change (name, .axiom (instantiateRuntimeTerm context ty)) ::
                instantiateLeanEnvironment context tail = (name, .axiom ty) :: tail
              rw [instantiateRuntimeTerm_of_scoped_zero context ty hty,
                ih htailAxiom htailDefinition]
          | defn ty value =>
              have hclosed := hdefinition name ty value (by simp)
              change (name, .defn (instantiateRuntimeTerm context ty)
                (instantiateRuntimeTerm context value)) ::
                instantiateLeanEnvironment context tail = (name, .defn ty value) :: tail
              rw [instantiateRuntimeTerm_of_scoped_zero context ty hclosed.1,
                instantiateRuntimeTerm_of_scoped_zero context value hclosed.2,
                ih htailAxiom htailDefinition]

theorem deltaValue_instantiateLeanEnvironment
    (context : RustRuntimeContext) (environment : LeanEnvironment) (name : String) :
    deltaValue (instantiateLeanEnvironment context environment) name =
      (deltaValue environment name).map (instantiateRuntimeTerm context) := by
  unfold deltaValue instantiateLeanEnvironment
  rw [← lookupDeclaration_mapEnvironmentTerms
    environment name (instantiateRuntimeTerm context)]
  cases lookupDeclaration environment name with
  | none => rfl
  | some declaration => cases declaration <;> rfl

/- The list-level substitution operation is exactly the context relation used
   by the typing-substitution metatheorem, as long as the removed binder is
   present in the source context. -/
theorem ContextSubstitution.of_substContextAt
    {replacement fresh : MiniKernel.Term} (newer suffix : List MiniKernel.Term) :
    MiniKernel.DependentPi.ContextSubstitution replacement fresh newer.length
      (newer ++ fresh :: suffix)
      (MiniKernel.DependentPi.substContextAt replacement newer.length
        (newer ++ fresh :: suffix)) := by
  induction newer with
  | nil =>
      simpa [MiniKernel.DependentPi.substContextAt] using
        (MiniKernel.DependentPi.ContextSubstitution.remove suffix :
          MiniKernel.DependentPi.ContextSubstitution replacement fresh 0
            (fresh :: suffix) suffix)
  | cons domain newer ih =>
      simpa [List.append_assoc, MiniKernel.DependentPi.substContextAt] using
        (MiniKernel.DependentPi.ContextSubstitution.extend ih)

theorem ContextOKConv.toContextOKSum {context : List MiniKernel.Term}
    (hcontext : MiniKernel.DependentPi.ContextOKConv context) :
    MiniKernel.DependentPi.ContextOKSum context := by
  induction hcontext with
  | nil => exact .base .nil
  | @extend context domain level htail hdomain ih =>
      exact .extend ih (.base hdomain)

/- Substituting a let beneath a well-formed prefix preserves well-formedness
   of that prefix. The theorem also transports the replacement typing across
   every retained declaration, which is the key premise for mixed contexts. -/
theorem ContextSubstitution.substContextAt_preserves_contextOKSum
    {replacement fresh : MiniKernel.Term} (newer suffix : List MiniKernel.Term)
    (hsource : MiniKernel.DependentPi.ContextOKSum (newer ++ fresh :: suffix))
    (htarget : MiniKernel.DependentPi.ContextOKSum suffix)
    (hreplacement : MiniKernel.DependentPi.HasTypeSum suffix replacement fresh) :
    MiniKernel.DependentPi.ContextOKSum
        (MiniKernel.DependentPi.substContextAt replacement newer.length
          (newer ++ fresh :: suffix)) ∧
      MiniKernel.DependentPi.HasTypeSum
        (MiniKernel.DependentPi.substContextAt replacement newer.length
          (newer ++ fresh :: suffix))
        (MiniKernel.liftBy newer.length 0 replacement)
        (MiniKernel.liftBy newer.length 0 fresh) := by
  induction newer generalizing suffix htarget hreplacement with
  | nil =>
      simpa [MiniKernel.DependentPi.substContextAt,
        MiniKernel.liftBy_zero] using ⟨htarget, hreplacement⟩
  | cons domain newer ih =>
      have hsourceFields : ∃ level,
          MiniKernel.DependentPi.ContextOKSum (newer ++ fresh :: suffix) ∧
          MiniKernel.DependentPi.HasTypeSum (newer ++ fresh :: suffix)
            domain (.sort level) := by
        cases hsource with
        | base hsourceConv =>
            cases hsourceConv with
            | @extend _ _ level hsourceTail hdomain =>
                exact ⟨level, ContextOKConv.toContextOKSum hsourceTail,
                  .base hdomain⟩
        | @extend _ _ level hsourceTail hdomain =>
            exact ⟨level, hsourceTail, hdomain⟩
      obtain ⟨level, hsourceTail, hdomain⟩ := hsourceFields
      obtain ⟨htargetTail, hreplacementTail⟩ :=
        ih suffix hsourceTail htarget hreplacement
      let hsub := ContextSubstitution.of_substContextAt
        (replacement := replacement) (fresh := fresh) newer suffix
      have hsubLength := hsub.length
      have htargetCut : newer.length ≤
          (MiniKernel.DependentPi.substContextAt replacement newer.length
            (newer ++ fresh :: suffix)).length := by
        have hlength :
            (newer ++ fresh :: suffix).length =
              (MiniKernel.DependentPi.substContextAt replacement newer.length
                (newer ++ fresh :: suffix)).length + 1 := by
          simpa [hsub] using hsubLength
        simp only [List.length_append, List.length_cons] at hlength
        omega
      have hfresh : MiniKernel.Scoped
          ((MiniKernel.DependentPi.substContextAt replacement newer.length
            (newer ++ fresh :: suffix)).length - newer.length) fresh := by
        have hscaled : MiniKernel.Scoped
            (((MiniKernel.DependentPi.substContextAt replacement newer.length
                (newer ++ fresh :: suffix)).length - newer.length) + newer.length)
            (MiniKernel.liftBy newer.length 0 fresh) := by
          simpa [Nat.sub_add_cancel htargetCut] using
            (MiniKernel.DependentPi.HasTypeSum.scoped hreplacementTail
              htargetTail.scoped).2
        exact (MiniKernel.scoped_liftBy_iff newer.length 0
          ((MiniKernel.DependentPi.substContextAt replacement newer.length
            (newer ++ fresh :: suffix)).length - newer.length)
          fresh (Nat.zero_le _)).1 hscaled
      have hdomainSub :=
        MiniKernel.DependentPi.ContextSubstitution.subst_preserves_typing_sum
          hsub htargetTail hfresh hreplacementTail hdomain
      let targetDomain := MiniKernel.substAt replacement newer.length domain
      have hdomainTarget : MiniKernel.DependentPi.HasTypeSum
          (MiniKernel.DependentPi.substContextAt replacement newer.length
            (newer ++ fresh :: suffix)) targetDomain (.sort level) := by
        simpa [targetDomain, MiniKernel.substAt] using hdomainSub
      have htargetFull : MiniKernel.DependentPi.ContextOKSum
          (targetDomain :: MiniKernel.DependentPi.substContextAt replacement
            newer.length (newer ++ fresh :: suffix)) :=
        .extend htargetTail hdomainTarget
      have hreplacementFull := hreplacementTail.weaken_insert
        htargetTail (Nat.zero_le _) htargetFull
      constructor
      · simpa [MiniKernel.DependentPi.substContextAt,
          List.append_assoc, targetDomain] using htargetFull
      · simpa [MiniKernel.DependentPi.substContextAt,
          List.append_assoc, targetDomain,
          MiniKernel.DependentPi.insertContextAt,
          MiniKernel.liftBy_comp] using hreplacementFull

theorem ContextSubstitution.substContextAt_preserves_typing_sum
    {replacement fresh term ty : MiniKernel.Term}
    (newer suffix : List MiniKernel.Term)
    (hsource : MiniKernel.DependentPi.ContextOKSum (newer ++ fresh :: suffix))
    (htarget : MiniKernel.DependentPi.ContextOKSum suffix)
    (hreplacement : MiniKernel.DependentPi.HasTypeSum suffix replacement fresh)
    (hterm : MiniKernel.DependentPi.HasTypeSum
      (newer ++ fresh :: suffix) term ty) :
    MiniKernel.DependentPi.HasTypeSum
      (MiniKernel.DependentPi.substContextAt replacement newer.length
        (newer ++ fresh :: suffix))
      (MiniKernel.substAt replacement newer.length term)
      (MiniKernel.substAt replacement newer.length ty) := by
  obtain ⟨htargetSub, hreplacementSub⟩ :=
    MiniKernel.PortCorrespondence.ContextSubstitution.substContextAt_preserves_contextOKSum
      (replacement := replacement) (fresh := fresh) newer suffix
      hsource htarget hreplacement
  let hsub := ContextSubstitution.of_substContextAt
    (replacement := replacement) (fresh := fresh) newer suffix
  have hcut : newer.length ≤
      (MiniKernel.DependentPi.substContextAt replacement newer.length
        (newer ++ fresh :: suffix)).length := by
    have hlength := hsub.length
    simp only [List.length_append, List.length_cons] at hlength
    omega
  have hfresh : MiniKernel.Scoped
      ((MiniKernel.DependentPi.substContextAt replacement newer.length
        (newer ++ fresh :: suffix)).length - newer.length) fresh := by
    have hscaled : MiniKernel.Scoped
        (((MiniKernel.DependentPi.substContextAt replacement newer.length
          (newer ++ fresh :: suffix)).length - newer.length) + newer.length)
        (MiniKernel.liftBy newer.length 0 fresh) := by
      simpa [Nat.sub_add_cancel hcut] using
        (MiniKernel.DependentPi.HasTypeSum.scoped hreplacementSub htargetSub.scoped).2
    exact (MiniKernel.scoped_liftBy_iff newer.length 0
      ((MiniKernel.DependentPi.substContextAt replacement newer.length
        (newer ++ fresh :: suffix)).length - newer.length)
      fresh (Nat.zero_le _)).1 hscaled
  exact MiniKernel.DependentPi.ContextSubstitution.subst_preserves_typing_sum
    hsub htargetSub hfresh hreplacementSub hterm

theorem substContextAt_append_suffix
    (replacement : MiniKernel.Term) (newer : List MiniKernel.Term)
    (fresh : MiniKernel.Term) (suffix : List MiniKernel.Term) :
    MiniKernel.DependentPi.substContextAt replacement newer.length
        (newer ++ fresh :: suffix) =
      MiniKernel.DependentPi.substContextAt replacement newer.length
        (newer ++ [fresh]) ++ suffix := by
  induction newer with
  | nil => simp [MiniKernel.DependentPi.substContextAt]
  | cons domain newer ih =>
      simp [MiniKernel.DependentPi.substContextAt, ih, List.append_assoc]

theorem substContextAt_prefix_length
    (replacement : MiniKernel.Term) (newer : List MiniKernel.Term)
    (fresh : MiniKernel.Term) :
    (MiniKernel.DependentPi.substContextAt replacement newer.length
      (newer ++ [fresh])).length = newer.length := by
  induction newer with
  | nil => simp [MiniKernel.DependentPi.substContextAt]
  | cons domain newer ih =>
      simp [MiniKernel.DependentPi.substContextAt, ih]

theorem instantiateRuntimeTermAux_of_noValues
    {context : RustRuntimeContext} {cutoff : Nat} {term : MiniKernel.Term}
    (hvalues : ∀ entry ∈ context, entry.value = none) :
    instantiateRuntimeTermAux context cutoff term = term := by
  induction context generalizing cutoff term with
  | nil => rfl
  | cons entry older ih =>
      have hhead := hvalues entry (by simp)
      have htail : ∀ item ∈ older, item.value = none := by
        intro item hitem
        exact hvalues item (by simp [hitem])
      simp [instantiateRuntimeTermAux, hhead, ih htail]

theorem instantiateRuntimeTermAux_const (context : RustRuntimeContext)
    (cutoff : Nat) (name : String) :
    instantiateRuntimeTermAux context cutoff (.const name) = .const name := by
  induction context generalizing cutoff with
  | nil => rfl
  | cons entry older ih =>
      cases hvalue : entry.value <;>
        simp [instantiateRuntimeTermAux, hvalue, ih, MiniKernel.substAt]

/-- Unfolding the newest local definition is erased by full instantiation:
the source variable and its lifted runtime value instantiate to the same term. -/
theorem newestRuntimeValueStep_instantiation_eq
    {context : RustRuntimeContext} {entry : RustContextEntry} {stored : RustTerm}
    (hlookup : lookupRuntimeValue (entry :: context) 0 = some stored) :
    instantiateRuntimeTerm (entry :: context) (.var 0) =
      instantiateRuntimeTerm (entry :: context) (erase (lift stored 0 1)) := by
  have hvalue : entry.value = some stored := by
    simpa [lookupRuntimeValue] using hlookup
  simp [instantiateRuntimeTerm, instantiateRuntimeTermAux, hvalue,
    erase_lift, MiniKernel.substAt,
    MiniKernel.substAt_liftBy_one_cancel, MiniKernel.liftBy_zero]

/-- Looking up a runtime definition at any context index agrees with
instantiating its variable occurrence and its lifted stored value. -/
theorem instantiateRuntimeTermAux_lookup_eq
    (context : RustRuntimeContext) (cutoff index : Nat) (stored : RustTerm)
    (hlookup : lookupRuntimeValue context index = some stored) :
    instantiateRuntimeTermAux context cutoff (.var (cutoff + index)) =
      instantiateRuntimeTermAux context cutoff
        (MiniKernel.liftBy (cutoff + index + 1) 0 (erase stored)) := by
  induction context generalizing cutoff index stored with
  | nil => simp [lookupRuntimeValue] at hlookup
  | cons entry older ih =>
      cases index with
      | zero =>
          simp only [lookupRuntimeValue] at hlookup
          cases hvalue : entry.value with
          | none => simp [hvalue] at hlookup
          | some value =>
              have hsome : some value = some stored := hvalue.symm.trans hlookup
              have hstored : stored = value := (Option.some.inj hsome).symm
              subst stored
              have hsource : MiniKernel.substAt (erase value) cutoff
                  (.var cutoff) = MiniKernel.liftBy cutoff 0 (erase value) := by
                simp [MiniKernel.substAt]
              have htarget : MiniKernel.substAt (erase value) cutoff
                  (MiniKernel.liftBy (cutoff + 1) 0 (erase value)) =
                    MiniKernel.liftBy cutoff 0 (erase value) := by
                simpa using MiniKernel.substAt_liftBy_above (erase value)
                  (cutoff + 1) cutoff 0 (erase value) (Nat.zero_le _)
                  (by omega)
              simp [instantiateRuntimeTermAux, hvalue, hsource, htarget]
      | succ index =>
          simp only [lookupRuntimeValue] at hlookup
          cases hvalue : entry.value with
          | none =>
              have htail := ih (cutoff + 1) index stored hlookup
              have hindex : cutoff + 1 + index = cutoff + (index + 1) := by omega
              have htarget : cutoff + 1 + index + 1 = cutoff + (index + 1) + 1 := by omega
              simp only [instantiateRuntimeTermAux, hvalue]
              rw [htarget, hindex] at htail
              exact htail
          | some value =>
              have hsource : MiniKernel.substAt (erase value) cutoff
                  (.var (cutoff + (index + 1))) = .var (cutoff + index) := by
                have hlt : ¬ cutoff + (index + 1) < cutoff := by omega
                have hne : cutoff + (index + 1) ≠ cutoff := by omega
                simp [MiniKernel.substAt, hlt, hne]
              have htarget : MiniKernel.substAt (erase value) cutoff
                  (MiniKernel.liftBy (cutoff + (index + 1) + 1) 0 (erase stored)) =
                    MiniKernel.liftBy (cutoff + index + 1) 0 (erase stored) := by
                have hcommute := MiniKernel.substAt_liftBy_above (erase value)
                  (cutoff + index + 2) cutoff 0 (erase stored)
                  (Nat.zero_le _) (by omega)
                simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcommute
              have htail := ih cutoff index stored hlookup
              simpa [instantiateRuntimeTermAux, hvalue, hsource, htarget] using htail

/-- Every runtime-local WHNF unfolding is equality after fully instantiating
the runtime context, regardless of the selected index. -/
theorem RustContextValueStep.instantiation_eq
    {context : RustRuntimeContext} {source target : RustTerm}
    (hstep : RustContextValueStep context source target) :
    instantiateRuntimeTerm context (erase source) =
      instantiateRuntimeTerm context (erase target) := by
  cases hstep with
  | value index stored hlookup =>
      simpa [instantiateRuntimeTerm, erase, erase_lift, Nat.zero_add] using
        instantiateRuntimeTermAux_lookup_eq context 0 index stored hlookup

theorem instantiateRuntimeTerm_of_noValues
    {context : RustRuntimeContext} {term : MiniKernel.Term}
    (hvalues : ∀ entry ∈ context, entry.value = none) :
    instantiateRuntimeTerm context term = term := by
  exact instantiateRuntimeTermAux_of_noValues hvalues

theorem instantiateRuntimeTypesAux_of_noValues
    {context : RustRuntimeContext} {cutoff : Nat} {types : List MiniKernel.Term}
    (hvalues : ∀ entry ∈ context, entry.value = none) :
    instantiateRuntimeTypesAux context cutoff types = types := by
  induction context generalizing cutoff types with
  | nil => rfl
  | cons entry older ih =>
      have hhead := hvalues entry (by simp)
      have htail : ∀ item ∈ older, item.value = none := by
        intro item hitem
        exact hvalues item (by simp [hitem])
      simp [instantiateRuntimeTypesAux, hhead, ih htail]

theorem instantiatedRuntimeContext_of_noValues
    {context : RustRuntimeContext}
    (hvalues : ∀ entry ∈ context, entry.value = none) :
    instantiatedRuntimeContext context = eraseRuntimeContextTypes context := by
  exact instantiateRuntimeTypesAux_of_noValues hvalues

/- Concrete equations check the de Bruijn behavior at the boundary between a
   let declaration and an older assumption. -/
example : instantiateRuntimeTerm
    ([⟨.natTy, some .zero⟩] : RustRuntimeContext) (.var 0) = .zero := by
  simp [instantiateRuntimeTerm, instantiateRuntimeTermAux, erase,
    MiniKernel.substAt, MiniKernel.liftBy]

example : instantiateRuntimeTerm
    ([⟨.natTy, some .zero⟩, ⟨.natTy, none⟩] : RustRuntimeContext)
      (.var 1) = .var 0 := by
  simp [instantiateRuntimeTerm, instantiateRuntimeTermAux, erase,
    MiniKernel.substAt]

example : instantiatedRuntimeContext
    ([⟨.natTy, some .zero⟩, ⟨.natTy, none⟩] : RustRuntimeContext) =
      [.natTy] := by
  simp [instantiatedRuntimeContext, instantiateRuntimeTerm,
    instantiateRuntimeTermAux, instantiateRuntimeTypesAux,
    eraseRuntimeContextTypes, erase, MiniKernel.substAt,
    MiniKernel.DependentPi.substContextAt, MiniKernel.liftBy_zero]

example : instantiateRuntimeTerm
    ([⟨.natTy, none⟩, ⟨.natTy, some .zero⟩] : RustRuntimeContext)
      (.var 1) = .zero := by
  simp [instantiateRuntimeTerm, instantiateRuntimeTermAux, erase,
    MiniKernel.substAt, MiniKernel.liftBy]

example : instantiateRuntimeTerm
    ([⟨.natTy, none⟩, ⟨.natTy, some (.bound 0)⟩,
      ⟨.natTy, none⟩] : RustRuntimeContext) (.var 1) = .var 1 := by
  simp [instantiateRuntimeTerm, instantiateRuntimeTermAux, erase,
    MiniKernel.substAt, MiniKernel.liftBy]

example : instantiatedRuntimeContext
    ([⟨.natTy, none⟩, ⟨.natTy, some .zero⟩] : RustRuntimeContext) =
      [.natTy] := by
  simp [instantiatedRuntimeContext, instantiateRuntimeTypesAux,
    eraseRuntimeContextTypes, erase, MiniKernel.DependentPi.substContextAt,
    MiniKernel.substAt, MiniKernel.liftBy]

example : instantiatedRuntimeContext
    ([⟨.bound 0, none⟩, ⟨.natTy, some (.bound 0)⟩,
      ⟨.natTy, none⟩] : RustRuntimeContext) = [.var 0, .natTy] := by
  simp [instantiatedRuntimeContext, instantiateRuntimeTypesAux,
    eraseRuntimeContextTypes, erase, MiniKernel.DependentPi.substContextAt,
    MiniKernel.substAt, MiniKernel.liftBy]

theorem eraseRuntimeContextTypes_length (context : RustRuntimeContext) :
    (eraseRuntimeContextTypes context).length = context.length := by
  simp [eraseRuntimeContextTypes]

/-- A runtime context is well typed when each new entry's type is formed in
the older prefix and each stored let value has that type there. -/
inductive RustRuntimeContextOK : RustRuntimeContext → Prop where
  | nil : RustRuntimeContextOK []
  | extend {context : RustRuntimeContext} {entry : RustContextEntry} {level : Nat} :
      RustRuntimeContextOK context →
      MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
        (erase entry.ty) (.sort level) →
      (∀ value, entry.value = some value →
        MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
          (erase value) (erase entry.ty)) →
      RustRuntimeContextOK (entry :: context)

/-- Certified global environments validate every declaration in the context
of earlier declarations, after resolving global names to their de Bruijn
positions. Axioms require a well-formed type; definitions require both a
well-formed type and a value checked at that type. -/
inductive CertifiedGlobalEnvironment : RustEnvironment → Prop where
  | nil : CertifiedGlobalEnvironment []
  | axiomValidated {environment : RustEnvironment} {name : String} {ty : RustTerm}
      {level : Nat} :
      CertifiedGlobalEnvironment environment →
      lookupDeclaration environment name = none →
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment 0 ty)) (.sort level) →
      CertifiedGlobalEnvironment (environment ++ [(name, .axiom ty)])
  | definitionValidated {environment : RustEnvironment} {name : String}
      {ty value : RustTerm} {level : Nat} :
      CertifiedGlobalEnvironment environment →
      lookupDeclaration environment name = none →
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment 0 ty)) (.sort level) →
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment 0 value))
        (erase (resolveGlobalNames environment 0 ty)) →
      CertifiedGlobalEnvironment (environment ++ [(name, .defn ty value)])

/-- Semantic success contract for the executable `sort_of` operation in the
global declaration context. This records its result level and the typing
derivation required for that result. -/
inductive SuccessfulSortOf (environment : RustEnvironment) (term : RustTerm) :
    Nat → Prop where
  | returnsSort {level : Nat} :
      MiniKernel.Scoped 0 (erase term) →
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment 0 term)) (.sort level) →
      SuccessfulSortOf environment term level

/-- Semantic success contract for public `check`: it first establishes that
the expected type inhabits a sort, then that the term has the expected type.
The first premise reflects `check`'s mandatory `sort_of expected` call. -/
inductive SuccessfulCheck (environment : RustEnvironment)
    (term expected : RustTerm) : Prop where
  | returnsUnit {level : Nat} :
      MiniKernel.Scoped 0 (erase term) →
      MiniKernel.Scoped 0 (erase expected) →
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment 0 expected)) (.sort level) →
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment 0 term))
        (erase (resolveGlobalNames environment 0 expected)) →
      SuccessfulCheck environment term expected

/-- Success contract for the checker after stored global definitions have
been instantiated. This is the semantic context used by the fuelled runtime
evaluator; it is distinct from the source declaration context. -/
inductive SuccessfulCheckAfterInstantiation (environment : RustEnvironment)
    (term expected : RustTerm) : Prop where
  | returnsUnit {level : Nat} :
      MiniKernel.Scoped 0 (erase term) →
      MiniKernel.Scoped 0 (erase expected) →
      MiniKernel.DependentPi.HasTypeSum
        (instantiatedRuntimeContext (resolvedRuntimeContext environment))
        (instantiateRuntimeTerm (resolvedRuntimeContext environment)
          (erase (resolveGlobalNames environment 0 expected)))
        (instantiateRuntimeTerm (resolvedRuntimeContext environment)
          (erase (.sort level))) →
      MiniKernel.DependentPi.HasTypeSum
        (instantiatedRuntimeContext (resolvedRuntimeContext environment))
        (instantiateRuntimeTerm (resolvedRuntimeContext environment)
          (erase (resolveGlobalNames environment 0 term)))
        (instantiateRuntimeTerm (resolvedRuntimeContext environment)
          (erase (resolveGlobalNames environment 0 expected))) →
      SuccessfulCheckAfterInstantiation environment term expected

/-- The source-scope premise rules out a local variable accidentally becoming
well typed by aliasing the first global entry after name resolution. -/
theorem SuccessfulSortOf.rejects_open_bound
    (environment : RustEnvironment) (level : Nat) :
    ¬ SuccessfulSortOf environment (.bound 0) level := by
  intro hsuccess
  cases hsuccess with
  | returnsSort hclosed _ => simp [MiniKernel.Scoped, erase] at hclosed

theorem SuccessfulCheck.rejects_open_bound
    (environment : RustEnvironment) (expected : RustTerm) :
    ¬ SuccessfulCheck environment (.bound 0) expected := by
  intro hsuccess
  cases hsuccess with
  | returnsUnit hclosed _ _ _ => simp [MiniKernel.Scoped, erase] at hclosed

/-- A root constant can pass `sort_of` only if global-name resolution finds a
declaration for it. -/
theorem SuccessfulSortOf.constant_is_declared
    (environment : RustEnvironment) (name : String) (level : Nat)
    (hsuccess : SuccessfulSortOf environment (.const name) level) :
    lookupIndexedDeclaration environment name ≠ none := by
  cases hsuccess with
  | returnsSort _ htyping =>
      intro hmissing
      have hresolved : resolveGlobalNames environment 0 (.const name) = .const name := by
        simp [resolveGlobalNames, hmissing]
      have htyping' : MiniKernel.DependentPi.HasTypeSum
          (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
          (.const name) (.sort level) := by
        simpa [hresolved, erase] using htyping
      exact MiniKernel.DependentPi.HasTypeSum.no_const htyping' rfl

/-- An undeclared root constant cannot pass public `check`, either as the
checked term or as the expected type. -/
theorem SuccessfulCheck.constant_is_declared
    (environment : RustEnvironment) (name : String) (expected : RustTerm)
    (hsuccess : SuccessfulCheck environment (.const name) expected) :
    lookupIndexedDeclaration environment name ≠ none := by
  cases hsuccess with
  | returnsUnit _ _ _ htyping =>
      intro hmissing
      have hresolved : resolveGlobalNames environment 0 (.const name) = .const name := by
        simp [resolveGlobalNames, hmissing]
      have htyping' : MiniKernel.DependentPi.HasTypeSum
          (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
          (.const name) (erase (resolveGlobalNames environment 0 expected)) := by
        simpa [hresolved, erase] using htyping
      exact MiniKernel.DependentPi.HasTypeSum.no_const htyping' rfl

theorem SuccessfulCheck.expected_constant_is_declared
    (environment : RustEnvironment) (term : RustTerm) (name : String)
    (hsuccess : SuccessfulCheck environment term (.const name)) :
    lookupIndexedDeclaration environment name ≠ none := by
  cases hsuccess with
  | @returnsUnit level _ _ htype _ =>
      intro hmissing
      have hresolved : resolveGlobalNames environment 0 (.const name) = .const name := by
        simp [resolveGlobalNames, hmissing]
      have htype' : MiniKernel.DependentPi.HasTypeSum
          (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
          (.const name) (.sort level) := by
        simpa [hresolved, erase] using htype
      exact MiniKernel.DependentPi.HasTypeSum.no_const htype' rfl

theorem SuccessfulSortOf.allNamesDeclared
    (environment : RustEnvironment) (term : RustTerm) (level : Nat)
    (hsuccess : SuccessfulSortOf environment term level) :
    AllGlobalNamesDeclared environment term := by
  cases hsuccess with
  | returnsSort _ htyping =>
      exact constantFree_resolved_implies_all_names_declared environment 0 term
        (MiniKernel.DependentPi.HasTypeSum.constantFree htyping)

theorem SuccessfulCheck.term_allNamesDeclared
    (environment : RustEnvironment) (term expected : RustTerm)
    (hsuccess : SuccessfulCheck environment term expected) :
    AllGlobalNamesDeclared environment term := by
  cases hsuccess with
  | returnsUnit _ _ _ htyping =>
      exact constantFree_resolved_implies_all_names_declared environment 0 term
        (MiniKernel.DependentPi.HasTypeSum.constantFree htyping)

theorem SuccessfulCheck.expected_allNamesDeclared
    (environment : RustEnvironment) (term expected : RustTerm)
    (hsuccess : SuccessfulCheck environment term expected) :
    AllGlobalNamesDeclared environment expected := by
  cases hsuccess with
  | returnsUnit _ _ htype _ =>
      exact constantFree_resolved_implies_all_names_declared environment 0 expected
        (MiniKernel.DependentPi.HasTypeSum.constantFree htype)

/-- The mathematical result required from one successful executable
declaration check. Axioms use `sort_of`; definitions call public `check`,
which validates the declared type and checks the body, all in the old
resolved environment. -/
inductive SuccessfulDeclarationValidation
    (environment : RustEnvironment) (name : String) : RustDeclaration → Prop where
  | validatedAxiom {ty : RustTerm} {level : Nat} :
      SuccessfulSortOf environment ty level →
      SuccessfulDeclarationValidation environment name (.axiom ty)
  | validatedDefinition {ty value : RustTerm} :
      SuccessfulCheck environment value ty →
      SuccessfulDeclarationValidation environment name (.defn ty value)

theorem SuccessfulDeclarationValidation.allNamesDeclared
    {environment : RustEnvironment} {name : String} {declaration : RustDeclaration}
    (hvalid : SuccessfulDeclarationValidation environment name declaration) :
    AllGlobalNamesDeclared environment (declarationType declaration) ∧
      (∀ value, declarationValue declaration = some value →
        AllGlobalNamesDeclared environment value) := by
  cases hvalid with
  | validatedAxiom hsort =>
      cases hsort with
      | returnsSort hclosed htyping =>
          constructor
          · exact SuccessfulSortOf.allNamesDeclared _ _ _
              (.returnsSort hclosed htyping)
          · intro value hvalue
            simp [declarationValue] at hvalue
  | validatedDefinition hcheck =>
      cases hcheck with
      | returnsUnit htermClosed hexpectedClosed htype hbody =>
          let hcheck' : SuccessfulCheck environment _ _ :=
            .returnsUnit htermClosed hexpectedClosed htype hbody
          have htypeNames := SuccessfulCheck.expected_allNamesDeclared _ _ _ hcheck'
          have hvalueNames := SuccessfulCheck.term_allNamesDeclared _ _ _ hcheck'
          constructor
          · simpa [declarationType] using htypeNames
          · intro stored hstored
            simp only [declarationValue, Option.some.injEq] at hstored
            subst stored
            exact hvalueNames

/-- A trace of successful per-declaration checks, each performed against the
environment before its atomic append. This is the semantic interface that a
Rust/C# validator-soundness proof must establish from actual checker returns. -/
inductive SuccessfulValidationTrace : RustEnvironment → Prop where
  | nil : SuccessfulValidationTrace []
  | append {environment : RustEnvironment} {name : String}
      {declaration : RustDeclaration} :
      SuccessfulValidationTrace environment →
      lookupDeclaration environment name = none →
      SuccessfulDeclarationValidation environment name declaration →
      SuccessfulValidationTrace (environment ++ [(name, declaration)])

/-- Every successful validation trace yields the certified environment
invariant used by the downstream global-variable and delta-preservation
theorems. -/
theorem SuccessfulValidationTrace.certifiedEnvironment
    {environment : RustEnvironment} (htrace : SuccessfulValidationTrace environment) :
    CertifiedGlobalEnvironment environment := by
  induction htrace with
  | nil => exact .nil
  | @append environment name declaration hprior hfresh hvalidated ih =>
      cases hvalidated with
      | validatedAxiom hsort =>
          cases hsort with
          | returnsSort _ htype => exact .axiomValidated ih hfresh htype
      | validatedDefinition hcheck =>
          cases hcheck with
          | returnsUnit _ _ htype hvalue => exact .definitionValidated ih hfresh htype hvalue

/-- Certified environments have globally unique declaration names, matching
the executable duplicate-name gate and ensuring a resolved constant has one
stable declaration origin. -/
theorem CertifiedGlobalEnvironment.names_nodup
    {environment : RustEnvironment} (hcert : CertifiedGlobalEnvironment environment) :
    (environment.map Prod.fst).Nodup := by
  induction hcert with
  | nil => simp
  | @axiomValidated environment name ty level hprior hfresh htype ih =>
      rw [List.map_append]
      simp only [List.map_cons, List.map_nil]
      apply List.nodup_append.mpr
      refine ⟨ih, by simp, ?_⟩
      intro existing hexisting newest hnewest
      simp only [List.mem_singleton] at hnewest
      subst newest
      have hnot : name ∉ environment.map Prod.fst := by
        intro hmem
        have hne := lookupDeclaration_none_iff_forall_ne environment name |>.mp hfresh
        rcases List.mem_map.mp hmem with ⟨entry, hentry, heq⟩
        exact (hne entry hentry heq).elim
      intro heq
      apply hnot
      rw [← heq]
      exact hexisting
  | @definitionValidated environment name ty value level hprior hfresh htype hvalue ih =>
      rw [List.map_append]
      simp only [List.map_cons, List.map_nil]
      apply List.nodup_append.mpr
      refine ⟨ih, by simp, ?_⟩
      intro existing hexisting newest hnewest
      simp only [List.mem_singleton] at hnewest
      subst newest
      have hnot : name ∉ environment.map Prod.fst := by
        intro hmem
        have hne := lookupDeclaration_none_iff_forall_ne environment name |>.mp hfresh
        rcases List.mem_map.mp hmem with ⟨entry, hentry, heq⟩
        exact (hne entry hentry heq).elim
      intro heq
      apply hnot
      rw [← heq]
      exact hexisting

theorem RustRuntimeContextOK.toContextOKSum {context : RustRuntimeContext}
    (hcontext : RustRuntimeContextOK context) :
    MiniKernel.DependentPi.ContextOKSum (eraseRuntimeContextTypes context) := by
  induction hcontext with
  | nil => exact .base .nil
  | @extend context entry level htail htype _ ih =>
      exact .extend ih htype

/-- Instantiating every stored local definition preserves well-formedness of
the runtime context, including dependent assumptions retained after lets are
removed. -/
theorem RustRuntimeContextOK.instantiateRuntimeTypesAux_preserves_contextOK
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    (newer : List MiniKernel.Term)
    (hsource : MiniKernel.DependentPi.ContextOKSum
      (newer ++ eraseRuntimeContextTypes context)) :
    MiniKernel.DependentPi.ContextOKSum
      (instantiateRuntimeTypesAux context newer.length
        (newer ++ eraseRuntimeContextTypes context)) := by
  induction hcontext generalizing newer with
  | nil =>
      simpa [instantiateRuntimeTypesAux, eraseRuntimeContextTypes] using hsource
  | @extend context entry level htail htype hvalues ih =>
      cases hvalue : entry.value with
      | none =>
          have hsource' : MiniKernel.DependentPi.ContextOKSum
              ((newer ++ [erase entry.ty]) ++ eraseRuntimeContextTypes context) := by
            simpa [eraseRuntimeContextTypes, List.append_assoc] using hsource
          simpa [instantiateRuntimeTypesAux, eraseRuntimeContextTypes, hvalue,
            List.append_assoc] using
            ih (newer := newer ++ [erase entry.ty]) hsource'
      | some value =>
          have hreplacement := hvalues value hvalue
          have hcontextStep :=
            MiniKernel.PortCorrespondence.ContextSubstitution.substContextAt_preserves_contextOKSum
              (replacement := erase value) (fresh := erase entry.ty)
              newer (eraseRuntimeContextTypes context)
              hsource htail.toContextOKSum hreplacement
          let newerTarget := MiniKernel.DependentPi.substContextAt
            (erase value) newer.length (newer ++ [erase entry.ty])
          have hnewerTargetLength : newerTarget.length = newer.length := by
            simpa [newerTarget] using
              substContextAt_prefix_length (erase value) newer (erase entry.ty)
          have hsplit := substContextAt_append_suffix (erase value)
            newer (erase entry.ty) (eraseRuntimeContextTypes context)
          rw [hsplit] at hcontextStep
          have htailContext := ih (newer := newerTarget) hcontextStep.1
          simp only [instantiateRuntimeTypesAux, eraseRuntimeContextTypes, hvalue]
          change MiniKernel.DependentPi.ContextOKSum
            (instantiateRuntimeTypesAux context newer.length
              (MiniKernel.DependentPi.substContextAt (erase value) newer.length
                (newer ++ erase entry.ty :: eraseRuntimeContextTypes context)))
          rw [hsplit]
          have htailContext' := htailContext
          rw [hnewerTargetLength] at htailContext'
          change MiniKernel.DependentPi.ContextOKSum
            (instantiateRuntimeTypesAux context newer.length
              (newerTarget ++ eraseRuntimeContextTypes context))
          exact htailContext'

/-- The context invariant needed by typing preservation follows directly from
the well-typed runtime-context certificate. -/
theorem RustRuntimeContextOK.instantiated_contextOK
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context) :
    MiniKernel.DependentPi.ContextOKSum (instantiatedRuntimeContext context) := by
  simpa [instantiatedRuntimeContext] using
    hcontext.instantiateRuntimeTypesAux_preserves_contextOK []
      hcontext.toContextOKSum

/- Removing the newest runtime let from a typed term and its type is exactly
   the context-substitution operation already proved in the independent
   typing metatheory. -/
theorem RustRuntimeContextOK.newestLet_instantiation_preserves_typing
    {context : RustRuntimeContext} {entry : RustContextEntry} {level : Nat}
    (hcontext : RustRuntimeContextOK (entry :: context))
    {value : RustTerm} (hvalue : entry.value = some value)
    {term ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (entry :: context)) term ty) :
    MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
      (MiniKernel.substAt (erase value) 0 term)
      (MiniKernel.substAt (erase value) 0 ty) := by
  cases hcontext with
  | extend htail htype hvalues =>
      have hcontextOK := htail.toContextOKSum
      have hreplacement := hvalues value hvalue
      have hfresh : MiniKernel.Scoped (eraseRuntimeContextTypes context).length
          (erase entry.ty) :=
        (MiniKernel.DependentPi.HasTypeSum.scoped htype hcontextOK.scoped).1
      have hsub : MiniKernel.DependentPi.ContextSubstitution
          (erase value) (erase entry.ty) 0
          (erase entry.ty :: eraseRuntimeContextTypes context)
          (eraseRuntimeContextTypes context) :=
        .remove (eraseRuntimeContextTypes context)
      have hreplacement' : MiniKernel.DependentPi.HasTypeSum
          (eraseRuntimeContextTypes context)
          (MiniKernel.liftBy 0 0 (erase value))
          (MiniKernel.liftBy 0 0 (erase entry.ty)) := by
        simpa only [MiniKernel.liftBy_zero] using hreplacement
      have htyped := MiniKernel.DependentPi.ContextSubstitution.subst_preserves_typing_sum
        hsub hcontextOK hfresh hreplacement' htyping
      simpa [eraseRuntimeContextTypes, MiniKernel.substAt] using htyped

/-- Instantiating all stored values preserves both a term and its inferred
type in arbitrary well-formed runtime contexts, including mixtures of local
assumptions and definitions. `prefix` records already-retained newer binders;
the generalization is what lets an older definition be substituted through
their dependent types. -/
theorem RustRuntimeContextOK.instantiateRuntimeTermAux_preserves_typing
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    (newer : List MiniKernel.Term)
    (hsource : MiniKernel.DependentPi.ContextOKSum
      (newer ++ eraseRuntimeContextTypes context))
    {term ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (newer ++ eraseRuntimeContextTypes context) term ty) :
    MiniKernel.DependentPi.HasTypeSum
      (instantiateRuntimeTypesAux context newer.length
        (newer ++ eraseRuntimeContextTypes context))
      (instantiateRuntimeTermAux context newer.length term)
      (instantiateRuntimeTermAux context newer.length ty) := by
  induction hcontext generalizing newer term ty with
  | nil =>
      simpa [instantiateRuntimeTypesAux, instantiateRuntimeTermAux,
        eraseRuntimeContextTypes] using htyping
  | @extend context entry level htail htype hvalues ih =>
      cases hvalue : entry.value with
      | none =>
          have hsource' : MiniKernel.DependentPi.ContextOKSum
              ((newer ++ [erase entry.ty]) ++ eraseRuntimeContextTypes context) := by
            simpa [eraseRuntimeContextTypes, List.append_assoc] using hsource
          have htyping' : MiniKernel.DependentPi.HasTypeSum
              ((newer ++ [erase entry.ty]) ++ eraseRuntimeContextTypes context)
              term ty := by
            simpa [eraseRuntimeContextTypes, List.append_assoc] using htyping
          have htailTyping := ih (newer := newer ++ [erase entry.ty])
            hsource' htyping'
          simpa [instantiateRuntimeTypesAux, instantiateRuntimeTermAux,
            eraseRuntimeContextTypes, hvalue, List.append_assoc] using htailTyping
      | some value =>
          have hreplacement := hvalues value hvalue
          have hcontextStep :=
            MiniKernel.PortCorrespondence.ContextSubstitution.substContextAt_preserves_contextOKSum
              (replacement := erase value) (fresh := erase entry.ty)
              newer (eraseRuntimeContextTypes context)
              hsource htail.toContextOKSum hreplacement
          have hstep :=
            MiniKernel.PortCorrespondence.ContextSubstitution.substContextAt_preserves_typing_sum
              (replacement := erase value) (fresh := erase entry.ty)
              (term := term) (ty := ty) newer (eraseRuntimeContextTypes context)
              hsource htail.toContextOKSum hreplacement htyping
          let newerTarget := MiniKernel.DependentPi.substContextAt
            (erase value) newer.length (newer ++ [erase entry.ty])
          have hnewerTargetLength : newerTarget.length = newer.length := by
            simpa [newerTarget] using
              substContextAt_prefix_length (erase value) newer (erase entry.ty)
          have hsplit := substContextAt_append_suffix (erase value)
            newer (erase entry.ty) (eraseRuntimeContextTypes context)
          rw [hsplit] at hcontextStep
          rw [hsplit] at hstep
          have htailTyping := ih (newer := newerTarget) hcontextStep.1 hstep
          simp only [instantiateRuntimeTypesAux, instantiateRuntimeTermAux,
            eraseRuntimeContextTypes, hvalue]
          change MiniKernel.DependentPi.HasTypeSum
            (instantiateRuntimeTypesAux context newer.length
              (MiniKernel.DependentPi.substContextAt (erase value) newer.length
                (newer ++ erase entry.ty :: eraseRuntimeContextTypes context)))
            (instantiateRuntimeTermAux context newer.length
              (MiniKernel.substAt (erase value) newer.length term))
            (instantiateRuntimeTermAux context newer.length
              (MiniKernel.substAt (erase value) newer.length ty))
          rw [hsplit]
          have htailTyping' := htailTyping
          rw [hnewerTargetLength] at htailTyping'
          change MiniKernel.DependentPi.HasTypeSum
            (instantiateRuntimeTypesAux context newer.length
              (newerTarget ++ eraseRuntimeContextTypes context))
            (instantiateRuntimeTermAux context newer.length
              (MiniKernel.substAt (erase value) newer.length term))
            (instantiateRuntimeTermAux context newer.length
              (MiniKernel.substAt (erase value) newer.length ty))
          exact htailTyping'

/-- The generalized prefix theorem specializes to preservation under
instantiation of every stored definition in any runtime context. -/
theorem RustRuntimeContextOK.instantiation_preserves_typing
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    {term ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes context) term ty) :
    MiniKernel.DependentPi.HasTypeSum (instantiatedRuntimeContext context)
      (instantiateRuntimeTerm context term)
      (instantiateRuntimeTerm context ty) := by
  simpa [instantiateRuntimeTerm, instantiatedRuntimeContext,
    eraseRuntimeContextTypes] using
    hcontext.instantiateRuntimeTermAux_preserves_typing []
      hcontext.toContextOKSum htyping

/- Iterating the newest-let theorem handles dependency chains in contexts
   containing only definitions. -/
theorem RustRuntimeContextOK.letOnly_instantiation_preserves_typing
    {context : RustRuntimeContext}
    (hcontext : RustRuntimeContextOK context)
    (hlets : ∀ entry, entry ∈ context → ∃ value, entry.value = some value)
    {term ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes context) term ty) :
    MiniKernel.DependentPi.HasTypeSum (instantiatedRuntimeContext context)
      (instantiateRuntimeTerm context term)
      (instantiateRuntimeTerm context ty) := by
  induction hcontext generalizing term ty with
  | nil =>
      simpa [instantiateRuntimeTerm, instantiateRuntimeTermAux,
        instantiatedRuntimeContext, instantiateRuntimeTypesAux,
        eraseRuntimeContextTypes] using htyping
  | @extend context entry level htail htype hvalues ih =>
      obtain ⟨value, hvalue⟩ := hlets entry (by simp)
      have htailLets : ∀ item, item ∈ context → ∃ stored, item.value = some stored := by
        intro item hitem
        exact hlets item (by simp [hitem])
      have hnewest := RustRuntimeContextOK.newestLet_instantiation_preserves_typing
        (level := level)
        (.extend htail htype hvalues) hvalue htyping
      have htailTyping := ih htailLets hnewest
      simpa [instantiateRuntimeTerm, instantiateRuntimeTermAux,
        instantiatedRuntimeContext, instantiateRuntimeTypesAux,
        eraseRuntimeContextTypes,
        MiniKernel.DependentPi.substContextAt, hvalue,
        MiniKernel.liftBy_zero] using htailTyping

/-- The declaration certificates make the resolved global runtime context
well typed. This is the formal invariant needed for global delta preservation;
correspondence from Rust/C# validation to these certificates remains separate. -/
theorem CertifiedGlobalEnvironment.runtimeContextOK {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment) :
    RustRuntimeContextOK (resolvedRuntimeContext environment) := by
  induction hcert with
  | nil => exact .nil
  | @axiomValidated environment name ty level hprior hfresh htype ih =>
      rw [resolvedRuntimeContext_append_singleton]
      apply RustRuntimeContextOK.extend ih
      · simpa [runtimeEntryOfDeclaration, resolveDeclaration, declarationType] using htype
      · intro value hvalue
        simp [runtimeEntryOfDeclaration, resolveDeclaration, declarationValue] at hvalue
  | @definitionValidated environment name ty value level hprior hfresh htype hvalue ih =>
      rw [resolvedRuntimeContext_append_singleton]
      apply RustRuntimeContextOK.extend ih
      · simpa [runtimeEntryOfDeclaration, resolveDeclaration, declarationType] using htype
      · intro stored hstored
        simp only [runtimeEntryOfDeclaration, resolveDeclaration,
          declarationValue, Option.some.injEq] at hstored
        subst stored
        simpa [runtimeEntryOfDeclaration, resolveDeclaration,
          declarationType, declarationValue] using hvalue

/-- A local runtime context is certified when each entry's type and optional
value check in the older local prefix followed by a successfully validated
global environment. This mirrors the context available when a local entry is
checked, before it is added to the runtime prefix. -/
inductive CertifiedLocalRuntimeContext (environment : RustEnvironment) :
    RustRuntimeContext → Prop where
  | nil (hglobals : SuccessfulValidationTrace environment) :
      CertifiedLocalRuntimeContext environment []
  | extend {older : RustRuntimeContext} {entry : RustContextEntry} {level : Nat} :
      CertifiedLocalRuntimeContext environment older →
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes
          (resolveLocalRuntimeContext environment older ++
            resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment older.length entry.ty))
        (.sort level) →
      (∀ value, entry.value = some value →
        MiniKernel.DependentPi.HasTypeSum
          (eraseRuntimeContextTypes
            (resolveLocalRuntimeContext environment older ++
              resolvedRuntimeContext environment))
          (erase (resolveGlobalNames environment older.length value))
          (erase (resolveGlobalNames environment older.length entry.ty))) →
      CertifiedLocalRuntimeContext environment (entry :: older)

/-- Local entry certificates compose with the certified global context to
give the combined runtime-context invariant required by mixed-trace
preservation. -/
theorem CertifiedLocalRuntimeContext.combined_contextOK
    {environment : RustEnvironment} {locals : RustRuntimeContext}
    (hlocals : CertifiedLocalRuntimeContext environment locals) :
    RustRuntimeContextOK
      (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment) := by
  induction hlocals with
  | nil hglobals => exact hglobals.certifiedEnvironment.runtimeContextOK
  | @extend older entry level hprior htype hvalues ih =>
      have hvalues' : ∀ value,
          (Option.map (resolveGlobalNames environment older.length) entry.value) =
            some value →
          MiniKernel.DependentPi.HasTypeSum
            (eraseRuntimeContextTypes
              (resolveLocalRuntimeContext environment older ++
                resolvedRuntimeContext environment))
            (erase value)
            (erase (resolveGlobalNames environment older.length entry.ty)) := by
        intro value hvalue
        cases hstored : entry.value with
        | none => simp [hstored] at hvalue
        | some stored =>
            simp [hstored] at hvalue
            subst value
            simpa [hstored] using hvalues stored hstored
      simpa [resolveLocalRuntimeContext, List.append_assoc] using
        (RustRuntimeContextOK.extend ih htype hvalues')

/-- Typing derivations in a certified global runtime context are scoped at
exactly the environment length. This packages context well-formedness with
the newest-first environment/context length correspondence. -/
theorem CertifiedGlobalEnvironment.typed_term_scoped
    {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment)
    {term ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment)) term ty) :
    MiniKernel.Scoped environment.length term ∧
      MiniKernel.Scoped environment.length ty := by
  have hctx := hcert.runtimeContextOK.toContextOKSum
  have hscope := MiniKernel.DependentPi.HasTypeSum.scoped htyping hctx.scoped
  rw [eraseRuntimeContextTypes_length, resolvedRuntimeContext_length] at hscope
  exact hscope

/-- Successful axiom/definition validation in a certified prefix implies the
resolved declaration type, and any definition body, are scoped in that prefix. -/
theorem SuccessfulDeclarationValidation.resolved_terms_scoped
    {environment : RustEnvironment} {name : String} {declaration : RustDeclaration}
    (hprior : CertifiedGlobalEnvironment environment)
    (hvalid : SuccessfulDeclarationValidation environment name declaration) :
    (MiniKernel.Scoped 0 (erase (declarationType declaration)) ∧
      MiniKernel.Scoped environment.length
        (erase (resolveGlobalNames environment 0 (declarationType declaration)))) ∧
    (∀ value, declarationValue declaration = some value →
      MiniKernel.Scoped 0 (erase value) ∧
      MiniKernel.Scoped environment.length
        (erase (resolveGlobalNames environment 0 value))) := by
  cases hvalid with
  | validatedAxiom hsort =>
      cases hsort with
      | returnsSort hclosed htype =>
          have hscope := hprior.typed_term_scoped htype
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simpa [declarationType] using hclosed
          · simpa [declarationType] using hscope.1
          · intro value hvalue
            simp [declarationValue] at hvalue
  | validatedDefinition hcheck =>
      cases hcheck with
      | returnsUnit htermClosed hexpectedClosed htype hvalue =>
          have htypeScope := hprior.typed_term_scoped htype
          have hvalueScope := hprior.typed_term_scoped hvalue
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simpa [declarationType] using hexpectedClosed
          · simpa [declarationType] using htypeScope.1
          · intro stored hstored
            simp only [declarationValue, Option.some.injEq] at hstored
            subst stored
            exact ⟨htermClosed, hvalueScope.1⟩

def DeclarationSourceClosed : RustDeclaration → Prop
  | .axiom ty => MiniKernel.Scoped 0 (erase ty)
  | .defn ty value =>
      MiniKernel.Scoped 0 (erase ty) ∧ MiniKernel.Scoped 0 (erase value)

/-- The public validation contracts ensure each accepted declaration's raw
source syntax is closed, before global names are translated to indices. -/
theorem SuccessfulDeclarationValidation.source_closed
    {environment : RustEnvironment} {name : String} {declaration : RustDeclaration}
    (hvalid : SuccessfulDeclarationValidation environment name declaration) :
    DeclarationSourceClosed declaration := by
  cases hvalid with
  | validatedAxiom hsort =>
      cases hsort with
      | returnsSort hclosed _ => simpa [DeclarationSourceClosed] using hclosed
  | validatedDefinition hcheck =>
      cases hcheck with
      | returnsUnit htermClosed hexpectedClosed _ _ =>
          simpa [DeclarationSourceClosed] using And.intro hexpectedClosed htermClosed

/-- Every declaration in a successful validation trace is closed in its
source form; no global entry can legitimize a free local index. -/
theorem SuccessfulValidationTrace.allDeclarationsClosed
    {environment : RustEnvironment} (htrace : SuccessfulValidationTrace environment) :
    ∀ entry ∈ environment, DeclarationSourceClosed entry.2 := by
  induction htrace with
  | nil => simp
  | @append environment name declaration hprior hfresh hvalid ih =>
      intro entry hmem
      rcases List.mem_append.mp hmem with hprevious | hlast
      · exact ih entry hprevious
      · simp only [List.mem_singleton] at hlast
        cases hlast
        exact hvalid.source_closed

/-- A definition in a successful validation trace was checked using only its
declaration prefix. Its raw type and body are closed, and every global name
they mention already occurs in that prefix. This stronger origin fact is
needed to compose global delta steps after resolving names. -/
theorem SuccessfulValidationTrace.indexedDefinition_prefixProperties
    {environment : RustEnvironment} (htrace : SuccessfulValidationTrace environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      index = suffix.length ∧
      MiniKernel.Scoped 0 (erase ty) ∧ MiniKernel.Scoped 0 (erase value) ∧
      AllGlobalNamesDeclared preEnv ty ∧ AllGlobalNamesDeclared preEnv value := by
  induction htrace generalizing name index ty value with
  | nil => simp [lookupIndexedDeclaration] at hlookup
  | @append prior freshName declaration hprior hfresh hvalid ih =>
      rw [lookupIndexedDeclaration_append_singleton] at hlookup
      by_cases hname : freshName = name
      · subst freshName
        simp at hlookup
        rcases hlookup with ⟨rfl, hdeclaration⟩
        cases hdeclaration
        have hclosed := hvalid.source_closed
        have hnames := hvalid.allNamesDeclared
        simp only [DeclarationSourceClosed] at hclosed
        simp only [declarationType, declarationValue] at hnames
        rcases hclosed with ⟨htyClosed, hvalueClosed⟩
        rcases hnames with ⟨htyNames, hvalueNames⟩
        exact ⟨prior, [], by simp, rfl, htyClosed, hvalueClosed,
          htyNames, hvalueNames value rfl⟩
      · cases hpriorLookup : lookupIndexedDeclaration prior name with
        | none => simp [hname, hpriorLookup] at hlookup
        | some found =>
            rcases found with ⟨oldIndex, oldDeclaration⟩
            have hpair : (oldIndex + 1, oldDeclaration) =
                (index, .defn ty value) := by
              simpa [hname, hpriorLookup] using hlookup
            rcases Prod.mk.inj hpair with ⟨hindex, hdeclaration⟩
            cases hdeclaration
            obtain ⟨preEnv, suffix, henv, hindexTail, htyClosed, hvalueClosed,
              htyNames, hvalueNames⟩ := ih hpriorLookup
            refine ⟨preEnv, suffix ++ [(freshName, declaration)], ?_, ?_,
              htyClosed, hvalueClosed, htyNames, hvalueNames⟩
            · rw [henv]
              simp [List.append_assoc]
            ·
              rw [List.length_append, List.length_singleton]
              omega

/-- Source closure of every declaration in a successful validation trace is
preserved by erasure into the Lean global environment. -/
theorem SuccessfulValidationTrace.erasedEnvironment_terms_scoped
    {environment : RustEnvironment} (htrace : SuccessfulValidationTrace environment) :
    (∀ name ty, (name, .axiom ty) ∈ eraseEnvironment environment →
      MiniKernel.Scoped 0 ty) ∧
    (∀ name ty value, (name, .defn ty value) ∈ eraseEnvironment environment →
      MiniKernel.Scoped 0 ty ∧ MiniKernel.Scoped 0 value) := by
  have hclosed := htrace.allDeclarationsClosed
  constructor
  · intro name ty hmem
    rcases List.mem_map.mp hmem with ⟨sourcePair, hsource, heq⟩
    rcases sourcePair with ⟨sourceName, declaration⟩
    cases declaration with
    | «axiom» sourceType =>
        simp only [eraseEnvironment, eraseDeclaration, Prod.mk.injEq] at heq
        rcases heq with ⟨hname, hdecl⟩
        subst sourceName
        injection hdecl with htype
        cases htype
        simpa [DeclarationSourceClosed] using
          hclosed (name, .axiom sourceType) hsource
    | defn sourceType value => simp [eraseEnvironment, eraseDeclaration] at heq
  · intro name ty value hmem
    rcases List.mem_map.mp hmem with ⟨sourcePair, hsource, heq⟩
    rcases sourcePair with ⟨sourceName, declaration⟩
    cases declaration with
    | «axiom» sourceType => simp [eraseEnvironment, eraseDeclaration] at heq
    | defn sourceType sourceValue =>
        simp only [eraseEnvironment, eraseDeclaration, Prod.mk.injEq] at heq
        rcases heq with ⟨hname, hdecl⟩
        subst sourceName
        injection hdecl with htype hvalue
        cases htype
        cases hvalue
        simpa [DeclarationSourceClosed] using
          hclosed (name, .defn sourceType sourceValue) hsource

/-- Successfully validated global declarations are closed, so instantiating
any local runtime context leaves their Lean environment unchanged. -/
theorem SuccessfulValidationTrace.instantiate_erasedEnvironment_eq
    {environment : RustEnvironment} (htrace : SuccessfulValidationTrace environment)
    (context : RustRuntimeContext) :
    instantiateLeanEnvironment context (eraseEnvironment environment) =
      eraseEnvironment environment := by
  exact instantiateLeanEnvironment_of_scoped context (eraseEnvironment environment)
    htrace.erasedEnvironment_terms_scoped.1 htrace.erasedEnvironment_terms_scoped.2

/-- Under a well-typed runtime context, a selected stored let value has the
same type as its variable after lifting from its home scope through the
intervening entries. -/
theorem RustRuntimeContextOK.liftedValue_typed
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    (index : Nat) (value : RustTerm)
    (hlookup : lookupRuntimeValue context index = some value) :
    ∃ ty : MiniKernel.Term,
      MiniKernel.DependentPi.lookupType (eraseRuntimeContextTypes context) index = some ty ∧
      MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
        (MiniKernel.liftBy (index + 1) 0 (erase value)) ty := by
  induction hcontext generalizing index with
  | nil => simp [lookupRuntimeValue] at hlookup
  | @extend context entry level htail htype hvalue ih =>
      cases index with
      | zero =>
          simp only [lookupRuntimeValue] at hlookup
          have htyped := hvalue value hlookup
          have htarget : MiniKernel.DependentPi.ContextOKSum
              (erase entry.ty :: eraseRuntimeContextTypes context) := .extend
                (RustRuntimeContextOK.toContextOKSum htail) htype
          have hweak := MiniKernel.DependentPi.HasTypeSum.weaken_insert
            (cutoff := 0) (fresh := erase entry.ty)
            (RustRuntimeContextOK.toContextOKSum htail) (by omega)
            (by simpa [MiniKernel.DependentPi.insertContextAt] using htarget) htyped
          refine ⟨MiniKernel.liftBy 1 0 (erase entry.ty), ?_, hweak⟩
          simp [eraseRuntimeContextTypes,
            MiniKernel.DependentPi.lookupType, MiniKernel.DependentPi.lookupHome]
      | succ index =>
          simp only [lookupRuntimeValue] at hlookup
          obtain ⟨ty, htylookup, htyped⟩ := ih index hlookup
          have htarget : MiniKernel.DependentPi.ContextOKSum
              (erase entry.ty :: eraseRuntimeContextTypes context) := .extend
                (RustRuntimeContextOK.toContextOKSum htail) htype
          have hweak := MiniKernel.DependentPi.HasTypeSum.weaken_insert
            (cutoff := 0) (fresh := erase entry.ty)
            (RustRuntimeContextOK.toContextOKSum htail) (by omega)
            (by simpa [MiniKernel.DependentPi.insertContextAt] using htarget) htyped
          refine ⟨MiniKernel.liftBy 1 0 ty, ?_, ?_⟩
          · exact lookupType_cons_succ (erase entry.ty) index htylookup
          · simpa [MiniKernel.liftBy_comp, Nat.add_assoc,
              eraseRuntimeContextTypes, List.map_cons,
              MiniKernel.DependentPi.insertContextAt] using hweak

/-- A definition just validated against a certified prefix is stored as the
newest entry of the resolved runtime context. The generic runtime-context
preservation theorem therefore types the exact lifted value selected by
WHNF, at the lifted declared type. -/
theorem certifiedAppendDefinition_value_typed
    {environment : RustEnvironment} {name : String} {ty value : RustTerm}
    {level : Nat}
    (hprior : CertifiedGlobalEnvironment environment)
    (hfresh : lookupDeclaration environment name = none)
    (htype : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment 0 ty)) (.sort level))
    (hvalue : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment 0 value))
      (erase (resolveGlobalNames environment 0 ty))) :
    MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes
        (resolvedRuntimeContext (environment ++ [(name, .defn ty value)])))
      (MiniKernel.liftBy 1 0 (erase (resolveGlobalNames environment 0 value)))
      (MiniKernel.liftBy 1 0 (erase (resolveGlobalNames environment 0 ty))) := by
  have hcert : CertifiedGlobalEnvironment (environment ++ [(name, .defn ty value)]) :=
    .definitionValidated hprior hfresh htype hvalue
  have hok := hcert.runtimeContextOK
  rw [resolvedRuntimeContext_append_singleton] at hok ⊢
  have hstored : lookupRuntimeValue
      (runtimeEntryOfDeclaration (resolveDeclaration environment (.defn ty value)) ::
        resolvedRuntimeContext environment) 0 =
      some (resolveGlobalNames environment 0 value) := by
    simp [lookupRuntimeValue, runtimeEntryOfDeclaration, resolveDeclaration,
      declarationValue]
  obtain ⟨storedType, hstoredType, hstoredTyped⟩ :=
    hok.liftedValue_typed 0 (resolveGlobalNames environment 0 value) hstored
  have hstoredType' :
      MiniKernel.liftBy 1 0 (erase (resolveGlobalNames environment 0 ty)) = storedType := by
    simpa [lookupRuntimeType, lookupType, lookupHome, contextTypes,
      eraseRuntimeContextTypes, runtimeEntryOfDeclaration, resolveDeclaration,
      declarationType, MiniKernel.DependentPi.lookupType, MiniKernel.DependentPi.lookupHome]
      using hstoredType
  rw [← hstoredType'] at hstoredTyped
  simpa [MiniKernel.liftBy, erase_lift] using hstoredTyped

/-- Any definition selected by name/index in a certified environment has a
corresponding value at that index in the resolved runtime context. Later
fresh declarations shift both the indexed lookup and the context position in
lockstep. -/
theorem CertifiedGlobalEnvironment.indexedDefinition_hasRuntimeValue
    {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ storedValue,
      lookupRuntimeValue (resolvedRuntimeContext environment) index =
        some storedValue := by
  induction hcert generalizing name index ty value with
  | nil =>
      simp [lookupIndexedDeclaration] at hlookup
  | @axiomValidated prior freshName freshTy level hprior hfresh htype ih =>
      rw [lookupIndexedDeclaration_append_singleton] at hlookup
      by_cases hname : freshName = name
      · simp [hname] at hlookup
      · cases hpriorLookup : lookupIndexedDeclaration prior name with
        | none => simp [hname, hpriorLookup] at hlookup
        | some found =>
          cases found with
          | mk oldIndex oldDeclaration =>
            rw [ite_eq_right hname, hpriorLookup] at hlookup
            have hpair : (oldIndex + 1, oldDeclaration) =
                (index, .defn ty value) := by simpa using hlookup
            rcases Prod.mk.inj hpair with ⟨hindex, hdecl⟩
            cases hdecl
            have hprevious : lookupIndexedDeclaration prior name =
                some (oldIndex, .defn ty value) := hpriorLookup
            obtain ⟨storedValue, hstored⟩ := ih hprevious
            rw [resolvedRuntimeContext_append_singleton]
            refine ⟨storedValue, ?_⟩
            simpa [lookupRuntimeValue, ← hindex] using hstored
  | @definitionValidated prior freshName freshTy freshValue level hprior hfresh htype hvalue ih =>
      rw [lookupIndexedDeclaration_append_singleton] at hlookup
      by_cases hname : freshName = name
      · simp [hname] at hlookup
        obtain ⟨rfl, hdecl⟩ := hlookup
        cases hdecl
        rw [resolvedRuntimeContext_append_singleton]
        refine ⟨resolveGlobalNames prior 0 freshValue, ?_⟩
        simp [lookupRuntimeValue, runtimeEntryOfDeclaration, resolveDeclaration,
          declarationValue]
      · cases hpriorLookup : lookupIndexedDeclaration prior name with
        | none => simp [hname, hpriorLookup] at hlookup
        | some found =>
          cases found with
          | mk oldIndex oldDeclaration =>
            rw [ite_eq_right hname, hpriorLookup] at hlookup
            have hpair : (oldIndex + 1, oldDeclaration) =
                (index, .defn ty value) := by simpa using hlookup
            rcases Prod.mk.inj hpair with ⟨hindex, hdecl⟩
            cases hdecl
            have hprevious : lookupIndexedDeclaration prior name =
                some (oldIndex, .defn ty value) := hpriorLookup
            obtain ⟨storedValue, hstored⟩ := ih hprevious
            rw [resolvedRuntimeContext_append_singleton]
            refine ⟨storedValue, ?_⟩
            simpa [lookupRuntimeValue, ← hindex] using hstored

/-- In a certified environment, an indexed definition comes from a unique
declaration position: its stored runtime value is exactly the declaration
body resolved against the prefix where the declaration was checked. -/
theorem CertifiedGlobalEnvironment.indexedDefinition_origin
    {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      index = suffix.length ∧
      lookupRuntimeValue (resolvedRuntimeContext environment) index =
        some (resolveGlobalNames preEnv 0 value) ∧
      MiniKernel.DependentPi.lookupType
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment)) index =
          some (MiniKernel.liftBy (index + 1) 0
            (erase (resolveGlobalNames preEnv 0 ty))) := by
  induction hcert generalizing name index ty value with
  | nil =>
      simp [lookupIndexedDeclaration] at hlookup
  | @axiomValidated prior freshName freshTy level hprior hfresh htype ih =>
      rw [lookupIndexedDeclaration_append_singleton] at hlookup
      by_cases hname : freshName = name
      · simp [hname] at hlookup
      · cases hpriorLookup : lookupIndexedDeclaration prior name with
        | none => simp [hname, hpriorLookup] at hlookup
        | some found =>
          cases found with
          | mk oldIndex oldDeclaration =>
            rw [ite_eq_right hname, hpriorLookup] at hlookup
            have hpair : (oldIndex + 1, oldDeclaration) =
                (index, .defn ty value) := by simpa using hlookup
            rcases Prod.mk.inj hpair with ⟨hindex, hdecl⟩
            cases hdecl
            obtain ⟨preEnv, suffix, henv, hindex', hvalue, htypeOld⟩ :=
              ih hpriorLookup
            have hshiftType := lookupType_append_shift
              [erase (resolveGlobalNames prior 0 freshTy)]
              (eraseRuntimeContextTypes (resolvedRuntimeContext prior))
              oldIndex
              (MiniKernel.liftBy (oldIndex + 1) 0
                (erase (resolveGlobalNames preEnv 0 ty))) htypeOld
            refine ⟨preEnv, suffix ++ [(freshName, .axiom freshTy)],
              ?_, ?_, ?_, ?_⟩
            · rw [henv]
              simp [List.append_assoc]
            · rw [← hindex]
              simp [hindex']
            · rw [resolvedRuntimeContext_append_singleton]
              rw [← hindex]
              simp only [lookupRuntimeValue]
              exact hvalue
            · rw [resolvedRuntimeContext_append_singleton, ← hindex]
              have hshiftType' := hshiftType
              rw [MiniKernel.liftBy_comp] at hshiftType'
              simpa [eraseRuntimeContextTypes, runtimeEntryOfDeclaration,
                resolveDeclaration, declarationType] using hshiftType'
  | @definitionValidated prior freshName freshTy freshValue level hprior hfresh htype hvalue ih =>
      rw [lookupIndexedDeclaration_append_singleton] at hlookup
      by_cases hname : freshName = name
      · subst name
        simp at hlookup
        rcases hlookup with ⟨hindex, hdecl⟩
        cases hindex
        cases hdecl
        subst ty
        subst value
        refine ⟨prior, [], ?_, rfl, ?_, ?_⟩
        · simp
        · rw [resolvedRuntimeContext_append_singleton]
          simp [lookupRuntimeValue, runtimeEntryOfDeclaration,
            resolveDeclaration, declarationValue]
        · rw [resolvedRuntimeContext_append_singleton]
          simp [eraseRuntimeContextTypes, runtimeEntryOfDeclaration,
            resolveDeclaration, declarationType, MiniKernel.DependentPi.lookupType,
            MiniKernel.DependentPi.lookupHome]
      · cases hpriorLookup : lookupIndexedDeclaration prior name with
        | none => simp [hname, hpriorLookup] at hlookup
        | some found =>
          cases found with
          | mk oldIndex oldDeclaration =>
            rw [ite_eq_right hname, hpriorLookup] at hlookup
            have hpair : (oldIndex + 1, oldDeclaration) =
                (index, .defn ty value) := by simpa using hlookup
            rcases Prod.mk.inj hpair with ⟨hindex, hdecl⟩
            cases hdecl
            obtain ⟨preEnv, suffix, henv, hindex', hvalue', htypeOld⟩ :=
              ih hpriorLookup
            have hshiftType := lookupType_append_shift
              [erase (resolveGlobalNames prior 0 freshTy)]
              (eraseRuntimeContextTypes (resolvedRuntimeContext prior))
              oldIndex
              (MiniKernel.liftBy (oldIndex + 1) 0
                (erase (resolveGlobalNames preEnv 0 ty))) htypeOld
            refine ⟨preEnv, suffix ++ [(freshName, .defn freshTy freshValue)],
              ?_, ?_, ?_, ?_⟩
            · rw [henv]
              simp [List.append_assoc]
            · rw [← hindex]
              simp [hindex']
            · rw [resolvedRuntimeContext_append_singleton]
              rw [← hindex]
              simp only [lookupRuntimeValue]
              exact hvalue'
            · rw [resolvedRuntimeContext_append_singleton, ← hindex]
              have hshiftType' := hshiftType
              rw [MiniKernel.liftBy_comp] at hshiftType'
              simpa [eraseRuntimeContextTypes, runtimeEntryOfDeclaration,
                resolveDeclaration, declarationType] using hshiftType'

/-- The resolved runtime context stores each declaration type in the
declaration-time scope; selecting its index returns that type lifted across
the declaration itself and all later entries. -/
theorem CertifiedGlobalEnvironment.indexedDeclaration_type_origin
    {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment)
    {name : String} {index : Nat} {declaration : RustDeclaration}
    (hlookup : lookupIndexedDeclaration environment name = some (index, declaration)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, declaration)] ++ suffix ∧
      index = suffix.length ∧
      MiniKernel.DependentPi.lookupType
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment)) index =
          some (MiniKernel.liftBy (index + 1) 0
            (erase (resolveGlobalNames preEnv 0 (declarationType declaration)))) := by
  induction hcert generalizing name index declaration with
  | nil =>
      simp [lookupIndexedDeclaration] at hlookup
  | @axiomValidated prior freshName freshTy level hprior hfresh htype ih =>
      rw [lookupIndexedDeclaration_append_singleton] at hlookup
      by_cases hname : freshName = name
      · subst name
        simp at hlookup
        rcases hlookup with ⟨hindex, hdecl⟩
        cases hindex
        cases hdecl
        refine ⟨prior, [], ?_, rfl, ?_⟩
        · simp
        · rw [resolvedRuntimeContext_append_singleton]
          simp [eraseRuntimeContextTypes, runtimeEntryOfDeclaration,
            resolveDeclaration, declarationType, MiniKernel.DependentPi.lookupType,
            MiniKernel.DependentPi.lookupHome]
      · cases hpriorLookup : lookupIndexedDeclaration prior name with
        | none => simp [hname, hpriorLookup] at hlookup
        | some found =>
          cases found with
          | mk oldIndex oldDeclaration =>
            rw [ite_eq_right hname, hpriorLookup] at hlookup
            have hpair : (oldIndex + 1, oldDeclaration) = (index, declaration) := by
              simpa using hlookup
            rcases Prod.mk.inj hpair with ⟨hindex, hdecl⟩
            cases hdecl
            obtain ⟨preEnv, suffix, henv, hindex', htypeOld⟩ :=
              ih hpriorLookup
            have hshift := lookupType_append_shift
              [erase (resolveGlobalNames prior 0 (declarationType
                (.axiom freshTy)))]
              (eraseRuntimeContextTypes (resolvedRuntimeContext prior))
              oldIndex
              (MiniKernel.liftBy (oldIndex + 1) 0
                (erase (resolveGlobalNames preEnv 0 (declarationType declaration))))
              htypeOld
            refine ⟨preEnv, suffix ++ [(freshName, .axiom freshTy)], ?_, ?_, ?_⟩
            · rw [henv]
              simp [List.append_assoc]
            · rw [← hindex]
              simp [hindex']
            · rw [resolvedRuntimeContext_append_singleton, ← hindex]
              have hshift' := hshift
              rw [MiniKernel.liftBy_comp] at hshift'
              simpa [eraseRuntimeContextTypes, runtimeEntryOfDeclaration,
                resolveDeclaration, declarationType] using hshift'
  | @definitionValidated prior freshName freshTy freshValue level hprior hfresh htype hvalue ih =>
      rw [lookupIndexedDeclaration_append_singleton] at hlookup
      by_cases hname : freshName = name
      · subst name
        simp at hlookup
        rcases hlookup with ⟨hindex, hdecl⟩
        cases hindex
        cases hdecl
        refine ⟨prior, [], ?_, rfl, ?_⟩
        · simp
        · rw [resolvedRuntimeContext_append_singleton]
          simp [eraseRuntimeContextTypes, runtimeEntryOfDeclaration,
            resolveDeclaration, declarationType, MiniKernel.DependentPi.lookupType,
            MiniKernel.DependentPi.lookupHome]
      · cases hpriorLookup : lookupIndexedDeclaration prior name with
        | none => simp [hname, hpriorLookup] at hlookup
        | some found =>
          cases found with
          | mk oldIndex oldDeclaration =>
            rw [ite_eq_right hname, hpriorLookup] at hlookup
            have hpair : (oldIndex + 1, oldDeclaration) = (index, declaration) := by
              simpa using hlookup
            rcases Prod.mk.inj hpair with ⟨hindex, hdecl⟩
            cases hdecl
            obtain ⟨preEnv, suffix, henv, hindex', htypeOld⟩ :=
              ih hpriorLookup
            have hshift := lookupType_append_shift
              [erase (resolveGlobalNames prior 0 (declarationType
                (.defn freshTy freshValue)))]
              (eraseRuntimeContextTypes (resolvedRuntimeContext prior))
              oldIndex
              (MiniKernel.liftBy (oldIndex + 1) 0
                (erase (resolveGlobalNames preEnv 0 (declarationType declaration))))
              htypeOld
            refine ⟨preEnv, suffix ++ [(freshName, .defn freshTy freshValue)],
              ?_, ?_, ?_⟩
            · rw [henv]
              simp [List.append_assoc]
            · rw [← hindex]
              simp [hindex']
            · rw [resolvedRuntimeContext_append_singleton, ← hindex]
              have hshift' := hshift
              rw [MiniKernel.liftBy_comp] at hshift'
              simpa [eraseRuntimeContextTypes, runtimeEntryOfDeclaration,
                resolveDeclaration, declarationType] using hshift'

/-- A certified global delta unfolding is the same lookup step as unfolding
the corresponding bound value in the resolved runtime context. Its source
global resolves to the certified index, and its stored body is resolved in
the declaration's home prefix. -/
theorem CertifiedGlobalEnvironment.resolvedDelta_contextValueStep
    {environment : RustEnvironment} (hcert : CertifiedGlobalEnvironment environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      index = suffix.length ∧
      erase (resolveGlobalNames environment 0 (.const name)) = .var index ∧
      RustContextValueStep (resolvedRuntimeContext environment) (.bound index)
        (lift (resolveGlobalNames preEnv 0 value) 0 (index + 1)) := by
  obtain ⟨preEnv, suffix, henv, hindex, hstored, _⟩ :=
    hcert.indexedDefinition_origin hlookup
  refine ⟨preEnv, suffix, henv, hindex, ?_, ?_⟩
  · simp [resolveGlobalNames_constant, hlookup, erase]
  · exact .value index (resolveGlobalNames preEnv 0 value) hstored

/-- The raw body of a validated global definition resolves in the final
environment to exactly the lifted body stored at its home position in the
resolved runtime context. -/
theorem SuccessfulValidationTrace.resolveDefinitionValue
    {environment : RustEnvironment} (htrace : SuccessfulValidationTrace environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      index = suffix.length ∧
      resolveGlobalNames environment 0 value =
        lift (resolveGlobalNames preEnv 0 value) 0 (index + 1) ∧
      RustContextValueStep (resolvedRuntimeContext environment) (.bound index)
        (lift (resolveGlobalNames preEnv 0 value) 0 (index + 1)) := by
  obtain ⟨preEnv, suffix, henv, hindex, _, hvalueClosed, _, hvalueNames⟩ :=
    htrace.indexedDefinition_prefixProperties hlookup
  have hcert := htrace.certifiedEnvironment
  obtain ⟨contextPrefix, contextSuffix, hcontextEnv, hcontextIndex,
    _, hcontextStep⟩ := hcert.resolvedDelta_contextValueStep hlookup
  have happend :
      preEnv ++ ([(name, .defn ty value)] ++ suffix) =
        contextPrefix ++ ([(name, .defn ty value)] ++ contextSuffix) := by
    simpa [List.append_assoc] using henv.symm.trans hcontextEnv
  have hprefixLength : preEnv.length = contextPrefix.length := by
    have hlenLeft : environment.length = preEnv.length + 1 + suffix.length := by
      rw [henv]
      simp [List.length_append]
      omega
    have hlenRight : environment.length = contextPrefix.length + 1 + contextSuffix.length := by
      rw [hcontextEnv]
      simp [List.length_append]
      omega
    omega
  have hprefixEq := List.append_inj_left happend hprefixLength
  have hcontextStep' : RustContextValueStep (resolvedRuntimeContext environment)
      (.bound index) (lift (resolveGlobalNames preEnv 0 value) 0 (index + 1)) := by
    rw [hprefixEq]
    simpa [hcontextIndex, hindex] using hcontextStep
  have hnodup := htrace.certifiedEnvironment.names_nodup
  rw [henv] at hnodup
  have hnodupSplit :
      (preEnv.map Prod.fst ++
        ([(name, PortDeclaration.defn ty value)] ++ suffix).map Prod.fst).Nodup := by
    simpa [List.map_append, List.append_assoc] using hnodup
  obtain ⟨_, _, hdisjoint⟩ := List.nodup_append.mp hnodupSplit
  have hfresh : ∀ entry, entry ∈ ([(name, .defn ty value)] ++ suffix) →
      lookupIndexedDeclaration preEnv entry.1 = none := by
    intro entry hentry
    have hnot : entry.1 ∉ preEnv.map Prod.fst := by
      intro hmem
      have htail : entry.1 ∈ ([(name, PortDeclaration.defn ty value)] ++ suffix).map Prod.fst :=
        List.mem_map.mpr ⟨entry, hentry, rfl⟩
      have hne := hdisjoint entry.1 hmem entry.1 htail
      exact hne rfl
    have hlookupDecl : lookupDeclaration preEnv entry.1 = none := by
      apply (lookupDeclaration_none_iff_forall_ne preEnv entry.1).2
      intro prior hprior heq
      apply hnot
      have hmem : entry.1 ∈ preEnv.map Prod.fst := by
        rw [← heq]
        exact List.mem_map.mpr ⟨prior, hprior, rfl⟩
      exact hmem
    have hmap := lookupIndexedDeclaration_declaration preEnv entry.1
    rw [hlookupDecl] at hmap
    cases hindex' : lookupIndexedDeclaration preEnv entry.1 with
    | none => rfl
    | some found => simp [hindex'] at hmap
  have hresolved := resolveGlobalNames_append_fresh preEnv
    ([(name, PortDeclaration.defn ty value)] ++ suffix) 0 value
    hvalueClosed hvalueNames hfresh
  have hresolved' : resolveGlobalNames environment 0 value =
      lift (resolveGlobalNames preEnv 0 value) 0 (suffix.length + 1) := by
    rw [henv]
    simpa [List.length_append, List.length_cons] using hresolved
  refine ⟨preEnv, suffix, henv, hindex, ?_, hcontextStep'⟩
  simpa [hindex, Nat.add_comm] using hresolved'


/-- Global delta steps become equality after instantiating the resolved
runtime context. This is the global-definition counterpart of local-let
stuttering and is the bridge used to extend typing preservation to certified
global environments. -/
theorem CertifiedGlobalEnvironment.resolvedDelta_instantiation_eq
    {environment : RustEnvironment} (hcert : CertifiedGlobalEnvironment environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      index = suffix.length ∧
      instantiateRuntimeTerm (resolvedRuntimeContext environment) (.var index) =
        instantiateRuntimeTerm (resolvedRuntimeContext environment)
          (MiniKernel.liftBy (index + 1) 0
            (erase (resolveGlobalNames preEnv 0 value))) := by
  obtain ⟨preEnv, suffix, henv, hindex, _, hstep⟩ :=
    hcert.resolvedDelta_contextValueStep hlookup
  refine ⟨preEnv, suffix, henv, hindex, ?_⟩
  simpa [erase, erase_lift, Nat.zero_add] using hstep.instantiation_eq

/-- In a certified environment, a named global resolves to a variable typed
at the resolved declaration type, under any local prefix. Unlike the raw
index correspondence, this theorem uses the same resolved context established
well formed by the certificate. -/
theorem CertifiedGlobalEnvironment.resolvedGlobalConstant_typing
    {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment)
    (locals : List MiniKernel.Term)
    {name : String} {index : Nat} {declaration : RustDeclaration}
    (hlookup : lookupIndexedDeclaration environment name = some (index, declaration)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, declaration)] ++ suffix ∧
      MiniKernel.DependentPi.HasTypeSum
        (locals ++ eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment locals.length (.const name)))
        (MiniKernel.liftBy (index + locals.length + 1) 0
          (erase (resolveGlobalNames preEnv 0 (declarationType declaration)))) := by
  obtain ⟨preEnv, suffix, henv, hindex, hlookupType⟩ :=
    hcert.indexedDeclaration_type_origin hlookup
  have hlocal := lookupType_append_shift locals
    (eraseRuntimeContextTypes (resolvedRuntimeContext environment)) index
    (MiniKernel.liftBy (index + 1) 0
      (erase (resolveGlobalNames preEnv 0 (declarationType declaration)))) hlookupType
  have htypeEq : MiniKernel.liftBy locals.length 0
      (MiniKernel.liftBy (index + 1) 0
        (erase (resolveGlobalNames preEnv 0 (declarationType declaration)))) =
      MiniKernel.liftBy (index + locals.length + 1) 0
        (erase (resolveGlobalNames preEnv 0 (declarationType declaration))) := by
    rw [MiniKernel.liftBy_comp]
    congr 1 <;> omega
  refine ⟨preEnv, suffix, henv, ?_⟩
  rw [resolveGlobalNames_constant, hlookup]
  simp only [erase]
  rw [← htypeEq]
  exact MiniKernel.DependentPi.HasTypeSum.base
    (MiniKernel.DependentPi.HasTypeConv.exact
      (MiniKernel.DependentPi.HasType.var hlocal))

/-- Certified indexed definitions select values whose WHNF unfolding is
well typed, even after any number of later fresh declarations have shifted
their indices. -/
theorem CertifiedGlobalEnvironment.indexedDefinition_value_typed
    {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ storedValue storedType,
      lookupRuntimeValue (resolvedRuntimeContext environment) index = some storedValue ∧
      MiniKernel.DependentPi.lookupType
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment)) index =
          some storedType ∧
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (MiniKernel.liftBy (index + 1) 0 (erase storedValue)) storedType := by
  obtain ⟨storedValue, hstored⟩ :=
    hcert.indexedDefinition_hasRuntimeValue hlookup
  obtain ⟨storedType, hstoredType, htyped⟩ :=
    hcert.runtimeContextOK.liftedValue_typed index storedValue hstored
  exact ⟨storedValue, storedType, hstored, hstoredType, htyped⟩

/-- The selected global delta target is typed at the declaration's resolved
type. The value and type origins share the declaration-time prefix. -/
theorem CertifiedGlobalEnvironment.indexedDefinition_delta_preserves_type
    {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (MiniKernel.liftBy (index + 1) 0
          (erase (resolveGlobalNames preEnv 0 value)))
        (MiniKernel.liftBy (index + 1) 0
          (erase (resolveGlobalNames preEnv 0 ty))) := by
  obtain ⟨preEnv, suffix, henv, hindex, hstored, htypeLookup⟩ :=
    hcert.indexedDefinition_origin hlookup
  obtain ⟨storedType, hstoredType, htyped⟩ :=
    hcert.runtimeContextOK.liftedValue_typed index
      (resolveGlobalNames preEnv 0 value) hstored
  have htypeEq : storedType = MiniKernel.liftBy (index + 1) 0
      (erase (resolveGlobalNames preEnv 0 ty)) := by
    rw [htypeLookup] at hstoredType
    exact Option.some.inj hstoredType.symm
  refine ⟨preEnv, suffix, henv, ?_⟩
  rw [htypeEq] at htyped
  simpa [hstored] using htyped

/-- End-to-end trace form of global delta preservation: once every declaration
has a successful validation derivation and is appended fresh, every selected
definition unfolds to a term typed at its resolved declaration type. -/
theorem SuccessfulValidationTrace.globalDefinition_delta_preserves_type
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (MiniKernel.liftBy (index + 1) 0
          (erase (resolveGlobalNames preEnv 0 value)))
        (MiniKernel.liftBy (index + 1) 0
          (erase (resolveGlobalNames preEnv 0 ty))) := by
  exact htrace.certifiedEnvironment.indexedDefinition_delta_preserves_type hlookup



/-- A let-bound variable's WHNF unfolding preserves its declared type when
the runtime context certifies each stored value in its home scope. -/
theorem RustRuntimeContextOK.contextValue_preserves_typing
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    {index : Nat} {value ty : RustTerm}
    (hvalue : lookupRuntimeValue context index = some value)
    (htype : lookupRuntimeType context index = some ty) :
    MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
      (MiniKernel.liftBy (index + 1) 0 (erase value)) (erase ty) := by
  obtain ⟨storedType, hstoredType, hstoredTyped⟩ :=
    hcontext.liftedValue_typed index value hvalue
  have hlookupLean := erase_lookupRuntimeType context index
  rw [htype] at hlookupLean
  have htypeEq : some storedType = some (erase ty) :=
    hstoredType.symm.trans hlookupLean.symm
  injection htypeEq with htypeEq
  subst storedType
  simpa [erase_lift] using hstoredTyped

/-- A context-dependent let-value WHNF step preserves a conversion-wrapped
variable typing derivation, using the runtime context's home-scope certificate. -/
theorem RustRuntimeContextOK.contextValue_step_preserves_typing
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    {index : Nat} {value target : RustTerm} {ty : MiniKernel.Term}
    (hstep : RustContextValueStep context (.bound index) target)
    (htyping : MiniKernel.DependentPi.HasTypeConv
      (eraseRuntimeContextTypes context) (.var index) ty) :
    MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
      (erase target) ty := by
  cases hstep with
  | value index value hvalue =>
      obtain ⟨sourceType, hsourceLookup, hsourceConv⟩ :=
        HasTypeConv.variable_lookup_general htyping rfl
      obtain ⟨valueType, hvalueLookup, hvalueTyped⟩ :=
        hcontext.liftedValue_typed index value hvalue
      have htypeEq : sourceType = valueType :=
        Option.some.inj (hsourceLookup.symm.trans hvalueLookup)
      subst sourceType
      have hctxScoped := hcontext.toContextOKSum.scoped
      have hvalueScopes := MiniKernel.DependentPi.HasTypeSum.scoped hvalueTyped hctxScoped
      have htypingScopes := MiniKernel.DependentPi.HasTypeSum.scoped
        (.base htyping) hctxScoped
      have htypeConv : MiniKernel.DependentPi.ScopedConv
          (eraseRuntimeContextTypes context).length valueType ty :=
        ⟨hsourceConv, hvalueScopes.2, htypingScopes.2⟩
      simpa [erase_lift] using
        MiniKernel.DependentPi.HasTypeSum.convert hvalueTyped htypeConv

/-- A typed global delta step preserves its result type by the certified
runtime-context value-step theorem. This exposes the same proof path used for
local let values, with the declaration-origin witness fixing the stored body. -/
theorem CertifiedGlobalEnvironment.resolvedDelta_preserves_typing_via_context
    {environment : RustEnvironment} (hcert : CertifiedGlobalEnvironment environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value))
    {targetType : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeConv
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (.var index) targetType) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      RustContextValueStep (resolvedRuntimeContext environment)
        (.bound index) (lift (resolveGlobalNames preEnv 0 value) 0 (index + 1)) ∧
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (MiniKernel.liftBy (index + 1) 0
          (erase (resolveGlobalNames preEnv 0 value))) targetType := by
  obtain ⟨preEnv, suffix, henv, hindex, _, hstep⟩ :=
    hcert.resolvedDelta_contextValueStep hlookup
  have htarget := RustRuntimeContextOK.contextValue_step_preserves_typing
    hcert.runtimeContextOK (value := lift (resolveGlobalNames preEnv 0 value) 0
      (index + 1)) hstep htyping
  refine ⟨preEnv, suffix, henv, hstep, ?_⟩
  simpa [erase, erase_lift, Nat.zero_add] using htarget



/-- The local-value preservation result composes through an application head:
if a let-bound function has a Pi type and the argument checks at its domain,
unfolding the function value preserves the application's dependent result type. -/
theorem RustRuntimeContextOK.appFunction_contextValue_preserves_typing
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    {index : Nat} {target arg : RustTerm} (name : String)
    (domain codomain : RustTerm)
    (hstep : RustContextValueStep context (.bound index) target)
    (htype : lookupRuntimeType context index = some (.pi name domain codomain))
    (harg : MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
      (erase arg) (erase domain)) :
    MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
      (.app (erase target) (erase arg))
      (MiniKernel.substTop (erase arg) (erase codomain)) := by
  cases hstep with
  | value _ value hvalue =>
      simpa [erase_lift] using MiniKernel.DependentPi.HasTypeSum.app
        (hcontext.contextValue_preserves_typing hvalue htype) harg

/-- A let-bound function preserves an application typing when its Pi type is
available only through conversion inversion. This is the typed counterpart of
WHNF reducing the function head before checking whether it is a lambda. -/
theorem RustRuntimeContextOK.appFunction_contextValue_preserves_typing_general
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    {index : Nat} {target arg : RustTerm} {ty : MiniKernel.Term}
    (hstep : RustContextValueStep context (.bound index) target)
    (htyping : MiniKernel.DependentPi.HasTypeConv
      (eraseRuntimeContextTypes context)
      (.app (.var index) (erase arg)) ty) :
    MiniKernel.DependentPi.HasTypeSum (eraseRuntimeContextTypes context)
      (.app (erase target) (erase arg)) ty := by
  cases hstep with
  | value index value hvalue =>
      obtain ⟨domain, codomain, hfn, harg, hresult⟩ :=
        htyping.invert_application_general rfl
      have hfn' := hcontext.contextValue_step_preserves_typing
        (value := value) (.value index value hvalue) hfn
      have happ := MiniKernel.DependentPi.HasTypeSum.app hfn' (.base harg)
      have hctxScoped := hcontext.toContextOKSum.scoped
      have happScopes := MiniKernel.DependentPi.HasTypeSum.scoped happ hctxScoped
      have htypingScopes := MiniKernel.DependentPi.HasTypeSum.scoped
        (.base htyping) hctxScoped
      have hresultConv : MiniKernel.DependentPi.ScopedConv
          (eraseRuntimeContextTypes context).length
          (MiniKernel.substTop (erase arg) codomain) ty :=
        ⟨hresult, happScopes.2, htypingScopes.2⟩
      simpa [erase_lift] using
        MiniKernel.DependentPi.HasTypeSum.convert happ hresultConv

theorem erase_runtimeEnvironmentContext (environment : RustEnvironment) :
    eraseRuntimeContextTypes (runtimeEnvironmentContext environment) =
      globalTypingContext environment := by
  induction environment with
  | nil => rfl
  | cons entry environment ih =>
      cases entry with
      | mk name declaration =>
          simp [runtimeEnvironmentContext, eraseRuntimeContextTypes,
            globalTypingContext, List.foldl_cons]

/-- A definition found by global name/index lookup is exactly the local value
selected at that de Bruijn index in the reversed runtime environment. -/
theorem definitionLookup_contextValueStep
    (environment : RustEnvironment) (name : String) (index : Nat)
    (ty value : RustTerm)
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    RustContextValueStep (runtimeEnvironmentContext environment) (.bound index)
      (lift value 0 (index + 1)) := by
  apply RustContextValueStep.value
  have hvalue := lookupIndexedDeclaration_runtimeValue environment name index
    (.defn ty value) hlookup
  simpa [declarationValue] using hvalue

theorem indexedDefinition_deltaValue
    (environment : RustEnvironment) (name : String) (index : Nat)
    (ty value : RustTerm)
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    deltaValue environment name = some value := by
  have hdeclaration := lookupIndexedDeclaration_declaration environment name
  rw [hlookup] at hdeclaration
  have hdecl := hdeclaration.symm
  simp [deltaValue, hdecl]

/-- If the global declarations form a well-typed runtime context, every
definition's indexed WHNF unfolding preserves its declared type after the
required lift into the full global context. -/
theorem RustRuntimeContextOK.globalDefinition_value_typed
    {environment : RustEnvironment}
    (hcontext : RustRuntimeContextOK (runtimeEnvironmentContext environment))
    (name : String) (index : Nat) (ty value : RustTerm)
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    MiniKernel.DependentPi.HasTypeSum (globalTypingContext environment)
      (MiniKernel.liftBy (index + 1) 0 (erase value))
      (MiniKernel.liftBy (index + 1) 0 (erase ty)) := by
  have hvalue := lookupIndexedDeclaration_runtimeValue environment name index
    (.defn ty value) hlookup
  simp only [declarationValue] at hvalue
  obtain ⟨storedType, hstoredType, hstoredTyped⟩ :=
    hcontext.liftedValue_typed index value hvalue
  rw [erase_runtimeEnvironmentContext environment] at hstoredType hstoredTyped
  have hdeclType := lookupIndexedDeclaration_type environment name index
    (.defn ty value) hlookup
  rw [hdeclType] at hstoredType
  have htypeEq : storedType =
      MiniKernel.liftBy (index + 1) 0 (erase ty) := by
    injection hstoredType with htypeEq
    exact htypeEq.symm
  rw [htypeEq] at hstoredTyped
  exact hstoredTyped

/-- Let-result typing bridge. If the stored runtime value has the declared
type and the body has a type under the extended context, Lean's
conversion-closed substitution theorem types the term and inferred type after
the let binder is removed, matching Rust's `subst_top` result. -/
theorem erased_let_result_typing (context : RustRuntimeContext)
    (entry : RustContextEntry) (value body bodyType : RustTerm)
    (hstored : entry.value = some value)
    (hctx : MiniKernel.DependentPi.ContextOKConv
      (context.map fun item => erase item.ty))
    (hvalue : MiniKernel.DependentPi.HasTypeConv
      (context.map fun item => erase item.ty) (erase value) (erase entry.ty))
    (hbody : MiniKernel.DependentPi.HasTypeConv
      (erase entry.ty :: context.map fun item => erase item.ty)
      (erase body) (erase bodyType)) :
    MiniKernel.DependentPi.HasTypeConv
      (context.map fun item => erase item.ty)
      (MiniKernel.substTop (erase value) (erase body))
      (MiniKernel.substTop (erase value) (erase bodyType)) := by
  have _hstored : entry.value = some value := hstored
  have hfresh : MiniKernel.Scoped
      ((context.map fun item => erase item.ty).length) (erase entry.ty) :=
    (MiniKernel.DependentPi.HasTypeConv.scoped hvalue hctx.scoped).2
  have hreplacement : MiniKernel.DependentPi.HasTypeConv
      (context.map fun item => erase item.ty)
      (MiniKernel.liftBy 0 0 (erase value))
      (MiniKernel.liftBy 0 0 (erase entry.ty)) := by
    simpa only [MiniKernel.liftBy_zero] using hvalue
  have hsubst := MiniKernel.DependentPi.ContextSubstitution.subst_preserves_typing_conv
    (MiniKernel.DependentPi.ContextSubstitution.remove
      (context.map fun item => erase item.ty))
    hctx hfresh hreplacement hbody
  simpa only [MiniKernel.substTop] using hsubst

/-- Pi formation has the same rule conclusion after erasing Rust binder hints. -/
theorem erased_pi_rule (context : RustContext) (domain codomain : RustTerm)
    (domainLevel codomainLevel : Nat)
    (hdomain : MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase domain) (.sort domainLevel))
    (hcodomain : MiniKernel.DependentPi.HasTypeConv
      (erase domain :: context.map erase) (erase codomain) (.sort codomainLevel)) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (.pi (erase domain) (erase codomain))
      (.sort (MiniKernel.DependentPi.piLevel domainLevel codomainLevel)) :=
  MiniKernel.DependentPi.HasTypeConv.pi hdomain hcodomain

/-- Lambda formation preserves the dependent codomain in the erased rule. -/
theorem erased_lambda_rule (context : RustContext) (domain body codomain : RustTerm)
    (domainLevel : Nat)
    (hdomain : MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase domain) (.sort domainLevel))
    (hbody : MiniKernel.DependentPi.HasTypeConv
      (erase domain :: context.map erase) (erase body) (erase codomain)) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (.lam (erase domain) (erase body)) (.pi (erase domain) (erase codomain)) :=
  MiniKernel.DependentPi.HasTypeConv.lam hdomain hbody

/-- Sigma formation translates through erasure with its binder-scoped
codomain premise. -/
theorem erased_sigma_rule (context : RustContext) (domain codomain : RustTerm)
    (domainLevel codomainLevel : Nat)
    (hdomain : MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase domain) (.sort domainLevel))
    (hcodomain : MiniKernel.DependentPi.HasTypeConv
      (erase domain :: context.map erase) (erase codomain) (.sort codomainLevel)) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (.sigma (erase domain) (erase codomain))
      (.sort (MiniKernel.DependentPi.sigmaLevel domainLevel codomainLevel)) :=
  MiniKernel.DependentPi.HasTypeConv.sigma hdomain hcodomain

/-- Application translates through erasure, including substitution of the
argument into the dependent codomain. -/
theorem erased_application_rule (context : RustContext)
    (fn arg domain codomain : RustTerm)
    (hfn : MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase fn) (.pi (erase domain) (erase codomain)))
    (harg : MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase arg) (erase domain)) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (.app (erase fn) (erase arg))
      (MiniKernel.substTop (erase arg) (erase codomain)) :=
  MiniKernel.DependentPi.HasTypeConv.app hfn harg

/-- Direct erased rules in the additive `HasTypeSum` judgment for universe,
variable, Pi, lambda, Sigma, and application formation. -/
theorem erased_sort_rule_sum (context : RustContext) (level : Nat) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.sort level) (.sort (level + 1)) :=
  .base (.exact (.sort (context.map erase) level))

theorem erased_variable_typing_sum (context : RustContext) (index : Nat)
    (ty : RustTerm) (hlookup : lookupType context index = some ty) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.var index) (erase ty) := by
  have herased := erase_lookupType context index
  rw [hlookup] at herased
  exact .base (.exact (.var (by simpa using herased.symm)))

theorem erased_pi_rule_sum (context : RustContext) (domain codomain : RustTerm)
    (domainLevel codomainLevel : Nat)
    (hdomain : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase domain) (.sort domainLevel))
    (hcodomain : MiniKernel.DependentPi.HasTypeSum
      (erase domain :: context.map erase) (erase codomain) (.sort codomainLevel)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.pi (erase domain) (erase codomain))
      (.sort (MiniKernel.DependentPi.piLevel domainLevel codomainLevel)) :=
  .pi hdomain hcodomain

theorem erased_lambda_rule_sum (context : RustContext) (domain body codomain : RustTerm)
    (domainLevel : Nat)
    (hdomain : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase domain) (.sort domainLevel))
    (hbody : MiniKernel.DependentPi.HasTypeSum
      (erase domain :: context.map erase) (erase body) (erase codomain)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.lam (erase domain) (erase body)) (.pi (erase domain) (erase codomain)) :=
  .lam hdomain hbody

theorem erased_sigma_rule_sum (context : RustContext) (domain codomain : RustTerm)
    (domainLevel codomainLevel : Nat)
    (hdomain : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase domain) (.sort domainLevel))
    (hcodomain : MiniKernel.DependentPi.HasTypeSum
      (erase domain :: context.map erase) (erase codomain) (.sort codomainLevel)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.sigma (erase domain) (erase codomain))
      (.sort (MiniKernel.DependentPi.sigmaLevel domainLevel codomainLevel)) :=
  .sigma hdomain hcodomain

theorem erased_application_rule_sum (context : RustContext)
    (fn arg domain codomain : RustTerm)
    (hfn : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase fn) (.pi (erase domain) (erase codomain)))
    (harg : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase arg) (erase domain)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.app (erase fn) (erase arg))
      (MiniKernel.substTop (erase arg) (erase codomain)) :=
  .app hfn harg

/-- Primitive natural-number rules translate directly to the independent
typing judgment after erasure. -/
theorem erased_nat_type_rule (context : RustContext) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase) .natTy (.sort 1) :=
  .base (.exact (.natTy (context.map erase)))

theorem erased_nat_zero_rule (context : RustContext) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase) .zero .natTy :=
  .base (.exact (.zero (context.map erase)))

theorem erased_nat_literal_rule (context : RustContext) (value : Nat) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase) (.natLit value) .natTy :=
  .base (.exact (.natLit (context.map erase) value))

theorem erased_nat_successor_rule (context : RustContext) (number : RustTerm)
    (hnumber : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase number) .natTy) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.succ (erase number)) .natTy :=
  .succ hnumber

/-- The unary natural recursor rule is preserved with the same dependent
step type, including both binder lifts. -/
theorem erased_natRec_rule (context : RustContext)
    (motive base step target : RustTerm) (level : Nat)
    (hmotive : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi .natTy (.sort level)))
    (hbase : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase base) (.app (erase motive) .zero))
    (hstep : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase step) (.pi .natTy
        (.pi (.app (MiniKernel.liftBy 1 0 (erase motive)) (.var 0))
          (.app (MiniKernel.liftBy 2 0 (erase motive)) (.succ (.var 1))))))
    (htarget : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) .natTy) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.natRec (erase motive) (erase base) (erase step) (erase target))
      (.app (erase motive) (erase target)) :=
  .natRec hmotive hbase hstep htarget

/-- Identity formation and reflexivity preserve their exact dependent types
under erasure. -/
theorem erased_identity_rule (context : RustContext) (type left right : RustTerm)
    (level : Nat)
    (htype : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase type) (.sort level))
    (hleft : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (erase type))
    (hright : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase right) (erase type)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.eq (erase type) (erase left) (erase right)) (.sort level) :=
  .eq htype hleft hright

theorem erased_reflexivity_rule (context : RustContext) (type value : RustTerm)
    (level : Nat)
    (htype : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase type) (.sort level))
    (hvalue : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase type)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.refl (erase type) (erase value))
      (.eq (erase type) (erase value) (erase value)) :=
  .refl htype hvalue

/-- Path induction (EqRec) retains the motive's nested endpoint/equality
binders and the exact reflexive base case after erasure. -/
theorem erased_eqRec_rule (context : RustContext)
    (type left motive base value equation : RustTerm)
    (typeLevel motiveLevel : Nat)
    (htype : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase type) (.sort typeLevel))
    (hleft : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (erase type))
    (hmotive : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel))))
    (hbase : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase base) (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left))))
    (hvalue : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase type))
    (hequation : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase equation) (.eq (erase type) (erase left) (erase value))) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.eqRec (erase type) (erase left) (erase motive) (erase base)
        (erase value) (erase equation))
      (.app (.app (erase motive) (erase value)) (erase equation)) :=
  .eqRec htype hleft hmotive hbase hvalue hequation

/-- Sum formation and injection rules translate directly through term erasure. -/
theorem erased_sum_rule (context : RustContext) (left right : RustTerm)
    (leftLevel rightLevel : Nat)
    (hleft : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (.sort leftLevel))
    (hright : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase right) (.sort rightLevel)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.sum (erase left) (erase right))
      (.sort (max leftLevel rightLevel)) :=
  .sum hleft hright

theorem erased_inl_rule (context : RustContext) (left right value : RustTerm)
    (leftLevel rightLevel : Nat)
    (hleft : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (.sort leftLevel))
    (hright : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase right) (.sort rightLevel))
    (hvalue : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase left)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.inl (.sum (erase left) (erase right)) (erase value))
      (.sum (erase left) (erase right)) :=
  .inl hleft hright hvalue

theorem erased_inr_rule (context : RustContext) (left right value : RustTerm)
    (leftLevel rightLevel : Nat)
    (hleft : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (.sort leftLevel))
    (hright : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase right) (.sort rightLevel))
    (hvalue : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase right)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.inr (.sum (erase left) (erase right)) (erase value))
      (.sum (erase left) (erase right)) :=
  .inr hleft hright hvalue

/-- Sigma pair construction and projections preserve their dependent result
types after erasure. -/
theorem erased_pair_rule (context : RustContext)
    (domain codomain first second : RustTerm) (domainLevel codomainLevel : Nat)
    (hdomain : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase domain) (.sort domainLevel))
    (hcodomain : MiniKernel.DependentPi.HasTypeSum
      (erase domain :: context.map erase) (erase codomain) (.sort codomainLevel))
    (hfirst : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase first) (erase domain))
    (hsecond : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase second) (MiniKernel.substTop (erase first) (erase codomain))) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.pair (.sigma (erase domain) (erase codomain)) (erase first) (erase second))
      (.sigma (erase domain) (erase codomain)) :=
  .pair hdomain hcodomain hfirst hsecond

theorem erased_fst_rule (context : RustContext) (pair domain codomain : RustTerm)
    (hpair : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase pair) (.sigma (erase domain) (erase codomain))) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.fst (erase pair)) (erase domain) :=
  .fst hpair

theorem erased_snd_rule (context : RustContext) (pair domain codomain : RustTerm)
    (hpair : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase pair) (.sigma (erase domain) (erase codomain))) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.snd (erase pair))
      (MiniKernel.substTop (.fst (erase pair)) (erase codomain)) :=
  .snd hpair

/-- Empty and Unit introduction/elimination rules translate directly into
the independent Sum typing judgment. -/
theorem erased_empty_rule (context : RustContext) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase) .empty (.sort 0) :=
  .base (.exact (.empty (context.map erase)))

theorem erased_emptyRec_rule (context : RustContext) (motive proof : RustTerm)
    (level : Nat)
    (hmotive : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.sort level))
    (hproof : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase proof) .empty) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.emptyRec (erase motive) (erase proof)) (erase motive) :=
  .emptyRec hmotive hproof

theorem erased_unit_rule (context : RustContext) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase) .unit (.sort 1) :=
  .base (.exact (.unit (context.map erase)))

theorem erased_star_rule (context : RustContext) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase) .star .unit :=
  .base (.exact (.star (context.map erase)))

theorem erased_unitRec_rule (context : RustContext)
    (motive proof target : RustTerm) (level : Nat)
    (hmotive : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi .unit (.sort level)))
    (hproof : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase proof) (.app (erase motive) .star))
    (htarget : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) .unit) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.unitRec (erase motive) (erase proof) (erase target))
      (.app (erase motive) (erase target)) :=
  .unitRec hmotive hproof htarget

/-- Dependent Sum elimination preserves its two branch types and target
typing, including the injected witness under each branch binder. -/
theorem erased_sumRec_rule (context : RustContext)
    (left right motive leftCase rightCase target : RustTerm)
    (leftLevel rightLevel motiveLevel : Nat)
    (hleft : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (.sort leftLevel))
    (hright : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase right) (.sort rightLevel))
    (hmotive : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive)
      (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)))
    (hleftCase : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase leftCase)
      (.pi (erase left)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0)))))
    (hrightCase : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase rightCase)
      (.pi (erase right)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0)))))
    (htarget : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) (.sum (erase left) (erase right))) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.sumRec (erase motive) (erase leftCase) (erase rightCase) (erase target))
      (.app (erase motive) (erase target)) :=
  .sumRec hleft hright hmotive hleftCase hrightCase htarget

/-- Any successful whole-term checked lift erases to Lean's unbounded lift. -/
theorem erase_checkedLift {maxIndex maxDepth maxShift cutoff amount : Nat}
    {term result : RustTerm}
    (hok : checkedLift maxIndex maxDepth maxShift term cutoff amount = some result) :
    erase result = MiniKernel.liftBy amount cutoff (erase term) := by
  simp only [checkedLift] at hok
  split at hok
  · cases hok
    exact erase_lift term cutoff amount
  · contradiction

/-- The executable one-pass substitution at a binder depth. At depth `d`,
indices below `d` are local, index `d` is replaced by the argument lifted into
the local scope, and larger indices are decremented. -/
def substAt (replacement term : RustTerm) (depth : Nat) : RustTerm :=
  mapVars term (fun index localDepth =>
    if index < localDepth then .bound index
    else if index = localDepth then lift replacement 0 localDepth
    else .bound (index - 1)) depth

/-- The executable one-pass top substitution, corresponding to Rust
`subst_top` and C# `SubstTop`, before machine-overflow checks. -/
def substTop (replacement term : RustTerm) : RustTerm :=
  substAt replacement term 0

/-- Binder depths at which the `index = depth` branch of source
`subst_top` calls `lift` on its replacement. It follows the same ordered
fields and binder changes as `mapVars`. -/
def substLiftDepths (term : RustTerm) (depth : Nat) : List Nat :=
  match term with
  | .sort _ | .const _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => []
  | .bound index => if index = depth then [depth] else []
  | .app fn arg => substLiftDepths fn depth ++ substLiftDepths arg depth
  | .lam _ domain body | .pi _ domain body | .sigma domain body =>
      substLiftDepths domain depth ++ substLiftDepths body (depth + 1)
  | .letE _ ty value body =>
      substLiftDepths ty depth ++ substLiftDepths value depth ++ substLiftDepths body (depth + 1)
  | .succ number | .fst number | .snd number => substLiftDepths number depth
  | .natRec motive base step target =>
      substLiftDepths motive depth ++ substLiftDepths base depth ++
        substLiftDepths step depth ++ substLiftDepths target depth
  | .eq ty left right =>
      substLiftDepths ty depth ++ substLiftDepths left depth ++ substLiftDepths right depth
  | .refl ty value => substLiftDepths ty depth ++ substLiftDepths value depth
  | .eqRec ty left motive base target proof =>
      substLiftDepths ty depth ++ substLiftDepths left depth ++
        substLiftDepths motive depth ++ substLiftDepths base depth ++
        substLiftDepths target depth ++ substLiftDepths proof depth
  | .emptyRec motive proof => substLiftDepths motive depth ++ substLiftDepths proof depth
  | .unitRec motive base target =>
      substLiftDepths motive depth ++ substLiftDepths base depth ++ substLiftDepths target depth
  | .pair sigmaTy first second =>
      substLiftDepths sigmaTy depth ++ substLiftDepths first depth ++ substLiftDepths second depth
  | .sum left right | .inl left right | .inr left right =>
      substLiftDepths left depth ++ substLiftDepths right depth
  | .sumRec motive leftCase rightCase target =>
      substLiftDepths motive depth ++ substLiftDepths leftCase depth ++
        substLiftDepths rightCase depth ++ substLiftDepths target depth
  | .sigmaRec sigmaTy motive branch target =>
      substLiftDepths sigmaTy depth ++ substLiftDepths motive depth ++
        substLiftDepths branch depth ++ substLiftDepths target depth

/-- Every bound-variable callback reached by the recursive `mapVars`
traversal, recorded in visitation order as `(index, binderDepth)`. -/
def mapVarsBoundCallbacks (term : RustTerm) (depth : Nat) : List (Nat × Nat) :=
  match term with
  | .sort _ | .const _ | .natTy | .zero | .natLit _ | .empty | .unit | .star => []
  | .bound index => [(index, depth)]
  | .app fn arg => mapVarsBoundCallbacks fn depth ++ mapVarsBoundCallbacks arg depth
  | .lam _ domain body | .pi _ domain body | .sigma domain body =>
      mapVarsBoundCallbacks domain depth ++ mapVarsBoundCallbacks body (depth + 1)
  | .letE _ ty value body =>
      mapVarsBoundCallbacks ty depth ++ mapVarsBoundCallbacks value depth ++
        mapVarsBoundCallbacks body (depth + 1)
  | .succ number | .fst number | .snd number => mapVarsBoundCallbacks number depth
  | .natRec motive base step target =>
      mapVarsBoundCallbacks motive depth ++ mapVarsBoundCallbacks base depth ++
        mapVarsBoundCallbacks step depth ++ mapVarsBoundCallbacks target depth
  | .eq ty left right =>
      mapVarsBoundCallbacks ty depth ++ mapVarsBoundCallbacks left depth ++
        mapVarsBoundCallbacks right depth
  | .refl ty value => mapVarsBoundCallbacks ty depth ++ mapVarsBoundCallbacks value depth
  | .eqRec ty left motive base target proof =>
      mapVarsBoundCallbacks ty depth ++ mapVarsBoundCallbacks left depth ++
        mapVarsBoundCallbacks motive depth ++ mapVarsBoundCallbacks base depth ++
        mapVarsBoundCallbacks target depth ++ mapVarsBoundCallbacks proof depth
  | .emptyRec motive proof =>
      mapVarsBoundCallbacks motive depth ++ mapVarsBoundCallbacks proof depth
  | .unitRec motive base target =>
      mapVarsBoundCallbacks motive depth ++ mapVarsBoundCallbacks base depth ++
        mapVarsBoundCallbacks target depth
  | .pair sigmaTy first second =>
      mapVarsBoundCallbacks sigmaTy depth ++ mapVarsBoundCallbacks first depth ++
        mapVarsBoundCallbacks second depth
  | .sum left right | .inl left right | .inr left right =>
      mapVarsBoundCallbacks left depth ++ mapVarsBoundCallbacks right depth
  | .sumRec motive leftCase rightCase target =>
      mapVarsBoundCallbacks motive depth ++ mapVarsBoundCallbacks leftCase depth ++
        mapVarsBoundCallbacks rightCase depth ++ mapVarsBoundCallbacks target depth
  | .sigmaRec sigmaTy motive branch target =>
      mapVarsBoundCallbacks sigmaTy depth ++ mapVarsBoundCallbacks motive depth ++
        mapVarsBoundCallbacks branch depth ++ mapVarsBoundCallbacks target depth

/-- The callback trace visits every bound occurrence exactly once and in the
same order as the structural variable-index collector. -/
theorem mapVarsBoundCallbacks_indices (term : RustTerm) (depth : Nat) :
    (mapVarsBoundCallbacks term depth).map Prod.fst = boundIndices term := by
  induction term generalizing depth <;>
    simp_all [mapVarsBoundCallbacks, boundIndices]

/-- Applying a variable callback produces exactly the bound indices contributed
by the corresponding callback trace. -/
theorem boundIndices_mapVars (term : RustTerm) (var : Nat → Nat → RustTerm)
    (depth : Nat) :
    boundIndices (mapVars term var depth) =
      (mapVarsBoundCallbacks term depth).flatMap
        (fun (index, localDepth) => boundIndices (var index localDepth)) := by
  induction term generalizing depth <;>
    simp_all [mapVars, mapVarsBoundCallbacks, boundIndices, List.flatMap_append]

/-- If every variable callback returns a term whose bound indices fit the
machine limit, the complete traversal result has the same bound. -/
theorem maxBoundIndex_mapVars_of_callbackBounds {term : RustTerm}
    {var : Nat → Nat → RustTerm} {depth maxIndex : Nat}
    (hcallback : ∀ index localDepth,
      (index, localDepth) ∈ mapVarsBoundCallbacks term depth →
        maxBoundIndex (var index localDepth) ≤ maxIndex) :
    maxBoundIndex (mapVars term var depth) ≤ maxIndex := by
  rw [maxBoundIndex_le_iff_forall, boundIndices_mapVars]
  intro index hindex
  rcases List.mem_flatMap.mp hindex with ⟨⟨sourceIndex, localDepth⟩, hcallbackAt, hindex⟩
  exact (maxBoundIndex_le_iff_forall.mp
    (hcallback sourceIndex localDepth hcallbackAt)) index hindex

def callbackLiftDepths (callbacks : List (Nat × Nat)) : List Nat :=
  callbacks.filterMap fun (index, depth) =>
    if index = depth then some depth else none

theorem substLiftDepths_eq_callbackLiftDepths (term : RustTerm) (depth : Nat) :
    substLiftDepths term depth =
      callbackLiftDepths (mapVarsBoundCallbacks term depth) := by
  induction term generalizing depth with
  | bound index =>
      by_cases hmatch : index = depth <;>
        simp [substLiftDepths, mapVarsBoundCallbacks, callbackLiftDepths, hmatch]
  | _ =>
      simp_all [substLiftDepths, mapVarsBoundCallbacks, callbackLiftDepths]

def substLiftChecks (maxIndex maxDepth maxShift : Nat)
    (replacement term : RustTerm) : Bool :=
  (substLiftDepths term 0).all fun depth =>
    decide (depth ≤ maxShift) &&
      decide (checkedSignedShiftMapVars maxIndex maxDepth 0 (Int.ofNat depth) replacement =
        some (lift replacement 0 depth))

theorem substLiftChecks_bounds_each_lift {maxIndex maxDepth maxShift : Nat}
    {replacement term : RustTerm}
    (hreplacement : maxBoundIndex replacement ≤ maxIndex)
    (hchecks : substLiftChecks maxIndex maxDepth maxShift replacement term = true)
    {depth : Nat} (hdepth : depth ∈ substLiftDepths term 0) :
    maxBoundIndex (lift replacement 0 depth) ≤ maxIndex := by
  have hcheck := (List.all_eq_true.mp hchecks) depth hdepth
  have hcheck' := hcheck
  change decide (depth ≤ maxShift) &&
      decide (checkedSignedShiftMapVars maxIndex maxDepth 0 (Int.ofNat depth) replacement =
        some (lift replacement 0 depth)) = true at hcheck'
  have hrunDecide := (Bool.and_eq_true_iff.mp hcheck').2
  have hrun : checkedSignedShiftMapVars maxIndex maxDepth 0 (Int.ofNat depth) replacement =
      some (lift replacement 0 depth) := of_decide_eq_true hrunDecide
  have hsuccess :
      (checkedSignedShiftMapVars maxIndex maxDepth 0 (Int.ofNat depth) replacement).isSome = true := by
    rw [hrun]
    rfl
  have ⟨hindex, _hdepth⟩ :=
    (checkedSignedShiftMapVars_isSome_iff).mp hsuccess
  have hsigned := (signedShiftIndicesCheck_iff_indexSafe).mp hindex
  have hpositive := mapVarsIndexSafe_of_positive_signed hreplacement hsigned
  exact (mapVarsIndexSafe_iff_maxBoundIndex).mp hpositive

theorem substTop_bound_of_checks {maxIndex maxDepth maxShift : Nat}
    {replacement term : RustTerm}
    (hreplacement : maxBoundIndex replacement ≤ maxIndex)
    (htermIndex : maxBoundIndex term ≤ maxIndex)
    (hchecks : substLiftChecks maxIndex maxDepth maxShift replacement term = true) :
    maxBoundIndex (substTop replacement term) ≤ maxIndex := by
  change maxBoundIndex (mapVars term
    (fun index depth =>
      if index < depth then .bound index
      else if index = depth then lift replacement 0 depth
      else .bound (index - 1)) 0) ≤ maxIndex
  apply maxBoundIndex_mapVars_of_callbackBounds
  intro index depth hcallback
  have hsourceMem : index ∈ boundIndices term := by
    rw [← mapVarsBoundCallbacks_indices term 0]
    exact List.mem_map.mpr ⟨(index, depth), hcallback, rfl⟩
  have hsource : index ≤ maxIndex :=
    (maxBoundIndex_le_iff_forall.mp htermIndex) index hsourceMem
  by_cases hlocal : index < depth
  · simp [hlocal, maxBoundIndex, boundIndices, maxList, hsource]
  · by_cases hmatch : index = depth
    · have hdepthMem : depth ∈ substLiftDepths term 0 := by
        rw [substLiftDepths_eq_callbackLiftDepths]
        apply List.mem_filterMap.mpr
        exact ⟨(index, depth), hcallback, by simp [hmatch]⟩
      have hlift := substLiftChecks_bounds_each_lift hreplacement hchecks hdepthMem
      simpa [hmatch, maxBoundIndex] using hlift
    · have hgreater : depth < index := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlocal)
        (Ne.symm hmatch)
      have hdec : index - 1 ≤ maxIndex := Nat.le_trans (Nat.sub_le _ _) hsource
      simp [hlocal, hmatch, maxBoundIndex, boundIndices, maxList, hdec]

/-- Bounded one-pass substitution model. It checks that both input terms use
representable indices, that the body traversal's binder depth fits the machine
limit, and that every replacement lift triggered by a matching de Bruijn index
fits both the signed shift limit and the output index bound. -/
def checkedSubstTopMapVars (maxIndex maxDepth maxShift : Nat)
    (replacement term : RustTerm) : Option RustTerm :=
  if maxBoundIndex replacement ≤ maxIndex ∧
      maxBoundIndex term ≤ maxIndex ∧
      maxBinderDepth term ≤ maxDepth ∧
      substLiftChecks maxIndex maxDepth maxShift replacement term = true then
    depthCheckedMapVars maxDepth 0
      (fun index depth =>
        if index < depth then .bound index
        else if index = depth then lift replacement 0 depth
        else .bound (index - 1)) term
  else none

theorem checkedSubstTopMapVars_sound {maxIndex maxDepth maxShift : Nat}
    {replacement term : RustTerm}
    (hreplacement : maxBoundIndex replacement ≤ maxIndex)
    (htermIndex : maxBoundIndex term ≤ maxIndex)
    (htermDepth : maxBinderDepth term ≤ maxDepth)
    (hlifts : substLiftChecks maxIndex maxDepth maxShift replacement term = true) :
    checkedSubstTopMapVars maxIndex maxDepth maxShift replacement term =
      some (substTop replacement term) := by
  have hdepth : mapVarsDepthSafe maxDepth term :=
    (mapVarsDepthSafe_iff_maxBinderDepth).2 htermDepth
  simp [checkedSubstTopMapVars, hreplacement, htermIndex, htermDepth, hlifts,
    depthCheckedMapVars_sound hdepth, substTop, substAt]

theorem checkedSubstTopMapVars_output_bound {maxIndex maxDepth maxShift : Nat}
    {replacement term result : RustTerm}
    (hreplacement : maxBoundIndex replacement ≤ maxIndex)
    (htermIndex : maxBoundIndex term ≤ maxIndex)
    (htermDepth : maxBinderDepth term ≤ maxDepth)
    (hlifts : substLiftChecks maxIndex maxDepth maxShift replacement term = true)
    (hrun : checkedSubstTopMapVars maxIndex maxDepth maxShift replacement term = some result) :
    maxBoundIndex result ≤ maxIndex := by
  rw [checkedSubstTopMapVars_sound hreplacement htermIndex htermDepth hlifts] at hrun
  cases hrun
  exact substTop_bound_of_checks hreplacement htermIndex hlifts

theorem checkedSubstTopMapVars_isSome_iff {maxIndex maxDepth maxShift : Nat}
    {replacement term : RustTerm} :
    (checkedSubstTopMapVars maxIndex maxDepth maxShift replacement term).isSome = true ↔
      maxBoundIndex replacement ≤ maxIndex ∧
      maxBoundIndex term ≤ maxIndex ∧
      maxBinderDepth term ≤ maxDepth ∧
      substLiftChecks maxIndex maxDepth maxShift replacement term = true := by
  by_cases hcheck : maxBoundIndex replacement ≤ maxIndex ∧
      maxBoundIndex term ≤ maxIndex ∧
      maxBinderDepth term ≤ maxDepth ∧
      substLiftChecks maxIndex maxDepth maxShift replacement term = true
  · have hdepth : mapVarsDepthSafe maxDepth term :=
      (mapVarsDepthSafe_iff_maxBinderDepth).2 hcheck.2.2.1
    simp [checkedSubstTopMapVars, hcheck, depthCheckedMapVars_isSome_iff, hdepth]
  · simp [checkedSubstTopMapVars, hcheck]

theorem checkedSubstTopMapVars_success_has_bounded_output
    {maxIndex maxDepth maxShift : Nat} {replacement term : RustTerm}
    (hsuccess :
      (checkedSubstTopMapVars maxIndex maxDepth maxShift replacement term).isSome = true) :
    ∃ result,
      checkedSubstTopMapVars maxIndex maxDepth maxShift replacement term = some result ∧
      maxBoundIndex result ≤ maxIndex := by
  cases hrun : checkedSubstTopMapVars maxIndex maxDepth maxShift replacement term with
  | none => simp [hrun] at hsuccess
  | some result =>
      have hsome :
          (checkedSubstTopMapVars maxIndex maxDepth maxShift replacement term).isSome = true := by
        rw [hrun]
        rfl
      have hconditions := (checkedSubstTopMapVars_isSome_iff).mp hsome
      rcases hconditions with ⟨hreplacement, hterm, hdepth, hlifts⟩
      have hbound := checkedSubstTopMapVars_output_bound
        hreplacement hterm hdepth hlifts hrun
      exact ⟨result, rfl, hbound⟩

theorem checkedSubstTopMapVars_nested_beta :
    checkedSubstTopMapVars 5 10 10 .zero
      (.lam "x" .natTy (.bound 1)) =
      some (.lam "x" .natTy .zero) := by
  decide

theorem checkedSubstTopMapVars_rejects_lift_overflow :
    checkedSubstTopMapVars 5 10 10 (.bound 5)
      (.lam "x" .natTy (.bound 1)) = none := by
  decide


/-- Substituting a local binder commutes with global-name resolution for a
constant. A known global at index `i` is first shifted past the binder and is
then decremented back to `i`; an unknown name remains a stuck constant. -/
theorem resolveGlobalNames_substAt_const (environment : RustEnvironment)
    (replacement : RustTerm) (depth : Nat) (name : String) :
    resolveGlobalNames environment depth (substAt replacement (.const name) depth) =
      substAt (resolveGlobalNames environment 0 replacement)
        (resolveGlobalNames environment (depth + 1) (.const name)) depth := by
  cases hlookup : lookupIndexedDeclaration environment name with
  | none => simp [resolveGlobalNames, substAt, mapVars, hlookup]
  | some found =>
      cases found with
      | mk index declaration =>
          simp [resolveGlobalNames, substAt, mapVars, hlookup,
            Nat.add_comm, Nat.add_left_comm]

/-- Substitution at a local cutoff commutes with resolution in an arbitrary
surrounding local context. The replacement is resolved at the context depth
outside the cutoff, while the body is resolved one binder deeper. -/
theorem resolveGlobalNames_substAt_atDepth (environment : RustEnvironment)
    (replacement term : RustTerm) (depth cutoff : Nat)
    (hcutoff : cutoff ≤ depth) :
    resolveGlobalNames environment depth (substAt replacement term cutoff) =
      substAt (resolveGlobalNames environment (depth - cutoff) replacement)
        (resolveGlobalNames environment (depth + 1) term) cutoff := by
  induction term generalizing replacement depth cutoff with
  | bound index =>
      by_cases hlt : index < cutoff
      · simp [substAt, mapVars, resolveGlobalNames, hlt]
      · by_cases heq : index = cutoff
        · subst index
          have hresolve := resolveGlobalNames_lift environment
            (depth - cutoff) 0 cutoff (Nat.zero_le _) replacement
          have hdepth : depth - cutoff + cutoff = depth := Nat.sub_add_cancel hcutoff
          simp only [substAt, mapVars, resolveGlobalNames, hlt, ↓reduceIte]
          rw [hdepth] at hresolve
          simpa using hresolve
        · have hgt : cutoff < index := by omega
          simp [substAt, mapVars, resolveGlobalNames, hlt, heq, hgt]
  | const name =>
      cases hlookup : lookupIndexedDeclaration environment name with
      | none => simp [substAt, mapVars, resolveGlobalNames, hlookup]
      | some found =>
          rcases found with ⟨index, declaration⟩
          have hgt : ¬ depth + (index + 1) < cutoff := by omega
          have hne : depth + (index + 1) ≠ cutoff := by omega
          simp [substAt, mapVars, resolveGlobalNames, hlookup, hgt, hne,
            Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  | lam name domain body ihDomain ihBody =>
      change RustTerm.lam name
          (resolveGlobalNames environment depth (substAt replacement domain cutoff))
          (resolveGlobalNames environment (depth + 1)
            (substAt replacement body (cutoff + 1))) =
        RustTerm.lam name
          (substAt (resolveGlobalNames environment (depth - cutoff) replacement)
            (resolveGlobalNames environment (depth + 1) domain) cutoff)
          (substAt (resolveGlobalNames environment (depth - cutoff) replacement)
            (resolveGlobalNames environment (depth + 2) body) (cutoff + 1))
      congr 1
      · exact ihDomain replacement depth cutoff hcutoff
      · have hcutoff' : cutoff + 1 ≤ depth + 1 := by omega
        have hbody := ihBody replacement (depth + 1) (cutoff + 1) hcutoff'
        have hsub : depth + 1 - (cutoff + 1) = depth - cutoff := by omega
        rw [hsub] at hbody
        simpa [Nat.add_assoc] using hbody
  | pi name domain codomain ihDomain ihCodomain =>
      change RustTerm.pi name
          (resolveGlobalNames environment depth (substAt replacement domain cutoff))
          (resolveGlobalNames environment (depth + 1)
            (substAt replacement codomain (cutoff + 1))) =
        RustTerm.pi name
          (substAt (resolveGlobalNames environment (depth - cutoff) replacement)
            (resolveGlobalNames environment (depth + 1) domain) cutoff)
          (substAt (resolveGlobalNames environment (depth - cutoff) replacement)
            (resolveGlobalNames environment (depth + 2) codomain) (cutoff + 1))
      congr 1
      · exact ihDomain replacement depth cutoff hcutoff
      · have hcutoff' : cutoff + 1 ≤ depth + 1 := by omega
        have hbody := ihCodomain replacement (depth + 1) (cutoff + 1) hcutoff'
        have hsub : depth + 1 - (cutoff + 1) = depth - cutoff := by omega
        rw [hsub] at hbody
        simpa [Nat.add_assoc] using hbody
  | letE name ty value body ihTy ihValue ihBody =>
      change RustTerm.letE name
          (resolveGlobalNames environment depth (substAt replacement ty cutoff))
          (resolveGlobalNames environment depth (substAt replacement value cutoff))
          (resolveGlobalNames environment (depth + 1)
            (substAt replacement body (cutoff + 1))) =
        RustTerm.letE name
          (substAt (resolveGlobalNames environment (depth - cutoff) replacement)
            (resolveGlobalNames environment (depth + 1) ty) cutoff)
          (substAt (resolveGlobalNames environment (depth - cutoff) replacement)
            (resolveGlobalNames environment (depth + 1) value) cutoff)
          (substAt (resolveGlobalNames environment (depth - cutoff) replacement)
            (resolveGlobalNames environment (depth + 2) body) (cutoff + 1))
      congr 1
      · exact ihTy replacement depth cutoff hcutoff
      · exact ihValue replacement depth cutoff hcutoff
      · have hcutoff' : cutoff + 1 ≤ depth + 1 := by omega
        have hbody := ihBody replacement (depth + 1) (cutoff + 1) hcutoff'
        have hsub : depth + 1 - (cutoff + 1) = depth - cutoff := by omega
        rw [hsub] at hbody
        simpa [Nat.add_assoc] using hbody
  | sigma domain codomain ihDomain ihCodomain =>
      change RustTerm.sigma
          (resolveGlobalNames environment depth (substAt replacement domain cutoff))
          (resolveGlobalNames environment (depth + 1)
            (substAt replacement codomain (cutoff + 1))) =
        RustTerm.sigma
          (substAt (resolveGlobalNames environment (depth - cutoff) replacement)
            (resolveGlobalNames environment (depth + 1) domain) cutoff)
          (substAt (resolveGlobalNames environment (depth - cutoff) replacement)
            (resolveGlobalNames environment (depth + 2) codomain) (cutoff + 1))
      congr 1
      · exact ihDomain replacement depth cutoff hcutoff
      · have hcutoff' : cutoff + 1 ≤ depth + 1 := by omega
        have hbody := ihCodomain replacement (depth + 1) (cutoff + 1) hcutoff'
        have hsub : depth + 1 - (cutoff + 1) = depth - cutoff := by omega
        rw [hsub] at hbody
        simpa [Nat.add_assoc] using hbody
  | _ => simp_all [resolveGlobalNames, substAt, mapVars]

/-- Full syntax substitution commutes with global-name resolution. The term
being substituted is resolved one binder deeper; substitution then removes
that offset from global indices and inserts the replacement at the matching
scope. -/
theorem resolveGlobalNames_substAt (environment : RustEnvironment)
    (replacement term : RustTerm) (depth : Nat) :
    resolveGlobalNames environment depth (substAt replacement term depth) =
      substAt (resolveGlobalNames environment 0 replacement)
        (resolveGlobalNames environment (depth + 1) term) depth := by
  induction term generalizing replacement depth with
  | bound index =>
      by_cases hlt : index < depth
      · simp [substAt, mapVars, resolveGlobalNames, hlt]
      · by_cases heq : index = depth
        · subst index
          simp only [substAt, mapVars, resolveGlobalNames, hlt, ↓reduceIte]
          simpa using resolveGlobalNames_lift environment 0 0 depth
            (Nat.zero_le _) replacement
        · simp [substAt, mapVars, resolveGlobalNames, hlt, heq]
  | const name => exact resolveGlobalNames_substAt_const environment replacement depth name
  | lam name domain body ihDomain ihBody =>
      change RustTerm.lam name
          (resolveGlobalNames environment depth (substAt replacement domain depth))
          (resolveGlobalNames environment (depth + 1)
            (substAt replacement body (depth + 1))) =
        RustTerm.lam name
          (substAt (resolveGlobalNames environment 0 replacement)
            (resolveGlobalNames environment (depth + 1) domain) depth)
          (substAt (resolveGlobalNames environment 0 replacement)
            (resolveGlobalNames environment (depth + 2) body) (depth + 1))
      congr 1
      · exact ihDomain replacement depth
      · exact ihBody replacement (depth + 1)
  | pi name domain codomain ihDomain ihCodomain =>
      change RustTerm.pi name
          (resolveGlobalNames environment depth (substAt replacement domain depth))
          (resolveGlobalNames environment (depth + 1)
            (substAt replacement codomain (depth + 1))) =
        RustTerm.pi name
          (substAt (resolveGlobalNames environment 0 replacement)
            (resolveGlobalNames environment (depth + 1) domain) depth)
          (substAt (resolveGlobalNames environment 0 replacement)
            (resolveGlobalNames environment (depth + 2) codomain) (depth + 1))
      congr 1
      · exact ihDomain replacement depth
      · exact ihCodomain replacement (depth + 1)
  | letE name ty value body ihTy ihValue ihBody =>
      change RustTerm.letE name
          (resolveGlobalNames environment depth (substAt replacement ty depth))
          (resolveGlobalNames environment depth (substAt replacement value depth))
          (resolveGlobalNames environment (depth + 1)
            (substAt replacement body (depth + 1))) =
        RustTerm.letE name
          (substAt (resolveGlobalNames environment 0 replacement)
            (resolveGlobalNames environment (depth + 1) ty) depth)
          (substAt (resolveGlobalNames environment 0 replacement)
            (resolveGlobalNames environment (depth + 1) value) depth)
          (substAt (resolveGlobalNames environment 0 replacement)
            (resolveGlobalNames environment (depth + 2) body) (depth + 1))
      congr 1
      · exact ihTy replacement depth
      · exact ihValue replacement depth
      · exact ihBody replacement (depth + 1)
  | sigma domain codomain ihDomain ihCodomain =>
      change RustTerm.sigma
          (resolveGlobalNames environment depth (substAt replacement domain depth))
          (resolveGlobalNames environment (depth + 1)
            (substAt replacement codomain (depth + 1))) =
        RustTerm.sigma
          (substAt (resolveGlobalNames environment 0 replacement)
            (resolveGlobalNames environment (depth + 1) domain) depth)
          (substAt (resolveGlobalNames environment 0 replacement)
            (resolveGlobalNames environment (depth + 2) codomain) (depth + 1))
      congr 1
      · exact ihDomain replacement depth
      · exact ihCodomain replacement (depth + 1)
  | _ => simp_all [substAt, mapVars, resolveGlobalNames]

theorem erase_substAt (replacement term : RustTerm) (depth : Nat) :
    erase (substAt replacement term depth) =
      MiniKernel.substAt (erase replacement) depth (erase term) := by
  induction term generalizing replacement depth with
  | sort level => rfl
  | bound index =>
      by_cases hlt : index < depth
      · simp [substAt, mapVars, erase, MiniKernel.substAt, hlt]
      · by_cases heq : index = depth
        · subst index
          simp [substAt, mapVars, erase, MiniKernel.substAt, hlt, erase_lift]
        · simp [substAt, mapVars, erase, MiniKernel.substAt, hlt, heq]
  | const name => rfl
  | app fn arg ihfn iharg =>
      change MiniKernel.Term.app (erase (substAt replacement fn depth))
        (erase (substAt replacement arg depth)) =
        MiniKernel.Term.app (MiniKernel.substAt (erase replacement) depth (erase fn))
          (MiniKernel.substAt (erase replacement) depth (erase arg))
      rw [ihfn replacement depth, iharg replacement depth]
  | lam name domain body ihdomain ihbody =>
      change MiniKernel.Term.lam (erase (substAt replacement domain depth))
        (erase (substAt replacement body (depth + 1))) =
        MiniKernel.Term.lam (MiniKernel.substAt (erase replacement) depth (erase domain))
          (MiniKernel.substAt (erase replacement) (depth + 1) (erase body))
      rw [ihdomain replacement depth, ihbody replacement (depth + 1)]
  | pi name domain codomain ihdomain ihcodomain =>
      change MiniKernel.Term.pi (erase (substAt replacement domain depth))
        (erase (substAt replacement codomain (depth + 1))) =
        MiniKernel.Term.pi (MiniKernel.substAt (erase replacement) depth (erase domain))
          (MiniKernel.substAt (erase replacement) (depth + 1) (erase codomain))
      rw [ihdomain replacement depth, ihcodomain replacement (depth + 1)]
  | letE name ty value body ihty ihvalue ihbody =>
      change MiniKernel.Term.letE (erase (substAt replacement ty depth))
        (erase (substAt replacement value depth)) (erase (substAt replacement body (depth + 1))) =
        MiniKernel.Term.letE (MiniKernel.substAt (erase replacement) depth (erase ty))
          (MiniKernel.substAt (erase replacement) depth (erase value))
          (MiniKernel.substAt (erase replacement) (depth + 1) (erase body))
      rw [ihty replacement depth, ihvalue replacement depth, ihbody replacement (depth + 1)]
  | natTy => rfl
  | zero => rfl
  | succ number ih =>
      change MiniKernel.Term.succ (erase (substAt replacement number depth)) =
        MiniKernel.Term.succ (MiniKernel.substAt (erase replacement) depth (erase number))
      rw [ih replacement depth]
  | natLit number => rfl
  | natRec motive base step target ihm ihb ihs iht =>
      change MiniKernel.Term.natRec (erase (substAt replacement motive depth))
        (erase (substAt replacement base depth)) (erase (substAt replacement step depth))
        (erase (substAt replacement target depth)) =
        MiniKernel.Term.natRec (MiniKernel.substAt (erase replacement) depth (erase motive))
          (MiniKernel.substAt (erase replacement) depth (erase base))
          (MiniKernel.substAt (erase replacement) depth (erase step))
          (MiniKernel.substAt (erase replacement) depth (erase target))
      rw [ihm replacement depth, ihb replacement depth, ihs replacement depth, iht replacement depth]
  | eq ty left right iht ihl ihr =>
      change MiniKernel.Term.eq (erase (substAt replacement ty depth)) (erase (substAt replacement left depth))
        (erase (substAt replacement right depth)) =
        MiniKernel.Term.eq (MiniKernel.substAt (erase replacement) depth (erase ty))
          (MiniKernel.substAt (erase replacement) depth (erase left))
          (MiniKernel.substAt (erase replacement) depth (erase right))
      rw [iht replacement depth, ihl replacement depth, ihr replacement depth]
  | refl ty value iht ihv =>
      change MiniKernel.Term.refl (erase (substAt replacement ty depth)) (erase (substAt replacement value depth)) =
        MiniKernel.Term.refl (MiniKernel.substAt (erase replacement) depth (erase ty))
          (MiniKernel.substAt (erase replacement) depth (erase value))
      rw [iht replacement depth, ihv replacement depth]
  | eqRec ty left motive base target proof iht ihl ihm ihb ihtarget ihp =>
      change MiniKernel.Term.eqRec (erase (substAt replacement ty depth)) (erase (substAt replacement left depth))
        (erase (substAt replacement motive depth)) (erase (substAt replacement base depth))
        (erase (substAt replacement target depth)) (erase (substAt replacement proof depth)) =
        MiniKernel.Term.eqRec (MiniKernel.substAt (erase replacement) depth (erase ty))
          (MiniKernel.substAt (erase replacement) depth (erase left))
          (MiniKernel.substAt (erase replacement) depth (erase motive))
          (MiniKernel.substAt (erase replacement) depth (erase base))
          (MiniKernel.substAt (erase replacement) depth (erase target))
          (MiniKernel.substAt (erase replacement) depth (erase proof))
      rw [iht replacement depth, ihl replacement depth, ihm replacement depth,
        ihb replacement depth, ihtarget replacement depth, ihp replacement depth]
  | empty => rfl
  | emptyRec motive proof ihm ihp =>
      change MiniKernel.Term.emptyRec (erase (substAt replacement motive depth))
        (erase (substAt replacement proof depth)) =
        MiniKernel.Term.emptyRec (MiniKernel.substAt (erase replacement) depth (erase motive))
          (MiniKernel.substAt (erase replacement) depth (erase proof))
      rw [ihm replacement depth, ihp replacement depth]
  | unit => rfl
  | star => rfl
  | unitRec motive base target ihm ihb iht =>
      change MiniKernel.Term.unitRec (erase (substAt replacement motive depth))
        (erase (substAt replacement base depth)) (erase (substAt replacement target depth)) =
        MiniKernel.Term.unitRec (MiniKernel.substAt (erase replacement) depth (erase motive))
          (MiniKernel.substAt (erase replacement) depth (erase base))
          (MiniKernel.substAt (erase replacement) depth (erase target))
      rw [ihm replacement depth, ihb replacement depth, iht replacement depth]
  | sigma domain codomain ihd ihc =>
      change MiniKernel.Term.sigma (erase (substAt replacement domain depth))
        (erase (substAt replacement codomain (depth + 1))) =
        MiniKernel.Term.sigma (MiniKernel.substAt (erase replacement) depth (erase domain))
          (MiniKernel.substAt (erase replacement) (depth + 1) (erase codomain))
      rw [ihd replacement depth, ihc replacement (depth + 1)]
  | sigmaRec sigmaTy motive branch target ihSigma ihMotive ihBranch ihTarget =>
      change MiniKernel.Term.sigmaRec (erase (substAt replacement sigmaTy depth))
        (erase (substAt replacement motive depth))
        (erase (substAt replacement branch depth))
        (erase (substAt replacement target depth)) =
        MiniKernel.Term.sigmaRec (MiniKernel.substAt (erase replacement) depth (erase sigmaTy))
          (MiniKernel.substAt (erase replacement) depth (erase motive))
          (MiniKernel.substAt (erase replacement) depth (erase branch))
          (MiniKernel.substAt (erase replacement) depth (erase target))
      rw [ihSigma replacement depth, ihMotive replacement depth,
        ihBranch replacement depth, ihTarget replacement depth]
  | pair sigmaTy first second ihs ihf ihsec =>
      change MiniKernel.Term.pair (erase (substAt replacement sigmaTy depth))
        (erase (substAt replacement first depth)) (erase (substAt replacement second depth)) =
        MiniKernel.Term.pair (MiniKernel.substAt (erase replacement) depth (erase sigmaTy))
          (MiniKernel.substAt (erase replacement) depth (erase first))
          (MiniKernel.substAt (erase replacement) depth (erase second))
      rw [ihs replacement depth, ihf replacement depth, ihsec replacement depth]
  | fst pair ih =>
      change MiniKernel.Term.fst (erase (substAt replacement pair depth)) =
        MiniKernel.Term.fst (MiniKernel.substAt (erase replacement) depth (erase pair))
      rw [ih replacement depth]
  | snd pair ih =>
      change MiniKernel.Term.snd (erase (substAt replacement pair depth)) =
        MiniKernel.Term.snd (MiniKernel.substAt (erase replacement) depth (erase pair))
      rw [ih replacement depth]
  | sum left right ihl ihr =>
      change MiniKernel.Term.sum (erase (substAt replacement left depth))
        (erase (substAt replacement right depth)) =
        MiniKernel.Term.sum (MiniKernel.substAt (erase replacement) depth (erase left))
          (MiniKernel.substAt (erase replacement) depth (erase right))
      rw [ihl replacement depth, ihr replacement depth]
  | inl sumTy value ihs ihv =>
      change MiniKernel.Term.inl (erase (substAt replacement sumTy depth))
        (erase (substAt replacement value depth)) =
        MiniKernel.Term.inl (MiniKernel.substAt (erase replacement) depth (erase sumTy))
          (MiniKernel.substAt (erase replacement) depth (erase value))
      rw [ihs replacement depth, ihv replacement depth]
  | inr sumTy value ihs ihv =>
      change MiniKernel.Term.inr (erase (substAt replacement sumTy depth))
        (erase (substAt replacement value depth)) =
        MiniKernel.Term.inr (MiniKernel.substAt (erase replacement) depth (erase sumTy))
          (MiniKernel.substAt (erase replacement) depth (erase value))
      rw [ihs replacement depth, ihv replacement depth]
  | sumRec motive leftCase rightCase target ihm ihl ihr iht =>
      change MiniKernel.Term.sumRec (erase (substAt replacement motive depth))
        (erase (substAt replacement leftCase depth))
        (erase (substAt replacement rightCase depth)) (erase (substAt replacement target depth)) =
        MiniKernel.Term.sumRec (MiniKernel.substAt (erase replacement) depth (erase motive))
          (MiniKernel.substAt (erase replacement) depth (erase leftCase))
          (MiniKernel.substAt (erase replacement) depth (erase rightCase))
          (MiniKernel.substAt (erase replacement) depth (erase target))
      rw [ihm replacement depth, ihl replacement depth, ihr replacement depth, iht replacement depth]

theorem erase_substTop (replacement term : RustTerm) :
    erase (substTop replacement term) =
      MiniKernel.substTop (erase replacement) (erase term) := by
  simpa [substTop, MiniKernel.substTop] using erase_substAt replacement term 0

theorem checkedSubstTopMapVars_erases {maxIndex maxDepth maxShift : Nat}
    {replacement term : RustTerm}
    (hreplacement : maxBoundIndex replacement ≤ maxIndex)
    (htermIndex : maxBoundIndex term ≤ maxIndex)
    (htermDepth : maxBinderDepth term ≤ maxDepth)
    (hlifts : substLiftChecks maxIndex maxDepth maxShift replacement term = true) :
    ∃ result,
      checkedSubstTopMapVars maxIndex maxDepth maxShift replacement term = some result ∧
      erase result = MiniKernel.substTop (erase replacement) (erase term) := by
  refine ⟨substTop replacement term,
    checkedSubstTopMapVars_sound hreplacement htermIndex htermDepth hlifts, ?_⟩
  exact erase_substTop replacement term

/-- A successful bounded substitution preserves typing. The operation result is
    related to the kernel substitution by erasure, so the existing structural
    substitution theorem transports typing to the returned Rust-shaped term. -/
theorem checkedSubstTopMapVars_preserves_typing {maxIndex maxDepth maxShift : Nat}
    {ctx : List CoreTerm} {replacement domain term bodyTy : RustTerm}
    (hctx : ContextOKSum ctx)
    (hreplacementType : HasTypeSum ctx (erase replacement) (erase domain))
    (hbodyType : HasTypeSum (erase domain :: ctx) (erase term) (erase bodyTy))
    (hreplacement : maxBoundIndex replacement ≤ maxIndex)
    (htermIndex : maxBoundIndex term ≤ maxIndex)
    (htermDepth : maxBinderDepth term ≤ maxDepth)
    (hlifts : substLiftChecks maxIndex maxDepth maxShift replacement term = true) :
    ∃ result,
      checkedSubstTopMapVars maxIndex maxDepth maxShift replacement term = some result ∧
      HasTypeSum ctx (erase result)
        (MiniKernel.substTop (erase replacement) (erase bodyTy)) := by
  obtain ⟨result, hrun, herase⟩ := checkedSubstTopMapVars_erases
    hreplacement htermIndex htermDepth hlifts
  have hdomainScope := (HasTypeSum.scoped hreplacementType hctx.scoped).2
  have hreplacementType' : HasTypeSum ctx
      (MiniKernel.liftBy 0 0 (erase replacement))
      (MiniKernel.liftBy 0 0 (erase domain)) := by
    simpa only [MiniKernel.liftBy_zero] using hreplacementType
  have hbodyTyping := ContextSubstitution.subst_preserves_typing_sum
    (ContextSubstitution.remove ctx) hctx hdomainScope hreplacementType' hbodyType
  have hbodyTyping' : HasTypeSum ctx
      (MiniKernel.substTop (erase replacement) (erase term))
      (MiniKernel.substTop (erase replacement) (erase bodyTy)) := by
    simpa only [MiniKernel.substTop] using hbodyTyping
  refine ⟨result, hrun, ?_⟩
  rw [herase]
  exact hbodyTyping'

/-- Algorithm-shaped result relation for a subset of Rust `infer`. It records
constructor results and their recursive premises, including binder context
extension. `maxLevel` models the machine integer limit used by
`level_successor`; the sort constructor exists only when that checked
increment succeeds. This is not yet a relation to the executable function. -/
inductive RustInferFragment (maxLevel : Nat) :
    RustContext → RustTerm → RustTerm → Prop where
  | sort {context : RustContext} {level next : Nat} :
      checkedUniverseSucc maxLevel level = some next →
      RustInferFragment maxLevel context (.sort level) (.sort next)
  | bound {context : RustContext} (index : Nat) {ty : RustTerm} :
      lookupType context index = some ty →
      RustInferFragment maxLevel context (.bound index) ty
  | natType (context : RustContext) : RustInferFragment maxLevel context .natTy (.sort 1)
  | zero (context : RustContext) : RustInferFragment maxLevel context .zero .natTy
  | literal (context : RustContext) (value : Nat) :
      RustInferFragment maxLevel context (.natLit value) .natTy
  | emptyType (context : RustContext) :
      RustInferFragment maxLevel context .empty (.sort 0)
  | unitType (context : RustContext) :
      RustInferFragment maxLevel context .unit (.sort 1)
  | star (context : RustContext) :
      RustInferFragment maxLevel context .star .unit
  | successor {context : RustContext} {number : RustTerm} {inferred : RustTerm} :
      RustInferFragment maxLevel context number .natTy →
      RustInferFragment maxLevel context (.succ number) .natTy
  | pi {context : RustContext} {name : String} {domain codomain : RustTerm} {i j : Nat} :
      RustInferFragment maxLevel context domain (.sort i) →
      RustInferFragment maxLevel (domain :: context) codomain (.sort j) →
      RustInferFragment maxLevel context (.pi name domain codomain)
        (.sort (MiniKernel.DependentPi.piLevel i j))
  | lam {context : RustContext} {name : String} {domain body inferred : RustTerm}
      {domainLevel : Nat} :
      RustInferFragment maxLevel context domain (.sort domainLevel) →
      RustInferFragment maxLevel (domain :: context) body inferred →
      RustInferFragment maxLevel context (.lam name domain body)
        (.pi name domain inferred)
  | appExact {context : RustContext} {fn arg domain codomain : RustTerm}
      {name : String} :
      RustInferFragment maxLevel context fn (.pi name domain codomain) →
      RustInferFragment maxLevel context arg domain →
      RustInferFragment maxLevel context (.app fn arg) (substTop arg codomain)
  | sigma {context : RustContext} {domain codomain : RustTerm}
      {i j : Nat} :
      RustInferFragment maxLevel context domain (.sort i) →
      RustInferFragment maxLevel (domain :: context) codomain (.sort j) →
      RustInferFragment maxLevel context (.sigma domain codomain)
        (.sort (MiniKernel.DependentPi.sigmaLevel i j))
  | pair {context : RustContext} {domain codomain first second : RustTerm}
      {i j : Nat} :
      RustInferFragment maxLevel context domain (.sort i) →
      RustInferFragment maxLevel (domain :: context) codomain (.sort j) →
      RustInferFragment maxLevel context first domain →
      RustInferFragment maxLevel context second (substTop first codomain) →
      RustInferFragment maxLevel context
        (.pair (.sigma domain codomain) first second) (.sigma domain codomain)
  | pairTyped {context : RustContext} {domain codomain first second : RustTerm}
      {level : Nat} :
      RustInferFragment maxLevel context (.sigma domain codomain) (.sort level) →
      RustInferFragment maxLevel context first domain →
      RustInferFragment maxLevel context second (substTop first codomain) →
      RustInferFragment maxLevel context
        (.pair (.sigma domain codomain) first second) (.sigma domain codomain)
  | fst {context : RustContext} {pair pairType domain codomain : RustTerm} :
      RustInferFragment maxLevel context pair pairType →
      MiniKernel.DependentPi.ScopedConv context.length (erase pairType)
        (.sigma (erase domain) (erase codomain)) →
      RustInferFragment maxLevel context (.fst pair) domain
  | snd {context : RustContext} {pair pairType domain codomain : RustTerm} :
      RustInferFragment maxLevel context pair pairType →
      MiniKernel.DependentPi.ScopedConv context.length (erase pairType)
        (.sigma (erase domain) (erase codomain)) →
      RustInferFragment maxLevel context (.snd pair)
        (substTop (.fst pair) codomain)
  | fstExact {context : RustContext} {pair domain codomain : RustTerm} :
      RustInferFragment maxLevel context pair (.sigma domain codomain) →
      RustInferFragment maxLevel context (.fst pair) domain
  | sndExact {context : RustContext} {pair domain codomain : RustTerm} :
      RustInferFragment maxLevel context pair (.sigma domain codomain) →
      RustInferFragment maxLevel context (.snd pair)
        (substTop (.fst pair) codomain)
  | natRec {context : RustContext} {motive base step target : RustTerm}
      {level : Nat} {motiveName : String} :
      RustInferFragment maxLevel context motive
        (.pi motiveName .natTy (.sort level)) →
      RustInferFragment maxLevel context base (.app motive .zero) →
      RustInferFragment maxLevel context step
        (.pi "n" .natTy
          (.pi "ih" (.app (lift motive 0 1) (.bound 0))
            (.app (lift motive 0 2) (.succ (.bound 1))))) →
      RustInferFragment maxLevel context target .natTy →
      RustInferFragment maxLevel context (.natRec motive base step target)
        (.app motive target)
  | emptyRec {context : RustContext} {motive proof : RustTerm} {level : Nat} :
      RustInferFragment maxLevel context motive (.sort level) →
      RustInferFragment maxLevel context proof .empty →
      RustInferFragment maxLevel context (.emptyRec motive proof) motive
  | unitRec {context : RustContext} {motive base target : RustTerm}
      {level : Nat} {motiveName : String} :
      RustInferFragment maxLevel context motive
        (.pi motiveName .unit (.sort level)) →
      RustInferFragment maxLevel context base (.app motive .star) →
      RustInferFragment maxLevel context target .unit →
      RustInferFragment maxLevel context (.unitRec motive base target)
        (.app motive target)
  | eq {context : RustContext} {type left right : RustTerm} {level : Nat} :
      RustInferFragment maxLevel context type (.sort level) →
      RustInferFragment maxLevel context left type →
      RustInferFragment maxLevel context right type →
      RustInferFragment maxLevel context (.eq type left right) (.sort level)
  | refl {context : RustContext} {type value : RustTerm} {level : Nat} :
      RustInferFragment maxLevel context type (.sort level) →
      RustInferFragment maxLevel context value type →
      RustInferFragment maxLevel context (.refl type value)
        (.eq type value value)
  | eqRec {context : RustContext} {type left motive base value equation : RustTerm}
      {typeLevel motiveLevel : Nat} {xName eName : String} :
      RustInferFragment maxLevel context type (.sort typeLevel) →
      RustInferFragment maxLevel context left type →
      RustInferFragment maxLevel context motive
        (.pi xName type
          (.pi eName (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
            (.sort motiveLevel))) →
      RustInferFragment maxLevel context base
        (.app (.app motive left) (.refl type left)) →
      RustInferFragment maxLevel context value type →
      RustInferFragment maxLevel context equation (.eq type left value) →
      RustInferFragment maxLevel context
        (.eqRec type left motive base value equation)
        (.app (.app motive value) equation)

/-- Every inference-fragment result has the corresponding
declarative typing derivation after erasure. -/
theorem RustInferFragment.sound {maxLevel : Nat} {context : RustContext}
    {term inferred : RustTerm}
    (hinfer : RustInferFragment maxLevel context term inferred) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase term) (erase inferred) := by
  cases hinfer with
  | sort hsuccess =>
      rename_i level next
      have hnext : next = level + 1 := by
        rw [checkedUniverseSucc_spec] at hsuccess
        split at hsuccess
        · injection hsuccess with h
          omega
        · contradiction
      subst next
      simpa [erase] using erased_sort_rule_sum context _
  | bound index hlookup => exact erased_variable_typing_sum context index _ hlookup
  | natType => simpa [erase] using erased_nat_type_rule context
  | zero => exact erased_nat_zero_rule context
  | literal _ value => exact erased_nat_literal_rule context value
  | emptyType => exact .base (.exact (.empty (context.map erase)))
  | unitType => exact .base (.exact (.unit (context.map erase)))
  | star => exact .base (.exact (.star (context.map erase)))
  | successor hnumber => exact erased_nat_successor_rule context _ (hnumber.sound)
  | pi hdomain hcodomain =>
      simpa [erase, MiniKernel.DependentPi.piLevel] using
        (MiniKernel.DependentPi.HasTypeSum.pi hdomain.sound hcodomain.sound)
  | lam hdomain hbody =>
      simpa [erase] using
        (MiniKernel.DependentPi.HasTypeSum.lam hdomain.sound hbody.sound)
  | appExact hfn harg =>
      simpa only [erase, erase_substTop] using
        MiniKernel.DependentPi.HasTypeSum.app hfn.sound harg.sound
  | sigma hdomain hcodomain =>
      simpa [erase, MiniKernel.DependentPi.sigmaLevel] using
        (MiniKernel.DependentPi.HasTypeSum.sigma hdomain.sound hcodomain.sound)
  | pair hdomain hcodomain hfirst hsecond =>
      rename_i domain codomain first second i j
      have hsecond' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase second) (MiniKernel.substTop (erase first) (erase codomain)) := by
        simpa only [erase_substTop] using hsecond.sound
      exact MiniKernel.DependentPi.HasTypeSum.pair
        hdomain.sound hcodomain.sound hfirst.sound hsecond' 
  | pairTyped hannotation hfirst hsecond =>
      rename_i domain codomain first second level
      obtain ⟨i, j, hdomain, hcodomain, _⟩ :=
        MiniKernel.DependentPi.HasTypeSum.invert_sigma_general
          hannotation.sound rfl
      have hsecond' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase second) (MiniKernel.substTop (erase first) (erase codomain)) := by
        simpa only [erase_substTop] using hsecond.sound
      exact MiniKernel.DependentPi.HasTypeSum.pair
        hdomain hcodomain hfirst.sound hsecond'
  | fst hpair hshape =>
      rename_i pair pairType codomain
      have hpairType : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase pair) (.sigma (erase inferred) (erase codomain)) :=
        .convert hpair.sound (by simpa using hshape)
      exact MiniKernel.DependentPi.HasTypeSum.fst hpairType
  | snd hpair hshape =>
      rename_i pair pairType domain codomain
      have hpairType : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase pair) (.sigma (erase domain) (erase codomain)) :=
        .convert hpair.sound (by simpa using hshape)
      simpa only [erase, erase_substTop] using
        (MiniKernel.DependentPi.HasTypeSum.snd hpairType)
  | fstExact hpair =>
      exact MiniKernel.DependentPi.HasTypeSum.fst hpair.sound
  | sndExact hpair =>
      simpa only [erase, erase_substTop] using
        (MiniKernel.DependentPi.HasTypeSum.snd hpair.sound)
  | natRec hmotive hbase hstep htarget =>
      rename_i motive base step target level motiveName
      have hstep' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase step) (.pi .natTy
            (.pi (.app (MiniKernel.liftBy 1 0 (erase motive)) (.var 0))
              (.app (MiniKernel.liftBy 2 0 (erase motive)) (.succ (.var 1))))) := by
        simpa [erase, erase_lift] using hstep.sound
      exact MiniKernel.DependentPi.HasTypeSum.natRec
        (by simpa [erase] using hmotive.sound)
        (by simpa [erase] using hbase.sound) hstep'
        (by simpa [erase] using htarget.sound)
  | emptyRec hmotive hproof =>
      exact MiniKernel.DependentPi.HasTypeSum.emptyRec
        hmotive.sound hproof.sound
  | unitRec hmotive hbase htarget =>
      exact MiniKernel.DependentPi.HasTypeSum.unitRec
        hmotive.sound hbase.sound htarget.sound
  | eq htype hleft hright =>
      exact MiniKernel.DependentPi.HasTypeSum.eq
        htype.sound hleft.sound hright.sound
  | refl htype hvalue =>
      exact MiniKernel.DependentPi.HasTypeSum.refl
        htype.sound hvalue.sound
  | eqRec htype hleft hmotive hbase hvalue hequation =>
      rename_i type left motive base value equation typeLevel motiveLevel xName eName
      have hmotive' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase motive) (.pi (erase type)
            (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
              (MiniKernel.liftBy 1 0 (erase left)) (.var 0))
              (.sort motiveLevel))) := by
        simpa [erase, erase_lift] using hmotive.sound
      exact MiniKernel.DependentPi.HasTypeSum.eqRec
        (by simpa [erase] using htype.sound)
        (by simpa [erase] using hleft.sound) hmotive'
        (by simpa [erase] using hbase.sound)
        (by simpa [erase] using hvalue.sound)
        (by simpa [erase] using hequation.sound)

/-- Executable reference model for the primitive Rust inference branches that
do not consult conversion or WHNF: universes, local variables, and Nat
constructors. This is intentionally a subset; it does not model Rust fuel,
errors, globals, or conversion-driven rules. -/
def rustInferPrimitive (maxLevel : Nat) (context : RustContext) :
    RustTerm → Option RustTerm
  | .sort level => (checkedUniverseSucc maxLevel level).map RustTerm.sort
  | .bound index => lookupType context index
  | .app fn arg =>
      match rustInferPrimitive maxLevel context fn with
      | some (.pi _ domain codomain) =>
          if rustInferPrimitive maxLevel context arg == some domain then
            some (substTop arg codomain)
          else none
      | _ => none
  | .natTy => some (.sort 1)
  | .zero => some .natTy
  | .natLit _ => some .natTy
  | .succ number =>
      if rustInferPrimitive maxLevel context number == some .natTy then
        some .natTy
      else none
  | .pi name domain codomain =>
      match rustInferPrimitive maxLevel context domain with
      | some (.sort domainLevel) =>
          match rustInferPrimitive maxLevel (domain :: context) codomain with
          | some (.sort codomainLevel) =>
              some (.sort (MiniKernel.DependentPi.piLevel domainLevel codomainLevel))
          | _ => none
      | _ => none
  | .lam name domain body =>
      match rustInferPrimitive maxLevel context domain with
      | some (.sort _) =>
          match rustInferPrimitive maxLevel (domain :: context) body with
          | some bodyType => some (.pi name domain bodyType)
          | _ => none
      | _ => none
  | .sigma domain codomain =>
      match rustInferPrimitive maxLevel context domain with
      | some (.sort domainLevel) =>
          match rustInferPrimitive maxLevel (domain :: context) codomain with
          | some (.sort codomainLevel) =>
              some (.sort (MiniKernel.DependentPi.sigmaLevel domainLevel codomainLevel))
          | _ => none
      | _ => none
  | .pair (.sigma domain codomain) first second =>
      match rustInferPrimitive maxLevel context (.sigma domain codomain) with
      | some (.sort _) =>
          if rustInferPrimitive maxLevel context first == some domain then
            if rustInferPrimitive maxLevel context second ==
                some (substTop first codomain) then
              some (.sigma domain codomain)
            else none
          else none
      | _ => none
  | .natRec motive base step target =>
      match rustInferPrimitive maxLevel context motive with
      | some (.pi _ .natTy (.sort level)) =>
          if rustInferPrimitive maxLevel context base ==
              some (.app motive .zero) then
            if rustInferPrimitive maxLevel context step ==
                some (.pi "n" .natTy
                  (.pi "ih" (.app (lift motive 0 1) (.bound 0))
                    (.app (lift motive 0 2) (.succ (.bound 1))))) then
              if rustInferPrimitive maxLevel context target == some .natTy then
                some (.app motive target)
              else none
            else none
          else none
      | _ => none
  | .eq type left right =>
      match rustInferPrimitive maxLevel context type with
      | some (.sort level) =>
          if rustInferPrimitive maxLevel context left == some type then
            if rustInferPrimitive maxLevel context right == some type then
              some (.sort level)
            else none
          else none
      | _ => none
  | .refl type value =>
      match rustInferPrimitive maxLevel context type with
      | some (.sort level) =>
          if rustInferPrimitive maxLevel context value == some type then
            some (.eq type value value)
          else none
      | _ => none
  | .eqRec type left motive base value equation =>
      match rustInferPrimitive maxLevel context type with
      | some (.sort _) =>
          if rustInferPrimitive maxLevel context left == some type then
            match rustInferPrimitive maxLevel context motive with
            | some (.pi _ motiveDomain
                (.pi _ proofDomain (.sort _))) =>
                if motiveDomain == type then
                  if proofDomain == .eq (lift type 0 1) (lift left 0 1) (.bound 0) then
                    if rustInferPrimitive maxLevel context base ==
                        some (.app (.app motive left) (.refl type left)) then
                      if rustInferPrimitive maxLevel context value == some type then
                        if rustInferPrimitive maxLevel context equation ==
                            some (.eq type left value) then
                          some (.app (.app motive value) equation)
                        else none
                      else none
                    else none
                  else none
                else none
            | _ => none
          else none
      | _ => none
  | .empty => some (.sort 0)
  | .emptyRec motive proof =>
      match rustInferPrimitive maxLevel context motive with
      | some (.sort _) =>
          if rustInferPrimitive maxLevel context proof == some .empty then
            some motive
          else none
      | _ => none
  | .unit => some (.sort 1)
  | .star => some .unit
  | .unitRec motive base target =>
      match rustInferPrimitive maxLevel context motive with
      | some (.pi _ .unit (.sort _)) =>
          if rustInferPrimitive maxLevel context base == some (.app motive .star) then
            if rustInferPrimitive maxLevel context target == some .unit then
              some (.app motive target)
            else none
          else none
      | _ => none
  | .fst pair =>
      match rustInferPrimitive maxLevel context pair with
      | some (.sigma domain _) => some domain
      | _ => none
  | .snd pair =>
      match rustInferPrimitive maxLevel context pair with
      | some (.sigma domain codomain) => some (substTop (.fst pair) codomain)
      | _ => none
  | _ => none

example : rustInferPrimitive 8 [] (.succ (.natLit 17)) = some .natTy := rfl

example : rustInferPrimitive 8 [.natTy] (.bound 0) = some .natTy := rfl

example : rustInferPrimitive 0 [] (.sort 0) = none := rfl

example : rustInferPrimitive 8 [] (.pi "n" .natTy (.sort 0)) =
    some (.sort 1) := by
      simp [rustInferPrimitive, checkedUniverseSucc, MiniKernel.DependentPi.piLevel]

example : rustInferPrimitive 8 [] (.lam "n" .natTy (.bound 0)) =
    some (.pi "n" .natTy .natTy) := rfl

example : rustInferPrimitive 8 []
    (.app (.lam "n" .natTy (.bound 0)) (.natLit 5)) = some .natTy := by
  simp [rustInferPrimitive, lookupType, lookupHome, substTop, substAt, mapVars, lift]

example : rustInferPrimitive 8 []
    (.app (.lam "n" .natTy (.bound 0)) .natTy) = none := by
  simp [rustInferPrimitive, lookupType, lookupHome]

example : rustInferPrimitive 8 [] (.sigma .natTy .natTy) =
    some (.sort 1) := rfl

example : rustInferPrimitive 8 [.sigma .natTy (.bound 0)] (.fst (.bound 0)) =
    some .natTy := rfl

example : rustInferPrimitive 8 [.sigma .natTy (.bound 0)] (.snd (.bound 0)) =
    some (.fst (.bound 0)) := rfl

example : rustInferPrimitive 8 []
    (.pair (.sigma .natTy .natTy) .zero (.natLit 4)) =
    some (.sigma .natTy .natTy) := by
  simp [rustInferPrimitive, checkedUniverseSucc, MiniKernel.DependentPi.sigmaLevel,
    substTop, substAt, mapVars, lift]

example : rustInferPrimitive 8
    [.natTy,
      .pi "n" .natTy
        (.pi "ih" (.app (.bound 2) (.bound 0))
          (.app (.bound 3) (.succ (.bound 1)))),
      .app (.bound 0) .zero,
      .pi "n" .natTy (.sort 1)]
    (.natRec (.bound 3) (.bound 2) (.bound 1) (.bound 0)) =
    some (.app (.bound 3) (.bound 0)) := by
  decide

example : rustInferPrimitive 8 [.empty, .sort 1]
    (.emptyRec (.bound 1) (.bound 0)) = some (.bound 1) := by
  decide

example : rustInferPrimitive 8
    [.unit, .app (.bound 0) .star, .pi "u" .unit (.sort 1)]
    (.unitRec (.bound 2) (.bound 1) (.bound 0)) =
    some (.app (.bound 2) (.bound 0)) := by
  decide

example : rustInferPrimitive 8 [] (.eq .natTy .zero .zero) =
    some (.sort 1) := rfl

example : rustInferPrimitive 8 [] (.refl .natTy .zero) =
    some (.eq .natTy .zero .zero) := rfl

example : rustInferPrimitive 8
    [.eq .natTy .zero (.bound 0), .natTy,
      .app (.app (.bound 0) .zero) (.refl .natTy .zero),
      .pi "x" .natTy
        (.pi "e" (.eq (lift .natTy 0 1) (lift .zero 0 1) (.bound 0))
          (.sort 1))]
    (.eqRec .natTy .zero (.bound 3) (.bound 2) (.bound 1) (.bound 0)) =
    some (.app (.app (.bound 3) (.bound 1)) (.bound 0)) := by
  decide

/-- Every successful result of the primitive executable reference model
constructs the corresponding algorithm-shaped inference evidence. -/
theorem rustInferPrimitive_sound {maxLevel : Nat} {context : RustContext}
    {term inferred : RustTerm}
    (hresult : rustInferPrimitive maxLevel context term = some inferred) :
    RustInferFragment maxLevel context term inferred := by
  induction term generalizing context inferred with
  | sort level =>
      unfold rustInferPrimitive at hresult
      cases hsuccess : checkedUniverseSucc maxLevel level with
      | none => simp [hsuccess] at hresult
      | some next =>
          simp [hsuccess] at hresult
          cases hresult
          exact .sort hsuccess
  | bound index =>
      exact .bound index hresult
  | app fn arg ihFn ihArg =>
      unfold rustInferPrimitive at hresult
      cases hfn : rustInferPrimitive maxLevel context fn with
      | none => simp [hfn] at hresult
      | some fnType =>
          cases fnType with
          | pi name domain codomain =>
              by_cases harg : rustInferPrimitive maxLevel context arg == some domain
              · have harg' : rustInferPrimitive maxLevel context arg = some domain :=
                  beq_iff_eq.mp harg
                simp [hfn, harg] at hresult
                cases hresult
                exact .appExact (ihFn hfn) (ihArg harg')
              · simp [hfn, harg] at hresult
          | _ => simp [hfn] at hresult
  | natTy =>
      simp only [rustInferPrimitive, Option.some.injEq] at hresult
      cases hresult
      exact .natType context
  | zero =>
      simp only [rustInferPrimitive, Option.some.injEq] at hresult
      cases hresult
      exact .zero context
  | natLit value =>
      simp only [rustInferPrimitive, Option.some.injEq] at hresult
      cases hresult
      exact .literal context value
  | succ number ih =>
      unfold rustInferPrimitive at hresult
      split at hresult
      · rename_i hnumber
        cases hresult
        have hnumber' : rustInferPrimitive maxLevel context number = some .natTy :=
          (beq_iff_eq.mp hnumber)
        exact @RustInferFragment.successor maxLevel context number .natTy
          (ih hnumber')
      · simp at hresult
  | pi name domain codomain ihDomain ihCodomain =>
      unfold rustInferPrimitive at hresult
      cases hdomain : rustInferPrimitive maxLevel context domain with
      | none => simp [hdomain] at hresult
      | some domainType =>
          cases domainType with
          | sort domainLevel =>
              cases hcodomain : rustInferPrimitive maxLevel (domain :: context) codomain with
              | none => simp [hdomain, hcodomain] at hresult
              | some codomainType =>
                  cases codomainType with
                  | sort codomainLevel =>
                      simp [hdomain, hcodomain] at hresult
                      cases hresult
                      exact .pi (ihDomain hdomain) (ihCodomain hcodomain)
                  | _ => simp [hdomain, hcodomain] at hresult
          | _ => simp [hdomain] at hresult
  | lam name domain body ihDomain ihBody =>
      unfold rustInferPrimitive at hresult
      cases hdomain : rustInferPrimitive maxLevel context domain with
      | none => simp [hdomain] at hresult
      | some domainType =>
          cases domainType with
          | sort domainLevel =>
              cases hbody : rustInferPrimitive maxLevel (domain :: context) body with
              | none => simp [hdomain, hbody] at hresult
              | some bodyType =>
                  simp [hdomain, hbody] at hresult
                  cases hresult
                  exact .lam (ihDomain hdomain) (ihBody hbody)
          | _ => simp [hdomain] at hresult
  | sigma domain codomain ihDomain ihCodomain =>
      unfold rustInferPrimitive at hresult
      cases hdomain : rustInferPrimitive maxLevel context domain with
      | none => simp [hdomain] at hresult
      | some domainType =>
          cases domainType with
          | sort domainLevel =>
              cases hcodomain : rustInferPrimitive maxLevel (domain :: context) codomain with
              | none => simp [hdomain, hcodomain] at hresult
              | some codomainType =>
                  cases codomainType with
                  | sort codomainLevel =>
                      simp [hdomain, hcodomain] at hresult
                      cases hresult
                      exact .sigma (ihDomain hdomain) (ihCodomain hcodomain)
                  | _ => simp [hdomain, hcodomain] at hresult
          | _ => simp [hdomain] at hresult
  | pair annotation first second ihAnnotation ihFirst ihSecond =>
      cases annotation with
      | sigma domain codomain =>
          unfold rustInferPrimitive at hresult
          cases hannotationResult : rustInferPrimitive maxLevel context
              (.sigma domain codomain) with
          | none => simp [hannotationResult] at hresult
          | some annotationType =>
              cases annotationType with
              | sort level =>
                  by_cases hfirst : rustInferPrimitive maxLevel context first == some domain
                  · have hfirstCheck : rustInferPrimitive maxLevel context first = some domain :=
                      beq_iff_eq.mp hfirst
                    by_cases hsecond : rustInferPrimitive maxLevel context second ==
                        some (substTop first codomain)
                    · have hsecondCheck : rustInferPrimitive maxLevel context second =
                          some (substTop first codomain) := beq_iff_eq.mp hsecond
                      simp [hannotationResult, hfirst, hsecond] at hresult
                      cases hresult
                      exact .pairTyped (ihAnnotation hannotationResult)
                        (ihFirst hfirstCheck) (ihSecond hsecondCheck)
                    · simp [hannotationResult, hfirst, hsecond] at hresult
                  · simp [hannotationResult, hfirst] at hresult
              | _ => simp [hannotationResult] at hresult
      | _ => simp [rustInferPrimitive] at hresult
  | fst pair ihPair =>
      unfold rustInferPrimitive at hresult
      cases hpair : rustInferPrimitive maxLevel context pair with
      | none => simp [hpair] at hresult
      | some pairType =>
          cases pairType with
          | sigma domain codomain =>
              simp [hpair] at hresult
              cases hresult
              exact .fstExact (ihPair hpair)
          | _ => simp [hpair] at hresult
  | snd pair ihPair =>
      unfold rustInferPrimitive at hresult
      cases hpair : rustInferPrimitive maxLevel context pair with
      | none => simp [hpair] at hresult
      | some pairType =>
          cases pairType with
          | sigma domain codomain =>
              simp [hpair] at hresult
              cases hresult
              exact .sndExact (ihPair hpair)
          | _ => simp [hpair] at hresult
  | empty =>
      simp only [rustInferPrimitive, Option.some.injEq] at hresult
      cases hresult
      exact .emptyType context
  | emptyRec motive proof ihMotive ihProof =>
      unfold rustInferPrimitive at hresult
      cases hmotive : rustInferPrimitive maxLevel context motive with
      | none => simp [hmotive] at hresult
      | some motiveType =>
          cases motiveType with
          | sort level =>
              by_cases hproof : rustInferPrimitive maxLevel context proof == some .empty
              · have hproof' : rustInferPrimitive maxLevel context proof = some .empty :=
                  beq_iff_eq.mp hproof
                simp [hmotive, hproof] at hresult
                cases hresult
                exact .emptyRec (ihMotive hmotive) (ihProof hproof')
              · simp [hmotive, hproof] at hresult
          | _ => simp [hmotive] at hresult
  | unit =>
      simp only [rustInferPrimitive, Option.some.injEq] at hresult
      cases hresult
      exact .unitType context
  | star =>
      simp only [rustInferPrimitive, Option.some.injEq] at hresult
      cases hresult
      exact .star context
  | unitRec motive base target ihMotive ihBase ihTarget =>
      unfold rustInferPrimitive at hresult
      cases hmotive : rustInferPrimitive maxLevel context motive with
      | none => simp [hmotive] at hresult
      | some motiveType =>
          cases motiveType with
          | pi name domain codomain =>
              cases domain with
              | unit =>
                  cases codomain with
                  | sort level =>
                      by_cases hbase : rustInferPrimitive maxLevel context base ==
                          some (.app motive .star)
                      · have hbase' : rustInferPrimitive maxLevel context base =
                            some (.app motive .star) := beq_iff_eq.mp hbase
                        by_cases htarget : rustInferPrimitive maxLevel context target == some .unit
                        · have htarget' : rustInferPrimitive maxLevel context target =
                              some .unit := beq_iff_eq.mp htarget
                          simp [hmotive, hbase, htarget] at hresult
                          cases hresult
                          exact .unitRec (ihMotive hmotive) (ihBase hbase') (ihTarget htarget')
                        · simp [hmotive, hbase, htarget] at hresult
                      · simp [hmotive, hbase] at hresult
                  | _ => simp [hmotive] at hresult
              | _ => simp [hmotive] at hresult
          | _ => simp [hmotive] at hresult
  | eq type left right ihType ihLeft ihRight =>
      unfold rustInferPrimitive at hresult
      cases htype : rustInferPrimitive maxLevel context type with
      | none => simp [htype] at hresult
      | some typeSort =>
          cases typeSort with
          | sort level =>
              by_cases hleft : rustInferPrimitive maxLevel context left == some type
              · have hleft' : rustInferPrimitive maxLevel context left = some type :=
                  beq_iff_eq.mp hleft
                by_cases hright : rustInferPrimitive maxLevel context right == some type
                · have hright' : rustInferPrimitive maxLevel context right = some type :=
                    beq_iff_eq.mp hright
                  simp [htype, hleft, hright] at hresult
                  cases hresult
                  exact .eq (ihType htype) (ihLeft hleft') (ihRight hright')
                · simp [htype, hleft, hright] at hresult
              · simp [htype, hleft] at hresult
          | _ => simp [htype] at hresult
  | refl type value ihType ihValue =>
      unfold rustInferPrimitive at hresult
      cases htype : rustInferPrimitive maxLevel context type with
      | none => simp [htype] at hresult
      | some typeSort =>
          cases typeSort with
          | sort level =>
              by_cases hvalue : rustInferPrimitive maxLevel context value == some type
              · have hvalue' : rustInferPrimitive maxLevel context value = some type :=
                  beq_iff_eq.mp hvalue
                simp [htype, hvalue] at hresult
                cases hresult
                exact .refl (ihType htype) (ihValue hvalue')
              · simp [htype, hvalue] at hresult
          | _ => simp [htype] at hresult
  | eqRec type left motive base value equation
      ihType ihLeft ihMotive ihBase ihValue ihEquation =>
      unfold rustInferPrimitive at hresult
      cases htype : rustInferPrimitive maxLevel context type with
      | none => simp [htype] at hresult
      | some typeSort =>
          cases typeSort with
          | sort typeLevel =>
              by_cases hleft : rustInferPrimitive maxLevel context left == some type
              · have hleft' : rustInferPrimitive maxLevel context left = some type :=
                  beq_iff_eq.mp hleft
                cases hmotive : rustInferPrimitive maxLevel context motive with
                | none => simp [htype, hleft, hmotive] at hresult
                | some motiveType =>
                    cases motiveType with
                    | pi xName motiveDomain codomain =>
                        cases codomain with
                        | pi eName proofDomain resultType =>
                            cases resultType with
                            | sort motiveLevel =>
                                by_cases hdomain : motiveDomain == type
                                · have hdomain' : motiveDomain = type := beq_iff_eq.mp hdomain
                                  by_cases hproofDomain : proofDomain ==
                                      .eq (lift type 0 1) (lift left 0 1) (.bound 0)
                                  · have hproofDomain' : proofDomain =
                                        .eq (lift type 0 1) (lift left 0 1) (.bound 0) :=
                                      beq_iff_eq.mp hproofDomain
                                    by_cases hbase : rustInferPrimitive maxLevel context base ==
                                        some (.app (.app motive left) (.refl type left))
                                    · have hbase' : rustInferPrimitive maxLevel context base =
                                          some (.app (.app motive left) (.refl type left)) :=
                                        beq_iff_eq.mp hbase
                                      by_cases hvalue : rustInferPrimitive maxLevel context value ==
                                          some type
                                      · have hvalue' : rustInferPrimitive maxLevel context value =
                                            some type := beq_iff_eq.mp hvalue
                                        by_cases hequation : rustInferPrimitive maxLevel context equation ==
                                            some (.eq type left value)
                                        · have hequation' : rustInferPrimitive maxLevel context equation =
                                              some (.eq type left value) := beq_iff_eq.mp hequation
                                          simp [htype, hleft, hmotive, hdomain, hproofDomain,
                                            hbase, hvalue, hequation] at hresult
                                          cases hresult
                                          have hmotive' : rustInferPrimitive maxLevel context motive =
                                              some (.pi xName type
                                                (.pi eName
                                                  (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
                                                  (.sort motiveLevel))) := by
                                            simpa [hdomain', hproofDomain'] using hmotive
                                          exact .eqRec (ihType htype) (ihLeft hleft')
                                            (ihMotive hmotive') (ihBase hbase')
                                            (ihValue hvalue') (ihEquation hequation')
                                        · simp [htype, hleft, hmotive, hdomain, hproofDomain,
                                            hbase, hvalue, hequation] at hresult
                                      · simp [htype, hleft, hmotive, hdomain, hproofDomain,
                                          hbase, hvalue] at hresult
                                    · simp [htype, hleft, hmotive, hdomain, hproofDomain,
                                        hbase] at hresult
                                  · simp [htype, hleft, hmotive, hdomain, hproofDomain] at hresult
                                · simp [htype, hleft, hmotive, hdomain] at hresult
                            | _ => simp [htype, hleft, hmotive] at hresult
                        | _ => simp [htype, hleft, hmotive] at hresult
                    | _ => simp [htype, hleft, hmotive] at hresult
              · simp [htype, hleft] at hresult
          | _ => simp [htype] at hresult
  | natRec motive base step target ihMotive ihBase ihStep ihTarget =>
      unfold rustInferPrimitive at hresult
      cases hmotive : rustInferPrimitive maxLevel context motive with
      | none => simp [hmotive] at hresult
      | some motiveType =>
          cases motiveType with
          | pi name domain codomain =>
              cases domain with
              | natTy =>
                  cases codomain with
                  | sort level =>
                      by_cases hbase : rustInferPrimitive maxLevel context base ==
                          some (.app motive .zero)
                      · have hbase' : rustInferPrimitive maxLevel context base =
                            some (.app motive .zero) := beq_iff_eq.mp hbase
                        by_cases hstep : rustInferPrimitive maxLevel context step ==
                            some (.pi "n" .natTy
                              (.pi "ih" (.app (lift motive 0 1) (.bound 0))
                                (.app (lift motive 0 2) (.succ (.bound 1)))))
                        · have hstep' : rustInferPrimitive maxLevel context step =
                              some (.pi "n" .natTy
                                (.pi "ih" (.app (lift motive 0 1) (.bound 0))
                                  (.app (lift motive 0 2) (.succ (.bound 1))))) :=
                              beq_iff_eq.mp hstep
                          by_cases htarget : rustInferPrimitive maxLevel context target ==
                              some .natTy
                          · have htarget' : rustInferPrimitive maxLevel context target =
                                some .natTy := beq_iff_eq.mp htarget
                            simp [hmotive, hbase, hstep, htarget] at hresult
                            cases hresult
                            exact .natRec (ihMotive hmotive) (ihBase hbase')
                              (ihStep hstep') (ihTarget htarget')
                          · simp [hmotive, hbase, hstep, htarget] at hresult
                        · simp [hmotive, hbase, hstep] at hresult
                      · simp [hmotive, hbase] at hresult
                  | _ => simp [hmotive] at hresult
              | _ => simp [hmotive] at hresult
          | _ => simp [hmotive] at hresult
  | _ => simp [rustInferPrimitive] at hresult

/-- Successful primitive reference inference yields a declarative typing
derivation after erasure, by composing the result bridge with fragment soundness. -/
theorem rustInferPrimitive_typed {maxLevel : Nat} {context : RustContext}
    {term inferred : RustTerm}
    (hresult : rustInferPrimitive maxLevel context term = some inferred) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase term) (erase inferred) :=
  (rustInferPrimitive_sound hresult).sound

/-- A primitive inference result remains well typed after all validated global
definitions are unfolded into the certified axiom context. This connects the
algorithm-shaped inference evaluator not only to typing under resolved global
indices, but also to the context in which definition bodies have been
instantiated. -/
theorem rustInferPrimitive_typed_afterGlobalInstantiation {maxLevel : Nat}
    {environment : RustEnvironment} {term inferred : RustTerm}
    (hcert : CertifiedGlobalEnvironment environment)
    (hresult : rustInferPrimitive maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 term) = some inferred) :
    MiniKernel.DependentPi.HasTypeSum
      (instantiatedRuntimeContext (resolvedRuntimeContext environment))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment)
        (erase (resolveGlobalNames environment 0 term)))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment) (erase inferred)) := by
  have htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment 0 term)) (erase inferred) := by
    simpa [erase_contextTypes] using rustInferPrimitive_typed hresult
  exact hcert.runtimeContextOK.instantiation_preserves_typing htyping

/-- An application is typed when the inferred function type converts to a Pi
and the inferred argument type converts to its domain. This exposes the
conversion premises used by executable WHNF plus `check`, while keeping the
dependent result substitution explicit. -/
theorem RustInferFragment.application_ofScopedConversions
    {maxLevel : Nat} {context : RustContext}
    {fn arg fnType argType domain codomain : RustTerm}
    (hfn : RustInferFragment maxLevel context fn fnType)
    (harg : RustInferFragment maxLevel context arg argType)
    (hfnShape : MiniKernel.DependentPi.ScopedConv context.length
      (erase fnType) (.pi (erase domain) (erase codomain)))
    (hargDomain : MiniKernel.DependentPi.ScopedConv context.length
      (erase argType) (erase domain)) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (.app (erase fn) (erase arg))
      (MiniKernel.substTop (erase arg) (erase codomain)) := by
  have hfnTyped := hfn.sound
  have hargTyped := harg.sound
  have hfnShape' : MiniKernel.DependentPi.ScopedConv (context.map erase).length
      (erase fnType) (.pi (erase domain) (erase codomain)) := by
    simpa using hfnShape
  have hargDomain' : MiniKernel.DependentPi.ScopedConv (context.map erase).length
      (erase argType) (erase domain) := by
    simpa using hargDomain
  have hfnPi := MiniKernel.DependentPi.HasTypeSum.convert hfnTyped hfnShape'
  have hargDomainTyped := MiniKernel.DependentPi.HasTypeSum.convert hargTyped hargDomain'
  exact MiniKernel.DependentPi.HasTypeSum.app hfnPi hargDomainTyped

/-- Exact root Sum formation reference case. The primitive fragment remains
focused on the base language; this helper composes two successful core sort
inferences with the executable Sum universe rule. -/
def rustInferPrimitiveSum (maxLevel : Nat) (context : RustContext)
    (left right : RustTerm) : Option RustTerm :=
  match rustInferPrimitive maxLevel context left with
  | some (.sort leftLevel) =>
      match rustInferPrimitive maxLevel context right with
      | some (.sort rightLevel) => some (.sort (max leftLevel rightLevel))
      | _ => none
  | _ => none

example : rustInferPrimitiveSum 8 [] .unit .empty = some (.sort 1) := rfl
example : rustInferPrimitiveSum 8 [] .natTy .natTy = some (.sort 1) := rfl

/-- Exact syntactic Sum annotation and payload case for the left injection. -/
def rustInferPrimitiveInl (maxLevel : Nat) (context : RustContext)
    (left right value : RustTerm) : Option RustTerm :=
  match rustInferPrimitive maxLevel context left with
  | some (.sort _) =>
      match rustInferPrimitive maxLevel context right with
      | some (.sort _) =>
          if rustInferPrimitive maxLevel context value == some left then
            some (.sum left right)
          else none
      | _ => none
  | _ => none

/-- Exact syntactic Sum annotation and payload case for the right injection. -/
def rustInferPrimitiveInr (maxLevel : Nat) (context : RustContext)
    (left right value : RustTerm) : Option RustTerm :=
  match rustInferPrimitive maxLevel context left with
  | some (.sort _) =>
      match rustInferPrimitive maxLevel context right with
      | some (.sort _) =>
          if rustInferPrimitive maxLevel context value == some right then
            some (.sum left right)
          else none
      | _ => none
  | _ => none

/-- Exact-shape SumRec inference. This models the algorithm's dependent branch
types and exact checks; motive/domain WHNF and conversion-driven cases remain
outside this reference slice. -/
def rustInferPrimitiveSumRec (maxLevel : Nat) (context : RustContext)
    (left right motive leftCase rightCase target : RustTerm) : Option RustTerm :=
  match rustInferPrimitive maxLevel context motive with
  | some (.pi _ (.sum motiveLeft motiveRight) (.sort _)) =>
      if motiveLeft == left && motiveRight == right then
        match rustInferPrimitive maxLevel context left with
        | some (.sort _) =>
            match rustInferPrimitive maxLevel context right with
            | some (.sort _) =>
                let leftCaseType := .pi "a" left
                  (.app (lift motive 0 1)
                    (.inl (lift (.sum left right) 0 1) (.bound 0)))
                let rightCaseType := .pi "b" right
                  (.app (lift motive 0 1)
                    (.inr (lift (.sum left right) 0 1) (.bound 0)))
                if rustInferPrimitive maxLevel context leftCase == some leftCaseType then
                  if rustInferPrimitive maxLevel context rightCase == some rightCaseType then
                    if rustInferPrimitive maxLevel context target == some (.sum left right) then
                      some (.app motive target)
                    else none
                  else none
                else none
            | _ => none
        | _ => none
      else none
  | _ => none

example : rustInferPrimitiveInl 8 [] .unit .empty .star =
    some (.sum .unit .empty) := by decide
example : rustInferPrimitiveInr 8 [] .unit .natTy .zero =
    some (.sum .unit .natTy) := by decide
example : rustInferPrimitiveInl 8 [] .unit .empty .zero = none := by decide

example :
    let sumTy := RustTerm.sum .natTy .empty
    let motiveType := RustTerm.pi "s" sumTy (.sort 1)
    let leftCaseType := RustTerm.pi "a" .natTy
      (.app (.bound 1) (.inl (lift sumTy 0 1) (.bound 0)))
    let rightCaseType := RustTerm.pi "b" .empty
      (.app (.bound 2) (.inr (lift sumTy 0 1) (.bound 0)))
    let context := [sumTy, rightCaseType, leftCaseType, motiveType]
    rustInferPrimitiveSumRec 8 context .natTy .empty
      (.bound 3) (.bound 2) (.bound 1) (.bound 0) =
      some (.app (.bound 3) (.bound 0)) := by
  decide

/-- Exact-annotation let inference, modeled at Rust's root-zeta result type.
The value's inferred type must equal the annotation syntactically; conversion
and WHNF cases are handled by the separate `RustLetInfer` relation. -/
def rustInferPrimitiveLet (maxLevel : Nat) (context : RustContext)
    (name : String) (type value body : RustTerm) : Option RustTerm :=
  match rustInferPrimitive maxLevel context type with
  | some (.sort _) =>
      if rustInferPrimitive maxLevel context value == some type then
        match rustInferPrimitive maxLevel (type :: context) body with
        | some bodyType => some (substTop value bodyType)
        | none => none
      else none
  | _ => none

example : rustInferPrimitiveLet 8 [] "n" .natTy (.natLit 5) (.bound 0) =
    some .natTy := by
  decide

example : rustInferPrimitiveLet 8 [] "n" .natTy .natTy (.bound 0) = none := by
  decide

/-- Exact-shape application case for the primitive reference model. It only
accepts a function whose modeled type is syntactically Pi and an argument
whose modeled type is syntactically the Pi domain. -/
def rustInferPrimitiveApplication (maxLevel : Nat) (context : RustContext)
    (fn arg : RustTerm) : Option RustTerm :=
  match rustInferPrimitive maxLevel context fn with
  | some (.pi _ domain codomain) =>
      match rustInferPrimitive maxLevel context arg with
      | some argType =>
          if argType == domain then some (substTop arg codomain) else none
      | none => none
  | _ => none

example : rustInferPrimitiveApplication 8 []
    (.lam "x" .natTy (.bound 0)) (.natLit 5) = some .natTy := rfl

example : rustInferPrimitiveApplication 8 []
    (.lam "x" .natTy (.bound 0)) .natTy = none := rfl

/-- Successful exact-shape reference application produces a typed dependent
application. This theorem deliberately leaves WHNF and definitional equality
to the separate modeled-conversion bridge. -/
theorem rustInferPrimitiveApplication_typed {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {fn arg inferred : RustTerm}
    (hresult : rustInferPrimitiveApplication maxLevel context fn arg =
      some inferred) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase (.app fn arg)) (erase inferred) := by
  unfold rustInferPrimitiveApplication at hresult
  cases hfnResult : rustInferPrimitive maxLevel context fn with
  | none => simp [hfnResult] at hresult
  | some fnType =>
      cases fnType with
      | pi name domain codomain =>
          cases hargResult : rustInferPrimitive maxLevel context arg with
          | none => simp [hfnResult, hargResult] at hresult
          | some argType =>
              by_cases hdomain : argType == domain
              · have hdomainEq : argType = domain := beq_iff_eq.mp hdomain
                simp [hfnResult, hargResult, hdomain] at hresult
                cases hresult
                have hfnFragment := rustInferPrimitive_sound hfnResult
                have hargFragment := rustInferPrimitive_sound hargResult
                have hfnTyped := hfnFragment.sound
                have hargTyped := hargFragment.sound
                have hfnScope :=
                  (MiniKernel.DependentPi.HasTypeSum.scoped hfnTyped
                    hcontext.scoped).2
                have hpiScope : MiniKernel.Scoped (context.map erase).length
                    (.pi (erase domain) (erase codomain)) := by
                  simpa [erase] using hfnScope
                have hfnConv : MiniKernel.DependentPi.ScopedConv
                    (context.map erase).length
                    (erase (.pi name domain codomain))
                    (.pi (erase domain) (erase codomain)) := by
                  exact ⟨.refl _, by simpa [erase] using hpiScope, hpiScope⟩
                have hdomainScope : MiniKernel.Scoped (context.map erase).length
                    (erase domain) := hpiScope.1
                have hargScope :=
                  (MiniKernel.DependentPi.HasTypeSum.scoped hargTyped
                    hcontext.scoped).2
                have hargConv : MiniKernel.DependentPi.ScopedConv
                    (context.map erase).length (erase argType) (erase domain) := by
                  subst argType
                  exact ⟨.refl _, hargScope, hdomainScope⟩
                have hfnAsPi :=
                  MiniKernel.DependentPi.HasTypeSum.convert hfnTyped hfnConv
                have hargAsDomain :=
                  MiniKernel.DependentPi.HasTypeSum.convert hargTyped hargConv
                rw [erase_substTop]
                change MiniKernel.DependentPi.HasTypeSum (context.map erase)
                  (.app (erase fn) (erase arg))
                  (MiniKernel.substTop (erase arg) (erase codomain))
                exact erased_application_rule_sum context fn arg domain codomain
                  hfnAsPi hargAsDomain
              · simp [hfnResult, hargResult, hdomain] at hresult
      | _ => simp [hfnResult] at hresult

/-- For a top-level executable-shaped let inference, the inferred result type
is valid for the source after its WHNF zeta step. This is the precise bridge
available while the declarative judgment still excludes raw let subjects. -/
theorem RustInferFragment.let_root_sound {maxLevel : Nat}
    {context : RustContext} (hcontext :
      MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {name : String} {type value body inferred : RustTerm} {level : Nat}
    (htype : RustInferFragment maxLevel context type (.sort level))
    (hvalue : RustInferFragment maxLevel context value type)
    (hbody : RustInferFragment maxLevel (type :: context) body inferred) :
    ∃ reduced,
      MiniKernel.DependentPi.WhnfRootStep
        (erase (.letE name type value body)) reduced ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase) reduced
        (erase (substTop value inferred)) := by
  have htypeTyping := htype.sound
  have htypeScoped := (MiniKernel.DependentPi.HasTypeSum.scoped
    htypeTyping (MiniKernel.DependentPi.ContextOKSum.scoped hcontext)).1
  have hbodyTyping : MiniKernel.DependentPi.HasTypeSum
      (erase type :: context.map erase) (erase body) (erase inferred) := by
    simpa using hbody.sound
  have hvalueTyping : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (MiniKernel.liftBy 0 0 (erase value))
      (MiniKernel.liftBy 0 0 (erase type)) := by
    simpa only [MiniKernel.liftBy_zero] using hvalue.sound
  have hbodySubstituted :=
    MiniKernel.DependentPi.ContextSubstitution.subst_preserves_typing_sum
      (MiniKernel.DependentPi.ContextSubstitution.remove (context.map erase))
      hcontext htypeScoped hvalueTyping hbodyTyping
  have hstep : MiniKernel.DependentPi.WhnfRootStep
      (erase (.letE name type value body))
      (MiniKernel.substTop (erase value) (erase body)) := by
    simpa [erase] using MiniKernel.DependentPi.WhnfRootStep.letE
      (erase type) (erase value) (erase body)
  refine ⟨MiniKernel.substTop (erase value) (erase body), hstep, ?_⟩
  simpa [MiniKernel.substTop, erase_substTop] using hbodySubstituted

/-- The current inference fragment also lands in the conversion-closed core
judgment. This stronger view supports substitution-based algorithm branches
such as let, whose executable inference result is the contracted body's type. -/
theorem RustInferFragment.soundConv {maxLevel : Nat} {context : RustContext}
    {term inferred : RustTerm}
    (hinfer : RustInferFragment maxLevel context term inferred) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase term) (erase inferred) := by
  cases hinfer with
  | sort hsuccess =>
      rename_i level next
      have hnext : next = level + 1 := by
        rw [checkedUniverseSucc_spec] at hsuccess
        split at hsuccess
        · injection hsuccess with h
          omega
        · contradiction
      subst next
      exact .exact (.sort (context.map erase) level)
  | bound index hlookup =>
      have herased := erase_lookupType context index
      rw [hlookup] at herased
      exact MiniKernel.DependentPi.HasTypeConv.exact
        (MiniKernel.DependentPi.HasType.var (by simpa using herased.symm))
  | natType => exact .exact (.natTy (context.map erase))
  | zero => exact .exact (.zero (context.map erase))
  | literal _ value => exact .exact (.natLit (context.map erase) value)
  | emptyType => exact .exact (.empty (context.map erase))
  | unitType => exact .exact (.unit (context.map erase))
  | star => exact .exact (.star (context.map erase))
  | successor hnumber => exact .succ hnumber.soundConv
  | pi hdomain hcodomain => exact .pi hdomain.soundConv hcodomain.soundConv
  | lam hdomain hbody => exact .lam hdomain.soundConv hbody.soundConv
  | appExact hfn harg =>
      simpa only [erase, erase_substTop] using
        MiniKernel.DependentPi.HasTypeConv.app hfn.soundConv harg.soundConv
  | sigma hdomain hcodomain => exact .sigma hdomain.soundConv hcodomain.soundConv
  | pair hdomain hcodomain hfirst hsecond =>
      rename_i domain codomain first second i j
      have hsecond' : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase second) (MiniKernel.substTop (erase first) (erase codomain)) := by
        simpa only [erase_substTop] using hsecond.soundConv
      exact MiniKernel.DependentPi.HasTypeConv.pair
        hdomain.soundConv hcodomain.soundConv hfirst.soundConv hsecond' 
  | pairTyped hannotation hfirst hsecond =>
      rename_i domain codomain first second level
      obtain ⟨i, j, hdomain, hcodomain, _⟩ :=
        MiniKernel.DependentPi.HasTypeConv.invert_sigma_general
          hannotation.soundConv rfl
      have hsecond' : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase second) (MiniKernel.substTop (erase first) (erase codomain)) := by
        simpa only [erase_substTop] using hsecond.soundConv
      exact MiniKernel.DependentPi.HasTypeConv.pair
        hdomain hcodomain hfirst.soundConv hsecond'
  | fst hpair hshape =>
      rename_i pair pairType codomain
      have hpairType : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase pair) (.sigma (erase inferred) (erase codomain)) :=
        .convert hpair.soundConv (by simpa using hshape)
      exact MiniKernel.DependentPi.HasTypeConv.fst hpairType
  | snd hpair hshape =>
      rename_i pair pairType domain codomain
      have hpairType : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase pair) (.sigma (erase domain) (erase codomain)) :=
        .convert hpair.soundConv (by simpa using hshape)
      simpa only [erase, erase_substTop] using
        (MiniKernel.DependentPi.HasTypeConv.snd hpairType)
  | fstExact hpair =>
      exact MiniKernel.DependentPi.HasTypeConv.fst hpair.soundConv
  | sndExact hpair =>
      simpa only [erase, erase_substTop] using
        (MiniKernel.DependentPi.HasTypeConv.snd hpair.soundConv)
  | natRec hmotive hbase hstep htarget =>
      rename_i motive base step target level motiveName
      have hstep' : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase step) (.pi .natTy
            (.pi (.app (MiniKernel.liftBy 1 0 (erase motive)) (.var 0))
              (.app (MiniKernel.liftBy 2 0 (erase motive)) (.succ (.var 1))))) := by
        simpa [erase, erase_lift] using hstep.soundConv
      exact MiniKernel.DependentPi.HasTypeConv.natRec
        (by simpa [erase] using hmotive.soundConv)
        (by simpa [erase] using hbase.soundConv) hstep'
        (by simpa [erase] using htarget.soundConv)
  | emptyRec hmotive hproof =>
      exact MiniKernel.DependentPi.HasTypeConv.emptyRec
        hmotive.soundConv hproof.soundConv
  | unitRec hmotive hbase htarget =>
      exact MiniKernel.DependentPi.HasTypeConv.unitRec
        hmotive.soundConv hbase.soundConv htarget.soundConv
  | eq htype hleft hright =>
      exact MiniKernel.DependentPi.HasTypeConv.eq
        htype.soundConv hleft.soundConv hright.soundConv
  | refl htype hvalue =>
      exact MiniKernel.DependentPi.HasTypeConv.refl
        htype.soundConv hvalue.soundConv
  | eqRec htype hleft hmotive hbase hvalue hequation =>
      rename_i type left motive base value equation typeLevel motiveLevel xName eName
      have hmotive' : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase motive) (.pi (erase type)
            (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
              (MiniKernel.liftBy 1 0 (erase left)) (.var 0))
              (.sort motiveLevel))) := by
        simpa [erase, erase_lift] using hmotive.soundConv
      exact MiniKernel.DependentPi.HasTypeConv.eqRec
        (by simpa [erase] using htype.soundConv)
        (by simpa [erase] using hleft.soundConv) hmotive'
        (by simpa [erase] using hbase.soundConv)
        (by simpa [erase] using hvalue.soundConv)
        (by simpa [erase] using hequation.soundConv)

/-- The Sum-extended inference slice reuses the established core fragment and
adds recursive formation, introduction, elimination, and function/pair
results in the stronger `HasTypeSum` judgment. -/
inductive RustSumInferFragment (maxLevel : Nat) :
    RustContext → RustTerm → RustTerm → Prop where
  | core {context : RustContext} {term inferred : RustTerm} :
      RustInferFragment maxLevel context term inferred →
      RustSumInferFragment maxLevel context term inferred
  | lam {context : RustContext} {name : String} {domain body inferred : RustTerm}
      {level : Nat} :
      RustSumInferFragment maxLevel context domain (.sort level) →
      RustSumInferFragment maxLevel (domain :: context) body inferred →
      RustSumInferFragment maxLevel context (.lam name domain body)
        (.pi name domain inferred)
  | app {context : RustContext} {fn arg domain codomain : RustTerm} {name : String} :
      RustSumInferFragment maxLevel context fn (.pi name domain codomain) →
      RustSumInferFragment maxLevel context arg domain →
      RustSumInferFragment maxLevel context (.app fn arg) (substTop arg codomain)
  | pair {context : RustContext} {domain codomain first second : RustTerm}
      {i j : Nat} :
      RustSumInferFragment maxLevel context domain (.sort i) →
      RustSumInferFragment maxLevel (domain :: context) codomain (.sort j) →
      RustSumInferFragment maxLevel context first domain →
      RustSumInferFragment maxLevel context second (substTop first codomain) →
      RustSumInferFragment maxLevel context (.pair (.sigma domain codomain) first second)
        (.sigma domain codomain)
  | fst {context : RustContext} {pair domain codomain : RustTerm} :
      RustSumInferFragment maxLevel context pair (.sigma domain codomain) →
      RustSumInferFragment maxLevel context (.fst pair) domain
  | snd {context : RustContext} {pair domain codomain : RustTerm} :
      RustSumInferFragment maxLevel context pair (.sigma domain codomain) →
      RustSumInferFragment maxLevel context (.snd pair)
        (substTop (.fst pair) codomain)
  | unitRec {context : RustContext} {motive base target : RustTerm}
      {name : String} {level : Nat} :
      RustSumInferFragment maxLevel context motive (.pi name .unit (.sort level)) →
      RustSumInferFragment maxLevel context base (.app motive .star) →
      RustSumInferFragment maxLevel context target .unit →
      RustSumInferFragment maxLevel context (.unitRec motive base target)
        (.app motive target)
  | natRec {context : RustContext} {motive base step target : RustTerm}
      {name : String} {level : Nat} :
      RustSumInferFragment maxLevel context motive (.pi name .natTy (.sort level)) →
      RustSumInferFragment maxLevel context base (.app motive .zero) →
      RustSumInferFragment maxLevel context step
        (.pi "n" .natTy
          (.pi "ih" (.app (lift motive 0 1) (.bound 0))
            (.app (lift motive 0 2) (.succ (.bound 1))))) →
      RustSumInferFragment maxLevel context target .natTy →
      RustSumInferFragment maxLevel context (.natRec motive base step target)
        (.app motive target)
  | natRecConverted {context : RustContext}
      {motive base step target motiveType baseType stepType targetType : RustTerm}
      {name : String} {level : Nat} :
      RustSumInferFragment maxLevel context motive motiveType →
      MiniKernel.DependentPi.ScopedConv context.length (erase motiveType)
        (.pi .natTy (.sort level)) →
      RustSumInferFragment maxLevel context base baseType →
      MiniKernel.DependentPi.ScopedConv context.length (erase baseType)
        (erase (.app motive .zero)) →
      RustSumInferFragment maxLevel context step stepType →
      MiniKernel.DependentPi.ScopedConv context.length (erase stepType)
        (erase (.pi "n" .natTy
          (.pi "ih" (.app (lift motive 0 1) (.bound 0))
            (.app (lift motive 0 2) (.succ (.bound 1)))))) →
      RustSumInferFragment maxLevel context target targetType →
      MiniKernel.DependentPi.ScopedConv context.length (erase targetType) .natTy →
      RustSumInferFragment maxLevel context (.natRec motive base step target)
        (.app motive target)
  | pi {context : RustContext} {name : String} {domain codomain : RustTerm}
      {i j : Nat} :
      RustSumInferFragment maxLevel context domain (.sort i) →
      RustSumInferFragment maxLevel (domain :: context) codomain (.sort j) →
      RustSumInferFragment maxLevel context (.pi name domain codomain)
        (.sort (MiniKernel.DependentPi.piLevel i j))
  | sigma {context : RustContext} {domain codomain : RustTerm} {i j : Nat} :
      RustSumInferFragment maxLevel context domain (.sort i) →
      RustSumInferFragment maxLevel (domain :: context) codomain (.sort j) →
      RustSumInferFragment maxLevel context (.sigma domain codomain)
        (.sort (MiniKernel.DependentPi.sigmaLevel i j))
  | sum {context : RustContext} {left right : RustTerm} {i j : Nat} :
      RustSumInferFragment maxLevel context left (.sort i) →
      RustSumInferFragment maxLevel context right (.sort j) →
      RustSumInferFragment maxLevel context (.sum left right)
        (.sort (max i j))
  | inl {context : RustContext} {left right value : RustTerm} {i j : Nat} :
      RustSumInferFragment maxLevel context left (.sort i) →
      RustSumInferFragment maxLevel context right (.sort j) →
      RustSumInferFragment maxLevel context value left →
      RustSumInferFragment maxLevel context (.inl (.sum left right) value)
        (.sum left right)
  | inr {context : RustContext} {left right value : RustTerm} {i j : Nat} :
      RustSumInferFragment maxLevel context left (.sort i) →
      RustSumInferFragment maxLevel context right (.sort j) →
      RustSumInferFragment maxLevel context value right →
      RustSumInferFragment maxLevel context (.inr (.sum left right) value)
        (.sum left right)
  | sumRec {context : RustContext}
      {left right motive leftCase rightCase target motiveType : RustTerm}
      {leftLevel rightLevel motiveLevel : Nat} :
      RustSumInferFragment maxLevel context left (.sort leftLevel) →
      RustSumInferFragment maxLevel context right (.sort rightLevel) →
      RustSumInferFragment maxLevel context motive motiveType →
      MiniKernel.DependentPi.ScopedConv context.length (erase motiveType)
        (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)) →
      RustSumInferFragment maxLevel context leftCase
        (.pi "a" left (.app (lift motive 0 1)
          (.inl (lift (.sum left right) 0 1) (.bound 0)))) →
      RustSumInferFragment maxLevel context rightCase
        (.pi "b" right (.app (lift motive 0 1)
          (.inr (lift (.sum left right) 0 1) (.bound 0)))) →
      RustSumInferFragment maxLevel context target (.sum left right) →
      RustSumInferFragment maxLevel context (.sumRec motive leftCase rightCase target)
        (.app motive target)

theorem RustSumInferFragment.sound {maxLevel : Nat} {context : RustContext}
    {term inferred : RustTerm}
    (hinfer : RustSumInferFragment maxLevel context term inferred) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase term) (erase inferred) := by
  induction hinfer with
  | core hcore => exact hcore.sound
  | lam hdomain hbody ihdomain ihbody => exact .lam ihdomain ihbody
  | app hfn harg ihfn iharg =>
      simpa only [erase, erase_substTop] using
        (MiniKernel.DependentPi.HasTypeSum.app ihfn iharg)
  | pair hdomain hcodomain hfirst hsecond ihdomain ihcodomain ihfirst ihsecond =>
      refine MiniKernel.DependentPi.HasTypeSum.pair ihdomain ihcodomain ihfirst ?_
      simpa only [erase, erase_substTop] using ihsecond
  | fst hpair ihpair => exact MiniKernel.DependentPi.HasTypeSum.fst ihpair
  | snd hpair ihpair =>
      simpa only [erase, erase_substTop] using
        (MiniKernel.DependentPi.HasTypeSum.snd ihpair)
  | unitRec hmotive hbase htarget ihmotive ihbase ihtarget =>
      exact MiniKernel.DependentPi.HasTypeSum.unitRec ihmotive ihbase ihtarget
  | natRec hmotive hbase hstep htarget ihmotive ihbase ihstep ihtarget =>
      rename_i context motive base step target motiveName motiveLevel
      have hmotive' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase motive) (.pi .natTy (.sort motiveLevel)) := by
        simpa [erase] using ihmotive
      have hstep' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase step)
          (.pi .natTy (.pi (.app (MiniKernel.liftBy 1 0 (erase motive)) (.var 0))
            (.app (MiniKernel.liftBy 2 0 (erase motive)) (.succ (.var 1))))) := by
        simpa [erase, erase_lift] using ihstep
      exact MiniKernel.DependentPi.HasTypeSum.natRec hmotive' ihbase hstep' ihtarget
  | natRecConverted hmotive hmotiveConv hbase hbaseConv hstep hstepConv
      htarget htargetConv ihmotive ihbase ihstep ihtarget =>
      rename_i context motive base step target motiveType baseType stepType targetType
        motiveName motiveLevel
      have hmotive' := MiniKernel.DependentPi.HasTypeSum.convert ihmotive
        (by simpa using hmotiveConv)
      have hbase' := MiniKernel.DependentPi.HasTypeSum.convert ihbase
        (by simpa using hbaseConv)
      have hstep' := MiniKernel.DependentPi.HasTypeSum.convert ihstep
        (by simpa [erase, erase_lift] using hstepConv)
      have htarget' := MiniKernel.DependentPi.HasTypeSum.convert ihtarget
        (by simpa using htargetConv)
      exact MiniKernel.DependentPi.HasTypeSum.natRec hmotive' hbase' hstep' htarget'
  | pi hdomain hcodomain ihdomain ihcodomain => exact .pi ihdomain ihcodomain
  | sigma hdomain hcodomain ihdomain ihcodomain => exact .sigma ihdomain ihcodomain
  | sum hleft hright ihleft ihright => exact .sum ihleft ihright
  | inl hleft hright hvalue ihleft ihright ihvalue => exact .inl ihleft ihright ihvalue
  | inr hleft hright hvalue ihleft ihright ihvalue => exact .inr ihleft ihright ihvalue
  | sumRec hleft hright hmotive hmotiveShape hleftCase hrightCase htarget
      ihleft ihright ihmotive ihleftCase ihrightCase ihtarget =>
      rename_i left right motive leftCase rightCase target motiveType
        leftLevel rightLevel motiveLevel
      have hmotive' := MiniKernel.DependentPi.HasTypeSum.convert ihmotive
        (by simpa using hmotiveShape)
      have hleftCase' := by simpa [erase, erase_lift] using ihleftCase
      have hrightCase' := by simpa [erase, erase_lift] using ihrightCase
      exact erased_sumRec_rule _ left right motive leftCase rightCase target
        leftLevel rightLevel motiveLevel ihleft ihright hmotive'
        hleftCase' hrightCase' ihtarget

/-- The exact root Sum reference case is sound for the executable rule's max
universe result. -/
theorem rustInferPrimitiveSum_sound {maxLevel : Nat} {context : RustContext}
    {left right : RustTerm} {inferred : RustTerm}
    (hresult : rustInferPrimitiveSum maxLevel context left right = some inferred) :
    RustSumInferFragment maxLevel context (.sum left right) inferred := by
  unfold rustInferPrimitiveSum at hresult
  cases hleft : rustInferPrimitive maxLevel context left with
  | none => simp [hleft] at hresult
  | some leftType =>
      cases leftType with
      | sort leftLevel =>
          cases hright : rustInferPrimitive maxLevel context right with
          | none => simp [hleft, hright] at hresult
          | some rightType =>
              cases rightType with
              | sort rightLevel =>
                  simp [hleft, hright] at hresult
                  cases hresult
                  exact .sum (.core (rustInferPrimitive_sound hleft))
                    (.core (rustInferPrimitive_sound hright))
              | _ => simp [hleft, hright] at hresult
      | _ => simp [hleft] at hresult

/-- Exact left injection reference results are typed by the audited Sum rule. -/
theorem rustInferPrimitiveInl_sound {maxLevel : Nat} {context : RustContext}
    {left right value inferred : RustTerm}
    (hresult : rustInferPrimitiveInl maxLevel context left right value = some inferred) :
    RustSumInferFragment maxLevel context (.inl (.sum left right) value) inferred := by
  unfold rustInferPrimitiveInl at hresult
  cases hleft : rustInferPrimitive maxLevel context left with
  | none => simp [hleft] at hresult
  | some leftType =>
      cases leftType with
      | sort leftLevel =>
          cases hright : rustInferPrimitive maxLevel context right with
          | none => simp [hleft, hright] at hresult
          | some rightType =>
              cases rightType with
              | sort rightLevel =>
                  by_cases hvalue : rustInferPrimitive maxLevel context value == some left
                  · have hvalue' : rustInferPrimitive maxLevel context value = some left :=
                      beq_iff_eq.mp hvalue
                    simp [hleft, hright, hvalue] at hresult
                    cases hresult
                    exact .inl (.core (rustInferPrimitive_sound hleft))
                      (.core (rustInferPrimitive_sound hright))
                      (.core (rustInferPrimitive_sound hvalue'))
                  · simp [hleft, hright, hvalue] at hresult
              | _ => simp [hleft, hright] at hresult
      | _ => simp [hleft] at hresult

/-- Exact right injection reference results are typed by the audited Sum rule. -/
theorem rustInferPrimitiveInr_sound {maxLevel : Nat} {context : RustContext}
    {left right value inferred : RustTerm}
    (hresult : rustInferPrimitiveInr maxLevel context left right value = some inferred) :
    RustSumInferFragment maxLevel context (.inr (.sum left right) value) inferred := by
  unfold rustInferPrimitiveInr at hresult
  cases hleft : rustInferPrimitive maxLevel context left with
  | none => simp [hleft] at hresult
  | some leftType =>
      cases leftType with
      | sort leftLevel =>
          cases hright : rustInferPrimitive maxLevel context right with
          | none => simp [hleft, hright] at hresult
          | some rightType =>
              cases rightType with
              | sort rightLevel =>
                  by_cases hvalue : rustInferPrimitive maxLevel context value == some right
                  · have hvalue' : rustInferPrimitive maxLevel context value = some right :=
                      beq_iff_eq.mp hvalue
                    simp [hleft, hright, hvalue] at hresult
                    cases hresult
                    exact .inr (.core (rustInferPrimitive_sound hleft))
                      (.core (rustInferPrimitive_sound hright))
                      (.core (rustInferPrimitive_sound hvalue'))
                  · simp [hleft, hright, hvalue] at hresult
              | _ => simp [hleft, hright] at hresult
      | _ => simp [hleft] at hresult

/-- Exact SumRec premises produce the inferred application type and a
machine-checked typing derivation. The context well-formedness assumption is
needed only to certify the reflexive scoped conversion for the motive shape. -/
theorem rustInferPrimitiveSumRec_sound {maxLevel : Nat} {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {left right motive leftCase rightCase target : RustTerm}
    {motiveName : String} {motiveLevel leftLevel rightLevel : Nat}
    (hmotive : rustInferPrimitive maxLevel context motive =
      some (.pi motiveName (.sum left right) (.sort motiveLevel)))
    (hleft : rustInferPrimitive maxLevel context left = some (.sort leftLevel))
    (hright : rustInferPrimitive maxLevel context right = some (.sort rightLevel))
    (hleftCase : rustInferPrimitive maxLevel context leftCase = some
      (.pi "a" left (.app (lift motive 0 1)
        (.inl (lift (.sum left right) 0 1) (.bound 0)))))
    (hrightCase : rustInferPrimitive maxLevel context rightCase = some
      (.pi "b" right (.app (lift motive 0 1)
        (.inr (lift (.sum left right) 0 1) (.bound 0)))))
    (htarget : rustInferPrimitive maxLevel context target = some (.sum left right)) :
    rustInferPrimitiveSumRec maxLevel context left right motive leftCase rightCase target =
        some (.app motive target) ∧
      RustSumInferFragment maxLevel context
        (.sumRec motive leftCase rightCase target) (.app motive target) := by
  have hcomputed : rustInferPrimitiveSumRec maxLevel context left right motive
      leftCase rightCase target = some (.app motive target) := by
    simp [rustInferPrimitiveSumRec, hmotive, hleft, hright, hleftCase, hrightCase, htarget]
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (erase (.pi motiveName (.sum left right) (.sort motiveLevel))) :=
    (rustInferPrimitive_sound hmotive).sound
  have hmotiveTypeScoped : MiniKernel.Scoped context.length
      (erase (.pi motiveName (.sum left right) (.sort motiveLevel))) := by
    simpa using (MiniKernel.DependentPi.HasTypeSum.scoped hmotiveTyped
      (MiniKernel.DependentPi.ContextOKSum.scoped hcontext)).2
  have hmotiveShape : MiniKernel.DependentPi.ScopedConv context.length
      (erase (.pi motiveName (.sum left right) (.sort motiveLevel)))
      (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)) := by
    refine ⟨MiniKernel.DependentPi.Conv.refl _, ?_, ?_⟩ <;> simpa [erase] using hmotiveTypeScoped
  refine ⟨hcomputed, .sumRec (.core (rustInferPrimitive_sound hleft))
    (.core (rustInferPrimitive_sound hright)) (.core (rustInferPrimitive_sound hmotive))
    hmotiveShape (.core (rustInferPrimitive_sound hleftCase))
    (.core (rustInferPrimitive_sound hrightCase))
    (.core (rustInferPrimitive_sound htarget))⟩

theorem rustInferPrimitiveSumRec_success_premises {maxLevel : Nat}
    {context : RustContext} {left right motive leftCase rightCase target inferred : RustTerm}
    (hresult : rustInferPrimitiveSumRec maxLevel context left right motive
      leftCase rightCase target = some inferred) :
    ∃ motiveName motiveLevel leftLevel rightLevel,
      rustInferPrimitive maxLevel context motive =
        some (.pi motiveName (.sum left right) (.sort motiveLevel)) ∧
      rustInferPrimitive maxLevel context left = some (.sort leftLevel) ∧
      rustInferPrimitive maxLevel context right = some (.sort rightLevel) ∧
      rustInferPrimitive maxLevel context leftCase = some
        (.pi "a" left (.app (lift motive 0 1)
          (.inl (lift (.sum left right) 0 1) (.bound 0)))) ∧
      rustInferPrimitive maxLevel context rightCase = some
        (.pi "b" right (.app (lift motive 0 1)
          (.inr (lift (.sum left right) 0 1) (.bound 0)))) ∧
      rustInferPrimitive maxLevel context target = some (.sum left right) ∧
      inferred = .app motive target := by
  have hnone_elim (hnone : rustInferPrimitiveSumRec maxLevel context left right motive
      leftCase rightCase target = none) : ∀ {P : Prop}, P := by
    rw [hnone] at hresult
    cases hresult
  cases hmotive : rustInferPrimitive maxLevel context motive with
  | none =>
      apply hnone_elim
      simp [rustInferPrimitiveSumRec, hmotive]
  | some motiveType =>
      cases motiveType with
      | pi motiveName motiveDomain motiveCodomain =>
          cases motiveDomain with
          | sum motiveLeft motiveRight =>
              cases motiveCodomain with
              | sort motiveLevel =>
                  by_cases hleftShape : motiveLeft == left
                  · have hleftShape' : motiveLeft = left := beq_iff_eq.mp hleftShape
                    subst motiveLeft
                    by_cases hrightShape : motiveRight == right
                    · have hrightShape' : motiveRight = right := beq_iff_eq.mp hrightShape
                      subst motiveRight
                      cases hleft : rustInferPrimitive maxLevel context left with
                      | none =>
                          apply hnone_elim
                          simp [rustInferPrimitiveSumRec, hmotive, hleft]
                      | some leftType =>
                          cases leftType with
                          | sort leftLevel =>
                              cases hright : rustInferPrimitive maxLevel context right with
                              | none =>
                                  apply hnone_elim
                                  simp [rustInferPrimitiveSumRec, hmotive, hleft, hright]
                              | some rightType =>
                                  cases rightType with
                                  | sort rightLevel =>
                                      let leftCaseType : RustTerm := .pi "a" left
                                        (.app (lift motive 0 1)
                                          (.inl (lift (.sum left right) 0 1) (.bound 0)))
                                      let rightCaseType : RustTerm := .pi "b" right
                                        (.app (lift motive 0 1)
                                          (.inr (lift (.sum left right) 0 1) (.bound 0)))
                                      by_cases hleftCase : rustInferPrimitive maxLevel context leftCase ==
                                          some leftCaseType
                                      · have hleftCase' : rustInferPrimitive maxLevel context leftCase =
                                            some leftCaseType := beq_iff_eq.mp hleftCase
                                        by_cases hrightCase : rustInferPrimitive maxLevel context rightCase ==
                                            some rightCaseType
                                        · have hrightCase' : rustInferPrimitive maxLevel context rightCase =
                                              some rightCaseType := beq_iff_eq.mp hrightCase
                                          by_cases htarget : rustInferPrimitive maxLevel context target ==
                                              some (.sum left right)
                                          · have htarget' : rustInferPrimitive maxLevel context target =
                                                some (.sum left right) := beq_iff_eq.mp htarget
                                            have hcomputed : rustInferPrimitiveSumRec maxLevel context
                                                left right motive leftCase rightCase target =
                                                some (.app motive target) := by
                                              simp [rustInferPrimitiveSumRec, hmotive, hleft, hright,
                                                leftCaseType, rightCaseType, hleftCase',
                                                hrightCase', htarget']
                                            rw [hcomputed] at hresult
                                            cases hresult
                                            exact ⟨motiveName, motiveLevel, leftLevel, rightLevel,
                                              rfl, rfl, rfl, hleftCase', hrightCase',
                                              htarget', rfl⟩
                                          · have htargetFalse :
                                                (rustInferPrimitive maxLevel context target ==
                                                  some (.sum left right)) = false := by
                                              cases hbool : rustInferPrimitive maxLevel context target ==
                                                  some (.sum left right) with
                                              | false => rfl
                                              | true => exact False.elim (htarget hbool)
                                            apply hnone_elim
                                            simp [rustInferPrimitiveSumRec, hmotive, hleft, hright,
                                              leftCaseType, rightCaseType, hleftCase',
                                              hrightCase', htargetFalse]
                                        · have hrightCaseFalse :
                                              (rustInferPrimitive maxLevel context rightCase ==
                                                some rightCaseType) = false := by
                                            cases hbool : rustInferPrimitive maxLevel context rightCase ==
                                                some rightCaseType with
                                            | false => rfl
                                            | true => exact False.elim (hrightCase hbool)
                                          apply hnone_elim
                                          simp [rustInferPrimitiveSumRec, hmotive, hleft, hright,
                                            leftCaseType, rightCaseType, hleftCase', hrightCaseFalse]
                                      · have hleftCaseFalse :
                                            (rustInferPrimitive maxLevel context leftCase ==
                                              some leftCaseType) = false := by
                                          cases hbool : rustInferPrimitive maxLevel context leftCase ==
                                              some leftCaseType with
                                          | false => rfl
                                          | true => exact False.elim (hleftCase hbool)
                                        apply hnone_elim
                                        simp [rustInferPrimitiveSumRec, hmotive, hleft, hright,
                                          leftCaseType, rightCaseType, hleftCaseFalse]
                                  | _ =>
                                      apply hnone_elim
                                      simp [rustInferPrimitiveSumRec, hmotive, hleft, hright]
                          | _ =>
                              apply hnone_elim
                              simp [rustInferPrimitiveSumRec, hmotive, hleft]
                    · apply hnone_elim
                      simp [rustInferPrimitiveSumRec, hmotive, hleftShape, hrightShape]
                  · apply hnone_elim
                    simp [rustInferPrimitiveSumRec, hmotive, hleftShape]
              | _ =>
                  apply hnone_elim
                  simp [rustInferPrimitiveSumRec, hmotive]
          | _ =>
              apply hnone_elim
              simp [rustInferPrimitiveSumRec, hmotive]
      | _ =>
          apply hnone_elim
          simp [rustInferPrimitiveSumRec, hmotive]

/-- Recursive reference slice for Sum formation and exact annotated injections.
Other constructors delegate to the already checked core primitive model. The
slice can nest Sum types and injections inside one another without widening
the conversion-closed base fragment. -/
def rustInferPrimitiveSumTree (maxLevel : Nat) (context : RustContext) :
    RustTerm → Option RustTerm
  | .lam name domain body =>
      match rustInferPrimitiveSumTree maxLevel context domain with
      | some (.sort _) =>
          match rustInferPrimitiveSumTree maxLevel (domain :: context) body with
          | some bodyType => some (.pi name domain bodyType)
          | _ => none
      | _ => none
  | .app fn arg =>
      match rustInferPrimitiveSumTree maxLevel context fn with
      | some (.pi _ domain codomain) =>
          if rustInferPrimitiveSumTree maxLevel context arg == some domain then
            some (substTop arg codomain)
          else none
      | _ => none
  | .pair (.sigma domain codomain) first second =>
      match rustInferPrimitiveSumTree maxLevel context (.sigma domain codomain) with
      | some (.sort _) =>
          if rustInferPrimitiveSumTree maxLevel context first == some domain then
            if rustInferPrimitiveSumTree maxLevel context second ==
                some (substTop first codomain) then
              some (.sigma domain codomain)
            else none
          else none
      | _ => none
  | .fst pair =>
      match rustInferPrimitiveSumTree maxLevel context pair with
      | some (.sigma domain _) => some domain
      | _ => none
  | .snd pair =>
      match rustInferPrimitiveSumTree maxLevel context pair with
      | some (.sigma domain codomain) =>
          some (substTop (.fst pair) codomain)
      | _ => none
  | .unitRec motive base target =>
      match rustInferPrimitiveSumTree maxLevel context motive with
      | some (.pi _ .unit (.sort _)) =>
          if rustInferPrimitiveSumTree maxLevel context base == some (.app motive .star) then
            if rustInferPrimitiveSumTree maxLevel context target == some .unit then
              some (.app motive target)
            else none
          else none
      | _ => none
  | .natRec motive base step target =>
      match rustInferPrimitiveSumTree maxLevel context motive with
      | some (.pi _ .natTy (.sort _)) =>
          let stepType := .pi "n" .natTy
            (.pi "ih" (.app (lift motive 0 1) (.bound 0))
              (.app (lift motive 0 2) (.succ (.bound 1))))
          if rustInferPrimitiveSumTree maxLevel context base == some (.app motive .zero) then
            if rustInferPrimitiveSumTree maxLevel context step == some stepType then
              if rustInferPrimitiveSumTree maxLevel context target == some .natTy then
                some (.app motive target)
              else none
            else none
          else none
      | _ => none
  | .pi name domain codomain =>
      match rustInferPrimitiveSumTree maxLevel context domain with
      | some (.sort domainLevel) =>
          match rustInferPrimitiveSumTree maxLevel (domain :: context) codomain with
          | some (.sort codomainLevel) =>
              some (.sort (MiniKernel.DependentPi.piLevel domainLevel codomainLevel))
          | _ => none
      | _ => none
  | .sigma domain codomain =>
      match rustInferPrimitiveSumTree maxLevel context domain with
      | some (.sort domainLevel) =>
          match rustInferPrimitiveSumTree maxLevel (domain :: context) codomain with
          | some (.sort codomainLevel) =>
              some (.sort (MiniKernel.DependentPi.sigmaLevel domainLevel codomainLevel))
          | _ => none
      | _ => none
  | .sum left right =>
      match rustInferPrimitiveSumTree maxLevel context left with
      | some (.sort leftLevel) =>
          match rustInferPrimitiveSumTree maxLevel context right with
          | some (.sort rightLevel) => some (.sort (max leftLevel rightLevel))
          | _ => none
      | _ => none
  | .inl annotation value =>
      match rustInferPrimitiveSumTree maxLevel context annotation with
      | some (.sort _) =>
          match annotation with
          | .sum left right =>
              if rustInferPrimitiveSumTree maxLevel context value == some left then
                some (.sum left right)
              else none
          | _ => none
      | _ => none
  | .inr annotation value =>
      match rustInferPrimitiveSumTree maxLevel context annotation with
      | some (.sort _) =>
          match annotation with
          | .sum left right =>
              if rustInferPrimitiveSumTree maxLevel context value == some right then
                some (.sum left right)
              else none
          | _ => none
      | _ => none
  | .sumRec motive leftCase rightCase target =>
      match rustInferPrimitive maxLevel context motive with
      | some (.pi _ (.sum left right) (.sort _)) =>
          rustInferPrimitiveSumRec maxLevel context left right motive leftCase rightCase target
      | _ => none
  | term => rustInferPrimitive maxLevel context term

example : rustInferPrimitiveSumTree 8 []
    (.sum (.sum .natTy .empty) (.sum .unit .natTy)) = some (.sort 1) := by decide

example : rustInferPrimitiveSumTree 8 []
    (.inl (.sum (.sum .natTy .empty) .unit)
      (.inl (.sum .natTy .empty) .zero)) =
    some (.sum (.sum .natTy .empty) .unit) := by decide

example : rustInferPrimitiveSumTree 8 []
    (.inr (.sum (.sum .natTy .empty) .unit) .star) =
    some (.sum (.sum .natTy .empty) .unit) := by decide

example : rustInferPrimitiveSumTree 8 []
    (.pi "s" (.sum .natTy .empty) .empty) = some (.sort 0) := by decide

example : rustInferPrimitiveSumTree 8 []
    (.sigma (.sum .natTy .empty) .empty) = some (.sort 1) := by decide

example : rustInferPrimitiveSumTree 8 []
    (.pi "n" .natTy (.sum .unit .empty)) = some (.sort 1) := by decide

example : rustInferPrimitiveSumTree 8 []
    (.sigma .natTy (.sum .unit .empty)) = some (.sort 1) := by decide

example :
    let sumTy := RustTerm.sum .natTy .empty
    rustInferPrimitiveSumTree 8 []
      (.app (.lam "s" sumTy (.bound 0)) (.inl sumTy .zero)) = some sumTy := by
  decide

example :
    let sumTy := RustTerm.sum .unit .empty
    rustInferPrimitiveSumTree 8 []
      (.pair (.sigma .natTy sumTy) (.natLit 2) (.inl sumTy .star)) =
      some (.sigma .natTy sumTy) := by
  decide

example :
    let pairTy := RustTerm.sigma .natTy (.eq .natTy (.bound 0) (.bound 0))
    let pair := RustTerm.pair pairTy (.natLit 2) (.refl .natTy (.natLit 2))
    rustInferPrimitiveSumTree 8 [] (.fst pair) = some .natTy := by
  decide

example :
    let pairTy := RustTerm.sigma .natTy (.eq .natTy (.bound 0) (.bound 0))
    let pair := RustTerm.pair pairTy (.natLit 2) (.refl .natTy (.natLit 2))
    rustInferPrimitiveSumTree 8 [] (.snd pair) =
      some (.eq .natTy (.fst pair) (.fst pair)) := by
  decide

example :
    let motiveType := RustTerm.pi "u" .unit (.sort 1)
    let baseType := RustTerm.app (.bound 0) .star
    let context := [baseType, motiveType]
    rustInferPrimitiveSumTree 8 context
      (.unitRec (.bound 1) (.bound 0) .star) =
      some (.app (.bound 1) .star) := by
  decide

example : rustInferPrimitiveSumTree 8
    [.natTy,
      .pi "n" .natTy
        (.pi "ih" (.app (.bound 2) (.bound 0))
          (.app (.bound 3) (.succ (.bound 1)))),
      .app (.bound 0) .zero,
      .pi "n" .natTy (.sort 1)]
    (.natRec (.bound 3) (.bound 2) (.bound 1) (.bound 0)) =
    some (.app (.bound 3) (.bound 0)) := by
  decide

def dependentEqNatMotive : RustTerm :=
  .lam "n" .natTy (.eq .natTy (.bound 0) (.bound 0))

def dependentEqNatBase : RustTerm := .refl .natTy .zero

def dependentEqNatStep : RustTerm :=
  .lam "n" .natTy
    (.lam "ih" (.eq .natTy (.bound 0) (.bound 0))
      (.refl .natTy (.succ (.bound 1))))

def dependentEqNatRec : RustTerm :=
  .natRec dependentEqNatMotive dependentEqNatBase dependentEqNatStep (.natLit 2)

example : rustInferPrimitiveSumTree 8 [] dependentEqNatMotive =
    some (.pi "n" .natTy (.sort 1)) := by
  decide

example : rustInferPrimitiveSumTree 8 [] dependentEqNatBase =
    some (.eq .natTy .zero .zero) := by
  decide

example : rustInferPrimitiveSumTree 8 [] dependentEqNatStep =
    some (.pi "n" .natTy
      (.pi "ih" (.eq .natTy (.bound 0) (.bound 0))
        (.eq .natTy (.succ (.bound 1)) (.succ (.bound 1))))) := by
  decide

example : rustInferPrimitiveSumTree 8 [] (.natLit 2) = some .natTy := by
  decide


example :
    let sumTy := RustTerm.sum .natTy .empty
    let motiveType := RustTerm.pi "s" sumTy (.sort 1)
    let leftCaseType := RustTerm.pi "a" .natTy
      (.app (.bound 1) (.inl (lift sumTy 0 1) (.bound 0)))
    let rightCaseType := RustTerm.pi "b" .empty
      (.app (.bound 2) (.inr (lift sumTy 0 1) (.bound 0)))
    let context := [sumTy, rightCaseType, leftCaseType, motiveType]
    rustInferPrimitiveSumTree 8 context (.sumRec (.bound 3) (.bound 2) (.bound 1) (.bound 0)) =
      some (.app (.bound 3) (.bound 0)) := by
  decide

/-- Every successful result in the recursive Sum slice constructs matching
Sum-aware inference evidence, then inherits the declarative typing theorem. -/
theorem rustInferPrimitiveSumTree_sound {maxLevel : Nat} {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {term inferred : RustTerm}
    (hresult : rustInferPrimitiveSumTree maxLevel context term = some inferred) :
    RustSumInferFragment maxLevel context term inferred := by
  induction term generalizing context inferred hcontext with
  | lam name domain body ihDomain ihBody =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hdomain : rustInferPrimitiveSumTree maxLevel context domain with
      | none => simp [hdomain] at hresult
      | some domainType =>
          cases domainType with
          | sort domainLevel =>
              cases hbody : rustInferPrimitiveSumTree maxLevel (domain :: context) body with
              | none => simp [hdomain, hbody] at hresult
              | some bodyType =>
                  simp [hdomain, hbody] at hresult
                  cases hresult
                  have hdomainTyping :=
                    (ihDomain (context := context) hcontext hdomain).sound
                  have hcontext' : MiniKernel.DependentPi.ContextOKSum
                      (erase domain :: context.map erase) :=
                    .extend hcontext hdomainTyping
                  exact .lam (ihDomain (context := context) hcontext hdomain)
                    (ihBody (context := domain :: context) hcontext' hbody)
          | _ => simp [hdomain] at hresult
  | app fn arg ihFn ihArg =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hfn : rustInferPrimitiveSumTree maxLevel context fn with
      | none => simp [hfn] at hresult
      | some fnType =>
          cases fnType with
          | pi name domain codomain =>
              by_cases harg : rustInferPrimitiveSumTree maxLevel context arg == some domain
              · have harg' : rustInferPrimitiveSumTree maxLevel context arg = some domain :=
                  beq_iff_eq.mp harg
                simp [hfn, harg] at hresult
                cases hresult
                exact .app (ihFn hcontext hfn) (ihArg hcontext harg')
              · simp [hfn, harg] at hresult
          | _ => simp [hfn] at hresult
  | pair annotation first second ihAnnotation ihFirst ihSecond =>
      cases annotation with
      | sigma domain codomain =>
          unfold rustInferPrimitiveSumTree at hresult
          cases hannotation : rustInferPrimitiveSumTree maxLevel context
              (.sigma domain codomain) with
          | none => simp [hannotation] at hresult
          | some annotationType =>
              cases annotationType with
              | sort level =>
                  by_cases hfirst : rustInferPrimitiveSumTree maxLevel context first ==
                      some domain
                  · have hfirst' : rustInferPrimitiveSumTree maxLevel context first =
                        some domain := beq_iff_eq.mp hfirst
                    by_cases hsecond : rustInferPrimitiveSumTree maxLevel context second ==
                        some (substTop first codomain)
                    · have hsecond' : rustInferPrimitiveSumTree maxLevel context second =
                          some (substTop first codomain) := beq_iff_eq.mp hsecond
                      simp [hannotation, hfirst, hsecond] at hresult
                      cases hresult
                      have hann := ihAnnotation hcontext hannotation
                      cases hann with
                      | sigma hdomain hcodomain =>
                          exact .pair hdomain hcodomain (ihFirst hcontext hfirst')
                            (ihSecond hcontext hsecond')
                      | core hcore =>
                          cases hcore with
                          | sigma hdomain hcodomain =>
                              exact .pair (.core hdomain) (.core hcodomain)
                                (ihFirst hcontext hfirst') (ihSecond hcontext hsecond')
                    · simp [hannotation, hfirst, hsecond] at hresult
                  · simp [hannotation, hfirst] at hresult
              | _ => simp [hannotation] at hresult
      | _ =>
          simp [rustInferPrimitiveSumTree, rustInferPrimitive] at hresult
  | fst pair ihPair =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hpair : rustInferPrimitiveSumTree maxLevel context pair with
      | none => simp [hpair] at hresult
      | some pairType =>
          cases pairType with
          | sigma domain codomain =>
              simp [hpair] at hresult
              cases hresult
              exact .fst (ihPair hcontext hpair)
          | _ => simp [hpair] at hresult
  | snd pair ihPair =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hpair : rustInferPrimitiveSumTree maxLevel context pair with
      | none => simp [hpair] at hresult
      | some pairType =>
          cases pairType with
          | sigma domain codomain =>
              simp [hpair] at hresult
              cases hresult
              exact .snd (ihPair hcontext hpair)
          | _ => simp [hpair] at hresult
  | unitRec motive base target ihMotive ihBase ihTarget =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hmotive : rustInferPrimitiveSumTree maxLevel context motive with
      | none => simp [hmotive] at hresult
      | some motiveType =>
          cases motiveType with
          | pi name domain codomain =>
              cases domain with
              | unit =>
                  cases codomain with
                  | sort level =>
                      by_cases hbase : rustInferPrimitiveSumTree maxLevel context base ==
                          some (.app motive .star)
                      · have hbase' : rustInferPrimitiveSumTree maxLevel context base =
                            some (.app motive .star) := beq_iff_eq.mp hbase
                        by_cases htarget : rustInferPrimitiveSumTree maxLevel context target ==
                            some .unit
                        · have htarget' : rustInferPrimitiveSumTree maxLevel context target =
                              some .unit := beq_iff_eq.mp htarget
                          simp [hmotive, hbase, htarget] at hresult
                          cases hresult
                          exact .unitRec (ihMotive hcontext hmotive)
                            (ihBase hcontext hbase') (ihTarget hcontext htarget')
                        · have htargetFalse :
                              (rustInferPrimitiveSumTree maxLevel context target ==
                                some .unit) = false := by
                            cases hbool : rustInferPrimitiveSumTree maxLevel context target ==
                                some .unit with
                            | false => rfl
                            | true => exact False.elim (htarget hbool)
                          simp [hmotive, hbase, htargetFalse] at hresult
                      · have hbaseFalse :
                            (rustInferPrimitiveSumTree maxLevel context base ==
                              some (.app motive .star)) = false := by
                          cases hbool : rustInferPrimitiveSumTree maxLevel context base ==
                              some (.app motive .star) with
                          | false => rfl
                          | true => exact False.elim (hbase hbool)
                        simp [hmotive, hbaseFalse] at hresult
                      | _ => simp [hmotive] at hresult
              | _ => simp [hmotive] at hresult
          | _ => simp [hmotive] at hresult
  | natRec motive base step target ihMotive ihBase ihStep ihTarget =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hmotive : rustInferPrimitiveSumTree maxLevel context motive with
      | none => simp [hmotive] at hresult
      | some motiveType =>
          cases motiveType with
          | pi motiveName domain codomain =>
              cases domain with
              | natTy =>
                  cases codomain with
                  | sort level =>
                      let stepType : RustTerm := .pi "n" .natTy
                        (.pi "ih" (.app (lift motive 0 1) (.bound 0))
                          (.app (lift motive 0 2) (.succ (.bound 1))))
                      by_cases hbase : rustInferPrimitiveSumTree maxLevel context base ==
                          some (.app motive .zero)
                      · have hbase' : rustInferPrimitiveSumTree maxLevel context base =
                            some (.app motive .zero) := beq_iff_eq.mp hbase
                        by_cases hstep : rustInferPrimitiveSumTree maxLevel context step ==
                            some stepType
                        · have hstep' : rustInferPrimitiveSumTree maxLevel context step =
                              some stepType := beq_iff_eq.mp hstep
                          by_cases htarget : rustInferPrimitiveSumTree maxLevel context target ==
                              some .natTy
                          · have htarget' : rustInferPrimitiveSumTree maxLevel context target =
                                some .natTy := beq_iff_eq.mp htarget
                            simp [hmotive, hbase, hstep, htarget, stepType] at hresult
                            cases hresult
                            exact .natRec (ihMotive hcontext hmotive)
                              (ihBase hcontext hbase') (ihStep hcontext hstep')
                              (ihTarget hcontext htarget')
                          · have htargetFalse :
                                (rustInferPrimitiveSumTree maxLevel context target ==
                                  some .natTy) = false := by
                              cases hbool : rustInferPrimitiveSumTree maxLevel context target ==
                                  some .natTy with
                              | false => rfl
                              | true => exact False.elim (htarget hbool)
                            simp [hmotive, hbase, hstep, htargetFalse, stepType] at hresult
                        · have hstepFalse :
                              (rustInferPrimitiveSumTree maxLevel context step ==
                                some stepType) = false := by
                            cases hbool : rustInferPrimitiveSumTree maxLevel context step ==
                                some stepType with
                            | false => rfl
                            | true => exact False.elim (hstep hbool)
                          simp [hmotive, hbase, hstepFalse, stepType] at hresult
                      · have hbaseFalse :
                            (rustInferPrimitiveSumTree maxLevel context base ==
                              some (.app motive .zero)) = false := by
                          cases hbool : rustInferPrimitiveSumTree maxLevel context base ==
                              some (.app motive .zero) with
                          | false => rfl
                          | true => exact False.elim (hbase hbool)
                        simp [hmotive, hbaseFalse, stepType] at hresult
                  | _ => simp [hmotive] at hresult
              | _ => simp [hmotive] at hresult
          | _ => simp [hmotive] at hresult
  | pi name domain codomain ihDomain ihCodomain =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hdomain : rustInferPrimitiveSumTree maxLevel context domain with
      | none => simp [hdomain] at hresult
      | some domainType =>
          cases domainType with
          | sort domainLevel =>
              cases hcodomain : rustInferPrimitiveSumTree maxLevel (domain :: context) codomain with
              | none => simp [hdomain, hcodomain] at hresult
              | some codomainType =>
                  cases codomainType with
                  | sort codomainLevel =>
                      simp [hdomain, hcodomain] at hresult
                      cases hresult
                      have hdomainTyping :=
                        (ihDomain (context := context) hcontext hdomain).sound
                      have hcontext' : MiniKernel.DependentPi.ContextOKSum
                          (erase domain :: context.map erase) :=
                        .extend hcontext hdomainTyping
                      exact .pi (ihDomain (context := context) hcontext hdomain)
                        (ihCodomain (context := domain :: context) hcontext' hcodomain)
                  | _ => simp [hdomain, hcodomain] at hresult
          | _ => simp [hdomain] at hresult
  | sigma domain codomain ihDomain ihCodomain =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hdomain : rustInferPrimitiveSumTree maxLevel context domain with
      | none => simp [hdomain] at hresult
      | some domainType =>
          cases domainType with
          | sort domainLevel =>
              cases hcodomain : rustInferPrimitiveSumTree maxLevel (domain :: context) codomain with
              | none => simp [hdomain, hcodomain] at hresult
              | some codomainType =>
                  cases codomainType with
                  | sort codomainLevel =>
                      simp [hdomain, hcodomain] at hresult
                      cases hresult
                      have hdomainTyping :=
                        (ihDomain (context := context) hcontext hdomain).sound
                      have hcontext' : MiniKernel.DependentPi.ContextOKSum
                          (erase domain :: context.map erase) :=
                        .extend hcontext hdomainTyping
                      exact .sigma (ihDomain (context := context) hcontext hdomain)
                        (ihCodomain (context := domain :: context) hcontext' hcodomain)
                  | _ => simp [hdomain, hcodomain] at hresult
          | _ => simp [hdomain] at hresult
  | sum left right ihLeft ihRight =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hleft : rustInferPrimitiveSumTree maxLevel context left with
      | none => simp [hleft] at hresult
      | some leftType =>
          cases leftType with
          | sort leftLevel =>
              cases hright : rustInferPrimitiveSumTree maxLevel context right with
              | none => simp [hleft, hright] at hresult
              | some rightType =>
                  cases rightType with
                  | sort rightLevel =>
                      simp [hleft, hright] at hresult
                      cases hresult
                      exact .sum (ihLeft hcontext hleft) (ihRight hcontext hright)
                  | _ => simp [hleft, hright] at hresult
          | _ => simp [hleft] at hresult
  | inl annotation value ihAnnotation ihValue =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hannotation : rustInferPrimitiveSumTree maxLevel context annotation with
      | none => simp [hannotation] at hresult
      | some annotationType =>
          cases annotationType with
          | sort level =>
              cases annotation with
              | sum left right =>
                  by_cases hvalue : rustInferPrimitiveSumTree maxLevel context value == some left
                  · have hvalue' : rustInferPrimitiveSumTree maxLevel context value = some left :=
                      beq_iff_eq.mp hvalue
                    simp [hannotation, hvalue] at hresult
                    cases hresult
                    have hsum := ihAnnotation hcontext hannotation
                    cases hsum with
                    | sum hleft hright => exact .inl hleft hright (ihValue hcontext hvalue')
                    | core hcore => cases hcore
                  · simp [hannotation, hvalue] at hresult
              | _ => rw [hannotation] at hresult; simp at hresult
          | _ => rw [hannotation] at hresult; simp at hresult
  | inr annotation value ihAnnotation ihValue =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hannotation : rustInferPrimitiveSumTree maxLevel context annotation with
      | none => simp [hannotation] at hresult
      | some annotationType =>
          cases annotationType with
          | sort level =>
              cases annotation with
              | sum left right =>
                  by_cases hvalue : rustInferPrimitiveSumTree maxLevel context value == some right
                  · have hvalue' : rustInferPrimitiveSumTree maxLevel context value = some right :=
                      beq_iff_eq.mp hvalue
                    simp [hannotation, hvalue] at hresult
                    cases hresult
                    have hsum := ihAnnotation hcontext hannotation
                    cases hsum with
                    | sum hleft hright => exact .inr hleft hright (ihValue hcontext hvalue')
                    | core hcore => cases hcore
                  · simp [hannotation, hvalue] at hresult
              | _ => rw [hannotation] at hresult; simp at hresult
          | _ => rw [hannotation] at hresult; simp at hresult
  | sumRec motive leftCase rightCase target _ _ _ _ =>
      unfold rustInferPrimitiveSumTree at hresult
      cases hmotive : rustInferPrimitive maxLevel context motive with
      | none => simp [hmotive] at hresult
      | some motiveType =>
          cases motiveType with
          | pi motiveName domain codomain =>
              cases domain with
              | sum left right =>
                  cases codomain with
                  | sort motiveLevel =>
                      simp only [hmotive] at hresult
                      obtain ⟨_motiveName, _motiveLevel, _leftLevel, _rightLevel,
                        hmotiveExact, hleft, hright, hleftCase, hrightCase, htarget,
                        hinferred⟩ :=
                          rustInferPrimitiveSumRec_success_premises hresult
                      cases hinferred
                      exact (rustInferPrimitiveSumRec_sound hcontext hmotiveExact hleft hright
                        hleftCase hrightCase htarget).2
                  | _ => simp [hmotive] at hresult
              | _ => simp [hmotive] at hresult
          | _ => simp [hmotive] at hresult
  | _ =>
      simp [rustInferPrimitiveSumTree] at hresult
      exact .core (rustInferPrimitive_sound hresult)

/-- The recursive Sum model now has a conversion-closed NatRec rule. This
closed dependent equality example uses beta conversion at the base and under
both binders of the step type, then derives declarative Sum typing. -/
theorem dependentEqNatRec_tree_sound :
    RustSumInferFragment 8 [] dependentEqNatRec
      (.app dependentEqNatMotive (.natLit 2)) := by
  have hcontext : MiniKernel.DependentPi.ContextOKSum
      (([] : RustContext).map erase) := by
    simpa using (MiniKernel.DependentPi.ContextOKSum.base
      MiniKernel.DependentPi.ContextOKConv.nil)
  have hmotive := rustInferPrimitiveSumTree_sound hcontext (by decide :
    rustInferPrimitiveSumTree 8 [] dependentEqNatMotive =
      some (.pi "n" .natTy (.sort 1)))
  have hbase := rustInferPrimitiveSumTree_sound hcontext (by decide :
    rustInferPrimitiveSumTree 8 [] dependentEqNatBase =
      some (.eq .natTy .zero .zero))
  have hstep := rustInferPrimitiveSumTree_sound hcontext (by decide :
    rustInferPrimitiveSumTree 8 [] dependentEqNatStep =
      some (.pi "n" .natTy
        (.pi "ih" (.eq .natTy (.bound 0) (.bound 0))
          (.eq .natTy (.succ (.bound 1)) (.succ (.bound 1))))))
  have htarget := rustInferPrimitiveSumTree_sound hcontext (by decide :
    rustInferPrimitiveSumTree 8 [] (.natLit 2) = some .natTy)
  refine @RustSumInferFragment.natRecConverted 8 [] dependentEqNatMotive
    dependentEqNatBase dependentEqNatStep (.natLit 2)
    (.pi "n" .natTy (.sort 1)) (.eq .natTy .zero .zero)
    (.pi "n" .natTy
      (.pi "ih" (.eq .natTy (.bound 0) (.bound 0))
        (.eq .natTy (.succ (.bound 1)) (.succ (.bound 1)))))
    .natTy "n" 1 hmotive ?_ hbase ?_ hstep ?_ htarget ?_
  · refine ⟨Conv.refl _, ?_, ?_⟩
    · simp [erase, MiniKernel.Scoped]
    · simp [erase, MiniKernel.Scoped]

  · refine ⟨Conv.symm (Conv.step (.beta .natTy
        (.eq .natTy (.var 0) (.var 0)) .zero)), ?_, ?_⟩
    · simp [erase, dependentEqNatMotive, MiniKernel.substTop,
        MiniKernel.substAt, MiniKernel.Scoped]
    · simp [erase, dependentEqNatMotive, MiniKernel.substTop,
        MiniKernel.substAt, MiniKernel.Scoped]
  · have hmotiveScoped : MiniKernel.Scoped 0 (erase dependentEqNatMotive) := by
      simp [erase, dependentEqNatMotive, MiniKernel.Scoped]
    have hmotiveLift1 : MiniKernel.Scoped 1
        (MiniKernel.liftBy 1 0 (erase dependentEqNatMotive)) :=
      MiniKernel.liftBy_preserves_scoped 1 0 0 _ hmotiveScoped
    have hmotiveLift2 : MiniKernel.Scoped 2
        (MiniKernel.liftBy 2 0 (erase dependentEqNatMotive)) :=
      MiniKernel.liftBy_preserves_scoped 2 0 0 _ hmotiveScoped
    refine ⟨?_, ?_, ?_⟩
    · change MiniKernel.DependentPi.Conv
        (MiniKernel.Term.pi .natTy
          (MiniKernel.Term.pi (.eq .natTy (.var 0) (.var 0))
            (.eq .natTy (.succ (.var 1)) (.succ (.var 1)))))
        (MiniKernel.Term.pi .natTy
          (MiniKernel.Term.pi (.app (MiniKernel.liftBy 1 0
              (.lam .natTy (.eq .natTy (.var 0) (.var 0)))) (.var 0))
            (.app (MiniKernel.liftBy 2 0
              (.lam .natTy (.eq .natTy (.var 0) (.var 0))))
              (.succ (.var 1)))))
      apply MiniKernel.DependentPi.Conv.pi (MiniKernel.DependentPi.Conv.refl _)
      apply MiniKernel.DependentPi.Conv.pi
      · exact MiniKernel.DependentPi.Conv.symm (MiniKernel.DependentPi.Conv.step (.beta .natTy
          (.eq .natTy (.var 0) (.var 0)) (.var 0)))
      · exact MiniKernel.DependentPi.Conv.symm (MiniKernel.DependentPi.Conv.step (.beta .natTy
          (.eq .natTy (.var 0) (.var 0)) (.succ (.var 1))))
    · simp [erase, dependentEqNatStep, erase_lift, MiniKernel.Scoped]
    · simp [erase, erase_lift, MiniKernel.Scoped, hmotiveLift1, hmotiveLift2]
  · refine ⟨Conv.refl _, ?_, ?_⟩
    · simp [erase, MiniKernel.Scoped]
    · simp [erase, MiniKernel.Scoped]

theorem dependentEqNatRec_tree_typed :
    MiniKernel.DependentPi.HasTypeSum [] (erase dependentEqNatRec)
      (erase (.app dependentEqNatMotive (.natLit 2))) :=
  dependentEqNatRec_tree_sound.sound


theorem rustInferPrimitiveSumTree_typed {maxLevel : Nat} {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {term inferred : RustTerm}
    (hresult : rustInferPrimitiveSumTree maxLevel context term = some inferred) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase term) (erase inferred) :=
  (rustInferPrimitiveSumTree_sound hcontext hresult).sound

/-- Inference over the Sum fragment extended by a recursive chain of root
lets. The result type follows the executable rule: each let substitutes its
value through the inferred body type. -/
inductive RustLetChainInferFragment (maxLevel : Nat) :
    RustContext → RustTerm → RustTerm → Prop where
  | core {context : RustContext} {term inferred : RustTerm} :
      RustSumInferFragment maxLevel context term inferred →
      RustLetChainInferFragment maxLevel context term inferred
  | letE {context : RustContext} {name : String}
      {type value body inferred : RustTerm} {level : Nat} :
      RustSumInferFragment maxLevel context type (.sort level) →
      RustSumInferFragment maxLevel context value type →
      RustLetChainInferFragment maxLevel (type :: context) body inferred →
      RustLetChainInferFragment maxLevel context (.letE name type value body)
        (substTop value inferred)

/-- A root-let chain reduces compatibly to a term with the algorithm's inferred
type. Each recursive body reduction is transported through the enclosing
let-value substitution. -/
theorem RustLetChainInferFragment.sound {maxLevel : Nat}
    {context : RustContext} {term inferred : RustTerm}
    (hinfer : RustLetChainInferFragment maxLevel context term inferred)
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase term) reduced ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase) reduced
        (erase inferred) := by
  induction hinfer with
  | core hcore => exact ⟨erase _, .refl _, hcore.sound⟩
  | @letE context name type value body inferred level htype hvalue hbody ih =>
      have htypeTyping := htype.sound
      have htypeScoped := (MiniKernel.DependentPi.HasTypeSum.scoped
        htypeTyping (MiniKernel.DependentPi.ContextOKSum.scoped hcontext)).1
      have hvalueTyping : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (MiniKernel.liftBy 0 0 (erase value))
          (MiniKernel.liftBy 0 0 (erase type)) := by
        simpa only [MiniKernel.liftBy_zero] using hvalue.sound
      have hbodyContext : MiniKernel.DependentPi.ContextOKSum
          (erase type :: context.map erase) :=
        .extend hcontext htypeTyping
      obtain ⟨reducedBody, hbodySteps, hbodyTyping⟩ := ih hbodyContext
      have hbodyStepsSub :=
        hbodySteps.substAt_source (replacement := erase value) 0
      have hbodyStepsSub' :
          MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
            (MiniKernel.substTop (erase value) (erase body))
            (MiniKernel.substTop (erase value) reducedBody) := by
        simpa [MiniKernel.substTop] using hbodyStepsSub
      have hbodySubstituted :=
        MiniKernel.DependentPi.ContextSubstitution.subst_preserves_typing_sum
          (MiniKernel.DependentPi.ContextSubstitution.remove (context.map erase))
          hcontext htypeScoped hvalueTyping hbodyTyping
      have hroot : MiniKernel.DependentPi.CompatibleStep
          (erase (.letE name type value body))
          (MiniKernel.substTop (erase value) (erase body)) := by
        exact .head (MiniKernel.DependentPi.WhnfRootStep.letE
          (erase type) (erase value) (erase body)).toHeadStep
      refine ⟨MiniKernel.substTop (erase value) reducedBody,
        .tail hroot hbodyStepsSub', ?_⟩
      simpa [MiniKernel.substTop, erase_substTop] using hbodySubstituted

/-- Successful exact-shape let inference in the reference model constructs a
let-chain derivation. Its soundness theorem therefore yields a typed zeta
reduct at the model's substituted result type. This bridges the modeled
inference branch to the general let-chain preservation result. -/
theorem rustInferPrimitiveLet_sound {maxLevel : Nat}
    {context : RustContext} {name : String} {type value body bodyType : RustTerm}
    {level : Nat}
    (htype : rustInferPrimitive maxLevel context type = some (.sort level))
    (hvalue : rustInferPrimitive maxLevel context value = some type)
    (hbody : rustInferPrimitive maxLevel (type :: context) body = some bodyType) :
    RustLetChainInferFragment maxLevel context
      (.letE name type value body) (substTop value bodyType) := by
  exact .letE (.core (rustInferPrimitive_sound htype))
    (.core (rustInferPrimitive_sound hvalue))
    (.core (.core (rustInferPrimitive_sound hbody)))

/-- End-to-end result for the reference model's successful root-let branch:
the returned result type is supported by a typed reduct of the source. -/
theorem rustInferPrimitiveLet_typedAfterZeta {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {name : String} {type value body bodyType : RustTerm} {level : Nat}
    (htype : rustInferPrimitive maxLevel context type = some (.sort level))
    (hvalue : rustInferPrimitive maxLevel context value = some type)
    (hbody : rustInferPrimitive maxLevel (type :: context) body = some bodyType) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.letE name type value body)) reduced ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase) reduced
        (erase (substTop value bodyType)) := by
  exact (rustInferPrimitiveLet_sound htype hvalue hbody).sound hcontext

/-- The raw source of a root-let chain remains scoped in its typing context. -/
theorem RustLetChainInferFragment.source_scoped {maxLevel : Nat}
    {context : RustContext} {term inferred : RustTerm}
    (hinfer : RustLetChainInferFragment maxLevel context term inferred)
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase)) :
    MiniKernel.Scoped context.length (erase term) := by
  induction hinfer with
  | core hcore =>
      simpa using (MiniKernel.DependentPi.HasTypeSum.scoped hcore.sound
        hcontext.scoped).1
  | @letE context name type value body inferred level htype hvalue hbody ih =>
      have htypeScope : MiniKernel.Scoped context.length (erase type) := by
        simpa using (MiniKernel.DependentPi.HasTypeSum.scoped
          htype.sound hcontext.scoped).1
      have hvalueScope : MiniKernel.Scoped context.length (erase value) := by
        simpa using (MiniKernel.DependentPi.HasTypeSum.scoped
          hvalue.sound hcontext.scoped).1
      have hbodyContext := MiniKernel.DependentPi.ContextOKSum.extend
        hcontext htype.sound
      have hbodyScope := ih hbodyContext
      change MiniKernel.Scoped context.length
        (.letE (erase type) (erase value) (erase body))
      exact ⟨htypeScope, hvalueScope, by simpa using hbodyScope⟩

/-- Let-chain reductions in both sides of an application compose into a
compatible reduction, while the application retains the algorithmic result
type. This is the first constructor-level extension beyond root-let chains. -/
theorem RustLetChainInferFragment.application_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {fn arg fnType argType domain codomain : RustTerm}
    (hfn : RustLetChainInferFragment maxLevel context fn fnType)
    (hfnConv : MiniKernel.DependentPi.ScopedConv context.length
      (erase fnType) (.pi (erase domain) (erase codomain)))
    (harg : RustLetChainInferFragment maxLevel context arg argType)
    (hargConv : MiniKernel.DependentPi.ScopedConv context.length
      (erase argType) (erase domain)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.app fn arg)) reduced ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase) reduced
        (erase (substTop arg codomain)) := by
  obtain ⟨fnReduced, hfnSteps, hfnTyped⟩ := hfn.sound hcontext
  obtain ⟨argReduced, hargSteps, hargTyped⟩ := harg.sound hcontext
  have hfnConv' : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (erase fnType)
      (.pi (erase domain) (erase codomain)) := by simpa using hfnConv
  have hargConv' : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (erase argType) (erase domain) := by
    simpa using hargConv
  have hfnTyped' := MiniKernel.DependentPi.HasTypeSum.convert hfnTyped hfnConv'
  have hargTyped' := MiniKernel.DependentPi.HasTypeSum.convert hargTyped hargConv'
  have happTyped := MiniKernel.DependentPi.HasTypeSum.app hfnTyped' hargTyped'
  have hsteps : MiniKernel.DependentPi.MultiStep
      MiniKernel.DependentPi.CompatibleStep (erase (.app fn arg))
      (.app fnReduced argReduced) := by
    have hfnApp := hfnSteps.map (fun f => .app f (erase arg))
      (by intro a b hab; exact .appFunction hab)
    have hargApp := hargSteps.map (fun a => .app fnReduced a)
      (by intro a b hab; exact .appArgument hab)
    exact hfnApp.trans hargApp
  have hargConversion : MiniKernel.DependentPi.Conv (erase arg) argReduced :=
    hargSteps.toCompatibleConv.toConv
  have hresultConv : MiniKernel.DependentPi.Conv
      (MiniKernel.substTop argReduced (erase codomain))
      (MiniKernel.substTop (erase arg) (erase codomain)) := by
    simpa only [MiniKernel.substTop] using
      hargConversion.symm.substAt_replacement (term := erase codomain) 0
  have hcodomainScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (erase codomain) := by simpa using hfnConv.2.2.2
  have hargSourceScope : MiniKernel.Scoped (context.map erase).length (erase arg) := by
    simpa using harg.source_scoped hcontext
  have hrawResultScope : MiniKernel.Scoped (context.map erase).length
      (MiniKernel.substTop (erase arg) (erase codomain)) :=
    MiniKernel.substTop_preserves_scoped (context.map erase).length
      (erase arg) (erase codomain) hargSourceScope hcodomainScope
  have htypedResultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped happTyped hcontext.scoped
  have hresultScopedConv : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (MiniKernel.substTop argReduced (erase codomain))
      (MiniKernel.substTop (erase arg) (erase codomain)) :=
    ⟨hresultConv, by simpa using htypedResultScope.2, hrawResultScope⟩
  have hfinalTyped :=
    MiniKernel.DependentPi.HasTypeSum.convert happTyped hresultScopedConv
  refine ⟨.app fnReduced argReduced, ?_, ?_⟩
  · simpa using hsteps
  · simpa [erase_substTop] using hfinalTyped

/-- A recursive let-chain in the operand of successor reduces under that
constructor and preserves the inferred natural-number type. -/
theorem RustLetChainInferFragment.successor_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {number : RustTerm}
    (hnumber : RustLetChainInferFragment maxLevel context number .natTy) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.succ number)) (.succ reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase) (.succ reduced)
        .natTy := by
  obtain ⟨reduced, hsteps, htyped⟩ := hnumber.sound hcontext
  have hnumberNat : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced .natTy := by simpa [erase] using htyped
  refine ⟨reduced, ?_, .succ hnumberNat⟩
  change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
    (.succ (erase number)) (.succ reduced)
  exact hsteps.map (fun term => .succ term)
    (by intro a b hab; exact .succ hab)

/-- Let-chains in both summands of a Sum type reduce under formation while
preserving the inferred universe level. -/
theorem RustLetChainInferFragment.sumFormation_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {left right : RustTerm} {leftLevel rightLevel : Nat}
    (hleft : RustLetChainInferFragment maxLevel context left (.sort leftLevel))
    (hright : RustLetChainInferFragment maxLevel context right (.sort rightLevel)) :
    ∃ reducedLeft reducedRight,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.sum left right)) (.sum reducedLeft reducedRight) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.sum reducedLeft reducedRight) (.sort (max leftLevel rightLevel)) := by
  obtain ⟨reducedLeft, hleftSteps, hleftTyping⟩ := hleft.sound hcontext
  obtain ⟨reducedRight, hrightSteps, hrightTyping⟩ := hright.sound hcontext
  have hleftReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedLeft (.sort leftLevel) := by simpa [erase] using hleftTyping
  have hrightReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedRight (.sort rightLevel) := by simpa [erase] using hrightTyping
  have hsumTyped := MiniKernel.DependentPi.HasTypeSum.sum
    hleftReducedTyped hrightReducedTyped
  have hleftSteps' := hleftSteps.map
    (fun next => .sum next (erase right))
    (by intro a b hab; exact .sumLeft hab)
  have hrightSteps' := hrightSteps.map
    (fun next => .sum reducedLeft next)
    (by intro a b hab; exact .sumRight hab)
  have hsteps := hleftSteps'.trans hrightSteps'
  refine ⟨reducedLeft, reducedRight, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.sum (erase left) (erase right)) (.sum reducedLeft reducedRight)
    exact hsteps
  · simpa [erase] using hsumTyped

/-- Let-chains in both summands of an inl annotation reduce beneath the
injection. The payload type and inferred Sum type are transported. -/
theorem RustLetChainInferFragment.inlType_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {left right value : RustTerm} {leftLevel rightLevel : Nat}
    (hleft : RustLetChainInferFragment maxLevel context left (.sort leftLevel))
    (hright : RustLetChainInferFragment maxLevel context right (.sort rightLevel))
    (hvalue : RustSumInferFragment maxLevel context value left) :
    ∃ reducedLeft reducedRight,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.inl (.sum left right) value))
        (.inl (.sum reducedLeft reducedRight) (erase value)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.inl (.sum reducedLeft reducedRight) (erase value))
        (.sum (erase left) (erase right)) := by
  obtain ⟨reducedLeft, hleftSteps, hleftTyping⟩ := hleft.sound hcontext
  obtain ⟨reducedRight, hrightSteps, hrightTyping⟩ := hright.sound hcontext
  have hleftReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedLeft (.sort leftLevel) := by simpa [erase] using hleftTyping
  have hrightReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedRight (.sort rightLevel) := by simpa [erase] using hrightTyping
  have hleftSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase left) := by simpa using hleft.source_scoped hcontext
  have hleftReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hleftReducedTyped hcontext.scoped
  have hleftConversion : MiniKernel.DependentPi.Conv (erase left) reducedLeft :=
    hleftSteps.toCompatibleConv.toConv
  have hleftScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (erase left) reducedLeft :=
    ⟨hleftConversion, hleftSourceScope, hleftReducedScope.1⟩
  have hrightSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase right) := by simpa using hright.source_scoped hcontext
  have hrightReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrightReducedTyped hcontext.scoped
  have hrightConversion : MiniKernel.DependentPi.Conv (erase right) reducedRight :=
    hrightSteps.toCompatibleConv.toConv
  have hsumSourceScope : MiniKernel.Scoped (context.map erase).length
      (.sum (erase left) (erase right)) := ⟨hleftSourceScope, hrightSourceScope⟩
  have hsumReducedTyped := MiniKernel.DependentPi.HasTypeSum.sum
    hleftReducedTyped hrightReducedTyped
  have hsumReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hsumReducedTyped hcontext.scoped
  have hsumConversion : MiniKernel.DependentPi.Conv
      (.sum (erase left) (erase right)) (.sum reducedLeft reducedRight) :=
    .sum hleftConversion hrightConversion
  have hsumScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.sum (erase left) (erase right)) (.sum reducedLeft reducedRight) :=
    ⟨hsumConversion, hsumSourceScope, hsumReducedScope.1⟩
  have hsumScopedConversion' : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.sum reducedLeft reducedRight) (.sum (erase left) (erase right)) :=
    ⟨hsumConversion.symm, hsumReducedScope.1, hsumSourceScope⟩
  have hvalueTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase left) := by simpa [erase] using hvalue.sound
  have hvalueTyped' := MiniKernel.DependentPi.HasTypeSum.convert hvalueTyped
    hleftScopedConversion
  have hinjectionTyped := MiniKernel.DependentPi.HasTypeSum.inl
    hleftReducedTyped hrightReducedTyped hvalueTyped'
  have hinjectionTyped' := MiniKernel.DependentPi.HasTypeSum.convert hinjectionTyped
    hsumScopedConversion'
  have hleftSteps' := hleftSteps.map
    (fun next => .inl (.sum next (erase right)) (erase value))
    (by intro a b hab; exact .inlType (.sumLeft hab))
  have hrightSteps' := hrightSteps.map
    (fun next => .inl (.sum reducedLeft next) (erase value))
    (by intro a b hab; exact .inlType (.sumRight hab))
  have hsteps := hleftSteps'.trans hrightSteps'
  refine ⟨reducedLeft, reducedRight, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.inl (.sum (erase left) (erase right)) (erase value))
      (.inl (.sum reducedLeft reducedRight) (erase value))
    exact hsteps
  · simpa [erase] using hinjectionTyped'

/-- Let-chains in both summands of an inr annotation reduce beneath the
injection. The payload type and inferred Sum type are transported. -/
theorem RustLetChainInferFragment.inrType_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {left right value : RustTerm} {leftLevel rightLevel : Nat}
    (hleft : RustLetChainInferFragment maxLevel context left (.sort leftLevel))
    (hright : RustLetChainInferFragment maxLevel context right (.sort rightLevel))
    (hvalue : RustSumInferFragment maxLevel context value right) :
    ∃ reducedLeft reducedRight,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.inr (.sum left right) value))
        (.inr (.sum reducedLeft reducedRight) (erase value)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.inr (.sum reducedLeft reducedRight) (erase value))
        (.sum (erase left) (erase right)) := by
  obtain ⟨reducedLeft, hleftSteps, hleftTyping⟩ := hleft.sound hcontext
  obtain ⟨reducedRight, hrightSteps, hrightTyping⟩ := hright.sound hcontext
  have hleftReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedLeft (.sort leftLevel) := by simpa [erase] using hleftTyping
  have hrightReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedRight (.sort rightLevel) := by simpa [erase] using hrightTyping
  have hrightSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase right) := by simpa using hright.source_scoped hcontext
  have hrightReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrightReducedTyped hcontext.scoped
  have hrightConversion : MiniKernel.DependentPi.Conv (erase right) reducedRight :=
    hrightSteps.toCompatibleConv.toConv
  have hrightScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (erase right) reducedRight :=
    ⟨hrightConversion, hrightSourceScope, hrightReducedScope.1⟩
  have hleftSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase left) := by simpa using hleft.source_scoped hcontext
  have hleftReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hleftReducedTyped hcontext.scoped
  have hleftConversion : MiniKernel.DependentPi.Conv (erase left) reducedLeft :=
    hleftSteps.toCompatibleConv.toConv
  have hsumSourceScope : MiniKernel.Scoped (context.map erase).length
      (.sum (erase left) (erase right)) := ⟨hleftSourceScope, hrightSourceScope⟩
  have hsumReducedTyped := MiniKernel.DependentPi.HasTypeSum.sum
    hleftReducedTyped hrightReducedTyped
  have hsumReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hsumReducedTyped hcontext.scoped
  have hsumConversion : MiniKernel.DependentPi.Conv
      (.sum (erase left) (erase right)) (.sum reducedLeft reducedRight) :=
    .sum hleftConversion hrightConversion
  have hsumScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.sum (erase left) (erase right)) (.sum reducedLeft reducedRight) :=
    ⟨hsumConversion, hsumSourceScope, hsumReducedScope.1⟩
  have hsumScopedConversion' : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.sum reducedLeft reducedRight) (.sum (erase left) (erase right)) :=
    ⟨hsumConversion.symm, hsumReducedScope.1, hsumSourceScope⟩
  have hvalueTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase right) := by simpa [erase] using hvalue.sound
  have hvalueTyped' := MiniKernel.DependentPi.HasTypeSum.convert hvalueTyped
    hrightScopedConversion
  have hinjectionTyped := MiniKernel.DependentPi.HasTypeSum.inr
    hleftReducedTyped hrightReducedTyped hvalueTyped'
  have hinjectionTyped' := MiniKernel.DependentPi.HasTypeSum.convert hinjectionTyped
    hsumScopedConversion'
  have hleftSteps' := hleftSteps.map
    (fun next => .inr (.sum next (erase right)) (erase value))
    (by intro a b hab; exact .inrType (.sumLeft hab))
  have hrightSteps' := hrightSteps.map
    (fun next => .inr (.sum reducedLeft next) (erase value))
    (by intro a b hab; exact .inrType (.sumRight hab))
  have hsteps := hleftSteps'.trans hrightSteps'
  refine ⟨reducedLeft, reducedRight, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.inr (.sum (erase left) (erase right)) (erase value))
      (.inr (.sum reducedLeft reducedRight) (erase value))
    exact hsteps
  · simpa [erase] using hinjectionTyped'

/-- Let-chains in both components of a dependent pair reduce compatibly.
When the first component changes, its conversion is substituted through the
Sigma codomain to recover the dependent type required by the second. -/
theorem RustLetChainInferFragment.pairComponents_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {domain codomain first second : RustTerm}
    {domainLevel codomainLevel : Nat}
    (hdomain : RustSumInferFragment maxLevel context domain (.sort domainLevel))
    (hcodomain : RustSumInferFragment maxLevel (domain :: context) codomain
      (.sort codomainLevel))
    (hfirst : RustLetChainInferFragment maxLevel context first domain)
    (hsecond : RustLetChainInferFragment maxLevel context second
      (substTop first codomain)) :
    ∃ reducedFirst reducedSecond,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.pair (.sigma domain codomain) first second))
        (.pair (.sigma (erase domain) (erase codomain))
          reducedFirst reducedSecond) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.pair (.sigma (erase domain) (erase codomain))
          reducedFirst reducedSecond)
        (.sigma (erase domain) (erase codomain)) := by
  have hdomainTyped := hdomain.sound
  have hbodyContext := MiniKernel.DependentPi.ContextOKSum.extend
    hcontext hdomainTyped
  have hcodomainTyped := hcodomain.sound
  obtain ⟨reducedFirst, hfirstSteps, hfirstTyped⟩ := hfirst.sound hcontext
  obtain ⟨reducedSecond, hsecondSteps, hsecondTyped⟩ :=
    hsecond.sound hcontext
  have hfirstTyped' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedFirst (erase domain) := by simpa [erase] using hfirstTyped
  have hcodomainTyped' : MiniKernel.DependentPi.HasTypeSum
      (erase domain :: context.map erase) (erase codomain)
      (.sort codomainLevel) := by simpa [erase] using hcodomainTyped
  have hsecondTyped' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedSecond (MiniKernel.substTop (erase first) (erase codomain)) := by
    simpa [erase_substTop] using hsecondTyped
  have hfirstConversion : MiniKernel.DependentPi.Conv
      (erase first) reducedFirst := hfirstSteps.toCompatibleConv.toConv
  have hfirstSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase first) := by simpa using hfirst.source_scoped hcontext
  have hfirstReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hfirstTyped' hcontext.scoped
  have hcodomainScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hcodomainTyped' hbodyContext.scoped
  have hsourceSecondScope : MiniKernel.Scoped (context.map erase).length
      (MiniKernel.substTop (erase first) (erase codomain)) :=
    MiniKernel.substTop_preserves_scoped (context.map erase).length
      (erase first) (erase codomain) hfirstSourceScope hcodomainScope.1
  have hdependentConversion : MiniKernel.DependentPi.Conv
      (MiniKernel.substTop (erase first) (erase codomain))
      (MiniKernel.substTop reducedFirst (erase codomain)) := by
    simpa only [MiniKernel.substTop] using
      hfirstConversion.substAt_replacement (term := erase codomain) 0
  have hdependentScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (MiniKernel.substTop (erase first) (erase codomain))
      (MiniKernel.substTop reducedFirst (erase codomain)) :=
    ⟨hdependentConversion, hsourceSecondScope,
      MiniKernel.substTop_preserves_scoped (context.map erase).length
        reducedFirst (erase codomain) hfirstReducedScope.1 hcodomainScope.1⟩
  have hsecondTyped'' := MiniKernel.DependentPi.HasTypeSum.convert
    hsecondTyped' hdependentScopedConversion
  have hpairTyped := MiniKernel.DependentPi.HasTypeSum.pair
    hdomainTyped hcodomainTyped' hfirstTyped' hsecondTyped''
  have hfirstPairSteps := hfirstSteps.map
    (fun next => .pair (.sigma (erase domain) (erase codomain)) next
      (erase second))
    (by intro a b hab; exact .pairFirst hab)
  have hsecondPairSteps := hsecondSteps.map
    (fun next => .pair (.sigma (erase domain) (erase codomain))
      reducedFirst next)
    (by intro a b hab; exact .pairSecond hab)
  have hsteps := hfirstPairSteps.trans hsecondPairSteps
  refine ⟨reducedFirst, reducedSecond, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.pair (.sigma (erase domain) (erase codomain))
        (erase first) (erase second))
      (.pair (.sigma (erase domain) (erase codomain))
        reducedFirst reducedSecond)
    exact hsteps
  · simpa [erase] using hpairTyped

/-- A recursive let-chain in the operand of first projection reduces under
`fst`; a scoped Sigma conversion supplies the projection's typing rule. -/
theorem RustLetChainInferFragment.firstProjection_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {pair pairType domain codomain : RustTerm}
    (hpair : RustLetChainInferFragment maxLevel context pair pairType)
    (hshape : MiniKernel.DependentPi.ScopedConv context.length
      (erase pairType) (.sigma (erase domain) (erase codomain))) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.fst pair)) (.fst reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase) (.fst reduced)
        (erase domain) := by
  obtain ⟨reduced, hsteps, htyped⟩ := hpair.sound hcontext
  have hshape' : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (erase pairType)
      (.sigma (erase domain) (erase codomain)) := by simpa using hshape
  have hpairTyped := MiniKernel.DependentPi.HasTypeSum.convert htyped hshape'
  have hprojected := MiniKernel.DependentPi.HasTypeSum.fst hpairTyped
  have hprojectionSteps := hsteps.map (fun term => .fst term)
    (by intro a b hab; exact .fst hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.fst (erase pair)) (.fst reduced)
    exact hprojectionSteps
  · simpa using hprojected

/-- A recursive let-chain in the operand of second projection reduces under
`snd`. Since its result type depends on the projected first component, the
projection reduction is transported through codomain substitution. -/
theorem RustLetChainInferFragment.secondProjection_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {pair pairType domain codomain : RustTerm}
    (hpair : RustLetChainInferFragment maxLevel context pair pairType)
    (hshape : MiniKernel.DependentPi.ScopedConv context.length
      (erase pairType) (.sigma (erase domain) (erase codomain))) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.snd pair)) (.snd reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase) (.snd reduced)
        (erase (substTop (.fst pair) codomain)) := by
  obtain ⟨reduced, hsteps, htyped⟩ := hpair.sound hcontext
  have hshape' : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (erase pairType)
      (.sigma (erase domain) (erase codomain)) := by simpa using hshape
  have hpairTyped := MiniKernel.DependentPi.HasTypeSum.convert htyped hshape'
  have hprojected := MiniKernel.DependentPi.HasTypeSum.snd hpairTyped
  have hprojectionSteps := hsteps.map (fun term => .snd term)
    (by intro a b hab; exact .snd hab)
  have hfirstSteps := hsteps.map (fun term => .fst term)
    (by intro a b hab; exact .fst hab)
  have hfirstConversion : MiniKernel.DependentPi.Conv
      (.fst (erase pair)) (.fst reduced) :=
    hfirstSteps.toCompatibleConv.toConv
  have hresultConversion : MiniKernel.DependentPi.Conv
      (MiniKernel.substTop (.fst reduced) (erase codomain))
      (MiniKernel.substTop (.fst (erase pair)) (erase codomain)) := by
    simpa only [MiniKernel.substTop] using
      hfirstConversion.symm.substAt_replacement (term := erase codomain) 0
  have hpairSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase pair) := by simpa using hpair.source_scoped hcontext
  have hrawFirstScope : MiniKernel.Scoped (context.map erase).length
      (.fst (erase pair)) := by simpa [MiniKernel.Scoped] using hpairSourceScope
  have hcodomainScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (erase codomain) := by simpa using hshape.2.2.2
  have hrawResultScope : MiniKernel.Scoped (context.map erase).length
      (MiniKernel.substTop (.fst (erase pair)) (erase codomain)) :=
    MiniKernel.substTop_preserves_scoped (context.map erase).length
      (.fst (erase pair)) (erase codomain) hrawFirstScope hcodomainScope
  have htypedResultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hprojected hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (MiniKernel.substTop (.fst reduced) (erase codomain))
      (MiniKernel.substTop (.fst (erase pair)) (erase codomain)) :=
    ⟨hresultConversion, by simpa using htypedResultScope.2, hrawResultScope⟩
  have hfinalTyped := MiniKernel.DependentPi.HasTypeSum.convert hprojected
    hresultScopedConversion
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.snd (erase pair)) (.snd reduced)
    exact hprojectionSteps
  · simpa [erase, erase_substTop] using hfinalTyped

/-- A recursive let-chain in a lambda body reduces beneath the binder. The
extended context is validated from the domain typing, and the resulting
lambda keeps the inferred dependent function type. -/
theorem RustLetChainInferFragment.lambdaBody_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {name : String} {domain body bodyType : RustTerm} {level : Nat}
    (hdomain : RustSumInferFragment maxLevel context domain (.sort level))
    (hbody : RustLetChainInferFragment maxLevel (domain :: context)
      body bodyType) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.lam name domain body)) (.lam (erase domain) reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.lam (erase domain) reduced) (.pi (erase domain) (erase bodyType)) := by
  have hdomainTyped := hdomain.sound
  have hbodyContext : MiniKernel.DependentPi.ContextOKSum
      (erase domain :: context.map erase) := .extend hcontext hdomainTyped
  obtain ⟨reduced, hsteps, hbodyTyped⟩ := hbody.sound hbodyContext
  have hbodyReduction := hsteps.map (fun term => .lam (erase domain) term)
    (by intro a b hab; exact .lamBody hab)
  have hlamTyped := MiniKernel.DependentPi.HasTypeSum.lam hdomainTyped hbodyTyped
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.lam (erase domain) (erase body)) (.lam (erase domain) reduced)
    exact hbodyReduction
  · simpa [erase] using hlamTyped

/-- A recursive let-chain in the codomain of a dependent function type
reduces under the binder. The domain itself supplies the validated extended
context required by the codomain typing derivation. -/
theorem RustLetChainInferFragment.piCodomain_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {name : String} {domain codomain : RustTerm} {domainLevel codomainLevel : Nat}
    (hdomain : RustSumInferFragment maxLevel context domain (.sort domainLevel))
    (hcodomain : RustLetChainInferFragment maxLevel (domain :: context)
      codomain (.sort codomainLevel)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.pi name domain codomain)) (.pi (erase domain) reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.pi (erase domain) reduced)
        (.sort (MiniKernel.DependentPi.piLevel domainLevel codomainLevel)) := by
  have hdomainTyped := hdomain.sound
  have hbodyContext : MiniKernel.DependentPi.ContextOKSum
      (erase domain :: context.map erase) := .extend hcontext hdomainTyped
  obtain ⟨reduced, hsteps, hcodomainTyped⟩ := hcodomain.sound hbodyContext
  have hcodomainReduction := hsteps.map (fun term => .pi (erase domain) term)
    (by intro a b hab; exact .piCodomain hab)
  have hpiTyped := MiniKernel.DependentPi.HasTypeSum.pi hdomainTyped hcodomainTyped
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.pi (erase domain) (erase codomain)) (.pi (erase domain) reduced)
    exact hcodomainReduction
  · simpa [erase, MiniKernel.DependentPi.piLevel] using hpiTyped

/-- A recursive let-chain in a dependent Sigma codomain reduces under the
binder, with the domain typing validating the extended context. -/
theorem RustLetChainInferFragment.sigmaCodomain_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {domain codomain : RustTerm} {domainLevel codomainLevel : Nat}
    (hdomain : RustSumInferFragment maxLevel context domain (.sort domainLevel))
    (hcodomain : RustLetChainInferFragment maxLevel (domain :: context)
      codomain (.sort codomainLevel)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.sigma domain codomain)) (.sigma (erase domain) reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.sigma (erase domain) reduced)
        (.sort (MiniKernel.DependentPi.sigmaLevel domainLevel codomainLevel)) := by
  have hdomainTyped := hdomain.sound
  have hbodyContext : MiniKernel.DependentPi.ContextOKSum
      (erase domain :: context.map erase) := .extend hcontext hdomainTyped
  obtain ⟨reduced, hsteps, hcodomainTyped⟩ := hcodomain.sound hbodyContext
  have hcodomainReduction := hsteps.map (fun term => .sigma (erase domain) term)
    (by intro a b hab; exact .sigmaCodomain hab)
  have hsigmaTyped := MiniKernel.DependentPi.HasTypeSum.sigma hdomainTyped hcodomainTyped
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.sigma (erase domain) (erase codomain)) (.sigma (erase domain) reduced)
    exact hcodomainReduction
  · simpa [erase, MiniKernel.DependentPi.sigmaLevel] using hsigmaTyped

/-- A recursive let-chain in the target of natural-number elimination
reduces beneath the recursor. Its dependent result type is converted along
the target reduction, preserving the exact type inferred for the source. -/
theorem RustLetChainInferFragment.natRecTarget_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {motive base step target : RustTerm} {level : Nat}
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi "n" .natTy (.sort level)))
    (hbase : RustSumInferFragment maxLevel context base (.app motive .zero))
    (hstep : RustSumInferFragment maxLevel context step
      (.pi "n" .natTy
        (.pi "ih" (.app (lift motive 0 1) (.bound 0))
          (.app (lift motive 0 2) (.succ (.bound 1))))))
    (htarget : RustLetChainInferFragment maxLevel context target .natTy) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.natRec motive base step target))
        (.natRec (erase motive) (erase base) (erase step) reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.natRec (erase motive) (erase base) (erase step) reduced)
        (erase (.app motive target)) := by
  obtain ⟨reduced, htargetSteps, htargetTyped⟩ := htarget.sound hcontext
  have hstepTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase step) (.pi .natTy
        (.pi (.app (MiniKernel.liftBy 1 0 (erase motive)) (.var 0))
          (.app (MiniKernel.liftBy 2 0 (erase motive)) (.succ (.var 1))))) := by
    simpa [erase, erase_lift] using hstep.sound
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi .natTy (.sort level)) := by
    simpa [erase] using hmotive.sound
  have hbaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase base) (.app (erase motive) .zero) := by
    simpa [erase] using hbase.sound
  have htargetNat : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced .natTy := by simpa [erase] using htargetTyped
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.natRec
    hmotiveTyped hbaseTyped hstepTyped htargetNat
  have htargetConversion : MiniKernel.DependentPi.Conv (erase target) reduced :=
    htargetSteps.toCompatibleConv.toConv
  have hresultConversion : MiniKernel.DependentPi.Conv
      (.app (erase motive) reduced) (.app (erase motive) (erase target)) :=
    (MiniKernel.DependentPi.Conv.app (.refl _) htargetConversion).symm
  have htargetSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase target) := by simpa using htarget.source_scoped hcontext
  have hmotiveScope : MiniKernel.Scoped (context.map erase).length
      (erase motive) := by
    exact (MiniKernel.DependentPi.HasTypeSum.scoped hmotive.sound
      hcontext.scoped).1
  have hrawResultScope : MiniKernel.Scoped (context.map erase).length
      (.app (erase motive) (erase target)) := ⟨hmotiveScope, htargetSourceScope⟩
  have htypedResultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (.app (erase motive) reduced)
      (.app (erase motive) (erase target)) :=
    ⟨hresultConversion, by simpa using htypedResultScope.2, hrawResultScope⟩
  have hfinalTyped :=
    MiniKernel.DependentPi.HasTypeSum.convert hrecTyped hresultScopedConversion
  have hsteps := htargetSteps.map
      (fun n => .natRec (erase motive) (erase base) (erase step) n)
      (by intro a b hab; exact .natRecTarget hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.natRec (erase motive) (erase base) (erase step) (erase target))
      (.natRec (erase motive) (erase base) (erase step) reduced)
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in the base case of NatRec reduces beneath the
recursor while keeping its result type unchanged. -/
theorem RustLetChainInferFragment.natRecBase_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {motive base step target : RustTerm} {level : Nat}
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi "n" .natTy (.sort level)))
    (hbase : RustLetChainInferFragment maxLevel context base
      (.app motive .zero))
    (hstep : RustSumInferFragment maxLevel context step
      (.pi "n" .natTy
        (.pi "ih" (.app (lift motive 0 1) (.bound 0))
          (.app (lift motive 0 2) (.succ (.bound 1))))))
    (htarget : RustSumInferFragment maxLevel context target .natTy) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.natRec motive base step target))
        (.natRec (erase motive) reduced (erase step) (erase target)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.natRec (erase motive) reduced (erase step) (erase target))
        (erase (.app motive target)) := by
  obtain ⟨reduced, hbaseSteps, hbaseTyping⟩ := hbase.sound hcontext
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi .natTy (.sort level)) := by
    simpa [erase] using hmotive.sound
  have hbaseReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced (.app (erase motive) .zero) := by
    simpa [erase] using hbaseTyping
  have hstepTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase step) (.pi .natTy
        (.pi (.app (MiniKernel.liftBy 1 0 (erase motive)) (.var 0))
          (.app (MiniKernel.liftBy 2 0 (erase motive))
            (.succ (.var 1))))) := by
    simpa [erase, erase_lift] using hstep.sound
  have htargetTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) .natTy := by simpa [erase] using htarget.sound
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.natRec
    hmotiveTyped hbaseReducedTyped hstepTyped htargetTyped
  have hsteps := hbaseSteps.map
    (fun next => .natRec (erase motive) next (erase step) (erase target))
    (by intro a b hab; exact .natRecBase hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.natRec (erase motive) (erase base) (erase step) (erase target))
      (.natRec (erase motive) reduced (erase step) (erase target))
    exact hsteps
  · simpa [erase] using hrecTyped

/-- A recursive let-chain in the successor case of NatRec reduces beneath the
recursor while preserving its dependent result type. -/
theorem RustLetChainInferFragment.natRecStep_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {motive base step target : RustTerm} {level : Nat}
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi "n" .natTy (.sort level)))
    (hbase : RustSumInferFragment maxLevel context base (.app motive .zero))
    (hstep : RustLetChainInferFragment maxLevel context step
      (.pi "n" .natTy
        (.pi "ih" (.app (lift motive 0 1) (.bound 0))
          (.app (lift motive 0 2) (.succ (.bound 1))))))
    (htarget : RustSumInferFragment maxLevel context target .natTy) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.natRec motive base step target))
        (.natRec (erase motive) (erase base) reduced (erase target)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.natRec (erase motive) (erase base) reduced (erase target))
        (erase (.app motive target)) := by
  obtain ⟨reduced, hstepSteps, hstepTyping⟩ := hstep.sound hcontext
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi .natTy (.sort level)) := by
    simpa [erase] using hmotive.sound
  have hbaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase base) (.app (erase motive) .zero) := by
    simpa [erase] using hbase.sound
  have hstepReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced
      (.pi .natTy
        (.pi (.app (MiniKernel.liftBy 1 0 (erase motive)) (.var 0))
          (.app (MiniKernel.liftBy 2 0 (erase motive))
            (.succ (.var 1))))) := by
    simpa [erase, erase_lift] using hstepTyping
  have htargetTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) .natTy := by simpa [erase] using htarget.sound
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.natRec
    hmotiveTyped hbaseTyped hstepReducedTyped htargetTyped
  have hsteps := hstepSteps.map
    (fun next => .natRec (erase motive) (erase base) next (erase target))
    (by intro a b hab; exact .natRecStep hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.natRec (erase motive) (erase base) (erase step) (erase target))
      (.natRec (erase motive) (erase base) reduced (erase target))
    exact hsteps
  · simpa [erase] using hrecTyped

/-- A recursive let-chain in the motive of NatRec transports its base and
step typings and converts the dependent result type to the original motive. -/
theorem RustLetChainInferFragment.natRecMotive_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {motive base step target : RustTerm} {level : Nat}
    (hmotive : RustLetChainInferFragment maxLevel context motive
      (.pi "n" .natTy (.sort level)))
    (hbase : RustSumInferFragment maxLevel context base (.app motive .zero))
    (hstep : RustSumInferFragment maxLevel context step
      (.pi "n" .natTy
        (.pi "ih" (.app (lift motive 0 1) (.bound 0))
          (.app (lift motive 0 2) (.succ (.bound 1))))))
    (htarget : RustSumInferFragment maxLevel context target .natTy) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.natRec motive base step target))
        (.natRec reduced (erase base) (erase step) (erase target)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.natRec reduced (erase base) (erase step) (erase target))
        (erase (.app motive target)) := by
  obtain ⟨reduced, hmotiveSteps, hmotiveTyping⟩ := hmotive.sound hcontext
  have hmotiveReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced (.pi .natTy (.sort level)) := by
    simpa [erase] using hmotiveTyping
  have hmotiveConversion : MiniKernel.DependentPi.Conv (erase motive) reduced :=
    hmotiveSteps.toCompatibleConv.toConv
  have hmotiveScope : MiniKernel.Scoped (context.map erase).length
      (erase motive) := by simpa using hmotive.source_scoped hcontext
  have hmotiveReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hmotiveReducedTyped hcontext.scoped
  have hzero : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      .zero .natTy := .base (.exact (.zero (context.map erase)))
  have hbaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase base) (.app (erase motive) .zero) := by
    simpa [erase] using hbase.sound
  have hbaseTargetType := MiniKernel.DependentPi.HasTypeSum.app
    hmotiveReducedTyped hzero
  have hbaseTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (.app (erase motive) .zero)
      (.app reduced .zero) := by
    exact ⟨.app hmotiveConversion (.refl .zero),
      (MiniKernel.DependentPi.HasTypeSum.scoped hbaseTyped hcontext.scoped).2,
      (MiniKernel.DependentPi.HasTypeSum.scoped hbaseTargetType
        hcontext.scoped).1⟩
  have hbaseTyped' := MiniKernel.DependentPi.HasTypeSum.convert hbaseTyped
    hbaseTypeConversion
  have hstepTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase step) (.pi .natTy
        (.pi (.app (MiniKernel.liftBy 1 0 (erase motive)) (.var 0))
          (.app (MiniKernel.liftBy 2 0 (erase motive))
            (.succ (.var 1))))) := by
    simpa [erase, erase_lift] using hstep.sound
  have hmotiveLift1 : MiniKernel.DependentPi.Conv
      (MiniKernel.liftBy 1 0 (erase motive)) (MiniKernel.liftBy 1 0 reduced) :=
    hmotiveConversion.liftBy 1 0
  have hmotiveLift2 : MiniKernel.DependentPi.Conv
      (MiniKernel.liftBy 2 0 (erase motive)) (MiniKernel.liftBy 2 0 reduced) :=
    hmotiveConversion.liftBy 2 0
  have hstepTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi .natTy (.pi (.app (MiniKernel.liftBy 1 0 (erase motive)) (.var 0))
        (.app (MiniKernel.liftBy 2 0 (erase motive)) (.succ (.var 1)))))
      (.pi .natTy (.pi (.app (MiniKernel.liftBy 1 0 reduced) (.var 0))
        (.app (MiniKernel.liftBy 2 0 reduced) (.succ (.var 1))))) := by
    have hmotiveScope' := hmotiveReducedScope.1
    have hmotiveLift1Scope : MiniKernel.Scoped ((context.map erase).length + 1)
        (MiniKernel.liftBy 1 0 reduced) := by
      simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
        0 reduced hmotiveScope'
    have hmotiveLift2Scope : MiniKernel.Scoped ((context.map erase).length + 2)
        (MiniKernel.liftBy 2 0 reduced) := by
      simpa using MiniKernel.liftBy_preserves_scoped 2 (context.map erase).length
        0 reduced hmotiveScope'
    have htargetStepScope : MiniKernel.Scoped (context.map erase).length
        (.pi .natTy (.pi (.app (MiniKernel.liftBy 1 0 reduced) (.var 0))
          (.app (MiniKernel.liftBy 2 0 reduced) (.succ (.var 1))))) := by
      simp only [MiniKernel.Scoped]
      exact ⟨trivial, ⟨⟨hmotiveLift1Scope, by omega⟩,
        ⟨hmotiveLift2Scope, by omega⟩⟩⟩
    refine ⟨.pi (.refl .natTy) (.pi
      (.app hmotiveLift1 (.refl (.var 0)))
      (.app hmotiveLift2 (.refl (.succ (.var 1))))),
      (MiniKernel.DependentPi.HasTypeSum.scoped hstepTyped hcontext.scoped).2,
      htargetStepScope⟩
  have hstepTyped' := MiniKernel.DependentPi.HasTypeSum.convert hstepTyped
    hstepTypeConversion
  have htargetTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) .natTy := by simpa [erase] using htarget.sound
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.natRec
    hmotiveReducedTyped hbaseTyped' hstepTyped' htargetTyped
  have hresultConversion : MiniKernel.DependentPi.Conv
      (.app reduced (erase target))
      (.app (erase motive) (erase target)) := by
    exact .app hmotiveConversion.symm (.refl _)
  have hresultSourceScope : MiniKernel.Scoped (context.map erase).length
      (.app (erase motive) (erase target)) :=
    ⟨hmotiveScope, (MiniKernel.DependentPi.HasTypeSum.scoped
      htargetTyped hcontext.scoped).1⟩
  have hresultTargetScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (.app reduced (erase target))
      (.app (erase motive) (erase target)) :=
    ⟨hresultConversion, hresultTargetScope.2, hresultSourceScope⟩
  have hfinalTyped := MiniKernel.DependentPi.HasTypeSum.convert hrecTyped
    hresultScopedConversion
  have hsteps := hmotiveSteps.map
    (fun next => .natRec next (erase base) (erase step) (erase target))
    (by intro a b hab; exact .natRecMotive hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.natRec (erase motive) (erase base) (erase step) (erase target))
      (.natRec reduced (erase base) (erase step) (erase target))
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in the target of unit elimination reduces beneath
the recursor, with its motive application transported along the reduction. -/
theorem RustLetChainInferFragment.unitRecTarget_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {motive base target : RustTerm} {level : Nat}
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi "u" .unit (.sort level)))
    (hbase : RustSumInferFragment maxLevel context base (.app motive .star))
    (htarget : RustLetChainInferFragment maxLevel context target .unit) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.unitRec motive base target))
        (.unitRec (erase motive) (erase base) reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.unitRec (erase motive) (erase base) reduced)
        (erase (.app motive target)) := by
  obtain ⟨reduced, htargetSteps, htargetTyped⟩ := htarget.sound hcontext
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi .unit (.sort level)) := by
    simpa [erase] using hmotive.sound
  have hbaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase base) (.app (erase motive) .star) := by
    simpa [erase] using hbase.sound
  have htargetUnit : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced .unit := by simpa [erase] using htargetTyped
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.unitRec
    hmotiveTyped hbaseTyped htargetUnit
  have htargetConversion : MiniKernel.DependentPi.Conv (erase target) reduced :=
    htargetSteps.toCompatibleConv.toConv
  have hresultConversion : MiniKernel.DependentPi.Conv
      (.app (erase motive) reduced) (.app (erase motive) (erase target)) :=
    (MiniKernel.DependentPi.Conv.app (.refl _) htargetConversion).symm
  have htargetSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase target) := by simpa using htarget.source_scoped hcontext
  have hmotiveScope : MiniKernel.Scoped (context.map erase).length
      (erase motive) := by
    exact (MiniKernel.DependentPi.HasTypeSum.scoped hmotive.sound
      hcontext.scoped).1
  have hrawResultScope : MiniKernel.Scoped (context.map erase).length
      (.app (erase motive) (erase target)) := ⟨hmotiveScope, htargetSourceScope⟩
  have htypedResultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (.app (erase motive) reduced)
      (.app (erase motive) (erase target)) :=
    ⟨hresultConversion, by simpa using htypedResultScope.2, hrawResultScope⟩
  have hfinalTyped :=
    MiniKernel.DependentPi.HasTypeSum.convert hrecTyped hresultScopedConversion
  have hsteps := htargetSteps.map
      (fun u => .unitRec (erase motive) (erase base) u)
      (by intro a b hab; exact .unitRecValue hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.unitRec (erase motive) (erase base) (erase target))
      (.unitRec (erase motive) (erase base) reduced)
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in the proof field of UnitRec reduces beneath the
eliminator without changing its result type. -/
theorem RustLetChainInferFragment.unitRecProof_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {motive proof target : RustTerm} {level : Nat}
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi "u" .unit (.sort level)))
    (hproof : RustLetChainInferFragment maxLevel context proof (.app motive .star))
    (htarget : RustSumInferFragment maxLevel context target .unit) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.unitRec motive proof target))
        (.unitRec (erase motive) reduced (erase target)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.unitRec (erase motive) reduced (erase target))
        (erase (.app motive target)) := by
  obtain ⟨reduced, hproofSteps, hproofTyping⟩ := hproof.sound hcontext
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi .unit (.sort level)) := by
    simpa [erase] using hmotive.sound
  have hproofReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced (.app (erase motive) .star) := by
    simpa [erase] using hproofTyping
  have htargetTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) .unit := by simpa [erase] using htarget.sound
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.unitRec
    hmotiveTyped hproofReducedTyped htargetTyped
  have hsteps := hproofSteps.map
    (fun next => .unitRec (erase motive) next (erase target))
    (by intro a b hab; exact .unitRecProof hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.unitRec (erase motive) (erase proof) (erase target))
      (.unitRec (erase motive) reduced (erase target))
    exact hsteps
  · simpa [erase] using hrecTyped

/-- A recursive let-chain in the motive field of UnitRec transports its proof
premise and dependent result type to the reduced motive. -/
theorem RustLetChainInferFragment.unitRecMotive_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {motive proof target : RustTerm} {level : Nat}
    (hmotive : RustLetChainInferFragment maxLevel context motive
      (.pi "u" .unit (.sort level)))
    (hproof : RustSumInferFragment maxLevel context proof (.app motive .star))
    (htarget : RustSumInferFragment maxLevel context target .unit) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.unitRec motive proof target))
        (.unitRec reduced (erase proof) (erase target)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.unitRec reduced (erase proof) (erase target))
        (erase (.app motive target)) := by
  obtain ⟨reduced, hmotiveSteps, hmotiveTyping⟩ := hmotive.sound hcontext
  have hmotiveReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced (.pi .unit (.sort level)) := by
    simpa [erase] using hmotiveTyping
  have hmotiveConversion : MiniKernel.DependentPi.Conv (erase motive) reduced :=
    hmotiveSteps.toCompatibleConv.toConv
  have hproofTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase proof) (.app (erase motive) .star) := by
    simpa [erase] using hproof.sound
  have hproofReducedType := MiniKernel.DependentPi.HasTypeSum.app
    hmotiveReducedTyped (.base (.exact (.star (context.map erase))))
  have hproofTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (.app (erase motive) .star)
      (.app reduced .star) := by
    exact ⟨.app hmotiveConversion (.refl .star),
      (MiniKernel.DependentPi.HasTypeSum.scoped hproofTyped hcontext.scoped).2,
      (MiniKernel.DependentPi.HasTypeSum.scoped hproofReducedType
        hcontext.scoped).1⟩
  have hproofTyped' := MiniKernel.DependentPi.HasTypeSum.convert hproofTyped
    hproofTypeConversion
  have htargetTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) .unit := by simpa [erase] using htarget.sound
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.unitRec
    hmotiveReducedTyped hproofTyped' htargetTyped
  have hresultConversion : MiniKernel.DependentPi.Conv
      (.app reduced (erase target)) (.app (erase motive) (erase target)) :=
    .app hmotiveConversion.symm (.refl _)
  have hmotiveSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase motive) := by simpa using hmotive.source_scoped hcontext
  have hsourceResultScope : MiniKernel.Scoped (context.map erase).length
      (.app (erase motive) (erase target)) :=
    ⟨hmotiveSourceScope, (MiniKernel.DependentPi.HasTypeSum.scoped
      htargetTyped hcontext.scoped).1⟩
  have htypedResultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (.app reduced (erase target))
      (.app (erase motive) (erase target)) :=
    ⟨hresultConversion, htypedResultScope.2, hsourceResultScope⟩
  have hfinalTyped := MiniKernel.DependentPi.HasTypeSum.convert hrecTyped
    hresultScopedConversion
  have hsteps := hmotiveSteps.map
    (fun next => .unitRec next (erase proof) (erase target))
    (by intro a b hab; exact .unitRecMotive hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.unitRec (erase motive) (erase proof) (erase target))
      (.unitRec reduced (erase proof) (erase target))
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in the motive field of EmptyRec transports the
eliminator result type to the reduced motive. -/
theorem RustLetChainInferFragment.emptyRecMotive_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {motive proof : RustTerm} {level : Nat}
    (hmotive : RustLetChainInferFragment maxLevel context motive (.sort level))
    (hproof : RustSumInferFragment maxLevel context proof .empty) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.emptyRec motive proof)) (.emptyRec reduced (erase proof)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.emptyRec reduced (erase proof)) (erase motive) := by
  obtain ⟨reduced, hmotiveSteps, hmotiveTyping⟩ := hmotive.sound hcontext
  have hmotiveReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced (.sort level) := by
    simpa [erase] using hmotiveTyping
  have hproofTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase proof) .empty := by simpa [erase] using hproof.sound
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.emptyRec
    hmotiveReducedTyped hproofTyped
  have hresultConversion : MiniKernel.DependentPi.Conv reduced (erase motive) :=
    hmotiveSteps.toCompatibleConv.toConv.symm
  have hmotiveSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase motive) := by simpa using hmotive.source_scoped hcontext
  have htypedResultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length reduced (erase motive) :=
    ⟨hresultConversion, htypedResultScope.2, hmotiveSourceScope⟩
  have hfinalTyped := MiniKernel.DependentPi.HasTypeSum.convert hrecTyped
    hresultScopedConversion
  have hsteps := hmotiveSteps.map
    (fun next => .emptyRec next (erase proof))
    (by intro a b hab; exact .emptyRecMotive hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.emptyRec (erase motive) (erase proof))
      (.emptyRec reduced (erase proof))
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in a proof eliminated by `emptyRec` reduces under
the eliminator; the motive and result type are unchanged. -/
theorem RustLetChainInferFragment.emptyRecProof_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {motive proof : RustTerm} {level : Nat}
    (hmotive : RustSumInferFragment maxLevel context motive (.sort level))
    (hproof : RustLetChainInferFragment maxLevel context proof .empty) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.emptyRec motive proof)) (.emptyRec (erase motive) reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.emptyRec (erase motive) reduced) (erase motive) := by
  obtain ⟨reduced, hproofSteps, hproofTyped⟩ := hproof.sound hcontext
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.sort level) := by
    simpa [erase] using hmotive.sound
  have hproofEmpty : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced .empty := by simpa [erase] using hproofTyped
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.emptyRec
    hmotiveTyped hproofEmpty
  have hsteps := hproofSteps.map
      (fun p => .emptyRec (erase motive) p)
      (by intro a b hab; exact .emptyRecProof hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.emptyRec (erase motive) (erase proof)) (.emptyRec (erase motive) reduced)
    exact hsteps
  · exact hrecTyped

/-- A recursive let-chain in an EqRec equation reduces beneath the recursor.
The result type is transported along the equation conversion to retain the
type synthesized for the original source term. -/
theorem RustLetChainInferFragment.eqRecEquation_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {type left motive base value equation : RustTerm}
    {typeLevel motiveLevel : Nat} {xName eName : String}
    (htype : RustSumInferFragment maxLevel context type (.sort typeLevel))
    (hleft : RustSumInferFragment maxLevel context left type)
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi xName type
        (.pi eName (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
          (.sort motiveLevel))))
    (hbase : RustSumInferFragment maxLevel context base
      (.app (.app motive left) (.refl type left)))
    (hvalue : RustSumInferFragment maxLevel context value type)
    (hequation : RustLetChainInferFragment maxLevel context equation
      (.eq type left value)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.eqRec type left motive base value equation))
        (.eqRec (erase type) (erase left) (erase motive) (erase base)
          (erase value) reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.eqRec (erase type) (erase left) (erase motive) (erase base)
          (erase value) reduced)
        (erase (.app (.app motive value) equation)) := by
  obtain ⟨reduced, hequationSteps, hequationTyped⟩ := hequation.sound hcontext
  have htypeTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase type) (.sort typeLevel) := by simpa [erase] using htype.sound
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (erase type) := by simpa [erase] using hleft.sound
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0))
          (.sort motiveLevel))) := by
    simpa [erase, erase_lift] using hmotive.sound
  have hbaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase base)
      (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left))) := by simpa [erase] using hbase.sound
  have hvalueTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase type) := by simpa [erase] using hvalue.sound
  have hequationReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced
      (.eq (erase type) (erase left) (erase value)) := by
    simpa [erase] using hequationTyped
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.eqRec
    htypeTyped hleftTyped hmotiveTyped hbaseTyped hvalueTyped hequationReducedTyped
  have hequationConversion : MiniKernel.DependentPi.Conv
      reduced (erase equation) := by
    exact hequationSteps.toCompatibleConv.toConv.symm
  have hresultConversion : MiniKernel.DependentPi.Conv
      (.app (.app (erase motive) (erase value)) reduced)
      (.app (.app (erase motive) (erase value)) (erase equation)) := by
    exact .app (.app (.refl _) (.refl _)) hequationConversion
  have hsourceResultScope : MiniKernel.Scoped (context.map erase).length
      (.app (.app (erase motive) (erase value)) (erase equation)) := by
    have hmotiveScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hmotiveTyped hcontext.scoped).1
    have hvalueScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hvalueTyped hcontext.scoped).1
    have hequationScope : MiniKernel.Scoped (context.map erase).length
        (erase equation) := by
      simpa using hequation.source_scoped hcontext
    exact ⟨⟨hmotiveScope, hvalueScope⟩, hequationScope⟩
  have hresultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.app (.app (erase motive) (erase value)) reduced)
      (.app (.app (erase motive) (erase value)) (erase equation)) :=
    ⟨hresultConversion, hresultScope.2, hsourceResultScope⟩
  have hfinalTyped :=
    MiniKernel.DependentPi.HasTypeSum.convert hrecTyped hresultScopedConversion
  have hsteps := hequationSteps.map
    (fun next => .eqRec (erase type) (erase left) (erase motive) (erase base)
      (erase value) next)
    (by intro a b hab; exact .eqRecEquation hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.eqRec (erase type) (erase left) (erase motive) (erase base)
        (erase value) (erase equation))
      (.eqRec (erase type) (erase left) (erase motive) (erase base)
        (erase value) reduced)
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in the proof field of EqRec reduces beneath the
recursor and retains the exact inferred result type. -/
theorem RustLetChainInferFragment.eqRecProof_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {type left motive value equation proof : RustTerm}
    {typeLevel motiveLevel : Nat} {xName eName : String}
    (htype : RustSumInferFragment maxLevel context type (.sort typeLevel))
    (hleft : RustSumInferFragment maxLevel context left type)
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi xName type
        (.pi eName (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
          (.sort motiveLevel))))
    (hvalue : RustSumInferFragment maxLevel context value type)
    (hequation : RustSumInferFragment maxLevel context equation
      (.eq type left value))
    (hproof : RustLetChainInferFragment maxLevel context proof
      (.app (.app motive left) (.refl type left))) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.eqRec type left motive proof value equation))
        (.eqRec (erase type) (erase left) (erase motive) reduced
          (erase value) (erase equation)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.eqRec (erase type) (erase left) (erase motive) reduced
          (erase value) (erase equation))
        (erase (.app (.app motive value) equation)) := by
  obtain ⟨reduced, hproofSteps, hproofTyped⟩ := hproof.sound hcontext
  have htypeTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase type) (.sort typeLevel) := by simpa [erase] using htype.sound
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (erase type) := by simpa [erase] using hleft.sound
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0))
          (.sort motiveLevel))) := by
    simpa [erase, erase_lift] using hmotive.sound
  have hvalueTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase type) := by simpa [erase] using hvalue.sound
  have hequationTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase equation) (.eq (erase type) (erase left) (erase value)) := by
    simpa [erase] using hequation.sound
  have hproofTyped' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced
      (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left))) := by
    simpa [erase] using hproofTyped
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.eqRec
    htypeTyped hleftTyped hmotiveTyped hproofTyped' hvalueTyped hequationTyped
  have hsteps := hproofSteps.map
    (fun next => .eqRec (erase type) (erase left) (erase motive) next
      (erase value) (erase equation))
    (by intro a b hab; exact .eqRecProof hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.eqRec (erase type) (erase left) (erase motive) (erase proof)
        (erase value) (erase equation))
      (.eqRec (erase type) (erase left) (erase motive) reduced
        (erase value) (erase equation))
    exact hsteps
  · simpa [erase] using hrecTyped

/-- A recursive let-chain in the EqRec value field reduces under the
recursor. Its endpoint change is transported through the equation premise and
the dependent motive result type. -/
theorem RustLetChainInferFragment.eqRecValue_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {type left motive proof value equation : RustTerm}
    {typeLevel motiveLevel : Nat} {xName eName : String}
    (htype : RustSumInferFragment maxLevel context type (.sort typeLevel))
    (hleft : RustSumInferFragment maxLevel context left type)
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi xName type
        (.pi eName (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
          (.sort motiveLevel))))
    (hproof : RustSumInferFragment maxLevel context proof
      (.app (.app motive left) (.refl type left)))
    (hvalue : RustLetChainInferFragment maxLevel context value type)
    (hequation : RustSumInferFragment maxLevel context equation
      (.eq type left value)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.eqRec type left motive proof value equation))
        (.eqRec (erase type) (erase left) (erase motive) (erase proof)
          reduced (erase equation)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.eqRec (erase type) (erase left) (erase motive) (erase proof)
          reduced (erase equation))
        (erase (.app (.app motive value) equation)) := by
  obtain ⟨reduced, hvalueSteps, hvalueTyping⟩ := hvalue.sound hcontext
  have htypeTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase type) (.sort typeLevel) := by simpa [erase] using htype.sound
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (erase type) := by simpa [erase] using hleft.sound
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0))
          (.sort motiveLevel))) := by
    simpa [erase, erase_lift] using hmotive.sound
  have hproofTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase proof)
      (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left))) := by simpa [erase] using hproof.sound
  have hvalueReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced (erase type) := by simpa [erase] using hvalueTyping
  have hequationTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase equation) (.eq (erase type) (erase left) (erase value)) := by
    simpa [erase] using hequation.sound
  have hvalueConversion : MiniKernel.DependentPi.Conv (erase value) reduced :=
    hvalueSteps.toCompatibleConv.toConv
  have htargetEquationType := MiniKernel.DependentPi.HasTypeSum.eq
    htypeTyped hleftTyped hvalueReducedTyped
  have hsourceEquationTypeScope :=
    (MiniKernel.DependentPi.HasTypeSum.scoped hequationTyped hcontext.scoped).2
  have htargetEquationTypeScope :=
    (MiniKernel.DependentPi.HasTypeSum.scoped htargetEquationType hcontext.scoped).1
  have hequationTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.eq (erase type) (erase left) (erase value))
      (.eq (erase type) (erase left) reduced) := by
    exact ⟨.eq (.refl _) (.refl _) hvalueConversion,
      hsourceEquationTypeScope, htargetEquationTypeScope⟩
  have hequationTyped' := MiniKernel.DependentPi.HasTypeSum.convert
    hequationTyped hequationTypeConversion
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.eqRec
    htypeTyped hleftTyped hmotiveTyped hproofTyped hvalueReducedTyped hequationTyped'
  have hresultConversion : MiniKernel.DependentPi.Conv
      (.app (.app (erase motive) reduced) (erase equation))
      (.app (.app (erase motive) (erase value)) (erase equation)) := by
    exact .app (.app (.refl _) hvalueConversion.symm) (.refl _)
  have hsourceResultScope : MiniKernel.Scoped (context.map erase).length
      (.app (.app (erase motive) (erase value)) (erase equation)) := by
    have hmotiveScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hmotiveTyped hcontext.scoped).1
    have hvalueScope : MiniKernel.Scoped (context.map erase).length
        (erase value) := by
      simpa using hvalue.source_scoped hcontext
    have hequationScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hequationTyped hcontext.scoped).1
    exact ⟨⟨hmotiveScope, hvalueScope⟩, hequationScope⟩
  have hresultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.app (.app (erase motive) reduced) (erase equation))
      (.app (.app (erase motive) (erase value)) (erase equation)) :=
    ⟨hresultConversion, hresultScope.2, hsourceResultScope⟩
  have hfinalTyped :=
    MiniKernel.DependentPi.HasTypeSum.convert hrecTyped hresultScopedConversion
  have hsteps := hvalueSteps.map
    (fun next => .eqRec (erase type) (erase left) (erase motive) (erase proof)
      next (erase equation))
    (by intro a b hab; exact .eqRecValue hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.eqRec (erase type) (erase left) (erase motive) (erase proof)
        (erase value) (erase equation))
      (.eqRec (erase type) (erase left) (erase motive) (erase proof)
        reduced (erase equation))
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in the left endpoint of EqRec reduces beneath the
recursor while preserving its inferred result type. -/
theorem RustLetChainInferFragment.eqRecLeft_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {type left motive proof value equation : RustTerm}
    {typeLevel motiveLevel : Nat} {xName eName : String}
    (htype : RustSumInferFragment maxLevel context type (.sort typeLevel))
    (hleft : RustLetChainInferFragment maxLevel context left type)
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi xName type
        (.pi eName (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
          (.sort motiveLevel))))
    (hproof : RustSumInferFragment maxLevel context proof
      (.app (.app motive left) (.refl type left)))
    (hvalue : RustSumInferFragment maxLevel context value type)
    (hequation : RustSumInferFragment maxLevel context equation
      (.eq type left value)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.eqRec type left motive proof value equation))
        (.eqRec (erase type) reduced (erase motive) (erase proof)
          (erase value) (erase equation)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.eqRec (erase type) reduced (erase motive) (erase proof)
          (erase value) (erase equation))
        (erase (.app (.app motive value) equation)) := by
  obtain ⟨reduced, hleftSteps, hleftTyping⟩ := hleft.sound hcontext
  have htypeTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase type) (.sort typeLevel) := by simpa [erase] using htype.sound
  have htypeScope := (MiniKernel.DependentPi.HasTypeSum.scoped
    htypeTyped hcontext.scoped).1
  have hleftReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced (erase type) := by simpa [erase] using hleftTyping
  have hleftSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase left) := by simpa using hleft.source_scoped hcontext
  have hleftTargetScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hleftReducedTyped hcontext.scoped
  have hleftConversion : MiniKernel.DependentPi.Conv (erase left) reduced :=
    hleftSteps.toCompatibleConv.toConv
  have hleftLiftedConversion : MiniKernel.DependentPi.Conv
      (MiniKernel.liftBy 1 0 (erase left)) (MiniKernel.liftBy 1 0 reduced) :=
    hleftConversion.liftBy 1 0
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0))
          (.sort motiveLevel))) := by
    simpa [erase, erase_lift] using hmotive.sound
  let hmotiveType' : CoreTerm := .pi (erase type)
      (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
        (MiniKernel.liftBy 1 0 reduced) (.var 0)) (.sort motiveLevel))
  have hmotiveTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (erase type) (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
        (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel)))
      hmotiveType' := by
    have htypeScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      htypeTyped hcontext.scoped).1
    have htypeLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
        (MiniKernel.liftBy 1 0 (erase type)) := by
      simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
        0 (erase type) htypeScope
    have hleftLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
        (MiniKernel.liftBy 1 0 reduced) := by
      simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
        0 reduced hleftTargetScope.1
    refine ⟨?_, (MiniKernel.DependentPi.HasTypeSum.scoped
        hmotiveTyped hcontext.scoped).2, ?_⟩
    change MiniKernel.DependentPi.Conv
      (.pi (erase type) (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
        (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel)))
      (.pi (erase type) (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
        (MiniKernel.liftBy 1 0 reduced) (.var 0)) (.sort motiveLevel)))
    · exact .pi (.refl _) (.pi
        (.eq (.refl _) hleftLiftedConversion (.refl _)) (.refl _))
    · simpa [hmotiveType', MiniKernel.Scoped, List.length_map] using
        (show MiniKernel.Scoped (context.map erase).length (erase type) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (erase type)) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 reduced) from
          ⟨htypeScope, htypeLiftScope, hleftLiftScope⟩)
  have hmotiveTyped' := MiniKernel.DependentPi.HasTypeSum.convert hmotiveTyped
    hmotiveTypeConversion
  have hproofTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase proof) (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left))) := by
    simpa [erase] using hproof.sound
  have hproofTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left)))
      (.app (.app (erase motive) reduced)
        (.refl (erase type) reduced)) := by
    have hmotiveScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hmotiveTyped' hcontext.scoped).1
    refine ⟨.app (.app (.refl _) hleftConversion)
      (.reflTerm (.refl _) hleftConversion),
      (MiniKernel.DependentPi.HasTypeSum.scoped hproofTyped hcontext.scoped).2,
      ?_⟩
    simpa [MiniKernel.Scoped] using
      (show (MiniKernel.Scoped (context.map erase).length (erase motive) ∧
          MiniKernel.Scoped (context.map erase).length reduced) ∧
        MiniKernel.Scoped (context.map erase).length (erase type) ∧
          MiniKernel.Scoped (context.map erase).length reduced from
        ⟨⟨hmotiveScope, hleftTargetScope.1⟩, htypeScope, hleftTargetScope.1⟩)
  have hproofTyped' := MiniKernel.DependentPi.HasTypeSum.convert hproofTyped
    hproofTypeConversion
  have hvalueTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase type) := by simpa [erase] using hvalue.sound
  have hequationTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase equation) (.eq (erase type) (erase left) (erase value)) := by
    simpa [erase] using hequation.sound
  have hequationTargetTyped := MiniKernel.DependentPi.HasTypeSum.eq
    htypeTyped hleftReducedTyped hvalueTyped
  have hequationTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.eq (erase type) (erase left) (erase value))
      (.eq (erase type) reduced (erase value)) := by
    exact ⟨.eq (.refl _) hleftConversion (.refl _),
      (MiniKernel.DependentPi.HasTypeSum.scoped hequationTyped hcontext.scoped).2,
      (MiniKernel.DependentPi.HasTypeSum.scoped hequationTargetTyped
        hcontext.scoped).1⟩
  have hequationTyped' := MiniKernel.DependentPi.HasTypeSum.convert
    hequationTyped hequationTypeConversion
  have hmotiveTyped'' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 reduced) (.var 0)) (.sort motiveLevel))) := by
    simpa [hmotiveType'] using hmotiveTyped'
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.eqRec
    htypeTyped hleftReducedTyped hmotiveTyped'' hproofTyped' hvalueTyped hequationTyped'
  have hsteps := hleftSteps.map
    (fun next => .eqRec (erase type) next (erase motive) (erase proof)
      (erase value) (erase equation))
    (by intro a b hab; exact .eqRecLeft hab)
  have hfinalTyped := hrecTyped
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.eqRec (erase type) (erase left) (erase motive) (erase proof)
        (erase value) (erase equation))
      (.eqRec (erase type) reduced (erase motive) (erase proof)
        (erase value) (erase equation))
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in the EqRec motive reduces beneath the recursor.
Its proof premise and dependent result type are converted to the reduct. -/
theorem RustLetChainInferFragment.eqRecMotive_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {type left motive proof value equation : RustTerm}
    {typeLevel motiveLevel : Nat} {xName eName : String}
    (htype : RustSumInferFragment maxLevel context type (.sort typeLevel))
    (hleft : RustSumInferFragment maxLevel context left type)
    (hmotive : RustLetChainInferFragment maxLevel context motive
      (.pi xName type
        (.pi eName (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
          (.sort motiveLevel))))
    (hproof : RustSumInferFragment maxLevel context proof
      (.app (.app motive left) (.refl type left)))
    (hvalue : RustSumInferFragment maxLevel context value type)
    (hequation : RustSumInferFragment maxLevel context equation
      (.eq type left value)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.eqRec type left motive proof value equation))
        (.eqRec (erase type) (erase left) reduced (erase proof)
          (erase value) (erase equation)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.eqRec (erase type) (erase left) reduced (erase proof)
          (erase value) (erase equation))
        (erase (.app (.app motive value) equation)) := by
  obtain ⟨reduced, hmotiveSteps, hmotiveTyping⟩ := hmotive.sound hcontext
  have htypeTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase type) (.sort typeLevel) := by simpa [erase] using htype.sound
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (erase type) := by simpa [erase] using hleft.sound
  have hmotiveReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced
      (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel))) := by
    simpa [erase, erase_lift] using hmotiveTyping
  have hproofTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase proof) (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left))) := by
    simpa [erase] using hproof.sound
  have hmotiveConversion : MiniKernel.DependentPi.Conv (erase motive) reduced :=
    hmotiveSteps.toCompatibleConv.toConv
  have hproofTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left)))
      (.app (.app reduced (erase left))
        (.refl (erase type) (erase left))) := by
    have hleftScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hleftTyped hcontext.scoped).1
    have htypeScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      htypeTyped hcontext.scoped).1
    have hproofScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hproofTyped hcontext.scoped).2
    have hmotiveScope : MiniKernel.Scoped (context.map erase).length
        (erase motive) := by simpa using hmotive.source_scoped hcontext
    have hmotiveReducedScope :=
      MiniKernel.DependentPi.HasTypeSum.scoped hmotiveReducedTyped hcontext.scoped
    refine ⟨.app (.app hmotiveConversion (.refl _))
      (.reflTerm (.refl _) (.refl _)), hproofScope, ?_⟩
    simpa [MiniKernel.Scoped] using
      (show (MiniKernel.Scoped (context.map erase).length reduced ∧
          MiniKernel.Scoped (context.map erase).length (erase left)) ∧
        MiniKernel.Scoped (context.map erase).length (erase type) ∧
          MiniKernel.Scoped (context.map erase).length (erase left) from
        ⟨⟨hmotiveReducedScope.1, hleftScope⟩, htypeScope, hleftScope⟩)
  have hproofTyped' := MiniKernel.DependentPi.HasTypeSum.convert hproofTyped
    hproofTypeConversion
  have hvalueTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase type) := by simpa [erase] using hvalue.sound
  have hequationTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase equation) (.eq (erase type) (erase left) (erase value)) := by
    simpa [erase] using hequation.sound
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.eqRec
    htypeTyped hleftTyped hmotiveReducedTyped hproofTyped' hvalueTyped hequationTyped
  have hresultConversion : MiniKernel.DependentPi.Conv
      (.app (.app reduced (erase value)) (erase equation))
      (.app (.app (erase motive) (erase value)) (erase equation)) := by
    exact .app (.app hmotiveConversion.symm (.refl _)) (.refl _)
  have hsourceResultScope : MiniKernel.Scoped (context.map erase).length
      (.app (.app (erase motive) (erase value)) (erase equation)) := by
    have hmotiveScope : MiniKernel.Scoped (context.map erase).length
        (erase motive) := by simpa using hmotive.source_scoped hcontext
    have hvalueScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hvalueTyped hcontext.scoped).1
    have hequationScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hequationTyped hcontext.scoped).1
    exact ⟨⟨hmotiveScope, hvalueScope⟩, hequationScope⟩
  have hresultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.app (.app reduced (erase value)) (erase equation))
      (.app (.app (erase motive) (erase value)) (erase equation)) :=
    ⟨hresultConversion, hresultScope.2, hsourceResultScope⟩
  have hfinalTyped := MiniKernel.DependentPi.HasTypeSum.convert hrecTyped
    hresultScopedConversion
  have hsteps := hmotiveSteps.map
    (fun next => .eqRec (erase type) (erase left) next (erase proof)
      (erase value) (erase equation))
    (by intro a b hab; exact .eqRecMotive hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.eqRec (erase type) (erase left) (erase motive) (erase proof)
        (erase value) (erase equation))
      (.eqRec (erase type) (erase left) reduced (erase proof)
        (erase value) (erase equation))
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in the carrier field of EqRec transports every
carrier-indexed premise to the reduced type before constructing the recursor. -/
theorem RustLetChainInferFragment.eqRecType_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {type left motive proof value equation : RustTerm}
    {typeLevel motiveLevel : Nat} {xName eName : String}
    (htype : RustLetChainInferFragment maxLevel context type (.sort typeLevel))
    (hleft : RustSumInferFragment maxLevel context left type)
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi xName type
        (.pi eName (.eq (lift type 0 1) (lift left 0 1) (.bound 0))
          (.sort motiveLevel))))
    (hproof : RustSumInferFragment maxLevel context proof
      (.app (.app motive left) (.refl type left)))
    (hvalue : RustSumInferFragment maxLevel context value type)
    (hequation : RustSumInferFragment maxLevel context equation
      (.eq type left value)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.eqRec type left motive proof value equation))
        (.eqRec reduced (erase left) (erase motive) (erase proof)
          (erase value) (erase equation)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.eqRec reduced (erase left) (erase motive) (erase proof)
          (erase value) (erase equation))
        (erase (.app (.app motive value) equation)) := by
  obtain ⟨reduced, htypeSteps, htypeTyping⟩ := htype.sound hcontext
  have htypeReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced (.sort typeLevel) := by
    simpa [erase] using htypeTyping
  have htypeSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase type) := by simpa using htype.source_scoped hcontext
  have htypeTargetScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped htypeReducedTyped hcontext.scoped
  have htypeConversion : MiniKernel.DependentPi.Conv (erase type) reduced :=
    htypeSteps.toCompatibleConv.toConv
  have htypeScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (erase type) reduced :=
    ⟨htypeConversion, htypeSourceScope, htypeTargetScope.1⟩
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (erase type) := by simpa [erase] using hleft.sound
  have hleftTyped' := MiniKernel.DependentPi.HasTypeSum.convert hleftTyped
    htypeScopedConversion
  have hvalueTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase value) (erase type) := by simpa [erase] using hvalue.sound
  have hvalueTyped' := MiniKernel.DependentPi.HasTypeSum.convert hvalueTyped
    htypeScopedConversion
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (erase type)
        (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel))) := by
    simpa [erase, erase_lift] using hmotive.sound
  have htypeLiftConversion : MiniKernel.DependentPi.Conv
      (MiniKernel.liftBy 1 0 (erase type)) (MiniKernel.liftBy 1 0 reduced) :=
    htypeConversion.liftBy 1 0
  let hmotiveType' : CoreTerm := .pi reduced
      (.pi (.eq (MiniKernel.liftBy 1 0 reduced)
        (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel))
  have hmotiveTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (erase type) (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
        (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel)))
      hmotiveType' := by
    have htypeLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
        (MiniKernel.liftBy 1 0 reduced) := by
      simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
        0 reduced htypeTargetScope.1
    have hleftScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hleftTyped' hcontext.scoped).1
    have hleftLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
        (MiniKernel.liftBy 1 0 (erase left)) := by
      simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
        0 (erase left) hleftScope
    refine ⟨?_, (MiniKernel.DependentPi.HasTypeSum.scoped
      hmotiveTyped hcontext.scoped).2, ?_⟩
    change MiniKernel.DependentPi.Conv
      (.pi (erase type) (.pi (.eq (MiniKernel.liftBy 1 0 (erase type))
        (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel)))
      (.pi reduced (.pi (.eq (MiniKernel.liftBy 1 0 reduced)
        (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel)))
    · exact .pi htypeConversion (.pi
        (.eq htypeLiftConversion (.refl _) (.refl _)) (.refl _))
    · simpa [hmotiveType', MiniKernel.Scoped, List.length_map] using
        (show MiniKernel.Scoped (context.map erase).length reduced ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 reduced) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (erase left)) from
          ⟨htypeTargetScope.1, htypeLiftScope, hleftLiftScope⟩)
  have hmotiveTyped' := MiniKernel.DependentPi.HasTypeSum.convert hmotiveTyped
    hmotiveTypeConversion
  have hmotiveTyped'' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi reduced
        (.pi (.eq (MiniKernel.liftBy 1 0 reduced)
          (MiniKernel.liftBy 1 0 (erase left)) (.var 0)) (.sort motiveLevel))) := by
    simpa [hmotiveType'] using hmotiveTyped'
  have hproofTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase proof) (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left))) := by
    simpa [erase] using hproof.sound
  have hproofTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.app (.app (erase motive) (erase left))
        (.refl (erase type) (erase left)))
      (.app (.app (erase motive) (erase left))
        (.refl reduced (erase left))) := by
    have hmotiveScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hmotiveTyped'' hcontext.scoped).1
    have hleftScope := (MiniKernel.DependentPi.HasTypeSum.scoped
      hleftTyped' hcontext.scoped).1
    refine ⟨.app (.app (.refl _) (.refl _))
      (.reflTerm htypeConversion (.refl _)),
      (MiniKernel.DependentPi.HasTypeSum.scoped hproofTyped hcontext.scoped).2,
      ?_⟩
    simpa [MiniKernel.Scoped] using
      (show (MiniKernel.Scoped (context.map erase).length (erase motive) ∧
          MiniKernel.Scoped (context.map erase).length (erase left)) ∧
        MiniKernel.Scoped (context.map erase).length reduced ∧
          MiniKernel.Scoped (context.map erase).length (erase left) from
        ⟨⟨hmotiveScope, hleftScope⟩, htypeTargetScope.1, hleftScope⟩)
  have hproofTyped' := MiniKernel.DependentPi.HasTypeSum.convert hproofTyped
    hproofTypeConversion
  have hequationTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase equation) (.eq (erase type) (erase left) (erase value)) := by
    simpa [erase] using hequation.sound
  have hequationTargetTyped := MiniKernel.DependentPi.HasTypeSum.eq
    htypeReducedTyped hleftTyped' hvalueTyped'
  have hequationTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.eq (erase type) (erase left) (erase value))
      (.eq reduced (erase left) (erase value)) := by
    exact ⟨.eq htypeConversion (.refl _) (.refl _),
      (MiniKernel.DependentPi.HasTypeSum.scoped hequationTyped hcontext.scoped).2,
      (MiniKernel.DependentPi.HasTypeSum.scoped hequationTargetTyped
        hcontext.scoped).1⟩
  have hequationTyped' := MiniKernel.DependentPi.HasTypeSum.convert
    hequationTyped hequationTypeConversion
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.eqRec
    htypeReducedTyped hleftTyped' hmotiveTyped'' hproofTyped' hvalueTyped' hequationTyped'
  have hsteps := htypeSteps.map
    (fun next => .eqRec next (erase left) (erase motive) (erase proof)
      (erase value) (erase equation))
    (by intro a b hab; exact .eqRecType hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.eqRec (erase type) (erase left) (erase motive) (erase proof)
        (erase value) (erase equation))
      (.eqRec reduced (erase left) (erase motive) (erase proof)
        (erase value) (erase equation))
    exact hsteps
  · simpa [erase] using hrecTyped

/-- A recursive let-chain in the scrutinee of SumRec reduces beneath the
eliminator and transports the dependent motive result type. -/
theorem RustLetChainInferFragment.sumRecTarget_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {left right motive leftCase rightCase target : RustTerm}
    {leftLevel rightLevel motiveLevel : Nat} {xName : String}
    (hleft : RustSumInferFragment maxLevel context left (.sort leftLevel))
    (hright : RustSumInferFragment maxLevel context right (.sort rightLevel))
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi xName (.sum left right) (.sort motiveLevel)))
    (hleftCase : RustSumInferFragment maxLevel context leftCase
      (.pi "left" left (.app (lift motive 0 1)
        (.inl (lift (.sum left right) 0 1) (.bound 0)))))
    (hrightCase : RustSumInferFragment maxLevel context rightCase
      (.pi "right" right (.app (lift motive 0 1)
        (.inr (lift (.sum left right) 0 1) (.bound 0)))))
    (htarget : RustLetChainInferFragment maxLevel context target (.sum left right)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.sumRec motive leftCase rightCase target))
        (.sumRec (erase motive) (erase leftCase) (erase rightCase) reduced) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.sumRec (erase motive) (erase leftCase) (erase rightCase) reduced)
        (erase (.app motive target)) := by
  obtain ⟨reduced, htargetSteps, htargetTyping⟩ := htarget.sound hcontext
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (.sort leftLevel) := by simpa [erase] using hleft.sound
  have hrightTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase right) (.sort rightLevel) := by simpa [erase] using hright.sound
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)) := by
    simpa [erase] using hmotive.sound
  have hleftCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase leftCase) (.pi (erase left)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hleftCase.sound
  have hrightCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase rightCase) (.pi (erase right)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hrightCase.sound
  have htargetSum : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced (.sum (erase left) (erase right)) := by
    simpa [erase] using htargetTyping
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.sumRec
    hleftTyped hrightTyped hmotiveTyped hleftCaseTyped hrightCaseTyped htargetSum
  have htargetConversion : MiniKernel.DependentPi.Conv (erase target) reduced :=
    htargetSteps.toCompatibleConv.toConv
  have hresultConversion : MiniKernel.DependentPi.Conv
      (.app (erase motive) reduced) (.app (erase motive) (erase target)) :=
    (MiniKernel.DependentPi.Conv.app (.refl _) htargetConversion).symm
  have htargetSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase target) := by simpa using htarget.source_scoped hcontext
  have hmotiveScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hmotiveTyped hcontext.scoped
  have hsourceResultScope : MiniKernel.Scoped (context.map erase).length
      (.app (erase motive) (erase target)) := ⟨hmotiveScope.1, htargetSourceScope⟩
  have htypedResultScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (.app (erase motive) reduced)
      (.app (erase motive) (erase target)) :=
    ⟨hresultConversion, htypedResultScope.2, hsourceResultScope⟩
  have hfinalTyped := MiniKernel.DependentPi.HasTypeSum.convert hrecTyped
    hresultScopedConversion
  have hsteps := htargetSteps.map
    (fun next => .sumRec (erase motive) (erase leftCase) (erase rightCase) next)
    (by intro a b hab; exact .sumRecTarget hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.sumRec (erase motive) (erase leftCase) (erase rightCase) (erase target))
      (.sumRec (erase motive) (erase leftCase) (erase rightCase) reduced)
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- Let-chains in both SumRec handlers reduce beneath the eliminator. Their
dependent handler types stay fixed, so the inferred result type is unchanged. -/
theorem RustLetChainInferFragment.sumRecCases_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {left right motive leftCase rightCase target : RustTerm}
    {leftLevel rightLevel motiveLevel : Nat} {xName : String}
    (hleft : RustSumInferFragment maxLevel context left (.sort leftLevel))
    (hright : RustSumInferFragment maxLevel context right (.sort rightLevel))
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi xName (.sum left right) (.sort motiveLevel)))
    (hleftCase : RustLetChainInferFragment maxLevel context leftCase
      (.pi "left" left (.app (lift motive 0 1)
        (.inl (lift (.sum left right) 0 1) (.bound 0)))))
    (hrightCase : RustLetChainInferFragment maxLevel context rightCase
      (.pi "right" right (.app (lift motive 0 1)
        (.inr (lift (.sum left right) 0 1) (.bound 0)))))
    (htarget : RustSumInferFragment maxLevel context target (.sum left right)) :
    ∃ reducedLeft reducedRight,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.sumRec motive leftCase rightCase target))
        (.sumRec (erase motive) reducedLeft reducedRight (erase target)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.sumRec (erase motive) reducedLeft reducedRight (erase target))
        (erase (.app motive target)) := by
  obtain ⟨reducedLeft, hleftSteps, hleftTyping⟩ := hleftCase.sound hcontext
  obtain ⟨reducedRight, hrightSteps, hrightTyping⟩ := hrightCase.sound hcontext
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (.sort leftLevel) := by simpa [erase] using hleft.sound
  have hrightTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase right) (.sort rightLevel) := by simpa [erase] using hright.sound
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)) := by
    simpa [erase] using hmotive.sound
  have hleftCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedLeft (.pi (erase left)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hleftTyping
  have hrightCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reducedRight (.pi (erase right)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hrightTyping
  have htargetTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) (.sum (erase left) (erase right)) := by
    simpa [erase] using htarget.sound
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.sumRec
    hleftTyped hrightTyped hmotiveTyped hleftCaseTyped hrightCaseTyped htargetTyped
  have hleftSteps' := hleftSteps.map
    (fun next => .sumRec (erase motive) next (erase rightCase) (erase target))
    (by intro a b hab; exact .sumRecLeft hab)
  have hrightSteps' := hrightSteps.map
    (fun next => .sumRec (erase motive) reducedLeft next (erase target))
    (by intro a b hab; exact .sumRecRight hab)
  have hsteps := hleftSteps'.trans hrightSteps'
  refine ⟨reducedLeft, reducedRight, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.sumRec (erase motive) (erase leftCase) (erase rightCase) (erase target))
      (.sumRec (erase motive) reducedLeft reducedRight (erase target))
    exact hsteps
  · simpa [erase] using hrecTyped

/-- A recursive let-chain in the SumRec motive transports both handler types
and the dependent eliminator result type to the reduced motive. -/
theorem RustLetChainInferFragment.sumRecMotive_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {left right motive leftCase rightCase target : RustTerm}
    {leftLevel rightLevel motiveLevel : Nat} {xName : String}
    (hleft : RustSumInferFragment maxLevel context left (.sort leftLevel))
    (hright : RustSumInferFragment maxLevel context right (.sort rightLevel))
    (hmotive : RustLetChainInferFragment maxLevel context motive
      (.pi xName (.sum left right) (.sort motiveLevel)))
    (hleftCase : RustSumInferFragment maxLevel context leftCase
      (.pi "left" left (.app (lift motive 0 1)
        (.inl (lift (.sum left right) 0 1) (.bound 0)))))
    (hrightCase : RustSumInferFragment maxLevel context rightCase
      (.pi "right" right (.app (lift motive 0 1)
        (.inr (lift (.sum left right) 0 1) (.bound 0)))))
    (htarget : RustSumInferFragment maxLevel context target (.sum left right)) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.sumRec motive leftCase rightCase target))
        (.sumRec reduced (erase leftCase) (erase rightCase) (erase target)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.sumRec reduced (erase leftCase) (erase rightCase) (erase target))
        (erase (.app motive target)) := by
  obtain ⟨reduced, hmotiveSteps, hmotiveTyping⟩ := hmotive.sound hcontext
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (.sort leftLevel) := by simpa [erase] using hleft.sound
  have hrightTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase right) (.sort rightLevel) := by simpa [erase] using hright.sound
  have hmotiveReducedTyped : MiniKernel.DependentPi.HasTypeSum
      (context.map erase) reduced
      (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)) := by
    simpa [erase] using hmotiveTyping
  have hmotiveReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hmotiveReducedTyped hcontext.scoped
  have hmotiveConversion : MiniKernel.DependentPi.Conv (erase motive) reduced :=
    hmotiveSteps.toCompatibleConv.toConv
  have hmotiveLiftedConversion : MiniKernel.DependentPi.Conv
      (MiniKernel.liftBy 1 0 (erase motive))
      (MiniKernel.liftBy 1 0 reduced) := hmotiveConversion.liftBy 1 0
  have hleftCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase leftCase) (.pi (erase left)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hleftCase.sound
  have hrightCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase rightCase) (.pi (erase right)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hrightCase.sound
  have hsumScope : MiniKernel.Scoped (context.map erase).length
      (.sum (erase left) (erase right)) := by
    exact (MiniKernel.DependentPi.HasTypeSum.scoped
      (MiniKernel.DependentPi.HasTypeSum.sum hleftTyped hrightTyped)
      hcontext.scoped).1
  have hsumLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) := by
    simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
      0 (.sum (erase left) (erase right)) hsumScope
  have hmotiveReducedLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (MiniKernel.liftBy 1 0 reduced) := by
    simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
      0 reduced hmotiveReducedScope.1
  have hleftCaseTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (erase left) (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0))))
      (.pi (erase left) (.app (MiniKernel.liftBy 1 0 reduced)
        (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0)))) := by
    have hleftScope :=
      (MiniKernel.DependentPi.HasTypeSum.scoped hleftTyped hcontext.scoped).1
    have htargetScope : MiniKernel.Scoped (context.map erase).length
        (.pi (erase left) (.app (MiniKernel.liftBy 1 0 reduced)
          (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
      simpa [MiniKernel.Scoped, List.length_map] using
        (show MiniKernel.Scoped (context.map erase).length (erase left) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 reduced) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) from
          ⟨hleftScope, hmotiveReducedLiftScope, hsumLiftScope⟩)
    exact ⟨.pi (.refl _) (.app hmotiveLiftedConversion (.refl _)),
      (MiniKernel.DependentPi.HasTypeSum.scoped hleftCaseTyped
        hcontext.scoped).2, htargetScope⟩
  have hrightCaseTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (erase right) (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0))))
      (.pi (erase right) (.app (MiniKernel.liftBy 1 0 reduced)
        (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0)))) := by
    have hrightScope :=
      (MiniKernel.DependentPi.HasTypeSum.scoped hrightTyped hcontext.scoped).1
    have htargetScope : MiniKernel.Scoped (context.map erase).length
        (.pi (erase right) (.app (MiniKernel.liftBy 1 0 reduced)
          (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
      simpa [MiniKernel.Scoped, List.length_map] using
        (show MiniKernel.Scoped (context.map erase).length (erase right) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 reduced) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) from
          ⟨hrightScope, hmotiveReducedLiftScope, hsumLiftScope⟩)
    exact ⟨.pi (.refl _) (.app hmotiveLiftedConversion (.refl _)),
      (MiniKernel.DependentPi.HasTypeSum.scoped hrightCaseTyped
        hcontext.scoped).2, htargetScope⟩
  have hleftCaseTargetTyped := MiniKernel.DependentPi.HasTypeSum.convert
    hleftCaseTyped hleftCaseTypeConversion
  have hrightCaseTargetTyped := MiniKernel.DependentPi.HasTypeSum.convert
    hrightCaseTyped hrightCaseTypeConversion
  have htargetTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) (.sum (erase left) (erase right)) := by
    simpa [erase] using htarget.sound
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.sumRec
    hleftTyped hrightTyped hmotiveReducedTyped hleftCaseTargetTyped
    hrightCaseTargetTyped htargetTyped
  have hmotiveSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase motive) := by simpa using hmotive.source_scoped hcontext
  have hresultConversion : MiniKernel.DependentPi.Conv
      (.app reduced (erase target))
      (.app (erase motive) (erase target)) :=
    .app hmotiveConversion.symm (.refl _)
  have hsourceResultScope : MiniKernel.Scoped (context.map erase).length
      (.app (erase motive) (erase target)) :=
    ⟨hmotiveSourceScope, (MiniKernel.DependentPi.HasTypeSum.scoped
      htargetTyped hcontext.scoped).1⟩
  have hresultTargetScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrecTyped hcontext.scoped
  have hresultScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length (.app reduced (erase target))
      (.app (erase motive) (erase target)) :=
    ⟨hresultConversion, hresultTargetScope.2, hsourceResultScope⟩
  have hfinalTyped := MiniKernel.DependentPi.HasTypeSum.convert hrecTyped
    hresultScopedConversion
  have hsteps := hmotiveSteps.map
    (fun next => .sumRec next (erase leftCase) (erase rightCase) (erase target))
    (by intro a b hab; exact .sumRecMotive hab)
  refine ⟨reduced, ?_, ?_⟩
  · change MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (.sumRec (erase motive) (erase leftCase) (erase rightCase) (erase target))
      (.sumRec reduced (erase leftCase) (erase rightCase) (erase target))
    exact hsteps
  · simpa [erase] using hfinalTyped

/-- A recursive let-chain in the left summand of SumRec transports the
motive, both handlers, and scrutinee typing to the reduced summand. -/
theorem RustLetChainInferFragment.sumRecLeft_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {left right motive leftCase rightCase target : RustTerm}
    {leftLevel rightLevel motiveLevel : Nat} {xName : String}
    (hleft : RustLetChainInferFragment maxLevel context left (.sort leftLevel))
    (hright : RustSumInferFragment maxLevel context right (.sort rightLevel))
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi xName (.sum left right) (.sort motiveLevel)))
    (hleftCase : RustSumInferFragment maxLevel context leftCase
      (.pi "left" left (.app (lift motive 0 1)
        (.inl (lift (.sum left right) 0 1) (.bound 0)))))
    (hrightCase : RustSumInferFragment maxLevel context rightCase
      (.pi "right" right (.app (lift motive 0 1)
        (.inr (lift (.sum left right) 0 1) (.bound 0)))))
    (htarget : RustSumInferFragment maxLevel context target (.sum left right)) :
    MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.sumRec motive leftCase rightCase target))
        (.sumRec (erase motive) (erase leftCase) (erase rightCase) (erase target)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.sumRec (erase motive) (erase leftCase) (erase rightCase) (erase target))
        (erase (.app motive target)) := by
  obtain ⟨reduced, hleftSteps, hleftTyping⟩ := hleft.sound hcontext
  have hleftReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced (.sort leftLevel) := by simpa [erase] using hleftTyping
  have hleftSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase left) := by simpa using hleft.source_scoped hcontext
  have hleftReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hleftReducedTyped hcontext.scoped
  have hleftConversion : MiniKernel.DependentPi.Conv (erase left) reduced :=
    hleftSteps.toCompatibleConv.toConv
  have hrightTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase right) (.sort rightLevel) := by simpa [erase] using hright.sound
  have hrightScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrightTyped hcontext.scoped
  have hsumScope : MiniKernel.Scoped (context.map erase).length
      (.sum (erase left) (erase right)) :=
    ⟨hleftSourceScope, hrightScope.1⟩
  have hsumReducedTyped := MiniKernel.DependentPi.HasTypeSum.sum
    hleftReducedTyped hrightTyped
  have hsumReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hsumReducedTyped hcontext.scoped
  have hsumConversion : MiniKernel.DependentPi.Conv
      (.sum (erase left) (erase right)) (.sum reduced (erase right)) :=
    .sum hleftConversion (.refl _)
  have hsumScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.sum (erase left) (erase right)) (.sum reduced (erase right)) :=
    ⟨hsumConversion, hsumScope, hsumReducedScope.1⟩
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)) := by
    simpa [erase] using hmotive.sound
  have hmotiveTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (.sum (erase left) (erase right)) (.sort motiveLevel))
      (.pi (.sum reduced (erase right)) (.sort motiveLevel)) := by
    have htargetScope : MiniKernel.Scoped (context.map erase).length
        (.pi (.sum reduced (erase right)) (.sort motiveLevel)) := by
      exact ⟨hsumReducedScope.1, trivial⟩
    exact ⟨.pi hsumConversion (.refl _),
      (MiniKernel.DependentPi.HasTypeSum.scoped hmotiveTyped hcontext.scoped).2,
      htargetScope⟩
  have hmotiveTyped' := MiniKernel.DependentPi.HasTypeSum.convert hmotiveTyped
    hmotiveTypeConversion
  have hmotiveLiftedConversion : MiniKernel.DependentPi.Conv
      (MiniKernel.liftBy 1 0 (erase motive)) (MiniKernel.liftBy 1 0 (erase motive)) :=
    .refl _
  have hsumLiftedConversion : MiniKernel.DependentPi.Conv
      (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
      (MiniKernel.liftBy 1 0 (.sum reduced (erase right))) :=
    hsumConversion.liftBy 1 0
  have hleftCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase leftCase) (.pi (erase left)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hleftCase.sound
  have hrightCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase rightCase) (.pi (erase right)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hrightCase.sound
  have hleftLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (MiniKernel.liftBy 1 0 reduced) := by
    simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
      0 reduced hleftReducedScope.1
  have hsumReducedLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (MiniKernel.liftBy 1 0 (.sum reduced (erase right))) := by
    simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
      0 (.sum reduced (erase right)) hsumReducedScope.1
  have hmotiveLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (MiniKernel.liftBy 1 0 (erase motive)) := by
    simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
      0 (erase motive) ((MiniKernel.DependentPi.HasTypeSum.scoped
        hmotiveTyped' hcontext.scoped).1)
  have hleftCaseTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (erase left) (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0))))
      (.pi reduced (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inl (MiniKernel.liftBy 1 0 (.sum reduced (erase right))) (.var 0)))) := by
    have htargetScope : MiniKernel.Scoped (context.map erase).length
        (.pi reduced (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inl (MiniKernel.liftBy 1 0 (.sum reduced (erase right))) (.var 0)))) := by
      simpa [MiniKernel.Scoped, List.length_map] using
        (show MiniKernel.Scoped (context.map erase).length reduced ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (erase motive)) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (.sum reduced (erase right))) from
          ⟨hleftReducedScope.1, hmotiveLiftScope, hsumReducedLiftScope⟩)
    exact ⟨.pi hleftConversion
      (.app (.refl _) (.inl hsumLiftedConversion (.refl _))),
      (MiniKernel.DependentPi.HasTypeSum.scoped hleftCaseTyped
        hcontext.scoped).2, htargetScope⟩
  have hrightCaseTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (erase right) (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0))))
      (.pi (erase right) (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inr (MiniKernel.liftBy 1 0 (.sum reduced (erase right))) (.var 0)))) := by
    have hrightLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
        (MiniKernel.liftBy 1 0 (erase right)) := by
      simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
        0 (erase right) hrightScope.1
    have htargetScope : MiniKernel.Scoped (context.map erase).length
        (.pi (erase right) (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inr (MiniKernel.liftBy 1 0 (.sum reduced (erase right))) (.var 0)))) := by
      simpa [MiniKernel.Scoped, List.length_map] using
        (show MiniKernel.Scoped (context.map erase).length (erase right) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (erase motive)) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (.sum reduced (erase right))) from
          ⟨hrightScope.1, hmotiveLiftScope, hsumReducedLiftScope⟩)
    exact ⟨.pi (.refl _) (.app (.refl _)
      (.inr hsumLiftedConversion (.refl _))),
      (MiniKernel.DependentPi.HasTypeSum.scoped hrightCaseTyped
        hcontext.scoped).2, htargetScope⟩
  have hleftCaseTyped' := MiniKernel.DependentPi.HasTypeSum.convert hleftCaseTyped
    hleftCaseTypeConversion
  have hrightCaseTyped' := MiniKernel.DependentPi.HasTypeSum.convert hrightCaseTyped
    hrightCaseTypeConversion
  have htargetTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) (.sum (erase left) (erase right)) := by
    simpa [erase] using htarget.sound
  have htargetTyped' := MiniKernel.DependentPi.HasTypeSum.convert htargetTyped
    hsumScopedConversion
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.sumRec
    hleftReducedTyped hrightTyped hmotiveTyped' hleftCaseTyped' hrightCaseTyped'
    htargetTyped'
  refine ⟨?_, ?_⟩
  · exact .refl _
  · simpa [erase] using hrecTyped

/-- A recursive let-chain in the right summand of SumRec transports the
motive, both handlers, and scrutinee typing to the reduced summand. -/
theorem RustLetChainInferFragment.sumRecRight_sound {maxLevel : Nat}
    {context : RustContext}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {left right motive leftCase rightCase target : RustTerm}
    {leftLevel rightLevel motiveLevel : Nat} {xName : String}
    (hleft : RustSumInferFragment maxLevel context left (.sort leftLevel))
    (hright : RustLetChainInferFragment maxLevel context right (.sort rightLevel))
    (hmotive : RustSumInferFragment maxLevel context motive
      (.pi xName (.sum left right) (.sort motiveLevel)))
    (hleftCase : RustSumInferFragment maxLevel context leftCase
      (.pi "left" left (.app (lift motive 0 1)
        (.inl (lift (.sum left right) 0 1) (.bound 0)))))
    (hrightCase : RustSumInferFragment maxLevel context rightCase
      (.pi "right" right (.app (lift motive 0 1)
        (.inr (lift (.sum left right) 0 1) (.bound 0)))))
    (htarget : RustSumInferFragment maxLevel context target (.sum left right)) :
    MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase (.sumRec motive leftCase rightCase target))
        (.sumRec (erase motive) (erase leftCase) (erase rightCase) (erase target)) ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (.sumRec (erase motive) (erase leftCase) (erase rightCase) (erase target))
        (erase (.app motive target)) := by
  obtain ⟨reduced, hrightSteps, hrightTyping⟩ := hright.sound hcontext
  have hleftTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase left) (.sort leftLevel) := by simpa [erase] using hleft.sound
  have hleftScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hleftTyped hcontext.scoped
  have hrightReducedTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      reduced (.sort rightLevel) := by simpa [erase] using hrightTyping
  have hrightSourceScope : MiniKernel.Scoped (context.map erase).length
      (erase right) := by simpa using hright.source_scoped hcontext
  have hrightReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hrightReducedTyped hcontext.scoped
  have hrightConversion : MiniKernel.DependentPi.Conv (erase right) reduced :=
    hrightSteps.toCompatibleConv.toConv
  have hsumScope : MiniKernel.Scoped (context.map erase).length
      (.sum (erase left) (erase right)) :=
    ⟨hleftScope.1, hrightSourceScope⟩
  have hsumReducedTyped := MiniKernel.DependentPi.HasTypeSum.sum
    hleftTyped hrightReducedTyped
  have hsumReducedScope :=
    MiniKernel.DependentPi.HasTypeSum.scoped hsumReducedTyped hcontext.scoped
  have hsumConversion : MiniKernel.DependentPi.Conv
      (.sum (erase left) (erase right)) (.sum (erase left) reduced) :=
    .sum (.refl _) hrightConversion
  have hsumScopedConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.sum (erase left) (erase right)) (.sum (erase left) reduced) :=
    ⟨hsumConversion, hsumScope, hsumReducedScope.1⟩
  have hmotiveTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase motive) (.pi (.sum (erase left) (erase right)) (.sort motiveLevel)) := by
    simpa [erase] using hmotive.sound
  have hmotiveTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (.sum (erase left) (erase right)) (.sort motiveLevel))
      (.pi (.sum (erase left) reduced) (.sort motiveLevel)) := by
    have htargetScope : MiniKernel.Scoped (context.map erase).length
        (.pi (.sum (erase left) reduced) (.sort motiveLevel)) := by
      exact ⟨hsumReducedScope.1, trivial⟩
    exact ⟨.pi hsumConversion (.refl _),
      (MiniKernel.DependentPi.HasTypeSum.scoped hmotiveTyped hcontext.scoped).2,
      htargetScope⟩
  have hmotiveTyped' := MiniKernel.DependentPi.HasTypeSum.convert hmotiveTyped
    hmotiveTypeConversion
  have hmotiveLiftedConversion : MiniKernel.DependentPi.Conv
      (MiniKernel.liftBy 1 0 (erase motive)) (MiniKernel.liftBy 1 0 (erase motive)) :=
    .refl _
  have hsumLiftedConversion : MiniKernel.DependentPi.Conv
      (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
      (MiniKernel.liftBy 1 0 (.sum (erase left) reduced)) :=
    hsumConversion.liftBy 1 0
  have hleftCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase leftCase) (.pi (erase left)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hleftCase.sound
  have hrightCaseTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase rightCase) (.pi (erase right)
        (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right)))
            (.var 0)))) := by
    simpa [erase, erase_lift] using hrightCase.sound
  have hrightLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (MiniKernel.liftBy 1 0 reduced) := by
    simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
      0 reduced hrightReducedScope.1
  have hsumReducedLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (MiniKernel.liftBy 1 0 (.sum (erase left) reduced)) := by
    simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
      0 (.sum (erase left) reduced) hsumReducedScope.1
  have hmotiveLiftScope : MiniKernel.Scoped ((context.map erase).length + 1)
      (MiniKernel.liftBy 1 0 (erase motive)) := by
    simpa using MiniKernel.liftBy_preserves_scoped 1 (context.map erase).length
      0 (erase motive) ((MiniKernel.DependentPi.HasTypeSum.scoped
        hmotiveTyped' hcontext.scoped).1)
  have hleftCaseTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (erase left) (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0))))
      (.pi (erase left) (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) reduced)) (.var 0)))) := by
    have htargetScope : MiniKernel.Scoped (context.map erase).length
        (.pi (erase left) (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inl (MiniKernel.liftBy 1 0 (.sum (erase left) reduced)) (.var 0)))) := by
      have hleftScope :=
        (MiniKernel.DependentPi.HasTypeSum.scoped hleftTyped hcontext.scoped).1
      simpa [MiniKernel.Scoped, List.length_map] using
        (show MiniKernel.Scoped (context.map erase).length (erase left) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (erase motive)) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (.sum (erase left) reduced)) from
          ⟨hleftScope, hmotiveLiftScope, hsumReducedLiftScope⟩)
    exact ⟨.pi (.refl _) (.app (.refl _)
      (.inl hsumLiftedConversion (.refl _))),
      (MiniKernel.DependentPi.HasTypeSum.scoped hleftCaseTyped
        hcontext.scoped).2, htargetScope⟩
  have hrightCaseTypeConversion : MiniKernel.DependentPi.ScopedConv
      (context.map erase).length
      (.pi (erase right) (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) (erase right))) (.var 0))))
      (.pi reduced (.app (MiniKernel.liftBy 1 0 (erase motive))
        (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) reduced)) (.var 0)))) := by
    have htargetScope : MiniKernel.Scoped (context.map erase).length
        (.pi reduced (.app (MiniKernel.liftBy 1 0 (erase motive))
          (.inr (MiniKernel.liftBy 1 0 (.sum (erase left) reduced)) (.var 0)))) := by
      simpa [MiniKernel.Scoped, List.length_map] using
        (show MiniKernel.Scoped (context.map erase).length reduced ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (erase motive)) ∧
          MiniKernel.Scoped ((context.map erase).length + 1)
            (MiniKernel.liftBy 1 0 (.sum (erase left) reduced)) from
          ⟨hrightReducedScope.1, hmotiveLiftScope, hsumReducedLiftScope⟩)
    exact ⟨.pi hrightConversion (.app (.refl _)
      (.inr hsumLiftedConversion (.refl _))),
      (MiniKernel.DependentPi.HasTypeSum.scoped hrightCaseTyped
        hcontext.scoped).2, htargetScope⟩
  have hleftCaseTyped' := MiniKernel.DependentPi.HasTypeSum.convert hleftCaseTyped
    hleftCaseTypeConversion
  have hrightCaseTyped' := MiniKernel.DependentPi.HasTypeSum.convert hrightCaseTyped
    hrightCaseTypeConversion
  have htargetTyped : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase target) (.sum (erase left) (erase right)) := by
    simpa [erase] using htarget.sound
  have htargetTyped' := MiniKernel.DependentPi.HasTypeSum.convert htargetTyped
    hsumScopedConversion
  have hrecTyped := MiniKernel.DependentPi.HasTypeSum.sumRec
    hleftTyped hrightReducedTyped hmotiveTyped' hleftCaseTyped' hrightCaseTyped'
    htargetTyped'
  exact ⟨.refl _, by simpa [erase] using hrecTyped⟩

/-- The recursive root-let chain result transports through an arbitrary
well-typed runtime context, instantiating both reduct and inferred type. -/
theorem RustLetChainInferFragment.sound_runtimeContext {maxLevel : Nat}
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    {term inferred : RustTerm}
    (hinfer : RustLetChainInferFragment maxLevel (contextTypes context)
      term inferred) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase term) reduced ∧
      MiniKernel.DependentPi.HasTypeSum (instantiatedRuntimeContext context)
        (instantiateRuntimeTerm context reduced)
        (instantiateRuntimeTerm context (erase inferred)) := by
  have hcontextTypes : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes context).map erase) := by
    rw [erase_contextTypes]
    exact hcontext.toContextOKSum
  obtain ⟨reduced, hsteps, htyping⟩ := hinfer.sound hcontextTypes
  rw [erase_contextTypes] at htyping
  exact ⟨reduced, hsteps,
    hcontext.instantiation_preserves_typing htyping⟩

/-- Root-let chain inference soundness composes with certified globals and
local entries, eliminating the need for callers to supply the combined
runtime-context invariant separately. -/
theorem RustLetChainInferFragment.sound_underLocals
    {environment : RustEnvironment} {locals : RustRuntimeContext}
    (hlocals : CertifiedLocalRuntimeContext environment locals)
    {maxLevel : Nat} {term inferred : RustTerm}
    (hinfer : RustLetChainInferFragment maxLevel
      (contextTypes (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)) term inferred) :
    ∃ reduced,
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
        (erase term) reduced ∧
      MiniKernel.DependentPi.HasTypeSum
        (instantiatedRuntimeContext
          (resolveLocalRuntimeContext environment locals ++
            resolvedRuntimeContext environment))
        (instantiateRuntimeTerm
          (resolveLocalRuntimeContext environment locals ++
            resolvedRuntimeContext environment) reduced)
        (instantiateRuntimeTerm
          (resolveLocalRuntimeContext environment locals ++
            resolvedRuntimeContext environment) (erase inferred)) := by
  exact hinfer.sound_runtimeContext hlocals.combined_contextOK

/-- The root-let zeta-substitution argument also accepts the full Sum
inference fragment, including dependent Sum elimination. -/
theorem RustSumInferFragment.let_root_sound {maxLevel : Nat}
    {context : RustContext} (hcontext :
      MiniKernel.DependentPi.ContextOKSum (context.map erase))
    {name : String} {type value body inferred : RustTerm} {level : Nat}
    (htype : RustSumInferFragment maxLevel context type (.sort level))
    (hvalue : RustSumInferFragment maxLevel context value type)
    (hbody : RustSumInferFragment maxLevel (type :: context) body inferred) :
    ∃ reduced,
      MiniKernel.DependentPi.WhnfRootStep
        (erase (.letE name type value body)) reduced ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase) reduced
        (erase (substTop value inferred)) := by
  have htypeTyping := htype.sound
  have htypeScoped := (MiniKernel.DependentPi.HasTypeSum.scoped
    htypeTyping (MiniKernel.DependentPi.ContextOKSum.scoped hcontext)).1
  have hbodyTyping : MiniKernel.DependentPi.HasTypeSum
      (erase type :: context.map erase) (erase body) (erase inferred) := by
    simpa using hbody.sound
  have hvalueTyping : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (MiniKernel.liftBy 0 0 (erase value))
      (MiniKernel.liftBy 0 0 (erase type)) := by
    simpa only [MiniKernel.liftBy_zero] using hvalue.sound
  have hbodySubstituted :=
    MiniKernel.DependentPi.ContextSubstitution.subst_preserves_typing_sum
      (MiniKernel.DependentPi.ContextSubstitution.remove (context.map erase))
      hcontext htypeScoped hvalueTyping hbodyTyping
  have hstep : MiniKernel.DependentPi.WhnfRootStep
      (erase (.letE name type value body))
      (MiniKernel.substTop (erase value) (erase body)) := by
    simpa [erase] using MiniKernel.DependentPi.WhnfRootStep.letE
      (erase type) (erase value) (erase body)
  refine ⟨MiniKernel.substTop (erase value) (erase body), hstep, ?_⟩
  simpa [MiniKernel.substTop, erase_substTop] using hbodySubstituted

/-- Root-let inference reduct soundness also holds over a well-typed runtime
context with stored local definitions. The result is transported through the
same context instantiation used by mixed-trace preservation. -/
theorem RustSumInferFragment.let_root_sound_runtimeContext {maxLevel : Nat}
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    {name : String} {type value body inferred : RustTerm} {level : Nat}
    (htype : RustSumInferFragment maxLevel (contextTypes context)
      type (.sort level))
    (hvalue : RustSumInferFragment maxLevel (contextTypes context) value type)
    (hbody : RustSumInferFragment maxLevel
      (type :: contextTypes context) body inferred) :
    ∃ reduced,
      MiniKernel.DependentPi.WhnfRootStep
        (erase (.letE name type value body)) reduced ∧
      MiniKernel.DependentPi.HasTypeSum
        (instantiatedRuntimeContext context)
        (instantiateRuntimeTerm context reduced)
        (instantiateRuntimeTerm context (erase (substTop value inferred))) := by
  have hcontextTypes : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes context).map erase) := by
    rw [erase_contextTypes]
    exact hcontext.toContextOKSum
  obtain ⟨reduced, hstep, htyping⟩ :=
    RustSumInferFragment.let_root_sound hcontextTypes htype hvalue hbody
  rw [erase_contextTypes] at htyping
  exact ⟨reduced, hstep,
    hcontext.instantiation_preserves_typing htyping⟩

/-- Compose root-let reduct soundness with successful global validation and
recursive local-entry certificates. This yields an instantiated typing result
directly in the mixed local/global context used by the runtime evaluator. -/
theorem RustSumInferFragment.let_root_sound_underLocals
    {environment : RustEnvironment}
    {locals : RustRuntimeContext}
    (hlocals : CertifiedLocalRuntimeContext environment locals)
    {maxLevel : Nat} {name : String}
    {type value body inferred : RustTerm} {level : Nat}
    (htype : RustSumInferFragment maxLevel
      (contextTypes (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)) type (.sort level))
    (hvalue : RustSumInferFragment maxLevel
      (contextTypes (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)) value type)
    (hbody : RustSumInferFragment maxLevel
      (type :: contextTypes (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)) body inferred) :
    ∃ reduced,
      MiniKernel.DependentPi.WhnfRootStep
        (erase (.letE name type value body)) reduced ∧
      MiniKernel.DependentPi.HasTypeSum
        (instantiatedRuntimeContext
          (resolveLocalRuntimeContext environment locals ++
            resolvedRuntimeContext environment))
        (instantiateRuntimeTerm
          (resolveLocalRuntimeContext environment locals ++
            resolvedRuntimeContext environment) reduced)
        (instantiateRuntimeTerm
          (resolveLocalRuntimeContext environment locals ++
            resolvedRuntimeContext environment)
          (erase (substTop value inferred))) := by
  exact RustSumInferFragment.let_root_sound_runtimeContext
    hlocals.combined_contextOK htype hvalue hbody

/-- Algorithm-shaped formation evidence for contexts created by assumption
binders. Each domain must itself infer to a sort in the preceding context. -/
inductive RustAssumptionContextFragment (maxLevel : Nat) :
    RustContext → Prop where
  | nil : RustAssumptionContextFragment maxLevel []
  | extend {context : RustContext} {domain : RustTerm} {level : Nat} :
      RustAssumptionContextFragment maxLevel context →
      RustSumInferFragment maxLevel context domain (.sort level) →
      RustAssumptionContextFragment maxLevel (domain :: context)

/-- Successful algorithm-shaped assumption-context formation supplies the
empty-global local certificate consumed by mixed-trace preservation. -/
theorem RustAssumptionContextFragment.toCertifiedLocalRuntimeContext
    {maxLevel : Nat} {context : RustContext}
    (hcontext : RustAssumptionContextFragment maxLevel context) :
    CertifiedLocalRuntimeContext [] (assumptionRuntimeContext context) := by
  induction hcontext with
  | nil => exact .nil .nil
  | @extend context domain level hprior hdomain ih =>
      refine CertifiedLocalRuntimeContext.extend (level := level) ih ?_ ?_
      · have hcontextTypes := erase_resolvedAssumptionRuntimeContext context
        rw [hcontextTypes]
        simp only [resolveGlobalNames_nil]
        exact hdomain.sound
      · intro value hvalue
        simp [assumptionRuntimeContext] at hvalue

/-- Empty-environment algorithm-shaped sort inference supplies the public
`sort_of` success contract, including raw source closure. -/
theorem RustInferFragment.successfulSortOf_empty {maxLevel : Nat}
    {term : RustTerm} {level : Nat}
    (hinfer : RustInferFragment maxLevel [] term (.sort level)) :
    SuccessfulSortOf [] term level := by
  have htyped := hinfer.sound
  have hscoped := MiniKernel.DependentPi.HasTypeSum.scoped htyped
    MiniKernel.DependentPi.ContextScoped.nil
  refine .returnsSort ?_ ?_
  · simpa [erase] using hscoped.1
  · simpa [erase, resolveGlobalNames_nil, resolvedRuntimeContext, runtimeEnvironmentContext,
      eraseRuntimeContextTypes] using htyped

/-- Inference-fragment soundness lifts to the public sort contract in an
arbitrary resolved global context. The raw source closure premise remains
explicit because name resolution can otherwise turn an open bound index into
a global-context variable. -/
theorem RustInferFragment.successfulSortOf_resolvedContext {maxLevel : Nat}
    {environment : RustEnvironment} {term : RustTerm} {level : Nat}
    (hinfer : RustInferFragment maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 term) (.sort level))
    (hclosed : MiniKernel.Scoped 0 (erase term)) :
    SuccessfulSortOf environment term level := by
  refine .returnsSort hclosed ?_
  simpa [erase, erase_contextTypes] using hinfer.sound

/-- Empty-environment inference plus a modeled successful type comparison
supplies the complete public `check` contract. The expected type is separately
proved to inhabit a sort, matching the executable checker's validation order. -/
theorem RustInferFragment.successfulCheck_empty {maxLevel : Nat}
    {term inferred expected : RustTerm} {level : Nat}
    (hinfer : RustInferFragment maxLevel [] term inferred)
    (hconversion : MiniKernel.DependentPi.ScopedConv 0
      (erase inferred) (erase expected))
    (hexpected : MiniKernel.DependentPi.HasTypeSum []
      (erase expected) (.sort level)) :
    SuccessfulCheck [] term expected := by
  have htyped := hinfer.sound
  have hchecked : MiniKernel.DependentPi.HasTypeSum []
      (erase term) (erase expected) := .convert htyped hconversion
  have htermScope := MiniKernel.DependentPi.HasTypeSum.scoped htyped
    MiniKernel.DependentPi.ContextScoped.nil
  have hexpectedScope := MiniKernel.DependentPi.HasTypeSum.scoped hexpected
    MiniKernel.DependentPi.ContextScoped.nil
  refine SuccessfulCheck.returnsUnit (level := level) ?_ ?_ ?_ ?_
  · simpa [erase] using htermScope.1
  · simpa [erase] using hexpectedScope.1
  · simpa [erase, resolveGlobalNames_nil, resolvedRuntimeContext, runtimeEnvironmentContext,
      eraseRuntimeContextTypes] using hexpected
  · simpa [erase, resolveGlobalNames_nil, resolvedRuntimeContext, runtimeEnvironmentContext,
      eraseRuntimeContextTypes] using hchecked

/-- The algorithm-shaped inference relation supplies the public `check`
contract over resolved globals when both recursive inference results and the
successful conversion are available. This preserves the checker's separate
expected-type validation and the raw closed-input boundary. -/
theorem RustInferFragment.successfulCheck_resolvedContext {maxLevel : Nat}
    {environment : RustEnvironment} {term inferred expected : RustTerm}
    {level : Nat}
    (hinfer : RustInferFragment maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 term) inferred)
    (hconversion : MiniKernel.DependentPi.ScopedConv
      ((contextTypes (resolvedRuntimeContext environment)).map erase).length
      (erase inferred) (erase (resolveGlobalNames environment 0 expected)))
    (hexpected : RustInferFragment maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 expected) (.sort level))
    (htermClosed : MiniKernel.Scoped 0 (erase term))
    (hexpectedClosed : MiniKernel.Scoped 0 (erase expected)) :
    SuccessfulCheck environment term expected := by
  have htyped := hinfer.sound
  have hchecked := MiniKernel.DependentPi.HasTypeSum.convert htyped hconversion
  refine .returnsUnit (level := level) htermClosed hexpectedClosed ?_ ?_
  · simpa [erase, erase_contextTypes] using hexpected.sound
  · simpa [erase, erase_contextTypes] using hchecked

/-- A direct successful result from the Lean primitive inference evaluator
supplies the public sort contract over resolved globals. This removes the
intermediate inference-fragment premise for the evaluator's covered branch
subset. -/
theorem rustInferPrimitive_successfulSortOf_resolvedContext {maxLevel : Nat}
    {environment : RustEnvironment} {term : RustTerm} {level : Nat}
    (hresult : rustInferPrimitive maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 term) = some (.sort level))
    (hclosed : MiniKernel.Scoped 0 (erase term)) :
    SuccessfulSortOf environment term level := by
  exact RustInferFragment.successfulSortOf_resolvedContext
    (rustInferPrimitive_sound hresult) hclosed

/-- Two successful primitive-inference results plus modeled conversion yield
the public check contract over resolved globals. The expected type's separate
sort validation and both raw-closure conditions remain explicit. -/
theorem rustInferPrimitive_successfulCheck_resolvedContext {maxLevel : Nat}
    {environment : RustEnvironment} {term expected inferred : RustTerm}
    {level : Nat}
    (hvalue : rustInferPrimitive maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 term) = some inferred)
    (hconversion : MiniKernel.DependentPi.ScopedConv
      ((contextTypes (resolvedRuntimeContext environment)).map erase).length
      (erase inferred) (erase (resolveGlobalNames environment 0 expected)))
    (hexpected : rustInferPrimitive maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 expected) = some (.sort level))
    (htermClosed : MiniKernel.Scoped 0 (erase term))
    (hexpectedClosed : MiniKernel.Scoped 0 (erase expected)) :
    SuccessfulCheck environment term expected := by
  exact RustInferFragment.successfulCheck_resolvedContext
    (rustInferPrimitive_sound hvalue) hconversion
    (rustInferPrimitive_sound hexpected) htermClosed hexpectedClosed

/-- A successful recursive Sum-aware reference inference result yields the
public sort contract when run on globally resolved syntax in a certified
environment. This composes executable-shaped recursion, name resolution,
context well-formedness, and fragment soundness. -/
theorem rustInferPrimitiveSumTree_successfulSortOf_resolvedContext
    {maxLevel : Nat} {environment : RustEnvironment} {term : RustTerm} {level : Nat}
    (hcert : CertifiedGlobalEnvironment environment)
    (hresult : rustInferPrimitiveSumTree maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 term) = some (.sort level))
    (hclosed : MiniKernel.Scoped 0 (erase term)) :
    SuccessfulSortOf environment term level := by
  have hcontext : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes (resolvedRuntimeContext environment)).map erase) := by
    simpa [erase_contextTypes] using hcert.runtimeContextOK.toContextOKSum
  have hinfer := rustInferPrimitiveSumTree_sound hcontext hresult
  refine .returnsSort hclosed ?_
  simpa [erase, erase_contextTypes] using hinfer.sound

/-- Exact-result recursive Sum inference composes to the public check
contract over certified globals. As in the executable checker, this slice
requires separate successful inference of the expected type. Its comparison
case is the exact erased result; conversion-driven checks remain covered by
the lower-level contract with an explicit scoped-conversion witness. -/
theorem rustInferPrimitiveSumTree_successfulCheck_exact_resolvedContext
    {maxLevel : Nat} {environment : RustEnvironment}
    {term expected inferred : RustTerm} {level : Nat}
    (hcert : CertifiedGlobalEnvironment environment)
    (hvalue : rustInferPrimitiveSumTree maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 term) = some inferred)
    (hmatch : erase inferred = erase (resolveGlobalNames environment 0 expected))
    (hexpected : rustInferPrimitiveSumTree maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 expected) = some (.sort level))
    (htermClosed : MiniKernel.Scoped 0 (erase term))
    (hexpectedClosed : MiniKernel.Scoped 0 (erase expected)) :
    SuccessfulCheck environment term expected := by
  have hcontext : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes (resolvedRuntimeContext environment)).map erase) := by
    simpa [erase_contextTypes] using hcert.runtimeContextOK.toContextOKSum
  have hvalueTyping := (rustInferPrimitiveSumTree_sound hcontext hvalue).sound
  have hexpectedTyping := (rustInferPrimitiveSumTree_sound hcontext hexpected).sound
  have hchecked : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment 0 term))
      (erase (resolveGlobalNames environment 0 expected)) := by
    simpa [erase, erase_contextTypes, hmatch] using hvalueTyping
  refine .returnsUnit (level := level) htermClosed hexpectedClosed ?_ ?_
  · simpa [erase, erase_contextTypes] using hexpectedTyping
  · exact hchecked

/-- Algorithm-shaped evidence for validating a sequence of global
declarations. A definition records inference of its annotation and body plus
the successful conversion used by public `check`; all source terms retain the
pre-resolution closedness requirement. -/
inductive RustFragmentValidationTrace (maxLevel : Nat) : RustEnvironment → Prop where
  | nil : RustFragmentValidationTrace maxLevel []
  | axiomDecl {environment : RustEnvironment} {name : String} {ty : RustTerm}
      {level : Nat} :
      RustFragmentValidationTrace maxLevel environment →
      lookupDeclaration environment name = none →
      RustInferFragment maxLevel (contextTypes (resolvedRuntimeContext environment))
        (resolveGlobalNames environment 0 ty) (.sort level) →
      MiniKernel.Scoped 0 (erase ty) →
      RustFragmentValidationTrace maxLevel (environment ++ [(name, .axiom ty)])
  | definitionDecl {environment : RustEnvironment} {name : String}
      {ty value inferred : RustTerm} {level : Nat} :
      RustFragmentValidationTrace maxLevel environment →
      lookupDeclaration environment name = none →
      RustInferFragment maxLevel (contextTypes (resolvedRuntimeContext environment))
        (resolveGlobalNames environment 0 ty) (.sort level) →
      RustInferFragment maxLevel (contextTypes (resolvedRuntimeContext environment))
        (resolveGlobalNames environment 0 value) inferred →
      MiniKernel.DependentPi.ScopedConv
        ((contextTypes (resolvedRuntimeContext environment)).map erase).length
        (erase inferred) (erase (resolveGlobalNames environment 0 ty)) →
      MiniKernel.Scoped 0 (erase ty) →
      MiniKernel.Scoped 0 (erase value) →
      RustFragmentValidationTrace maxLevel (environment ++ [(name, .defn ty value)])

/-- Each modeled declaration-validation step yields the semantic validation
contract, so a sequence of algorithm-shaped results certifies the resulting
global environment. This remains conditional on modeled inference and
conversion evidence, not on executable Rust/C# returns. -/
theorem RustFragmentValidationTrace.sound {maxLevel : Nat}
    {environment : RustEnvironment}
    (htrace : RustFragmentValidationTrace maxLevel environment) :
    SuccessfulValidationTrace environment := by
  induction htrace with
  | nil => exact .nil
  | @axiomDecl environment name ty level hprior hfresh hinfer hclosed ih =>
      exact .append ih hfresh
        (.validatedAxiom (RustInferFragment.successfulSortOf_resolvedContext
          hinfer hclosed))
  | @definitionDecl environment name ty value inferred level hprior hfresh htype hvalue
      hconversion htypeClosed hvalueClosed ih =>
      exact .append ih hfresh (.validatedDefinition
        (RustInferFragment.successfulCheck_resolvedContext hvalue hconversion htype
          hvalueClosed htypeClosed))

/-- Algorithm-shaped declaration evidence composes into the certified global
environment invariant used by name resolution and global reduction. -/
theorem RustFragmentValidationTrace.certifiedEnvironment {maxLevel : Nat}
    {environment : RustEnvironment}
    (htrace : RustFragmentValidationTrace maxLevel environment) :
    CertifiedGlobalEnvironment environment :=
  htrace.sound.certifiedEnvironment

/-- Application case of Rust synthesis. The hypotheses model recursive results
and the conversions establishing Pi shape and argument compatibility. The
executable WHNF and definitional-equality procedures remain separate. -/
inductive RustAppInfer (maxLevel : Nat) (context : RustContext) :
    RustTerm → RustTerm → Prop where
  | app {fn arg domain codomain fnType argType : RustTerm} :
      RustInferFragment maxLevel context fn fnType →
      MiniKernel.DependentPi.ScopedConv (context.length) (erase fnType)
        (.pi (erase domain) (erase codomain)) →
      RustInferFragment maxLevel context arg argType →
      MiniKernel.DependentPi.ScopedConv (context.length) (erase argType)
        (erase domain) →
      RustAppInfer maxLevel context (.app fn arg) (substTop arg codomain)

/-- Application preserves dependent substitution under erasure once the
synthesized function and argument types are convertible to the required Pi
and domain types. -/
theorem RustAppInfer.sound {maxLevel : Nat} {context : RustContext}
    {term inferred : RustTerm} (hinfer : RustAppInfer maxLevel context term inferred) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase term) (erase inferred) := by
  cases hinfer with
  | app hfn hfnConv harg hargConv =>
      rename_i fn arg domain codomain fnType argType
      rw [erase_substTop]
      have hfnConv' : MiniKernel.DependentPi.ScopedConv
          (context.map erase).length (erase fnType)
          (.pi (erase domain) (erase codomain)) := by simpa using hfnConv
      have hargConv' : MiniKernel.DependentPi.ScopedConv
          (context.map erase).length (erase argType) (erase domain) := by
        simpa using hargConv
      have hfn' : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase fn) (.pi (erase domain) (erase codomain)) :=
        .convert hfn.soundConv hfnConv'
      have harg' : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase arg) (erase domain) :=
        .convert harg.soundConv hargConv'
      exact erased_application_rule_sum context _ _ _ _ (.base hfn') (.base harg')

/-- In the empty global context, a conversion-aware application derivation plus
an expected type inhabiting a sort gives the public successful-check contract.
This includes the checker's separate validation of the expected type. -/
theorem RustAppInfer.successfulCheck_empty {maxLevel : Nat}
    {term inferred expected : RustTerm} {level : Nat}
    (hinfer : RustAppInfer maxLevel [] term inferred)
    (hconversion : MiniKernel.DependentPi.ScopedConv 0
      (erase inferred) (erase expected))
    (hexpected : MiniKernel.DependentPi.HasTypeSum []
      (erase expected) (.sort level)) :
    SuccessfulCheck [] term expected := by
  have htyped := hinfer.sound
  have hchecked : MiniKernel.DependentPi.HasTypeSum []
      (erase term) (erase expected) := .convert htyped hconversion
  have htermScope := MiniKernel.DependentPi.HasTypeSum.scoped htyped
    MiniKernel.DependentPi.ContextScoped.nil
  have hexpectedScope := MiniKernel.DependentPi.HasTypeSum.scoped hexpected
    MiniKernel.DependentPi.ContextScoped.nil
  refine SuccessfulCheck.returnsUnit (level := level) ?_ ?_ ?_ ?_
  · simpa [erase] using htermScope.1
  · simpa [erase] using hexpectedScope.1
  · simpa [erase, resolveGlobalNames_nil, resolvedRuntimeContext,
      runtimeEnvironmentContext, eraseRuntimeContextTypes] using hexpected
  · simpa [erase, resolveGlobalNames_nil, resolvedRuntimeContext,
      runtimeEnvironmentContext, eraseRuntimeContextTypes] using hchecked

/-- Sum-extended application inference uses the same scoped conversion
premises, but recursive results may now include Sum formation and injections. -/
inductive RustSumAppInfer (maxLevel : Nat) (context : RustContext) :
    RustTerm → RustTerm → Prop where
  | app {fn arg domain codomain fnType argType : RustTerm} :
      RustSumInferFragment maxLevel context fn fnType →
      MiniKernel.DependentPi.ScopedConv (context.length) (erase fnType)
        (.pi (erase domain) (erase codomain)) →
      RustSumInferFragment maxLevel context arg argType →
      MiniKernel.DependentPi.ScopedConv (context.length) (erase argType)
        (erase domain) →
      RustSumAppInfer maxLevel context (.app fn arg) (substTop arg codomain)

theorem RustSumAppInfer.sound {maxLevel : Nat} {context : RustContext}
    {term inferred : RustTerm} (hinfer : RustSumAppInfer maxLevel context term inferred) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase term) (erase inferred) := by
  cases hinfer with
  | app hfn hfnConv harg hargConv =>
      rename_i fn arg domain codomain fnType argType
      rw [erase_substTop]
      have hfnConv' : MiniKernel.DependentPi.ScopedConv
          (context.map erase).length (erase fnType)
          (.pi (erase domain) (erase codomain)) := by simpa using hfnConv
      have hargConv' : MiniKernel.DependentPi.ScopedConv
          (context.map erase).length (erase argType) (erase domain) := by
        simpa using hargConv
      have hfn' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase fn) (.pi (erase domain) (erase codomain)) :=
        .convert hfn.sound hfnConv'
      have harg' : MiniKernel.DependentPi.HasTypeSum (context.map erase)
          (erase arg) (erase domain) :=
        .convert harg.sound hargConv'
      exact erased_application_rule_sum context fn arg domain codomain hfn' harg'

/-- Sum-extended application derivations also produce the empty-environment
public successful-check contract, once the result converts to the expected
type and that expected type is checked to inhabit a sort. -/
theorem RustSumAppInfer.successfulCheck_empty {maxLevel : Nat}
    {term inferred expected : RustTerm} {level : Nat}
    (hinfer : RustSumAppInfer maxLevel [] term inferred)
    (hconversion : MiniKernel.DependentPi.ScopedConv 0
      (erase inferred) (erase expected))
    (hexpected : MiniKernel.DependentPi.HasTypeSum []
      (erase expected) (.sort level)) :
    SuccessfulCheck [] term expected := by
  have htyped := hinfer.sound
  have hchecked : MiniKernel.DependentPi.HasTypeSum []
      (erase term) (erase expected) := .convert htyped hconversion
  have htermScope := MiniKernel.DependentPi.HasTypeSum.scoped htyped
    MiniKernel.DependentPi.ContextScoped.nil
  have hexpectedScope := MiniKernel.DependentPi.HasTypeSum.scoped hexpected
    MiniKernel.DependentPi.ContextScoped.nil
  refine SuccessfulCheck.returnsUnit (level := level) ?_ ?_ ?_ ?_
  · simpa [erase] using htermScope.1
  · simpa [erase] using hexpectedScope.1
  · simpa [erase, resolveGlobalNames_nil, resolvedRuntimeContext,
      runtimeEnvironmentContext, eraseRuntimeContextTypes] using hexpected
  · simpa [erase, resolveGlobalNames_nil, resolvedRuntimeContext,
      runtimeEnvironmentContext, eraseRuntimeContextTypes] using hchecked

/-- Erasing after resolving names and substituting a top-level binder is the
same as Lean substitution on the resolved argument and the body resolved one
binder deeper. -/
theorem erase_resolved_substTop (environment : RustEnvironment)
    (replacement term : RustTerm) :
    erase (resolveGlobalNames environment 0 (substTop replacement term)) =
      MiniKernel.substTop
        (erase (resolveGlobalNames environment 0 replacement))
        (erase (resolveGlobalNames environment 1 term)) := by
  rw [show substTop replacement term = substAt replacement term 0 by rfl]
  rw [resolveGlobalNames_substAt]
  rw [erase_substAt]
  rfl

/-- A Rust-shaped beta redex contracts by `substTop`; erasure of that
operation and Lean's conversion-closed beta-preservation theorem show the
contracted executable term retains its type. -/
theorem erased_beta_application_preserves_typing (context : RustContext)
    (domain body argument : RustTerm) (ty : MiniKernel.Term)
    (hctx : MiniKernel.DependentPi.ContextOKConv (context.map erase))
    (hredex : MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (.app (.lam (erase domain) (erase body)) (erase argument)) ty) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase (substTop argument body)) ty := by
  rw [erase_substTop]
  exact MiniKernel.DependentPi.beta_application_preserves_typing_conv hctx hredex

/-- Beta preservation after global-name resolution. This theorem connects a
named Rust redex to the Lean de Bruijn beta theorem, including the extra binder
depth used to resolve references in the lambda body. -/
theorem erased_resolved_beta_application_preserves_typing
    (environment : RustEnvironment) (context : List MiniKernel.Term)
    (domain body argument : RustTerm) (ty : MiniKernel.Term)
    (hctx : MiniKernel.DependentPi.ContextOKConv context)
    (hredex : MiniKernel.DependentPi.HasTypeConv context
      (.app
        (.lam (erase (resolveGlobalNames environment 0 domain))
          (erase (resolveGlobalNames environment 1 body)))
        (erase (resolveGlobalNames environment 0 argument))
      ) ty) :
    MiniKernel.DependentPi.HasTypeConv context
      (erase (resolveGlobalNames environment 0 (substTop argument body))) ty := by
  rw [erase_resolved_substTop]
  exact MiniKernel.DependentPi.beta_application_preserves_typing_conv hctx hredex

/-- Let preservation after name resolution. The value and let type are
resolved in the outer context, while the body and its type are resolved one
binder deeper; conversion-closed context substitution then types both the
contracted body and its inferred type. -/
theorem erased_resolved_let_result_typing
    (environment : RustEnvironment) (context : List MiniKernel.Term)
    (type value body bodyType : RustTerm)
    (hctx : MiniKernel.DependentPi.ContextOKConv context)
    (hvalue : MiniKernel.DependentPi.HasTypeConv context
      (erase (resolveGlobalNames environment 0 value))
      (erase (resolveGlobalNames environment 0 type)))
    (hbody : MiniKernel.DependentPi.HasTypeConv
      (erase (resolveGlobalNames environment 0 type) :: context)
      (erase (resolveGlobalNames environment 1 body))
      (erase (resolveGlobalNames environment 1 bodyType))) :
    MiniKernel.DependentPi.HasTypeConv context
      (erase (resolveGlobalNames environment 0 (substTop value body)))
      (erase (resolveGlobalNames environment 0 (substTop value bodyType))) := by
  have htypeScoped : MiniKernel.Scoped context.length
      (erase (resolveGlobalNames environment 0 type)) :=
    (MiniKernel.DependentPi.HasTypeConv.scoped hvalue hctx.scoped).2
  have hreplacement : MiniKernel.DependentPi.HasTypeConv context
      (MiniKernel.liftBy 0 0 (erase (resolveGlobalNames environment 0 value)))
      (MiniKernel.liftBy 0 0 (erase (resolveGlobalNames environment 0 type))) := by
    simpa only [MiniKernel.liftBy_zero] using hvalue
  have hsubst := MiniKernel.DependentPi.ContextSubstitution.subst_preserves_typing_conv
    (MiniKernel.DependentPi.ContextSubstitution.remove context)
    hctx htypeScoped hreplacement hbody
  rw [erase_resolved_substTop, erase_resolved_substTop]
  exact hsubst

/-- Let-inference slice. It records the inferred value type and its
definitional conversion to the annotation, then infers the body in the
extended type context. The executable conversion and fuel simulations remain
separate obligations. -/
inductive RustLetInfer (maxLevel : Nat) (context : RustContext) :
    RustTerm → RustTerm → Prop where
  | letE {name : String} {type value valueType body bodyType : RustTerm}
      {level : Nat} :
      RustInferFragment maxLevel context type (.sort level) →
      RustInferFragment maxLevel context value valueType →
      MiniKernel.DependentPi.ScopedConv (context.length)
        (erase valueType) (erase type) →
      RustInferFragment maxLevel (type :: context) body bodyType →
      RustLetInfer maxLevel context (.letE name type value body)
        (substTop value bodyType)

/-- The contracted body has the inferred result type even when the value's
synthesized type only converts to the let annotation. -/
theorem RustLetInfer.sound_contracts {maxLevel : Nat} {context : RustContext}
    {term inferred : RustTerm}
    (hctx : MiniKernel.DependentPi.ContextOKConv (context.map erase))
    (hinfer : RustLetInfer maxLevel context term inferred) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase (match term with
        | .letE _ _ value body => substTop value body
        | other => other))
      (erase inferred) := by
  cases hinfer with
  | letE htype hvalue hconversion hbody =>
      rename_i name type value valueType body bodyType level
      have hconversion' : MiniKernel.DependentPi.ScopedConv
          (context.map erase).length (erase valueType) (erase type) := by
        simpa using hconversion
      have hvalueTyped : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase value) (erase type) :=
        MiniKernel.DependentPi.HasTypeConv.convert hvalue.soundConv hconversion'
      have hvalue' : MiniKernel.DependentPi.HasTypeConv (context.map erase)
          (erase (resolveGlobalNames [] 0 value))
          (erase (resolveGlobalNames [] 0 type)) := by
        simpa only [resolveGlobalNames_nil] using hvalueTyped
      have hbody' : MiniKernel.DependentPi.HasTypeConv
          (erase (resolveGlobalNames [] 0 type) :: context.map erase)
          (erase (resolveGlobalNames [] 1 body))
          (erase (resolveGlobalNames [] 1 bodyType)) := by
        simpa only [List.map_cons, resolveGlobalNames_nil] using hbody.soundConv
      have hresult := erased_resolved_let_result_typing [] (context.map erase)
        type value body bodyType hctx hvalue' hbody'
      simpa only [resolveGlobalNames_nil] using hresult

/-- Exact primitive let inference is sound for the zeta-contracted subject
and the type returned by Rust's inference rule. -/
theorem rustInferPrimitiveLet_contract_typed {maxLevel : Nat}
    {context : RustContext} (hcontext :
      MiniKernel.DependentPi.ContextOKConv (context.map erase))
    {name : String} {type value body inferred : RustTerm}
    (hresult : rustInferPrimitiveLet maxLevel context name type value body =
      some inferred) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase (substTop value body)) (erase inferred) := by
  unfold rustInferPrimitiveLet at hresult
  cases htypeResult : rustInferPrimitive maxLevel context type with
  | none => simp [htypeResult] at hresult
  | some typeResult =>
      cases typeResult with
      | sort level =>
          by_cases hvalue : rustInferPrimitive maxLevel context value == some type
          · have hvalueResult : rustInferPrimitive maxLevel context value = some type :=
              beq_iff_eq.mp hvalue
            cases hbodyResult : rustInferPrimitive maxLevel (type :: context) body with
            | none => simp [htypeResult, hvalue, hbodyResult] at hresult
            | some bodyType =>
                simp [htypeResult, hvalue, hbodyResult] at hresult
                cases hresult
                have htypeFragment := rustInferPrimitive_sound htypeResult
                have hvalueFragment := rustInferPrimitive_sound hvalueResult
                have hbodyFragment := rustInferPrimitive_sound hbodyResult
                have htypeScoped : MiniKernel.Scoped context.length (erase type) := by
                  simpa using MiniKernel.DependentPi.HasTypeConv.scoped
                    htypeFragment.soundConv hcontext.scoped |>.1
                have hvalueScoped : MiniKernel.Scoped context.length (erase type) := by
                  simpa using MiniKernel.DependentPi.HasTypeConv.scoped
                    hvalueFragment.soundConv hcontext.scoped |>.2
                have hconversion : MiniKernel.DependentPi.ScopedConv
                    context.length (erase type) (erase type) := by
                  exact ⟨.refl _, hvalueScoped, htypeScoped⟩
                exact RustLetInfer.sound_contracts hcontext
                  (RustLetInfer.letE (name := name) htypeFragment hvalueFragment
                    hconversion hbodyFragment)
          · simp [htypeResult, hvalue] at hresult
      | _ => simp [htypeResult] at hresult

/-- Root contractions implemented by Rust WHNF whose result is substitution
through the term. -/
inductive RustRootStep : RustTerm → RustTerm → Prop where
  | beta (name : String) (domain body argument : RustTerm) :
      RustRootStep (.app (.lam name domain body) argument)
        (substTop argument body)
  | letE (name : String) (type value body : RustTerm) :
      RustRootStep (.letE name type value body) (substTop value body)
  | eqRecRefl (type left motive proof value reflType reflValue : RustTerm) :
      RustRootStep
        (.eqRec type left motive proof value (.refl reflType reflValue)) proof
  | fstPair (type first second : RustTerm) :
      RustRootStep (.fst (.pair type first second)) first
  | sndPair (type first second : RustTerm) :
      RustRootStep (.snd (.pair type first second)) second
  | sigmaRecPair (sigmaTy motive branch pairTy first second : RustTerm) :
      RustRootStep (.sigmaRec sigmaTy motive branch (.pair pairTy first second))
        (.app (.app branch first) second)
  | sumRecInl (motive left right sumType value : RustTerm) :
      RustRootStep (.sumRec motive left right (.inl sumType value)) (.app left value)
  | sumRecInr (motive left right sumType value : RustTerm) :
      RustRootStep (.sumRec motive left right (.inr sumType value)) (.app right value)
  | unitRecStar (motive proof : RustTerm) :
      RustRootStep (.unitRec motive proof .star) proof
  | natRecZero (motive base step : RustTerm) :
      RustRootStep (.natRec motive base step .zero) base
  | natRecSucc (motive base step number : RustTerm) :
      RustRootStep (.natRec motive base step (.succ number))
        (.app (.app step number) (.natRec motive base step number))
  | natRecNumeralZero (motive base step : RustTerm) :
      RustRootStep (.natRec motive base step (.natLit 0)) base
  | natRecNumeralSucc (motive base step : RustTerm) (number : Nat) :
      RustRootStep (.natRec motive base step (.natLit (number + 1)))
        (.app (.app step (.natLit number))
          (.natRec motive base step (.natLit number)))

/-- Root contraction is functional: each executable redex has one result. -/
theorem RustRootStep.deterministic {source target₁ target₂ : RustTerm}
    (h₁ : RustRootStep source target₁) (h₂ : RustRootStep source target₂) :
    target₁ = target₂ := by
  cases h₁ <;> cases h₂ <;> simp_all [substTop]

/-- Name resolution preserves every syntax-only evaluator contraction.
Substitution redexes use `resolveGlobalNames_substAt`, so constants embedded
under binders are shifted consistently with the resolved body. -/
theorem RustRootStep.resolveNames
    {environment : RustEnvironment} {source target : RustTerm}
    (hstep : RustRootStep source target) :
    RustRootStep (resolveGlobalNames environment 0 source)
      (resolveGlobalNames environment 0 target) := by
  cases hstep with
  | beta name domain body argument =>
      have hresolve := resolveGlobalNames_substAt environment argument body 0
      change RustRootStep
        (.app (.lam name (resolveGlobalNames environment 0 domain)
          (resolveGlobalNames environment 1 body))
          (resolveGlobalNames environment 0 argument))
        (resolveGlobalNames environment 0 (substAt argument body 0))
      rw [hresolve]
      exact .beta name (resolveGlobalNames environment 0 domain)
        (resolveGlobalNames environment 1 body)
        (resolveGlobalNames environment 0 argument)
  | letE name type value body =>
      have hresolve := resolveGlobalNames_substAt environment value body 0
      change RustRootStep
        (.letE name (resolveGlobalNames environment 0 type)
          (resolveGlobalNames environment 0 value)
          (resolveGlobalNames environment 1 body))
        (resolveGlobalNames environment 0 (substAt value body 0))
      rw [hresolve]
      exact .letE name (resolveGlobalNames environment 0 type)
        (resolveGlobalNames environment 0 value)
        (resolveGlobalNames environment 1 body)
  | eqRecRefl => exact .eqRecRefl _ _ _ _ _ _ _
  | fstPair => exact .fstPair _ _ _
  | sndPair => exact .sndPair _ _ _
  | sigmaRecPair => exact .sigmaRecPair _ _ _ _ _ _
  | sumRecInl => exact .sumRecInl _ _ _ _ _
  | sumRecInr => exact .sumRecInr _ _ _ _ _
  | unitRecStar => exact .unitRecStar _ _
  | natRecZero => exact .natRecZero _ _ _
  | natRecSucc => exact .natRecSucc _ _ _ _
  | natRecNumeralZero => exact .natRecNumeralZero _ _ _
  | natRecNumeralSucc => exact .natRecNumeralSucc _ _ _ _

/-- Syntax-only root contractions commute with name resolution at any local
depth. The depth-parametric form is required when an evaluator trace runs
inside a local runtime context. -/
theorem RustRootStep.resolveNamesAtDepth
    {environment : RustEnvironment} (depth : Nat)
    {source target : RustTerm} (hstep : RustRootStep source target) :
    RustRootStep (resolveGlobalNames environment depth source)
      (resolveGlobalNames environment depth target) := by
  cases hstep with
  | beta name domain body argument =>
      have hresolve := resolveGlobalNames_substAt_atDepth environment
        argument body depth 0 (Nat.zero_le _)
      change RustRootStep
        (.app (.lam name (resolveGlobalNames environment depth domain)
          (resolveGlobalNames environment (depth + 1) body))
          (resolveGlobalNames environment depth argument))
        (resolveGlobalNames environment depth (substAt argument body 0))
      rw [hresolve]
      exact .beta name (resolveGlobalNames environment depth domain)
        (resolveGlobalNames environment (depth + 1) body)
        (resolveGlobalNames environment depth argument)
  | letE name type value body =>
      have hresolve := resolveGlobalNames_substAt_atDepth environment
        value body depth 0 (Nat.zero_le _)
      change RustRootStep
        (.letE name (resolveGlobalNames environment depth type)
          (resolveGlobalNames environment depth value)
          (resolveGlobalNames environment (depth + 1) body))
        (resolveGlobalNames environment depth (substAt value body 0))
      rw [hresolve]
      exact .letE name (resolveGlobalNames environment depth type)
        (resolveGlobalNames environment depth value)
        (resolveGlobalNames environment (depth + 1) body)
  | eqRecRefl => exact .eqRecRefl _ _ _ _ _ _ _
  | fstPair => exact .fstPair _ _ _
  | sndPair => exact .sndPair _ _ _
  | sigmaRecPair => exact .sigmaRecPair _ _ _ _ _ _
  | sumRecInl => exact .sumRecInl _ _ _ _ _
  | sumRecInr => exact .sumRecInr _ _ _ _ _
  | unitRecStar => exact .unitRecStar _ _
  | natRecZero => exact .natRecZero _ _ _
  | natRecSucc => exact .natRecSucc _ _ _ _
  | natRecNumeralZero => exact .natRecNumeralZero _ _ _
  | natRecNumeralSucc => exact .natRecNumeralSucc _ _ _ _

/-- Executable shape of the syntax-only root contractions used by WHNF.
Recursive evaluation of function/target positions and environment lookup are
handled by the surrounding evaluator, not by this one-step branch function. -/
def rustRootContract : RustTerm → Option RustTerm
  | .app (.lam _ _ body) argument => some (substTop argument body)
  | .letE _ _ value body => some (substTop value body)
  | .eqRec _ _ _ proof _ (.refl _ _) => some proof
  | .fst (.pair _ first _) => some first
  | .snd (.pair _ _ second) => some second
  | .sigmaRec _ _ branch (.pair _ first second) =>
      some (.app (.app branch first) second)
  | .sumRec _ left _ (.inl _ value) => some (.app left value)
  | .sumRec _ _ right (.inr _ value) => some (.app right value)
  | .unitRec _ proof .star => some proof
  | .natRec _ base _ .zero => some base
  | .natRec motive base step (.succ number) =>
      some (.app (.app step number) (.natRec motive base step number))
  | .natRec _ base _ (.natLit 0) => some base
  | .natRec motive base step (.natLit (number + 1)) =>
      some (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number)))
  | _ => none

/-- The branch function implements every modeled syntax root contraction. -/
theorem RustRootStep.to_rustRootContract {source target : RustTerm}
    (h : RustRootStep source target) : rustRootContract source = some target := by
  cases h <;> rfl

/-- Conversely, every successful syntax root-branch result is a modeled
contraction. Thus the option-valued branch function and `RustRootStep` agree
exactly, including the compact numeral cases. -/
theorem RustRootStep.of_rustRootContract {source target : RustTerm}
    (h : rustRootContract source = some target) : RustRootStep source target := by
  cases source with
  | app fn argument =>
      cases fn with
      | lam name domain body =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .beta name domain body argument
      | _ => simp [rustRootContract] at h
  | letE name type value body =>
      have heq := Option.some.inj (by simpa [rustRootContract] using h)
      cases heq
      exact .letE name type value body
  | eqRec type left motive proof value equation =>
      cases equation with
      | refl reflType reflValue =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .eqRecRefl _ _ _ _ _ _ _
      | _ => simp [rustRootContract] at h
  | fst pair =>
      cases pair with
      | pair type first second =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .fstPair _ _ _
      | _ => simp [rustRootContract] at h
  | snd pair =>
      cases pair with
      | pair type first second =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .sndPair _ _ _
      | _ => simp [rustRootContract] at h
  | sigmaRec sigmaTy motive branch targetTerm =>
      cases targetTerm with
      | pair pairTy first second =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .sigmaRecPair sigmaTy motive branch pairTy first second
      | _ => simp [rustRootContract] at h
  | sumRec motive left right targetTerm =>
      cases targetTerm with
      | inl sumType value =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .sumRecInl motive left right sumType value
      | inr sumType value =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .sumRecInr motive left right sumType value
      | _ => simp [rustRootContract] at h
  | unitRec motive proof targetTerm =>
      cases targetTerm with
      | star =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .unitRecStar _ _
      | _ => simp [rustRootContract] at h
  | natRec motive base step targetTerm =>
      cases targetTerm with
      | zero =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .natRecZero _ _ _
      | succ number =>
          have heq := Option.some.inj (by simpa [rustRootContract] using h)
          cases heq
          exact .natRecSucc motive base step number
      | natLit number =>
          cases number with
          | zero =>
              have heq := Option.some.inj (by simpa [rustRootContract] using h)
              cases heq
              exact .natRecNumeralZero _ _ _
          | succ predecessor =>
              have heq := Option.some.inj (by simpa [rustRootContract] using h)
              cases heq
              exact .natRecNumeralSucc motive base step predecessor
      | _ => simp [rustRootContract] at h
  | _ => simp [rustRootContract] at h

/-- Erasure sends the Rust beta and let contractions to Lean `HeadStep`. -/
theorem erase_rootStep {source target : RustTerm} (h : RustRootStep source target) :
    MiniKernel.DependentPi.HeadStep (erase source) (erase target) := by
  cases h with
  | beta name domain body argument =>
      simpa [erase, erase_substTop] using
        (MiniKernel.DependentPi.HeadStep.beta (erase domain) (erase body) (erase argument))
  | letE name type value body =>
      simpa [erase, erase_substTop] using
        (MiniKernel.DependentPi.HeadStep.letE (erase type) (erase value) (erase body))
  | eqRecRefl =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.eqRecRefl _ _ _ _ _ _ _)
  | fstPair =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.fstPair _ _ _)
  | sndPair =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.sndPair _ _ _)
  | sigmaRecPair sigmaTy motive branch pairTy first second =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.sigmaRecPair (erase sigmaTy) (erase pairTy)
          (erase motive) (erase branch) (erase first) (erase second))
  | sumRecInl motive left right sumType value =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.sumRecInl (erase motive) (erase left)
          (erase right) (erase sumType) (erase value))
  | sumRecInr motive left right sumType value =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.sumRecInr (erase motive) (erase left)
          (erase right) (erase sumType) (erase value))
  | unitRecStar =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.unitRecStar _ _)
  | natRecZero =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.natRecZero _ _ _)
  | natRecSucc motive base step number =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.natRecSucc (erase motive) (erase base)
          (erase step) (erase number))
  | natRecNumeralZero =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.natRecNumeralZero _ _ _)
  | natRecNumeralSucc motive base step number =>
      simpa [erase] using
        (MiniKernel.DependentPi.HeadStep.natRecNumeralSucc (erase motive) (erase base)
          (erase step) number)

/-- Rust root contractions erase to the root-only Lean evaluator relation. -/
theorem erase_rootStep_toWhnfRootStep {source target : RustTerm}
    (h : RustRootStep source target) :
    MiniKernel.DependentPi.WhnfRootStep (erase source) (erase target) := by
  cases h with
  | beta name domain body argument =>
      simpa [erase, erase_substTop] using
        (MiniKernel.DependentPi.WhnfRootStep.beta (erase domain) (erase body)
          (erase argument))
  | letE name type value body =>
      simpa [erase, erase_substTop] using
        (MiniKernel.DependentPi.WhnfRootStep.letE (erase type) (erase value) (erase body))
  | eqRecRefl =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.eqRecRefl _ _ _ _ _ _ _)
  | fstPair =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.fstPair _ _ _)
  | sndPair =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.sndPair _ _ _)
  | sigmaRecPair sigmaTy motive branch pairTy first second =>
      simpa [erase] using
        (MiniKernel.DependentPi.WhnfRootStep.sigmaRecPair (erase sigmaTy) (erase pairTy)
          (erase motive) (erase branch) (erase first) (erase second))
  | sumRecInl motive left right sumType value =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.sumRecInl
        (erase motive) (erase left) (erase right) (erase sumType) (erase value))
  | sumRecInr motive left right sumType value =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.sumRecInr
        (erase motive) (erase left) (erase right) (erase sumType) (erase value))
  | unitRecStar =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.unitRecStar _ _)
  | natRecZero =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.natRecZero _ _ _)
  | natRecSucc motive base step number =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.natRecSucc
        (erase motive) (erase base) (erase step) (erase number))
  | natRecNumeralZero =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.natRecNumeralZero _ _ _)
  | natRecNumeralSucc motive base step number =>
      simpa [erase] using (MiniKernel.DependentPi.WhnfRootStep.natRecNumeralSucc
        (erase motive) (erase base) (erase step) number)

/-- Every syntax-only Lean root contraction has a Rust root-step witness on
canonical reifications, with exactly the same erased target. -/
theorem RustRootStep.of_whnfRootStep {source target : MiniKernel.Term}
    (hstep : MiniKernel.DependentPi.WhnfRootStep source target) :
    ∃ rustTarget, RustRootStep (reify source) rustTarget ∧ erase rustTarget = target := by
  cases hstep with
  | beta domain body arg =>
      refine ⟨substTop (reify arg) (reify body), .beta "" (reify domain)
        (reify body) (reify arg), ?_⟩
      simpa only [erase_substTop, erase_reify]
  | letE ty value body =>
      refine ⟨substTop (reify value) (reify body), .letE "" (reify ty)
        (reify value) (reify body), ?_⟩
      simpa only [erase_substTop, erase_reify]
  | eqRecRefl ty left motive proof value reflType reflValue =>
      refine ⟨reify target, .eqRecRefl (reify ty) (reify left) (reify motive)
        (reify target) (reify value) (reify reflType) (reify reflValue), ?_⟩
      simp [erase, reify]
  | fstPair ty first second =>
      refine ⟨reify target, .fstPair (reify ty) (reify target) (reify second), ?_⟩
      simp [erase, reify]
  | sndPair ty first second =>
      refine ⟨reify target, .sndPair (reify ty) (reify first) (reify target), ?_⟩
      simp [erase, reify]
  | sigmaRecPair sigmaTy pairTy motive branch first second =>
      refine ⟨.app (.app (reify branch) (reify first)) (reify second),
        .sigmaRecPair (reify sigmaTy) (reify motive) (reify branch)
          (reify pairTy) (reify first) (reify second), ?_⟩
      simp [erase, reify]
  | sumRecInl motive left right ty value =>
      refine ⟨.app (reify left) (reify value),
        .sumRecInl (reify motive) (reify left) (reify right) (reify ty) (reify value), ?_⟩
      simp [erase, reify]
  | sumRecInr motive left right ty value =>
      refine ⟨.app (reify right) (reify value),
        .sumRecInr (reify motive) (reify left) (reify right) (reify ty) (reify value), ?_⟩
      simp [erase, reify]
  | unitRecStar motive proof =>
      refine ⟨reify target, .unitRecStar (reify motive) (reify target), ?_⟩
      simp [erase, reify]
  | natRecZero motive base step =>
      refine ⟨reify target, .natRecZero (reify motive) (reify target) (reify step), ?_⟩
      simp [erase, reify]
  | natRecSucc motive base step number =>
      refine ⟨.app (.app (reify step) (reify number))
        (.natRec (reify motive) (reify base) (reify step) (reify number)),
        .natRecSucc (reify motive) (reify base) (reify step) (reify number), ?_⟩
      simp [erase, reify]
  | natRecNumeralZero motive base step =>
      refine ⟨reify target, .natRecNumeralZero (reify motive) (reify target) (reify step), ?_⟩
      simp [erase, reify]
  | natRecNumeralSucc motive base step number =>
      refine ⟨.app (.app (reify step) (.natLit number))
        (.natRec (reify motive) (reify base) (reify step) (.natLit number)),
        .natRecNumeralSucc (reify motive) (reify base) (reify step) number, ?_⟩
      simp [erase, reify]

/- Instantiating local definitions is a composition of capture-avoiding
substitutions. The independent HeadStep substitution theorem transports every
syntax-directed root contraction through this composition. -/
theorem instantiateRuntimeTermAux_preserves_headStep
    (context : RustRuntimeContext) (cutoff : Nat)
    {source target : MiniKernel.Term}
    (hstep : MiniKernel.DependentPi.HeadStep source target) :
    MiniKernel.DependentPi.HeadStep
      (instantiateRuntimeTermAux context cutoff source)
      (instantiateRuntimeTermAux context cutoff target) := by
  induction context generalizing cutoff source target with
  | nil => simpa [instantiateRuntimeTermAux] using hstep
  | cons entry older ih =>
      cases hvalue : entry.value with
      | none =>
          simpa [instantiateRuntimeTermAux, hvalue] using
            ih (cutoff + 1) hstep
      | some value =>
          simpa [instantiateRuntimeTermAux, hvalue] using
            ih cutoff (hstep.substAt (erase value) cutoff)

theorem RustRootStep.instantiate_preserves_HeadStep
    {context : RustRuntimeContext} {source target : RustTerm}
    (hstep : RustRootStep source target) :
    MiniKernel.DependentPi.HeadStep
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  have herased := erase_rootStep hstep
  simpa [instantiateRuntimeTerm] using
    instantiateRuntimeTermAux_preserves_headStep context 0 herased

/-- Local-context instantiation also preserves root-only reductions, without
introducing the extra successor-field steps permitted by `HeadStep`. -/
theorem instantiateRuntimeTermAux_preserves_WhnfRootStep
    (context : RustRuntimeContext) (cutoff : Nat)
    {source target : MiniKernel.Term}
    (hstep : MiniKernel.DependentPi.WhnfRootStep source target) :
    MiniKernel.DependentPi.WhnfRootStep
      (instantiateRuntimeTermAux context cutoff source)
      (instantiateRuntimeTermAux context cutoff target) := by
  induction context generalizing cutoff source target with
  | nil => simpa [instantiateRuntimeTermAux] using hstep
  | cons entry older ih =>
      cases hvalue : entry.value with
      | none =>
          simpa [instantiateRuntimeTermAux, hvalue] using
            ih (cutoff + 1) hstep
      | some value =>
          simpa [instantiateRuntimeTermAux, hvalue] using
            ih cutoff (hstep.substAt (erase value) cutoff)

theorem RustRootStep.instantiate_preserves_WhnfRootStep
    {context : RustRuntimeContext} {source target : RustTerm}
    (hstep : RustRootStep source target) :
    MiniKernel.DependentPi.WhnfRootStep
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  have herased := erase_rootStep_toWhnfRootStep hstep
  simpa [instantiateRuntimeTerm] using
    instantiateRuntimeTermAux_preserves_WhnfRootStep context 0 herased

/-- Context-closed syntax reductions used by the executable WHNF evaluator,
excluding environment delta and runtime let-value lookup. -/
inductive RustCoreWhnfStep : RustTerm → RustTerm → Prop where
  | root {source target : RustTerm} :
      RustRootStep source target → RustCoreWhnfStep source target
  | appFunction {fn fn' arg : RustTerm} :
      RustCoreWhnfStep fn fn' → RustCoreWhnfStep (.app fn arg) (.app fn' arg)
  | natRecTarget {motive base step target target' : RustTerm} :
      RustCoreWhnfStep target target' →
      RustCoreWhnfStep (.natRec motive base step target) (.natRec motive base step target')
  | eqRecTarget {type left motive proof value equation equation' : RustTerm} :
      RustCoreWhnfStep equation equation' →
      RustCoreWhnfStep (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | fstTarget {pair pair' : RustTerm} :
      RustCoreWhnfStep pair pair' → RustCoreWhnfStep (.fst pair) (.fst pair')
  | sndTarget {pair pair' : RustTerm} :
      RustCoreWhnfStep pair pair' → RustCoreWhnfStep (.snd pair) (.snd pair')
  | sumRecTarget {motive left right target target' : RustTerm} :
      RustCoreWhnfStep target target' →
      RustCoreWhnfStep (.sumRec motive left right target) (.sumRec motive left right target')
  | sigmaRecTarget {sigmaTy motive branch target target' : RustTerm} :
      RustCoreWhnfStep target target' →
      RustCoreWhnfStep (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch target')
  | unitRecTarget {motive proof target target' : RustTerm} :
      RustCoreWhnfStep target target' →
      RustCoreWhnfStep (.unitRec motive proof target) (.unitRec motive proof target')
  | emptyRecProof {motive proof proof' : RustTerm} :
      RustCoreWhnfStep proof proof' →
      RustCoreWhnfStep (.emptyRec motive proof) (.emptyRec motive proof')

/-- Every context-closed executable core reduction erases to one Lean
`HeadStep`, whose typing preservation is established by the metatheory. -/
theorem erase_coreWhnfStep {source target : RustTerm} (h : RustCoreWhnfStep source target) :
    MiniKernel.DependentPi.HeadStep (erase source) (erase target) := by
  induction h with
  | root hroot => exact erase_rootStep hroot
  | appFunction _ ih => simpa [erase] using MiniKernel.DependentPi.HeadStep.appFunction ih
  | natRecTarget _ ih => simpa [erase] using MiniKernel.DependentPi.HeadStep.natRecTarget ih
  | eqRecTarget _ ih => simpa [erase] using MiniKernel.DependentPi.HeadStep.eqRecTarget ih
  | fstTarget _ ih => simpa [erase] using MiniKernel.DependentPi.HeadStep.fstTarget ih
  | sndTarget _ ih => simpa [erase] using MiniKernel.DependentPi.HeadStep.sndTarget ih
  | sumRecTarget _ ih => simpa [erase] using MiniKernel.DependentPi.HeadStep.sumRecTarget ih
  | sigmaRecTarget _ ih => simpa [erase] using MiniKernel.DependentPi.HeadStep.sigmaRecTarget ih
  | unitRecTarget _ ih => simpa [erase] using MiniKernel.DependentPi.HeadStep.unitRecTarget ih
  | emptyRecProof _ ih => simpa [erase] using MiniKernel.DependentPi.HeadStep.emptyRecProof ih

/-- Syntax-directed WHNF steps remain Lean head steps after instantiating
local definitions. This covers beta, local let contraction, projections,
recursor contractions, and the evaluator's recursive head positions. -/
theorem RustCoreWhnfStep.instantiate_preserves_HeadStep
    {context : RustRuntimeContext} {source target : RustTerm}
    (hstep : RustCoreWhnfStep source target) :
    MiniKernel.DependentPi.HeadStep
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  have herased := erase_coreWhnfStep hstep
  simpa [instantiateRuntimeTerm] using
    instantiateRuntimeTermAux_preserves_headStep context 0 herased

inductive RustCoreWhnfMultiStep : RustTerm → RustTerm → Prop where
  | refl (term : RustTerm) : RustCoreWhnfMultiStep term term
  | tail {source middle target : RustTerm} :
      RustCoreWhnfStep source middle → RustCoreWhnfMultiStep middle target →
      RustCoreWhnfMultiStep source target

/-- A sequence of syntax-directed WHNF steps remains a Lean head-step
sequence after local definitions are instantiated. -/
theorem RustCoreWhnfMultiStep.instantiate_preserves_steps
    {context : RustRuntimeContext} {source target : RustTerm}
    (hsteps : RustCoreWhnfMultiStep source target) :
    MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.HeadStep
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  induction hsteps with
  | refl term => exact .refl _
  | tail hstep _ ih =>
      exact .tail (RustCoreWhnfStep.instantiate_preserves_HeadStep hstep) ih


theorem erase_coreWhnfMultiStep {source target : RustTerm}
    (h : RustCoreWhnfMultiStep source target) :
    MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.HeadStep
      (erase source) (erase target) := by
  induction h with
  | refl term => exact .refl (erase term)
  | tail hstep _ ih => exact .tail (erase_coreWhnfStep hstep) ih

/-- Sequence-level typing preservation for all context-closed core WHNF
computations. Environment delta and let-value unfolding need corresponding
well-typed-environment/context premises and are excluded from this theorem. -/
theorem RustCoreWhnfMultiStep.preserves_typing
    {source target : RustTerm} {ty : MiniKernel.Term}
    {context : List MiniKernel.Term}
    (hcontext : MiniKernel.DependentPi.ContextOKSum context)
    (htyping : MiniKernel.DependentPi.HasTypeSum context (erase source) ty)
    (hsteps : RustCoreWhnfMultiStep source target) :
    MiniKernel.DependentPi.HasTypeSum context (erase target) ty := by
  have hlean := erase_coreWhnfMultiStep hsteps
  have preserve : ∀ {left right : MiniKernel.Term},
      MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.HeadStep left right →
      MiniKernel.DependentPi.HasTypeSum context left ty →
      MiniKernel.DependentPi.HasTypeSum context right ty := by
    intro left right hmulti
    induction hmulti with
    | refl => intro hleft; exact hleft
    | tail hstep _ ih =>
        intro hleft
        apply ih
        exact MiniKernel.DependentPi.HasTypeSum.compatibleStep_preserves_typing
          hcontext hleft (.head hstep)
  exact preserve hlean htyping

/-- Environment-aware Lean head reduction consists of ordinary syntax-driven
head steps and one global definition-unfolding step. -/
inductive LeanEnvHeadStep (environment : LeanEnvironment) :
    MiniKernel.Term → MiniKernel.Term → Prop where
  | core {source target : MiniKernel.Term} :
      MiniKernel.DependentPi.HeadStep source target →
      LeanEnvHeadStep environment source target
  | delta (name : String) (value : MiniKernel.Term) :
      deltaValue environment name = some value →
      LeanEnvHeadStep environment (.const name) value

/-- Environment-aware root steps are preserved by substitution when the
environment's declaration terms receive the same substitution. -/
theorem LeanEnvHeadStep.substAt {environment : LeanEnvironment}
    {source target : MiniKernel.Term} (hstep : LeanEnvHeadStep environment source target)
    (replacement : MiniKernel.Term) (cutoff : Nat) :
    LeanEnvHeadStep
      (mapEnvironmentTerms (MiniKernel.substAt replacement cutoff) environment)
      (MiniKernel.substAt replacement cutoff source)
      (MiniKernel.substAt replacement cutoff target) := by
  cases hstep with
  | core hcore => exact .core (hcore.substAt replacement cutoff)
  | delta name =>
      have hdelta : deltaValue environment name = some target := by assumption
      have hmapped := deltaValue_mapEnvironmentTerms
        (MiniKernel.substAt replacement cutoff) environment name
      have hvalue : deltaValue
          (mapEnvironmentTerms (MiniKernel.substAt replacement cutoff) environment) name =
            some (MiniKernel.substAt replacement cutoff target) := by
        rw [hmapped, hdelta]
        rfl
      simpa [MiniKernel.substAt] using
        LeanEnvHeadStep.delta name (MiniKernel.substAt replacement cutoff target) hvalue

inductive RustEnvRootStep (environment : RustEnvironment) :
    RustTerm → RustTerm → Prop where
  | core {source target : RustTerm} :
      RustRootStep source target → RustEnvRootStep environment source target
  | delta (name : String) (value : RustTerm) :
      deltaValue environment name = some value →
      RustEnvRootStep environment (.const name) value

/-- Both syntax contractions and global delta steps remain valid after local
instantiation when the Lean global environment is transformed by the same
term substitution. -/
theorem RustEnvRootStep.instantiate_preserves_LeanEnvHeadStep
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (hstep : RustEnvRootStep environment source target) :
    LeanEnvHeadStep (instantiateLeanEnvironment context (eraseEnvironment environment))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  cases hstep with
  | core hcore => exact .core (RustRootStep.instantiate_preserves_HeadStep hcore)
  | delta =>
      simp only [instantiateRuntimeTerm, erase]
      rw [instantiateRuntimeTermAux_const]
      apply LeanEnvHeadStep.delta
      rw [deltaValue_instantiateLeanEnvironment]
      exact congrArg (Option.map (instantiateRuntimeTerm context))
        (erased_constant_delta (by assumption))

inductive LeanEnvWhnfRootStep (environment : LeanEnvironment) :
    MiniKernel.Term → MiniKernel.Term → Prop where
  | core {source target : MiniKernel.Term} :
      MiniKernel.DependentPi.WhnfRootStep source target →
      LeanEnvWhnfRootStep environment source target
  | delta (name : String) (value : MiniKernel.Term) :
      deltaValue environment name = some value →
      LeanEnvWhnfRootStep environment (.const name) value

theorem RustEnvRootStep.instantiate_preserves_LeanEnvWhnfRootStep
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (hstep : RustEnvRootStep environment source target) :
    LeanEnvWhnfRootStep
      (instantiateLeanEnvironment context (eraseEnvironment environment))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  cases hstep with
  | core hcore =>
      exact .core (RustRootStep.instantiate_preserves_WhnfRootStep hcore)
  | delta =>
      simp only [instantiateRuntimeTerm, erase]
      rw [instantiateRuntimeTermAux_const]
      apply LeanEnvWhnfRootStep.delta
      rw [deltaValue_instantiateLeanEnvironment]
      exact congrArg (Option.map (instantiateRuntimeTerm context))
        (erased_constant_delta (by assumption))

/-- For a successfully validated global environment, the root-step simulation
lands in the original Lean environment; no declaration transformation remains. -/
theorem RustEnvRootStep.instantiate_preserves_LeanEnvHeadStep_of_validationTrace
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (htrace : SuccessfulValidationTrace environment)
    (hstep : RustEnvRootStep environment source target) :
    LeanEnvHeadStep (eraseEnvironment environment)
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  have hmapped := RustEnvRootStep.instantiate_preserves_LeanEnvHeadStep (context := context) hstep
  rw [htrace.instantiate_erasedEnvironment_eq context] at hmapped
  exact hmapped

/-- A runtime root step covers all three WHNF head branches: syntax
contraction, global definition unfolding, and local let-value unfolding. -/
inductive RustRuntimeRootStep (context : RustRuntimeContext)
    (environment : RustEnvironment) : RustTerm → RustTerm → Prop where
  | environment {source target : RustTerm} :
      RustEnvRootStep environment source target →
      RustRuntimeRootStep context environment source target
  | contextValue {source target : RustTerm} :
      RustContextValueStep context source target →
      RustRuntimeRootStep context environment source target

/-- A root step in a successfully validated named environment has a matching
root step after resolving globals into the runtime context. Syntax contractions
keep their resolved target; global delta steps use the certified lifted value,
and that value is exactly the resolution of the raw delta target. -/
theorem SuccessfulValidationTrace.envRootStep_resolves
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    {source target : RustTerm}
    (hstep : RustEnvRootStep environment source target) :
    ∃ resolvedTarget,
      RustRuntimeRootStep (resolvedRuntimeContext environment) []
        (resolveGlobalNames environment 0 source) resolvedTarget ∧
      (resolvedTarget = resolveGlobalNames environment 0 target ∨
        ∃ name index ty body preEnv suffix,
          source = .const name ∧ target = body ∧
          environment = preEnv ++ [(name, .defn ty body)] ++ suffix ∧
          index = suffix.length ∧
          resolvedTarget = lift (resolveGlobalNames preEnv 0 body) 0 (index + 1) ∧
          resolveGlobalNames environment 0 body = resolvedTarget) := by
  cases hstep with
  | core hcore =>
      exact ⟨resolveGlobalNames environment 0 target,
        .environment (.core hcore.resolveNames), Or.inl rfl⟩
  | delta name _ hdelta =>
      unfold deltaValue at hdelta
      cases hdeclaration : lookupDeclaration environment name with
      | none => simp [hdeclaration] at hdelta
      | some declaration =>
          cases declaration with
          | «axiom» ty => simp [deltaValue, hdeclaration] at hdelta
          | defn ty body =>
              have hbody : body = target := by
                simpa [deltaValue, hdeclaration] using hdelta
              subst body
              have hindexed := lookupIndexedDeclaration_declaration environment name
              rw [hdeclaration] at hindexed
              cases hlookup : lookupIndexedDeclaration environment name with
              | none => simp [hlookup] at hindexed
              | some found =>
                  rcases found with ⟨index, declaration⟩
                  simp [hlookup] at hindexed
                  have hdecl : declaration = .defn ty target := hindexed
                  subst declaration
                  have hglobalLookup : lookupIndexedDeclaration environment name =
                      some (index, .defn ty target) := hlookup
                  obtain ⟨preEnv, suffix, henv, hindex, hresolvedBody, hcontextStep⟩ :=
                    htrace.resolveDefinitionValue hglobalLookup
                  have hsource : resolveGlobalNames environment 0 (.const name) =
                      .bound index := by
                    rw [resolveGlobalNames_constant, hglobalLookup]
                    rfl
                  refine ⟨lift (resolveGlobalNames preEnv 0 target) 0 (index + 1),
                    ?_, Or.inr ⟨name, index, ty, target, preEnv, suffix,
                      rfl, rfl, henv, hindex, rfl, ?_⟩⟩
                  · rw [hsource]
                    exact .contextValue hcontextStep
                  · exact hresolvedBody

/-- A validated global definition remains selectable after a resolved local
prefix is placed in front of the global runtime context. Its de Bruijn index
is shifted by the local prefix length, and runtime lifting accounts for that
same prefix. -/
theorem SuccessfulValidationTrace.resolveDefinitionValue_underLocals
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    (locals : RustRuntimeContext)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      index = suffix.length ∧
      resolveGlobalNames environment locals.length (.const name) =
        .bound (index + locals.length) ∧
      lookupRuntimeValue (resolvedRuntimeContext environment) index =
        some (resolveGlobalNames preEnv 0 value) ∧
      RustContextValueStep
        (resolveLocalRuntimeContext environment locals ++
          resolvedRuntimeContext environment)
        (.bound (index + locals.length))
        (lift (resolveGlobalNames preEnv 0 value) 0
          (index + locals.length + 1)) := by
  obtain ⟨preEnv, suffix, henv, hindex, hstored, _⟩ :=
    htrace.certifiedEnvironment.indexedDefinition_origin hlookup
  have hcombined := lookupRuntimeValue_append_suffix
    (resolveLocalRuntimeContext environment locals)
    (resolvedRuntimeContext environment) index
    (resolveGlobalNames preEnv 0 value) hstored
  have hcombined' : lookupRuntimeValue
      (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)
      (locals.length + index) =
      some (resolveGlobalNames preEnv 0 value) := by
    simpa [length_resolveLocalRuntimeContext] using hcombined
  have hsource : resolveGlobalNames environment locals.length (.const name) =
      .bound (index + locals.length) := by
    rw [resolveGlobalNames_constant]
    simp [hlookup]
  have hcombined'' : lookupRuntimeValue
      (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)
      (index + locals.length) =
      some (resolveGlobalNames preEnv 0 value) := by
    simpa [Nat.add_comm] using hcombined'
  refine ⟨preEnv, suffix, henv, hindex, hsource, hstored, ?_⟩
  exact RustContextValueStep.value (index := index + locals.length)
    (resolveGlobalNames preEnv 0 value) hcombined''

/-- Resolving a validated global delta body beneath local binders is exactly
the runtime lookup's home-scoped value lifted across the global and local
prefixes. -/
theorem SuccessfulValidationTrace.resolveDefinitionTarget_underLocals
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    (locals : RustRuntimeContext)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      index = suffix.length ∧
      resolveGlobalNames environment locals.length value =
        lift (resolveGlobalNames preEnv 0 value) 0
          (locals.length + index + 1) := by
  obtain ⟨preEnv, suffix, henv, hindex, _hsource, _hstored, _hstep⟩ :=
    htrace.resolveDefinitionValue_underLocals locals hlookup
  obtain ⟨preEnv', suffix', henv', hindex', hresolved, _hstep'⟩ :=
    htrace.resolveDefinitionValue hlookup
  have hdecompositions :
      preEnv ++ ([(name, .defn ty value)] ++ suffix) =
        preEnv' ++ ([(name, .defn ty value)] ++ suffix') := by
    simpa [List.append_assoc] using henv.symm.trans henv'
  have hlen : preEnv.length = preEnv'.length := by
    have hleft : environment.length = preEnv.length + 1 + suffix.length := by
      rw [henv]
      simp only [List.length_append, List.length_cons, List.length_nil]
    have hright : environment.length = preEnv'.length + 1 + suffix'.length := by
      rw [henv']
      simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hpreEq := List.append_inj_left hdecompositions hlen
  have hresolved' : resolveGlobalNames environment 0 value =
      lift (resolveGlobalNames preEnv 0 value) 0 (index + 1) := by
    simpa [hpreEq, hindex] using hresolved
  obtain ⟨_, _, _, _, _, hclosed, _, _⟩ :=
    htrace.indexedDefinition_prefixProperties hlookup
  have hlift : lift value 0 locals.length = value :=
    lift_scoped_identity value 0 locals.length hclosed
  have hresolveLift := resolveGlobalNames_lift environment 0 0 locals.length
    (Nat.zero_le _) value
  rw [hlift] at hresolveLift
  refine ⟨preEnv, suffix, henv, hindex, ?_⟩
  calc
    resolveGlobalNames environment locals.length value =
        lift (resolveGlobalNames environment 0 value) 0 locals.length := by
          simpa using hresolveLift
    _ = lift (lift (resolveGlobalNames preEnv 0 value) 0 (index + 1)) 0
        locals.length := by rw [hresolved']
    _ = lift (resolveGlobalNames preEnv 0 value) 0
        (locals.length + index + 1) := by
          rw [lift_comp]
          congr 1
          omega

/-- Both syntax and validated global-delta root steps simulate exactly in a
runtime context with resolved locals in front of the resolved globals. -/
theorem SuccessfulValidationTrace.envRootStep_resolves_underLocals
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    (locals : RustRuntimeContext)
    {source target : RustTerm}
    (hstep : RustEnvRootStep environment source target) :
    RustRuntimeRootStep
      (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)
      []
      (resolveGlobalNames environment locals.length source)
      (resolveGlobalNames environment locals.length target) := by
  cases hstep with
  | core hcore =>
      exact .environment (.core (hcore.resolveNamesAtDepth
        (environment := environment) locals.length))
  | delta name _ hdelta =>
      unfold deltaValue at hdelta
      cases hdeclaration : lookupDeclaration environment name with
      | none => simp [hdeclaration] at hdelta
      | some declaration =>
          cases declaration with
          | «axiom» ty => simp [deltaValue, hdeclaration] at hdelta
          | defn ty body =>
              have hbody : body = target := by
                simpa [deltaValue, hdeclaration] using hdelta
              subst body
              have hindexed := lookupIndexedDeclaration_declaration environment name
              rw [hdeclaration] at hindexed
              cases hlookup : lookupIndexedDeclaration environment name with
              | none => simp [hlookup] at hindexed
              | some found =>
                  rcases found with ⟨index, declaration⟩
                  simp [hlookup] at hindexed
                  have hdecl : declaration = .defn ty target := hindexed
                  subst declaration
                  have hglobalLookup : lookupIndexedDeclaration environment name =
                      some (index, .defn ty target) := hlookup
                  obtain ⟨preEnv, suffix, henv, hindex, hsource, hstored, hcontextStep⟩ :=
                    htrace.resolveDefinitionValue_underLocals locals hglobalLookup
                  obtain ⟨preEnv', suffix', henv', hindex', htarget⟩ :=
                    htrace.resolveDefinitionTarget_underLocals locals hglobalLookup
                  have hdecompositions :
                      preEnv ++ ([(name, .defn ty target)] ++ suffix) =
                        preEnv' ++ ([(name, .defn ty target)] ++ suffix') := by
                    simpa [List.append_assoc] using henv.symm.trans henv'
                  have hlen : preEnv.length = preEnv'.length := by
                    have hleft : environment.length = preEnv.length + 1 + suffix.length := by
                      rw [henv]
                      simp only [List.length_append, List.length_cons, List.length_nil]
                    have hright : environment.length = preEnv'.length + 1 + suffix'.length := by
                      rw [henv']
                      simp only [List.length_append, List.length_cons, List.length_nil]
                    omega
                  have hpreEq := List.append_inj_left hdecompositions hlen
                  have htarget' : resolveGlobalNames environment locals.length target =
                      lift (resolveGlobalNames preEnv 0 target) 0
                        (index + locals.length + 1) := by
                    simpa [hpreEq, hindex, hindex', Nat.add_comm,
                      Nat.add_left_comm, Nat.add_assoc] using htarget
                  rw [hsource, htarget']
                  exact .contextValue hcontextStep

/-- The existential simulation above chooses the exact resolved raw target.
This projection is convenient when composing recursive evaluator contexts. -/
theorem SuccessfulValidationTrace.envRootStep_resolves_exact
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    {source target : RustTerm}
    (hstep : RustEnvRootStep environment source target) :
    RustRuntimeRootStep (resolvedRuntimeContext environment) []
      (resolveGlobalNames environment 0 source)
      (resolveGlobalNames environment 0 target) := by
  obtain ⟨resolvedTarget, hresolvedStep, halign⟩ :=
    htrace.envRootStep_resolves hstep
  rcases halign with halign | ⟨_, _, _, body, _, _, _, htarget, _, _, hresolvedTarget, htargetResolved⟩
  · simpa [halign] using hresolvedStep
  · subst target
    rw [htargetResolved]
    simpa [hresolvedTarget] using hresolvedStep

/-- Option-valued specification of WHNF's root cases over its global and
local runtime environments. -/
def rustRuntimeRootContract (context : RustRuntimeContext)
    (environment : RustEnvironment) : RustTerm → Option RustTerm
  | .const name => deltaValue environment name
  | .bound index => liftedRuntimeValue context index
  | term => rustRootContract term

/-- The combined runtime root function has exactly the modeled root steps. -/
theorem RustRuntimeRootStep.iff_rustRuntimeRootContract
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm} :
    RustRuntimeRootStep context environment source target ↔
      rustRuntimeRootContract context environment source = some target := by
  constructor
  · intro h
    cases source with
    | const name =>
        cases h with
        | environment hroot =>
            cases hroot with
            | core hcore => cases hcore
            | delta _ _ hlookup => simpa [rustRuntimeRootContract] using hlookup
        | contextValue hvalue => cases hvalue
    | bound index =>
        cases h with
        | environment hroot =>
            cases hroot with
            | core hcore => cases hcore
        | contextValue hvalue =>
            cases hvalue with
            | value _ _ hlookup =>
                simpa [rustRuntimeRootContract, liftedRuntimeValue, hlookup]
    | _ =>
        cases h with
        | environment hroot =>
            cases hroot with
            | core hcore =>
                simpa [rustRuntimeRootContract] using hcore.to_rustRootContract
        | contextValue hvalue => cases hvalue
  · intro h
    cases source with
    | const name =>
        cases hlookup : deltaValue environment name with
        | none => simp [rustRuntimeRootContract, hlookup] at h
        | some value =>
            simp [rustRuntimeRootContract, hlookup] at h
            cases h
            exact .environment (.delta name _ hlookup)
    | bound index =>
        cases hlookup : lookupRuntimeValue context index with
        | none => simp [rustRuntimeRootContract, liftedRuntimeValue, hlookup] at h
        | some value =>
            simp [rustRuntimeRootContract, liftedRuntimeValue, hlookup] at h
            cases h
            exact .contextValue (.value index value hlookup)
    | _ =>
        exact .environment (.core (RustRootStep.of_rustRootContract
          (by simpa [rustRuntimeRootContract] using h)))

/-- The combined runtime root relation has one result for each source term. -/
theorem RustRuntimeRootStep.deterministic {context : RustRuntimeContext}
    {environment : RustEnvironment} {source target₁ target₂ : RustTerm}
    (h₁ : RustRuntimeRootStep context environment source target₁)
    (h₂ : RustRuntimeRootStep context environment source target₂) :
    target₁ = target₂ := by
  have h₁' := RustRuntimeRootStep.iff_rustRuntimeRootContract.mp h₁
  have h₂' := RustRuntimeRootStep.iff_rustRuntimeRootContract.mp h₂
  rw [h₁'] at h₂'
  exact Option.some.inj h₂'

/-- A failed runtime root-contract lookup is exactly the absence of any
modeled runtime root transition. -/
theorem RustRuntimeRootStep.none_iff_noStep {context : RustRuntimeContext}
    {environment : RustEnvironment} (source : RustTerm) :
    rustRuntimeRootContract context environment source = none ↔
      ∀ target, ¬ RustRuntimeRootStep context environment source target := by
  constructor
  · intro h target hstep
    have hcontract := RustRuntimeRootStep.iff_rustRuntimeRootContract.mp hstep
    rw [h] at hcontract
    cases hcontract
  · intro h
    cases hresult : rustRuntimeRootContract context environment source with
    | none => rfl
    | some target => exact False.elim (h target
        (RustRuntimeRootStep.iff_rustRuntimeRootContract.mpr hresult))

theorem LeanEnvWhnfRootStep.substAt {environment : LeanEnvironment}
    {source target : MiniKernel.Term} (hstep : LeanEnvWhnfRootStep environment source target)
    (replacement : MiniKernel.Term) (cutoff : Nat) :
    LeanEnvWhnfRootStep
      (mapEnvironmentTerms (MiniKernel.substAt replacement cutoff) environment)
      (MiniKernel.substAt replacement cutoff source)
      (MiniKernel.substAt replacement cutoff target) := by
  cases hstep with
  | core hcore => exact .core (hcore.substAt replacement cutoff)
  | delta name =>
      have hdelta : deltaValue environment name = some target := by assumption
      have hmapped := deltaValue_mapEnvironmentTerms
        (MiniKernel.substAt replacement cutoff) environment name
      have hvalue : deltaValue
          (mapEnvironmentTerms (MiniKernel.substAt replacement cutoff) environment) name =
            some (MiniKernel.substAt replacement cutoff target) := by
        rw [hmapped, hdelta]
        rfl
      simpa [MiniKernel.substAt] using
        LeanEnvWhnfRootStep.delta name (MiniKernel.substAt replacement cutoff target) hvalue

/-- Environment-aware Lean root steps have Rust witnesses over the canonical
reification of the Lean environment, with matching erased targets. -/
theorem RustEnvRootStep.of_LeanEnvWhnfRootStep {environment : LeanEnvironment}
    {source target : MiniKernel.Term}
    (hstep : LeanEnvWhnfRootStep environment source target) :
    ∃ rustTarget,
      RustEnvRootStep (reifyEnvironment environment) (reify source) rustTarget ∧
        erase rustTarget = target := by
  cases hstep with
  | core hcore =>
      obtain ⟨rustTarget, hroot, herased⟩ := RustRootStep.of_whnfRootStep hcore
      exact ⟨rustTarget, .core hroot, herased⟩
  | delta name _ hdelta =>
      have hdelta' :
          deltaValue (reifyEnvironment environment) name = some (reify target) := by
        change deltaValue (mapEnvironmentTerms reify environment) name = some (reify target)
        rw [deltaValue_mapEnvironmentTerms, hdelta]
        rfl
      exact ⟨reify target, .delta name (reify target) hdelta', by simp [reify]⟩

/-- Recursive weak-head evaluation with narrow root contractions. This keeps
the evaluator's descent positions explicit and never inherits the extra
successor-field reduction of `HeadStep`. -/
inductive LeanEnvWhnfEvalStep (environment : LeanEnvironment) :
    MiniKernel.Term → MiniKernel.Term → Prop where
  | root {source target : MiniKernel.Term} :
      LeanEnvWhnfRootStep environment source target →
      LeanEnvWhnfEvalStep environment source target
  | appFunction {fn fn' arg : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment fn fn' →
      LeanEnvWhnfEvalStep environment (.app fn arg) (.app fn' arg)
  | natRecTarget {motive base step target target' : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment target target' →
      LeanEnvWhnfEvalStep environment (.natRec motive base step target)
        (.natRec motive base step target')
  | eqRecTarget {type left motive proof value equation equation' : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment equation equation' →
      LeanEnvWhnfEvalStep environment (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | fstTarget {pair pair' : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment pair pair' →
      LeanEnvWhnfEvalStep environment (.fst pair) (.fst pair')
  | sndTarget {pair pair' : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment pair pair' →
      LeanEnvWhnfEvalStep environment (.snd pair) (.snd pair')
  | sumRecTarget {motive left right target target' : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment target target' →
      LeanEnvWhnfEvalStep environment (.sumRec motive left right target)
        (.sumRec motive left right target')
  | sigmaRecTarget {sigmaTy motive branch target target' : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment target target' →
      LeanEnvWhnfEvalStep environment (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch target')
  | unitRecTarget {motive proof target target' : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment target target' →
      LeanEnvWhnfEvalStep environment (.unitRec motive proof target)
        (.unitRec motive proof target')
  | emptyRecProof {motive proof proof' : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment proof proof' →
      LeanEnvWhnfEvalStep environment (.emptyRec motive proof)
        (.emptyRec motive proof')

/-- In an empty global environment, environment-aware Lean WHNF evaluation
steps are compatible reductions, lifted through the evaluator's actual
recursive positions. -/
theorem LeanEnvWhnfEvalStep.empty_toCompatibleStep
    {source target : MiniKernel.Term}
    (hstep : LeanEnvWhnfEvalStep [] source target) :
    MiniKernel.DependentPi.CompatibleStep source target := by
  induction hstep with
  | root hroot =>
      cases hroot with
      | core hcore => exact .head hcore.toHeadStep
      | delta name value hdelta => simp [deltaValue, lookupDeclaration] at hdelta
  | appFunction _ ih => exact .appFunction ih
  | natRecTarget _ ih => exact .natRecTarget ih
  | eqRecTarget _ ih => exact .eqRecEquation ih
  | fstTarget _ ih => exact .fst ih
  | sndTarget _ ih => exact .snd ih
  | sumRecTarget _ ih => exact .sumRecTarget ih
  | sigmaRecTarget _ ih => exact .sigmaRecTarget ih
  | unitRecTarget _ ih => exact .unitRecValue ih
  | emptyRecProof _ ih => exact .emptyRecProof ih

theorem LeanEnvWhnfEvalStep.substAt {environment : LeanEnvironment}
    {source target : MiniKernel.Term} (hstep : LeanEnvWhnfEvalStep environment source target)
    (replacement : MiniKernel.Term) (cutoff : Nat) :
    LeanEnvWhnfEvalStep
      (mapEnvironmentTerms (MiniKernel.substAt replacement cutoff) environment)
      (MiniKernel.substAt replacement cutoff source)
      (MiniKernel.substAt replacement cutoff target) := by
  induction hstep with
  | root hroot => exact .root (hroot.substAt replacement cutoff)
  | appFunction _ ih => simpa [MiniKernel.substAt] using LeanEnvWhnfEvalStep.appFunction ih
  | natRecTarget _ ih => simpa [MiniKernel.substAt] using LeanEnvWhnfEvalStep.natRecTarget ih
  | eqRecTarget _ ih => simpa [MiniKernel.substAt] using LeanEnvWhnfEvalStep.eqRecTarget ih
  | fstTarget _ ih => simpa [MiniKernel.substAt] using LeanEnvWhnfEvalStep.fstTarget ih
  | sndTarget _ ih => simpa [MiniKernel.substAt] using LeanEnvWhnfEvalStep.sndTarget ih
  | sumRecTarget _ ih => simpa [MiniKernel.substAt] using LeanEnvWhnfEvalStep.sumRecTarget ih
  | sigmaRecTarget _ ih => simpa [MiniKernel.substAt] using LeanEnvWhnfEvalStep.sigmaRecTarget ih
  | unitRecTarget _ ih => simpa [MiniKernel.substAt] using LeanEnvWhnfEvalStep.unitRecTarget ih
  | emptyRecProof _ ih => simpa [MiniKernel.substAt] using LeanEnvWhnfEvalStep.emptyRecProof ih

inductive LeanRuntimeRootStep (environment : LeanEnvironment) :
    MiniKernel.Term → MiniKernel.Term → Prop where
  | environment {source target : MiniKernel.Term} :
      LeanEnvWhnfRootStep environment source target →
      LeanRuntimeRootStep environment source target
  | contextValue {source target : MiniKernel.Term} :
      LeanContextValueStep source target →
      LeanRuntimeRootStep environment source target

/-- Exact Lean specification of a runtime root decision, with local lookup
indexed by the same concrete context as the Rust evaluator. -/
inductive LeanRuntimeRootStepIn (context : RustRuntimeContext)
    (environment : LeanEnvironment) : MiniKernel.Term → MiniKernel.Term → Prop where
  | environment {source target : MiniKernel.Term} :
      LeanEnvWhnfRootStep environment source target →
      LeanRuntimeRootStepIn context environment source target
  | contextValue {source target : MiniKernel.Term} :
      LeanContextValueStepIn context source target →
      LeanRuntimeRootStepIn context environment source target

/-- Every exact context-indexed Lean runtime root decision has a Rust runtime
root witness over reified syntax and environment, with the exact erased
target. -/
theorem RustRuntimeRootStep.of_LeanRuntimeRootStepIn
    {context : RustRuntimeContext} {environment : LeanEnvironment}
    {source target : MiniKernel.Term}
    (hstep : LeanRuntimeRootStepIn context environment source target) :
    ∃ rustTarget,
      RustRuntimeRootStep context (reifyEnvironment environment)
        (reify source) rustTarget ∧ erase (reify source) = source ∧
          erase rustTarget = target := by
  cases hstep with
  | environment hroot =>
      obtain ⟨rustTarget, hroot', htarget⟩ :=
        RustEnvRootStep.of_LeanEnvWhnfRootStep hroot
      exact ⟨rustTarget, .environment hroot', by simp [erase_reify], htarget⟩
  | contextValue hvalue =>
      obtain ⟨rustTarget, hvalue', hsource, htarget⟩ :=
        RustContextValueStep.of_LeanContextValueStepIn hvalue
      exact ⟨rustTarget, .contextValue hvalue', hsource, htarget⟩

/-- Exact context-indexed Lean runtime root reduction is deterministic. The
proof reflects both choices to Rust and uses determinism of its root contract. -/
theorem LeanRuntimeRootStepIn.deterministic
    {context : RustRuntimeContext} {environment : LeanEnvironment}
    {source target₁ target₂ : MiniKernel.Term}
    (h₁ : LeanRuntimeRootStepIn context environment source target₁)
    (h₂ : LeanRuntimeRootStepIn context environment source target₂) :
    target₁ = target₂ := by
  obtain ⟨rustTarget₁, hrust₁, _, herase₁⟩ :=
    RustRuntimeRootStep.of_LeanRuntimeRootStepIn h₁
  obtain ⟨rustTarget₂, hrust₂, _, herase₂⟩ :=
    RustRuntimeRootStep.of_LeanRuntimeRootStepIn h₂
  have htarget : rustTarget₁ = rustTarget₂ :=
    RustRuntimeRootStep.deterministic hrust₁ hrust₂
  rw [htarget] at herase₁
  exact herase₁.symm.trans herase₂

/-- A Rust root decision maps through instantiation to a root-only Lean
runtime step, or to equality when it unfolds a local let value. -/
theorem RustRuntimeRootStep.instantiate_step_or_eq_eval
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (hstep : RustRuntimeRootStep context environment source target) :
    LeanRuntimeRootStep
      (instantiateLeanEnvironment context (eraseEnvironment environment))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) ∨
    instantiateRuntimeTerm context (erase source) =
      instantiateRuntimeTerm context (erase target) := by
  cases hstep with
  | environment hroot =>
      exact Or.inl (.environment
        (RustEnvRootStep.instantiate_preserves_LeanEnvWhnfRootStep hroot))
  | contextValue hvalue => exact Or.inr (RustContextValueStep.instantiation_eq hvalue)

/-- A certified global delta step has typed source and target in one resolved
context and at one shared declaration-time type. The target is the stored body
resolved in its home prefix and lifted over its declaration and newer entries. -/
theorem CertifiedGlobalEnvironment.globalDelta_endpoints_typed
    {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment)
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      RustEnvRootStep environment (.const name) value ∧
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment 0 (.const name)))
        (MiniKernel.liftBy (index + 1) 0
          (erase (resolveGlobalNames preEnv 0 ty))) ∧
      MiniKernel.DependentPi.HasTypeSum
        (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (MiniKernel.liftBy (index + 1) 0
          (erase (resolveGlobalNames preEnv 0 value)))
        (MiniKernel.liftBy (index + 1) 0
          (erase (resolveGlobalNames preEnv 0 ty))) := by
  obtain ⟨preEnv, suffix, henv, hindex, hstored, htypeLookup⟩ :=
    hcert.indexedDefinition_origin hlookup
  have hdeltaValue := indexedDefinition_deltaValue environment name index ty value hlookup
  have hconstant : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment 0 (.const name)))
      (MiniKernel.liftBy (index + 1) 0
        (erase (resolveGlobalNames preEnv 0 ty))) := by
    rw [resolveGlobalNames_constant, hlookup]
    exact MiniKernel.DependentPi.HasTypeSum.base
      (MiniKernel.DependentPi.HasTypeConv.exact
        (MiniKernel.DependentPi.HasType.var htypeLookup))
  obtain ⟨storedType, hstoredType, htyped⟩ :=
    hcert.runtimeContextOK.liftedValue_typed index
      (resolveGlobalNames preEnv 0 value) hstored
  have htypeEq : storedType = MiniKernel.liftBy (index + 1) 0
      (erase (resolveGlobalNames preEnv 0 ty)) := by
    rw [htypeLookup] at hstoredType
    exact Option.some.inj hstoredType.symm
  rw [htypeEq] at htyped
  refine ⟨preEnv, suffix, henv, .delta name value hdeltaValue, hconstant, ?_⟩
  simpa [hstored] using htyped


/-- Every modeled Rust root reduction step maps to the corresponding
environment-aware Lean head step after erasure. -/
theorem HasTypeSum.weaken_prefix {globals locals : List MiniKernel.Term}
    {term ty : MiniKernel.Term}
    (hcombined : MiniKernel.DependentPi.ContextOKSum (locals ++ globals))
    (h : MiniKernel.DependentPi.HasTypeSum globals term ty) :
    MiniKernel.DependentPi.HasTypeSum (locals ++ globals)
      (MiniKernel.liftBy locals.length 0 term)
      (MiniKernel.liftBy locals.length 0 ty) := by
  induction locals with
  | nil => simpa [MiniKernel.liftBy_zero] using h
  | cons head tail ih =>
      change MiniKernel.DependentPi.ContextOKSum (head :: (tail ++ globals)) at hcombined
      have htail : MiniKernel.DependentPi.ContextOKSum (tail ++ globals) := by
        cases hcombined with
        | base hconv =>
            cases hconv with
            | extend hconvTail _ => exact .base hconvTail
        | extend hsumTail _ => exact hsumTail
      have htailTyping := ih htail
      have hweak := htailTyping.weaken_insert htail (Nat.zero_le _) hcombined
      simpa [List.cons_append, MiniKernel.DependentPi.insertContextAt,
        MiniKernel.liftBy_comp, Nat.add_comm] using hweak

/-- Certified delta endpoints remain typed beneath any well-formed local
prefix. Both endpoints share the declaration-time type with all index shifts
accounted for. -/
theorem CertifiedGlobalEnvironment.globalDelta_endpoints_typed_under_locals
    {environment : RustEnvironment} (hcert : CertifiedGlobalEnvironment environment)
    (locals : List MiniKernel.Term)
    (hlocals : MiniKernel.DependentPi.ContextOKSum
      (locals ++ eraseRuntimeContextTypes (resolvedRuntimeContext environment)))
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value)) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      RustEnvRootStep environment (.const name) value ∧
      MiniKernel.DependentPi.HasTypeSum
        (locals ++ eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (erase (resolveGlobalNames environment locals.length (.const name)))
        (MiniKernel.liftBy (index + locals.length + 1) 0
          (erase (resolveGlobalNames preEnv 0 ty))) ∧
      MiniKernel.DependentPi.HasTypeSum
        (locals ++ eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (MiniKernel.liftBy (index + locals.length + 1) 0
          (erase (resolveGlobalNames preEnv 0 value)))
        (MiniKernel.liftBy (index + locals.length + 1) 0
          (erase (resolveGlobalNames preEnv 0 ty))) := by
  obtain ⟨preEnv, suffix, henv, hstep, hsource, htarget⟩ :=
    hcert.globalDelta_endpoints_typed hlookup
  have hsource' := HasTypeSum.weaken_prefix
    (globals := eraseRuntimeContextTypes (resolvedRuntimeContext environment))
    (locals := locals) hlocals hsource
  have htarget' := HasTypeSum.weaken_prefix
    (globals := eraseRuntimeContextTypes (resolvedRuntimeContext environment))
    (locals := locals) hlocals htarget
  have htypeShift (term : RustTerm) :
      MiniKernel.liftBy locals.length 0
          (MiniKernel.liftBy (index + 1) 0 (erase (resolveGlobalNames preEnv 0 term))) =
        MiniKernel.liftBy (index + locals.length + 1) 0
          (erase (resolveGlobalNames preEnv 0 term)) := by
    rw [MiniKernel.liftBy_comp]
    congr 1 <;> omega
  have hsourceTerm :
      MiniKernel.liftBy locals.length 0
          (erase (resolveGlobalNames environment 0 (.const name))) =
        erase (resolveGlobalNames environment locals.length (.const name)) := by
    rw [resolveGlobalNames_constant, hlookup, resolveGlobalNames_constant, hlookup]
    rfl
  refine ⟨preEnv, suffix, henv, hstep, ?_, ?_⟩
  · rw [← hsourceTerm]
    simpa only [htypeShift] using hsource'
  · simpa only [htypeShift] using htarget'

/-- A certified global definition step preserves any conversion-wrapped
typing of its constant, including when local binders precede the global
context. The shared lookup witness aligns the declaration type with the
source type before transporting the target through conversion. -/
theorem CertifiedGlobalEnvironment.globalDelta_step_preserves_typing
    {environment : RustEnvironment} (hcert : CertifiedGlobalEnvironment environment)
    (locals : List MiniKernel.Term)
    (hlocals : MiniKernel.DependentPi.ContextOKSum
      (locals ++ eraseRuntimeContextTypes (resolvedRuntimeContext environment)))
    {name : String} {index : Nat} {ty value : RustTerm}
    (hlookup : lookupIndexedDeclaration environment name =
      some (index, .defn ty value))
    {targetType : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeConv
      (locals ++ eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment locals.length (.const name))) targetType) :
    ∃ preEnv suffix,
      environment = preEnv ++ [(name, .defn ty value)] ++ suffix ∧
      RustEnvRootStep environment (.const name) value ∧
      MiniKernel.DependentPi.HasTypeSum
        (locals ++ eraseRuntimeContextTypes (resolvedRuntimeContext environment))
        (MiniKernel.liftBy (index + locals.length + 1) 0
          (erase (resolveGlobalNames preEnv 0 value))) targetType := by
  obtain ⟨preEnv, suffix, henv, hstep, hsource, htarget⟩ :=
    hcert.globalDelta_endpoints_typed_under_locals locals hlocals hlookup
  have hresolved : resolveGlobalNames environment locals.length (.const name) =
      .bound (index + locals.length) := by
    rw [resolveGlobalNames_constant, hlookup]
  rw [hresolved] at htyping hsource
  obtain ⟨sourceType, hsourceLookup, hsourceConv⟩ :=
    HasTypeConv.variable_lookup_general htyping rfl
  obtain ⟨endpointType, hendpointLookup, hendpointConv⟩ :=
    HasTypeSum.variable_lookup_general hsource rfl
  have htypeEq : endpointType = sourceType :=
    Option.some.inj (hendpointLookup.symm.trans hsourceLookup)
  subst endpointType
  have hsourceScoped := MiniKernel.DependentPi.HasTypeSum.scoped hsource hlocals.scoped
  have htypingScoped := MiniKernel.DependentPi.HasTypeConv.scoped htyping hlocals.scoped
  have htargetScoped := MiniKernel.DependentPi.HasTypeSum.scoped htarget hlocals.scoped
  have hconversion : MiniKernel.DependentPi.ScopedConv
      (locals ++ eraseRuntimeContextTypes (resolvedRuntimeContext environment)).length
      (MiniKernel.liftBy (index + locals.length + 1) 0
        (erase (resolveGlobalNames preEnv 0 ty))) targetType :=
    ⟨hendpointConv.symm.trans hsourceConv,
      hsourceScoped.2, htypingScoped.2⟩
  have htarget' := MiniKernel.DependentPi.HasTypeSum.convert htarget hconversion
  exact ⟨preEnv, suffix, henv, hstep, htarget'⟩

theorem erase_envRootStep {environment : RustEnvironment}
    {source target : RustTerm} (h : RustEnvRootStep environment source target) :
    LeanEnvHeadStep (eraseEnvironment environment) (erase source) (erase target) := by
  cases h with
  | core hcore => exact .core (erase_rootStep hcore)
  | delta =>
      apply LeanEnvHeadStep.delta
      exact erased_constant_delta (by assumption)

theorem erase_envRootStep_toWhnf {environment : RustEnvironment}
    {source target : RustTerm} (h : RustEnvRootStep environment source target) :
    LeanEnvWhnfRootStep (eraseEnvironment environment) (erase source) (erase target) := by
  cases h with
  | core hcore => exact .core (erase_rootStep_toWhnfRootStep hcore)
  | delta =>
      apply LeanEnvWhnfRootStep.delta
      exact erased_constant_delta (by assumption)

/-- Every successful combined Rust root branch erases to the corresponding
Lean global or local runtime step. -/
theorem erase_rustRuntimeRootContract {context : RustRuntimeContext}
    {environment : RustEnvironment} {source target : RustTerm}
    (h : rustRuntimeRootContract context environment source = some target) :
    LeanRuntimeRootStep (eraseEnvironment environment) (erase source) (erase target) := by
  have hstep := RustRuntimeRootStep.iff_rustRuntimeRootContract.mpr h
  cases hstep with
  | environment hroot => exact .environment (erase_envRootStep_toWhnf hroot)
  | contextValue hvalue => exact .contextValue (erase_contextValueStep hvalue)

/-- Finite sequences of Rust-shaped root reductions. This relation is an
operational closure; relating the executable fuel-driven WHNF function to it
is the subsequent evaluator-simulation obligation. -/
inductive RustEnvMultiStep (environment : RustEnvironment) :
    RustTerm → RustTerm → Prop where
  | refl (term : RustTerm) : RustEnvMultiStep environment term term
  | tail {source middle target : RustTerm} :
      RustEnvRootStep environment source middle →
      RustEnvMultiStep environment middle target →
      RustEnvMultiStep environment source target

/-- Erasure maps every finite modeled Rust root-step sequence to Lean's
environment-aware multi-step reduction. -/
theorem erase_envMultiStep {environment : RustEnvironment}
    {source target : RustTerm} (h : RustEnvMultiStep environment source target) :
    MiniKernel.DependentPi.MultiStep
      (LeanEnvHeadStep (eraseEnvironment environment)) (erase source) (erase target) := by
  induction h with
  | refl term => exact .refl (erase term)
  | tail hstep _ ih => exact .tail (erase_envRootStep hstep) ih

/-- Recursive evaluation contexts used by WHNF: function position and the
target/proof/equation positions of eliminators. -/
inductive RustEnvWhnfStep (environment : RustEnvironment) :
    RustTerm → RustTerm → Prop where
  | root {source target : RustTerm} :
      RustEnvRootStep environment source target → RustEnvWhnfStep environment source target
  | appFunction {fn fn' arg : RustTerm} :
      RustEnvWhnfStep environment fn fn' →
      RustEnvWhnfStep environment (.app fn arg) (.app fn' arg)
  | natRecTarget {motive base step target target' : RustTerm} :
      RustEnvWhnfStep environment target target' →
      RustEnvWhnfStep environment (.natRec motive base step target)
        (.natRec motive base step target')
  | eqRecTarget {type left motive proof value equation equation' : RustTerm} :
      RustEnvWhnfStep environment equation equation' →
      RustEnvWhnfStep environment (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | fstTarget {pair pair' : RustTerm} :
      RustEnvWhnfStep environment pair pair' →
      RustEnvWhnfStep environment (.fst pair) (.fst pair')
  | sndTarget {pair pair' : RustTerm} :
      RustEnvWhnfStep environment pair pair' →
      RustEnvWhnfStep environment (.snd pair) (.snd pair')
  | sumRecTarget {motive left right target target' : RustTerm} :
      RustEnvWhnfStep environment target target' →
      RustEnvWhnfStep environment (.sumRec motive left right target)
        (.sumRec motive left right target')
  | sigmaRecTarget {sigmaTy motive branch target target' : RustTerm} :
      RustEnvWhnfStep environment target target' →
      RustEnvWhnfStep environment (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch target')
  | unitRecTarget {motive proof target target' : RustTerm} :
      RustEnvWhnfStep environment target target' →
      RustEnvWhnfStep environment (.unitRec motive proof target)
        (.unitRec motive proof target')
  | emptyRecProof {motive proof proof' : RustTerm} :
      RustEnvWhnfStep environment proof proof' →
      RustEnvWhnfStep environment (.emptyRec motive proof) (.emptyRec motive proof')

inductive LeanEnvWhnfStep (environment : LeanEnvironment) :
    MiniKernel.Term → MiniKernel.Term → Prop where
  | root {source target : MiniKernel.Term} :
      LeanEnvHeadStep environment source target → LeanEnvWhnfStep environment source target
  | appFunction {fn fn' arg : MiniKernel.Term} :
      LeanEnvWhnfStep environment fn fn' →
      LeanEnvWhnfStep environment (.app fn arg) (.app fn' arg)
  | natRecTarget {motive base step target target' : MiniKernel.Term} :
      LeanEnvWhnfStep environment target target' →
      LeanEnvWhnfStep environment (.natRec motive base step target)
        (.natRec motive base step target')
  | eqRecTarget {type left motive proof value equation equation' : MiniKernel.Term} :
      LeanEnvWhnfStep environment equation equation' →
      LeanEnvWhnfStep environment (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | fstTarget {pair pair' : MiniKernel.Term} :
      LeanEnvWhnfStep environment pair pair' →
      LeanEnvWhnfStep environment (.fst pair) (.fst pair')
  | sndTarget {pair pair' : MiniKernel.Term} :
      LeanEnvWhnfStep environment pair pair' →
      LeanEnvWhnfStep environment (.snd pair) (.snd pair')
  | sumRecTarget {motive left right target target' : MiniKernel.Term} :
      LeanEnvWhnfStep environment target target' →
      LeanEnvWhnfStep environment (.sumRec motive left right target)
        (.sumRec motive left right target')
  | sigmaRecTarget {sigmaTy motive branch target target' : MiniKernel.Term} :
      LeanEnvWhnfStep environment target target' →
      LeanEnvWhnfStep environment (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch target')
  | unitRecTarget {motive proof target target' : MiniKernel.Term} :
      LeanEnvWhnfStep environment target target' →
      LeanEnvWhnfStep environment (.unitRec motive proof target)
        (.unitRec motive proof target')
  | emptyRecProof {motive proof proof' : MiniKernel.Term} :
      LeanEnvWhnfStep environment proof proof' →
      LeanEnvWhnfStep environment (.emptyRec motive proof) (.emptyRec motive proof')

/-- Recursive environment WHNF steps are also preserved by a synchronized
term and environment substitution. -/
theorem LeanEnvWhnfStep.substAt {environment : LeanEnvironment}
    {source target : MiniKernel.Term}
    (hstep : LeanEnvWhnfStep environment source target)
    (replacement : MiniKernel.Term) (cutoff : Nat) :
    LeanEnvWhnfStep
      (mapEnvironmentTerms (MiniKernel.substAt replacement cutoff) environment)
      (MiniKernel.substAt replacement cutoff source)
      (MiniKernel.substAt replacement cutoff target) := by
  induction hstep with
  | root hroot => exact .root (hroot.substAt replacement cutoff)
  | appFunction _ ih =>
      simpa [MiniKernel.substAt] using LeanEnvWhnfStep.appFunction ih
  | natRecTarget _ ih =>
      simpa [MiniKernel.substAt] using LeanEnvWhnfStep.natRecTarget ih
  | eqRecTarget _ ih =>
      simpa [MiniKernel.substAt] using LeanEnvWhnfStep.eqRecTarget ih
  | fstTarget _ ih =>
      simpa [MiniKernel.substAt] using LeanEnvWhnfStep.fstTarget ih
  | sndTarget _ ih =>
      simpa [MiniKernel.substAt] using LeanEnvWhnfStep.sndTarget ih
  | sumRecTarget _ ih =>
      simpa [MiniKernel.substAt] using LeanEnvWhnfStep.sumRecTarget ih
  | sigmaRecTarget _ ih =>
      simpa [MiniKernel.substAt] using LeanEnvWhnfStep.sigmaRecTarget ih
  | unitRecTarget _ ih =>
      simpa [MiniKernel.substAt] using LeanEnvWhnfStep.unitRecTarget ih
  | emptyRecProof _ ih =>
      simpa [MiniKernel.substAt] using LeanEnvWhnfStep.emptyRecProof ih

/-- Composing the context's capture-avoiding substitutions also transforms
global declarations, preserving each environment-aware WHNF step. -/
theorem instantiateRuntimeTermAux_preserves_LeanEnvWhnfStep
    (context : RustRuntimeContext) (cutoff : Nat) (environment : LeanEnvironment)
    {source target : MiniKernel.Term}
    (hstep : LeanEnvWhnfStep environment source target) :
    LeanEnvWhnfStep
      (mapEnvironmentTerms (instantiateRuntimeTermAux context cutoff) environment)
      (instantiateRuntimeTermAux context cutoff source)
      (instantiateRuntimeTermAux context cutoff target) := by
  induction context generalizing cutoff environment source target with
  | nil =>
      change LeanEnvWhnfStep (mapEnvironmentTerms id environment) source target
      rw [mapEnvironmentTerms_id]
      exact hstep
  | cons entry older ih =>
      cases hvalue : entry.value with
      | none =>
          simpa [instantiateRuntimeTermAux, hvalue] using
            ih (cutoff + 1) environment hstep
      | some value =>
          have hsubstituted := hstep.substAt (erase value) cutoff
          simpa [instantiateRuntimeTermAux, hvalue, mapEnvironmentTerms_comp,
            Function.comp_def] using
            ih cutoff (mapEnvironmentTerms (MiniKernel.substAt (erase value) cutoff)
              environment) hsubstituted

/-- With no global definitions, every environment-aware Lean WHNF step is an
ordinary calculus head step. -/
theorem LeanEnvWhnfStep.empty_toHeadStep {source target : MiniKernel.Term}
    (h : LeanEnvWhnfStep [] source target) :
    MiniKernel.DependentPi.HeadStep source target := by
  induction h with
  | root hroot =>
      cases hroot with
      | core hcore => exact hcore
      | delta name value hdelta => simp [deltaValue, lookupDeclaration] at hdelta
  | appFunction _ ih => exact .appFunction ih
  | natRecTarget _ ih => exact .natRecTarget ih
  | eqRecTarget _ ih => exact .eqRecTarget ih
  | fstTarget _ ih => exact .fstTarget ih
  | sndTarget _ ih => exact .sndTarget ih
  | sumRecTarget _ ih => exact .sumRecTarget ih
  | sigmaRecTarget _ ih => exact .sigmaRecTarget ih
  | unitRecTarget _ ih => exact .unitRecTarget ih
  | emptyRecProof _ ih => exact .emptyRecProof ih

/-- Erasure preserves every recursive WHNF evaluation-context step. -/
theorem erase_envWhnfStep {environment : RustEnvironment} {source target : RustTerm}
    (h : RustEnvWhnfStep environment source target) :
    LeanEnvWhnfStep (eraseEnvironment environment) (erase source) (erase target) := by
  induction h with
  | root hroot => exact .root (erase_envRootStep hroot)
  | appFunction _ ih => simpa [erase] using LeanEnvWhnfStep.appFunction ih
  | natRecTarget _ ih => simpa [erase] using LeanEnvWhnfStep.natRecTarget ih
  | eqRecTarget _ ih => simpa [erase] using LeanEnvWhnfStep.eqRecTarget ih
  | fstTarget _ ih => simpa [erase] using LeanEnvWhnfStep.fstTarget ih
  | sndTarget _ ih => simpa [erase] using LeanEnvWhnfStep.sndTarget ih
  | sumRecTarget _ ih => simpa [erase] using LeanEnvWhnfStep.sumRecTarget ih
  | sigmaRecTarget _ ih => simpa [erase] using LeanEnvWhnfStep.sigmaRecTarget ih
  | unitRecTarget _ ih => simpa [erase] using LeanEnvWhnfStep.unitRecTarget ih
  | emptyRecProof _ ih => simpa [erase] using LeanEnvWhnfStep.emptyRecProof ih

/-- The same erasure theorem for the evaluator-faithful relation with
root-only contractions. -/
theorem erase_envWhnfStep_toEval {environment : RustEnvironment}
    {source target : RustTerm} (h : RustEnvWhnfStep environment source target) :
    LeanEnvWhnfEvalStep (eraseEnvironment environment) (erase source) (erase target) := by
  induction h with
  | root hroot => exact .root (erase_envRootStep_toWhnf hroot)
  | appFunction _ ih => simpa [erase] using LeanEnvWhnfEvalStep.appFunction ih
  | natRecTarget _ ih => simpa [erase] using LeanEnvWhnfEvalStep.natRecTarget ih
  | eqRecTarget _ ih => simpa [erase] using LeanEnvWhnfEvalStep.eqRecTarget ih
  | fstTarget _ ih => simpa [erase] using LeanEnvWhnfEvalStep.fstTarget ih
  | sndTarget _ ih => simpa [erase] using LeanEnvWhnfEvalStep.sndTarget ih
  | sumRecTarget _ ih => simpa [erase] using LeanEnvWhnfEvalStep.sumRecTarget ih
  | sigmaRecTarget _ ih => simpa [erase] using LeanEnvWhnfEvalStep.sigmaRecTarget ih
  | unitRecTarget _ ih => simpa [erase] using LeanEnvWhnfEvalStep.unitRecTarget ih
  | emptyRecProof _ ih => simpa [erase] using LeanEnvWhnfEvalStep.emptyRecProof ih

/-- The narrow evaluator relation is stable under a sequence of local
substitutions, while global declaration terms receive the same substitutions. -/
theorem instantiateRuntimeTermAux_preserves_LeanEnvWhnfEvalStep
    (context : RustRuntimeContext) (cutoff : Nat) (environment : LeanEnvironment)
    {source target : MiniKernel.Term}
    (hstep : LeanEnvWhnfEvalStep environment source target) :
    LeanEnvWhnfEvalStep
      (mapEnvironmentTerms (instantiateRuntimeTermAux context cutoff) environment)
      (instantiateRuntimeTermAux context cutoff source)
      (instantiateRuntimeTermAux context cutoff target) := by
  induction context generalizing cutoff environment source target with
  | nil =>
      change LeanEnvWhnfEvalStep (mapEnvironmentTerms id environment) source target
      rw [mapEnvironmentTerms_id]
      exact hstep
  | cons entry older ih =>
      cases hvalue : entry.value with
      | none =>
          simpa [instantiateRuntimeTermAux, hvalue] using
            ih (cutoff + 1) environment hstep
      | some value =>
          have hsubstituted := hstep.substAt (erase value) cutoff
          simpa [instantiateRuntimeTermAux, hvalue, mapEnvironmentTerms_comp,
            Function.comp_def] using
            ih cutoff (mapEnvironmentTerms (MiniKernel.substAt (erase value) cutoff)
              environment) hsubstituted

/-- Recursive Rust WHNF steps remain in the narrow Lean evaluator relation
after local runtime-context instantiation. -/
theorem RustEnvWhnfStep.instantiate_preserves_LeanEnvWhnfEvalStep
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm} (hstep : RustEnvWhnfStep environment source target) :
    LeanEnvWhnfEvalStep
      (instantiateLeanEnvironment context (eraseEnvironment environment))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  change LeanEnvWhnfEvalStep
    (mapEnvironmentTerms (instantiateRuntimeTermAux context 0) (eraseEnvironment environment))
    (instantiateRuntimeTermAux context 0 (erase source))
    (instantiateRuntimeTermAux context 0 (erase target))
  exact instantiateRuntimeTermAux_preserves_LeanEnvWhnfEvalStep context 0
    (eraseEnvironment environment) (erase_envWhnfStep_toEval hstep)

theorem RustEnvWhnfStep.instantiate_preserves_LeanEnvWhnfStep
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (hstep : RustEnvWhnfStep environment source target) :
    LeanEnvWhnfStep (instantiateLeanEnvironment context (eraseEnvironment environment))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  change LeanEnvWhnfStep
    (mapEnvironmentTerms (instantiateRuntimeTermAux context 0) (eraseEnvironment environment))
    (instantiateRuntimeTermAux context 0 (erase source))
    (instantiateRuntimeTermAux context 0 (erase target))
  exact instantiateRuntimeTermAux_preserves_LeanEnvWhnfStep context 0
    (eraseEnvironment environment) (erase_envWhnfStep hstep)

inductive RustEnvWhnfMultiStep (environment : RustEnvironment) :
    RustTerm → RustTerm → Prop where
  | refl (term : RustTerm) : RustEnvWhnfMultiStep environment term term
  | tail {source middle target : RustTerm} :
      RustEnvWhnfStep environment source middle →
      RustEnvWhnfMultiStep environment middle target →
      RustEnvWhnfMultiStep environment source target

/-- Recursive WHNF-context sequences erase to environment-aware Lean
multi-step reduction. -/
theorem erase_envWhnfMultiStep {environment : RustEnvironment}
    {source target : RustTerm} (h : RustEnvWhnfMultiStep environment source target) :
    MiniKernel.DependentPi.MultiStep
      (LeanEnvWhnfStep (eraseEnvironment environment)) (erase source) (erase target) := by
  induction h with
  | refl term => exact .refl (erase term)
  | tail hstep _ ih => exact .tail (erase_envWhnfStep hstep) ih

/-- Recursive Rust WHNF traces transport through local instantiation while
remaining in the root-only Lean evaluator relation. -/
theorem RustEnvWhnfMultiStep.instantiate_toLeanEvalMultiStep
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (htrace : RustEnvWhnfMultiStep environment source target) :
    MiniKernel.DependentPi.MultiStep
      (LeanEnvWhnfEvalStep (instantiateLeanEnvironment context
        (eraseEnvironment environment)))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  induction htrace with
  | refl term => exact .refl _
  | tail hstep _ ih =>
      exact .tail (RustEnvWhnfStep.instantiate_preserves_LeanEnvWhnfEvalStep hstep) ih

/-- A finite Rust WHNF sequence in an empty global environment translates to
Lean convertibility. In a nonempty environment, delta unfolding still needs
the certified-global context bridge before it can enter pure `Conv`. -/
theorem RustEnvWhnfMultiStep.empty_toConv {source target : RustTerm}
    (h : RustEnvWhnfMultiStep [] source target) :
    MiniKernel.DependentPi.Conv (erase source) (erase target) := by
  induction h with
  | refl term => exact .refl (erase term)
  | tail hstep hrest ih =>
      rename_i source middle target
      have hstep' : LeanEnvWhnfStep [] (erase source) (erase middle) := by
        simpa [eraseEnvironment] using erase_envWhnfStep hstep
      exact .trans (.step hstep'.empty_toHeadStep) ih

/-- The same WHNF simulation supplies the conversion premise used by
application inference when both endpoints are scoped in the local context. -/
theorem RustEnvWhnfMultiStep.empty_scopedConv {source target : RustTerm}
    (depth : Nat) (h : RustEnvWhnfMultiStep [] source target)
    (hsource : MiniKernel.Scoped depth (erase source))
    (htarget : MiniKernel.Scoped depth (erase target)) :
    MiniKernel.DependentPi.ScopedConv depth (erase source) (erase target) :=
  ⟨h.empty_toConv, hsource, htarget⟩

/-- The empty-environment Rust WHNF simulation also yields a finite
compatible-reduction path, which can be used with typing preservation rather
than only as an untyped conversion witness. -/
theorem RustEnvWhnfMultiStep.empty_toCompatibleMulti {source target : RustTerm}
    (h : RustEnvWhnfMultiStep [] source target) :
    MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (erase source) (erase target) := by
  induction h with
  | refl term => exact .refl (erase term)
  | tail hstep hrest ih =>
      rename_i source middle target
      have hstep' : LeanEnvWhnfStep [] (erase source) (erase middle) := by
        simpa [eraseEnvironment] using erase_envWhnfStep hstep
      exact .tail (.head hstep'.empty_toHeadStep) ih

theorem HasTypeSum.compatibleSteps_preserves_typing
    {context : List MiniKernel.DependentPi.CoreTerm}
    {source target ty : MiniKernel.DependentPi.CoreTerm}
    (hctx : MiniKernel.DependentPi.ContextOKSum context)
    (htyping : MiniKernel.DependentPi.HasTypeSum context source ty)
    (hsteps : MiniKernel.DependentPi.MultiStep
      MiniKernel.DependentPi.CompatibleStep source target) :
    MiniKernel.DependentPi.HasTypeSum context target ty := by
  induction hsteps with
  | refl => exact htyping
  | tail hstep _ ih =>
      exact ih (MiniKernel.DependentPi.HasTypeSum.compatibleStep_preserves_typing
        hctx htyping hstep)

/-- Typing survives any modeled empty-environment Rust WHNF sequence. This
composes the operation simulation with compatible-step preservation in the
independent typing metatheory. -/
theorem RustEnvWhnfMultiStep.empty_preserves_typing {context : RustContext}
    {source target : RustTerm} {ty : MiniKernel.Term}
    (hctx : MiniKernel.DependentPi.ContextOKConv (context.map erase))
    (htyping : MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase source) ty)
    (hsteps : RustEnvWhnfMultiStep [] source target) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase) (erase target) ty :=
  MiniKernel.DependentPi.HasTypeConv.compatibleSteps_preserves_typing
    hctx htyping hsteps.empty_toCompatibleMulti

theorem RustEnvWhnfMultiStep.empty_preserves_typing_sum {context : RustContext}
    {source target : RustTerm} {ty : MiniKernel.DependentPi.CoreTerm}
    (hctx : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    (htyping : MiniKernel.DependentPi.HasTypeSum (context.map erase)
      (erase source) ty)
    (hsteps : RustEnvWhnfMultiStep [] source target) :
    MiniKernel.DependentPi.HasTypeSum (context.map erase) (erase target) ty :=
  HasTypeSum.compatibleSteps_preserves_typing hctx htyping
    hsteps.empty_toCompatibleMulti

/-- Empty-environment WHNF preserves scope because each erased step is a
syntax-directed Lean head step. -/
theorem RustEnvWhnfMultiStep.empty_preserves_scope {source target : RustTerm}
    (depth : Nat) (h : RustEnvWhnfMultiStep [] source target)
    (hsource : MiniKernel.Scoped depth (erase source)) :
    MiniKernel.Scoped depth (erase target) := by
  induction h with
  | refl term => exact hsource
  | tail hstep hrest ih =>
      rename_i source middle target
      have hstep' : LeanEnvWhnfStep [] (erase source) (erase middle) := by
        simpa [eraseEnvironment] using erase_envWhnfStep hstep
      exact ih (hstep'.empty_toHeadStep.preserves_scoped depth hsource)

/-- Compose the function-type WHNF path with the application inference rule.
This is the complete modeled application case when no global definitions or
let-valued context entries are unfolded. -/
theorem RustAppInfer.ofEmptyWhnf {maxLevel : Nat} {context : RustContext}
    {fn arg domain codomain fnType argType : RustTerm} (piName : String)
    (hctx : MiniKernel.DependentPi.ContextOKConv (context.map erase))
    (hfn : RustInferFragment maxLevel context fn fnType)
    (hfnWhnf : RustEnvWhnfMultiStep [] fnType (.pi piName domain codomain))
    (harg : RustInferFragment maxLevel context arg argType)
    (hargConv : MiniKernel.DependentPi.ScopedConv (context.length)
      (erase argType) (erase domain)) :
    RustAppInfer maxLevel context (.app fn arg) (substTop arg codomain) := by
  have hfnTypeScoped :=
    (MiniKernel.DependentPi.HasTypeConv.scoped hfn.soundConv hctx.scoped).2
  have hfnTypeScoped' : MiniKernel.Scoped context.length (erase fnType) := by
    simpa using hfnTypeScoped
  have hpiScoped := hfnWhnf.empty_preserves_scope context.length hfnTypeScoped'
  have hfnConv := hfnWhnf.empty_scopedConv context.length hfnTypeScoped' hpiScoped
  exact .app hfn hfnConv harg hargConv

theorem RustSumAppInfer.ofEmptyWhnf {maxLevel : Nat} {context : RustContext}
    {fn arg domain codomain fnType argType : RustTerm} (piName : String)
    (hctx : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    (hfn : RustSumInferFragment maxLevel context fn fnType)
    (hfnWhnf : RustEnvWhnfMultiStep [] fnType (.pi piName domain codomain))
    (harg : RustSumInferFragment maxLevel context arg argType)
    (hargConv : MiniKernel.DependentPi.ScopedConv (context.length)
      (erase argType) (erase domain)) :
    RustSumAppInfer maxLevel context (.app fn arg) (substTop arg codomain) := by
  have hfnTyped := hfn.sound
  have hfnTypeScoped :=
    (MiniKernel.DependentPi.HasTypeSum.scoped hfnTyped hctx.scoped).2
  have hfnTypeScoped' : MiniKernel.Scoped context.length (erase fnType) := by
    simpa using hfnTypeScoped
  have hpiScoped := hfnWhnf.empty_preserves_scope context.length hfnTypeScoped'
  have hfnConv := hfnWhnf.empty_scopedConv context.length hfnTypeScoped' hpiScoped
  exact .app hfn hfnConv harg hargConv

/-- Complete modeled runtime WHNF steps include global/syntax-driven steps
and context-dependent let-value unfolding, closed under the same recursive
evaluation positions as the executable evaluator. -/
inductive RustRuntimeWhnfStep (context : RustRuntimeContext)
    (environment : RustEnvironment) : RustTerm → RustTerm → Prop where
  | environment {source target : RustTerm} :
      RustEnvWhnfStep environment source target →
      RustRuntimeWhnfStep context environment source target
  | contextValue {source target : RustTerm} :
      RustContextValueStep context source target →
      RustRuntimeWhnfStep context environment source target
  | appFunction {fn fn' arg : RustTerm} :
      RustRuntimeWhnfStep context environment fn fn' →
      RustRuntimeWhnfStep context environment (.app fn arg) (.app fn' arg)
  | natRecTarget {motive base step target target' : RustTerm} :
      RustRuntimeWhnfStep context environment target target' →
      RustRuntimeWhnfStep context environment (.natRec motive base step target)
        (.natRec motive base step target')
  | eqRecTarget {type left motive proof value equation equation' : RustTerm} :
      RustRuntimeWhnfStep context environment equation equation' →
      RustRuntimeWhnfStep context environment (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | fstTarget {pair pair' : RustTerm} :
      RustRuntimeWhnfStep context environment pair pair' →
      RustRuntimeWhnfStep context environment (.fst pair) (.fst pair')
  | sndTarget {pair pair' : RustTerm} :
      RustRuntimeWhnfStep context environment pair pair' →
      RustRuntimeWhnfStep context environment (.snd pair) (.snd pair')
  | sumRecTarget {motive left right target target' : RustTerm} :
      RustRuntimeWhnfStep context environment target target' →
      RustRuntimeWhnfStep context environment (.sumRec motive left right target)
        (.sumRec motive left right target')
  | sigmaRecTarget {sigmaTy motive branch target target' : RustTerm} :
      RustRuntimeWhnfStep context environment target target' →
      RustRuntimeWhnfStep context environment (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch target')
  | unitRecTarget {motive proof target target' : RustTerm} :
      RustRuntimeWhnfStep context environment target target' →
      RustRuntimeWhnfStep context environment (.unitRec motive proof target)
        (.unitRec motive proof target')
  | emptyRecProof {motive proof proof' : RustTerm} :
      RustRuntimeWhnfStep context environment proof proof' →
      RustRuntimeWhnfStep context environment (.emptyRec motive proof)
        (.emptyRec motive proof')

/-- Every recursive environment WHNF step in a successfully validated
environment becomes an exact runtime step after resolving global names into
the certified runtime context. This composes the root delta alignment with
all WHNF evaluation positions. -/
theorem SuccessfulValidationTrace.envWhnfStep_resolves
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    {source target : RustTerm}
    (hstep : RustEnvWhnfStep environment source target) :
    RustRuntimeWhnfStep (resolvedRuntimeContext environment) []
      (resolveGlobalNames environment 0 source)
      (resolveGlobalNames environment 0 target) := by
  induction hstep with
  | root hroot =>
      have hresolved := htrace.envRootStep_resolves_exact hroot
      cases hresolved with
      | environment henv => exact .environment (.root henv)
      | contextValue hcontext => exact .contextValue hcontext
  | appFunction _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.appFunction ih
  | natRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.natRecTarget ih
  | eqRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.eqRecTarget ih
  | fstTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.fstTarget ih
  | sndTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.sndTarget ih
  | sumRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.sumRecTarget ih
  | sigmaRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.sigmaRecTarget ih
  | unitRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.unitRecTarget ih
  | emptyRecProof _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.emptyRecProof ih

/-- Environment WHNF steps resolve exactly in a combined runtime context with
locals in front of the certified global definitions. -/
theorem SuccessfulValidationTrace.envWhnfStep_resolves_underLocals
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    (locals : RustRuntimeContext)
    {source target : RustTerm}
    (hstep : RustEnvWhnfStep environment source target) :
    RustRuntimeWhnfStep
      (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)
      []
      (resolveGlobalNames environment locals.length source)
      (resolveGlobalNames environment locals.length target) := by
  induction hstep with
  | root hroot =>
      have hresolved := htrace.envRootStep_resolves_underLocals locals hroot
      cases hresolved with
      | environment henv => exact .environment (.root henv)
      | contextValue hcontext => exact .contextValue hcontext
  | appFunction _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.appFunction ih
  | natRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.natRecTarget ih
  | eqRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.eqRecTarget ih
  | fstTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.fstTarget ih
  | sndTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.sndTarget ih
  | sumRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.sumRecTarget ih
  | sigmaRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.sigmaRecTarget ih
  | unitRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.unitRecTarget ih
  | emptyRecProof _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.emptyRecProof ih

/-- Complete mixed runtime WHNF steps simulate exactly after resolving global
names at the current local-context depth. Both local lookup and global delta
targets land in the same combined runtime context. -/
theorem SuccessfulValidationTrace.runtimeWhnfStep_resolves_underLocals
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    (locals : RustRuntimeContext)
    {source target : RustTerm}
    (hstep : RustRuntimeWhnfStep locals environment source target) :
    RustRuntimeWhnfStep
      (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)
      []
      (resolveGlobalNames environment locals.length source)
      (resolveGlobalNames environment locals.length target) := by
  induction hstep with
  | environment henv =>
      exact htrace.envWhnfStep_resolves_underLocals locals henv
  | contextValue hcontext =>
      cases hcontext with
      | value index stored hlookup =>
          exact .contextValue
            (RustContextValueStep.resolveGlobalNames_underLocals
              (environment := environment) (locals := locals)
              (globals := resolvedRuntimeContext environment)
              (.value index stored hlookup))
  | appFunction _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.appFunction ih
  | natRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.natRecTarget ih
  | eqRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.eqRecTarget ih
  | fstTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.fstTarget ih
  | sndTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.sndTarget ih
  | sumRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.sumRecTarget ih
  | sigmaRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.sigmaRecTarget ih
  | unitRecTarget _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.unitRecTarget ih
  | emptyRecProof _ ih =>
      simpa [resolveGlobalNames] using RustRuntimeWhnfStep.emptyRecProof ih

inductive LeanRuntimeWhnfStep (environment : LeanEnvironment) :
    MiniKernel.Term → MiniKernel.Term → Prop where
  | environment {source target : MiniKernel.Term} :
      LeanEnvWhnfStep environment source target →
      LeanRuntimeWhnfStep environment source target
  | contextValue {source target : MiniKernel.Term} :
      LeanContextValueStep source target →
      LeanRuntimeWhnfStep environment source target
  | appFunction {fn fn' arg : MiniKernel.Term} :
      LeanRuntimeWhnfStep environment fn fn' →
      LeanRuntimeWhnfStep environment (.app fn arg) (.app fn' arg)
  | natRecTarget {motive base step target target' : MiniKernel.Term} :
      LeanRuntimeWhnfStep environment target target' →
      LeanRuntimeWhnfStep environment (.natRec motive base step target)
        (.natRec motive base step target')
  | eqRecTarget {type left motive proof value equation equation' : MiniKernel.Term} :
      LeanRuntimeWhnfStep environment equation equation' →
      LeanRuntimeWhnfStep environment (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | fstTarget {pair pair' : MiniKernel.Term} :
      LeanRuntimeWhnfStep environment pair pair' →
      LeanRuntimeWhnfStep environment (.fst pair) (.fst pair')
  | sndTarget {pair pair' : MiniKernel.Term} :
      LeanRuntimeWhnfStep environment pair pair' →
      LeanRuntimeWhnfStep environment (.snd pair) (.snd pair')
  | sumRecTarget {motive left right target target' : MiniKernel.Term} :
      LeanRuntimeWhnfStep environment target target' →
      LeanRuntimeWhnfStep environment (.sumRec motive left right target)
        (.sumRec motive left right target')
  | sigmaRecTarget {sigmaTy motive branch target target' : MiniKernel.Term} :
      LeanRuntimeWhnfStep environment target target' →
      LeanRuntimeWhnfStep environment (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch target')
  | unitRecTarget {motive proof target target' : MiniKernel.Term} :
      LeanRuntimeWhnfStep environment target target' →
      LeanRuntimeWhnfStep environment (.unitRec motive proof target)
        (.unitRec motive proof target')
  | emptyRecProof {motive proof proof' : MiniKernel.Term} :
      LeanRuntimeWhnfStep environment proof proof' →
      LeanRuntimeWhnfStep environment (.emptyRec motive proof)
        (.emptyRec motive proof')

 /-- Runtime WHNF simulation relation using the narrow evaluator relation and
the explicit local-let stutter boundary. -/
inductive LeanRuntimeWhnfEvalStep (environment : LeanEnvironment) :
    MiniKernel.Term → MiniKernel.Term → Prop where
  | environment {source target : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment source target →
      LeanRuntimeWhnfEvalStep environment source target
  | contextValue {source target : MiniKernel.Term} :
      LeanContextValueStep source target →
      LeanRuntimeWhnfEvalStep environment source target
  | appFunction {fn fn' arg : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStep environment fn fn' →
      LeanRuntimeWhnfEvalStep environment (.app fn arg) (.app fn' arg)
  | natRecTarget {motive base step target target' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStep environment target target' →
      LeanRuntimeWhnfEvalStep environment (.natRec motive base step target)
        (.natRec motive base step target')
  | eqRecTarget {type left motive proof value equation equation' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStep environment equation equation' →
      LeanRuntimeWhnfEvalStep environment (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | fstTarget {pair pair' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStep environment pair pair' →
      LeanRuntimeWhnfEvalStep environment (.fst pair) (.fst pair')
  | sndTarget {pair pair' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStep environment pair pair' →
      LeanRuntimeWhnfEvalStep environment (.snd pair) (.snd pair')
  | sumRecTarget {motive left right target target' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStep environment target target' →
      LeanRuntimeWhnfEvalStep environment (.sumRec motive left right target)
        (.sumRec motive left right target')
  | sigmaRecTarget {sigmaTy motive branch target target' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStep environment target target' →
      LeanRuntimeWhnfEvalStep environment (.sigmaRec sigmaTy motive branch target)
        (.sigmaRec sigmaTy motive branch target')
  | unitRecTarget {motive proof target target' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStep environment target target' →
      LeanRuntimeWhnfEvalStep environment (.unitRec motive proof target)
        (.unitRec motive proof target')
  | emptyRecProof {motive proof proof' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStep environment proof proof' →
      LeanRuntimeWhnfEvalStep environment (.emptyRec motive proof)
        (.emptyRec motive proof')

/-- Exact runtime counterpart indexed by the concrete Rust local context.
Global/syntax computation uses the narrow evaluator relation; local unfolding
must satisfy `LeanContextValueStepIn` for this very context. -/
inductive LeanRuntimeWhnfEvalStepIn (context : RustRuntimeContext)
    (environment : LeanEnvironment) : MiniKernel.Term → MiniKernel.Term → Prop where
  | environment {source target : MiniKernel.Term} :
      LeanEnvWhnfEvalStep environment source target →
      LeanRuntimeWhnfEvalStepIn context environment source target
  | contextValue {source target : MiniKernel.Term} :
      LeanContextValueStepIn context source target →
      LeanRuntimeWhnfEvalStepIn context environment source target
  | appFunction {fn fn' arg : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStepIn context environment fn fn' →
      LeanRuntimeWhnfEvalStepIn context environment (.app fn arg) (.app fn' arg)
  | natRecTarget {motive base step target target' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStepIn context environment target target' →
      LeanRuntimeWhnfEvalStepIn context environment (.natRec motive base step target)
        (.natRec motive base step target')
  | eqRecTarget {type left motive proof value equation equation' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStepIn context environment equation equation' →
      LeanRuntimeWhnfEvalStepIn context environment
        (.eqRec type left motive proof value equation)
        (.eqRec type left motive proof value equation')
  | fstTarget {pair pair' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStepIn context environment pair pair' →
      LeanRuntimeWhnfEvalStepIn context environment (.fst pair) (.fst pair')
  | sndTarget {pair pair' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStepIn context environment pair pair' →
      LeanRuntimeWhnfEvalStepIn context environment (.snd pair) (.snd pair')
  | sumRecTarget {motive left right target target' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStepIn context environment target target' →
      LeanRuntimeWhnfEvalStepIn context environment
        (.sumRec motive left right target) (.sumRec motive left right target')
  | sigmaRecTarget {sigmaTy motive branch target target' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStepIn context environment target target' →
      LeanRuntimeWhnfEvalStepIn context environment
        (.sigmaRec sigmaTy motive branch target) (.sigmaRec sigmaTy motive branch target')
  | unitRecTarget {motive proof target target' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStepIn context environment target target' →
      LeanRuntimeWhnfEvalStepIn context environment (.unitRec motive proof target)
        (.unitRec motive proof target')
  | emptyRecProof {motive proof proof' : MiniKernel.Term} :
      LeanRuntimeWhnfEvalStepIn context environment proof proof' →
      LeanRuntimeWhnfEvalStepIn context environment (.emptyRec motive proof)
        (.emptyRec motive proof')

/-- Reflect every environment-aware Lean weak-head evaluation step into the
corresponding Rust recursive evaluation position. -/
theorem RustEnvWhnfStep.of_LeanEnvWhnfEvalStep
    {environment : LeanEnvironment} {source target : MiniKernel.Term}
    (hstep : LeanEnvWhnfEvalStep environment source target) :
    ∃ rustTarget,
      RustEnvWhnfStep (reifyEnvironment environment) (reify source) rustTarget ∧
        erase (reify source) = source ∧ erase rustTarget = target := by
  induction hstep with
  | root hroot =>
      obtain ⟨rustTarget, hroot', htarget⟩ :=
        RustEnvRootStep.of_LeanEnvWhnfRootStep hroot
      exact ⟨rustTarget, .root hroot', by simp [erase_reify], htarget⟩
  | appFunction _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.app rustTarget (reify _), .appFunction hstep', by simpa using hsource,
        by simpa [erase] using htarget⟩
  | natRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.natRec (reify _) (reify _) (reify _) rustTarget,
        .natRecTarget hstep', by simpa using hsource, by simpa [erase] using htarget⟩
  | eqRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.eqRec (reify _) (reify _) (reify _) (reify _) (reify _) rustTarget,
        .eqRecTarget hstep', by simpa using hsource, by simpa [erase] using htarget⟩
  | fstTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.fst rustTarget, .fstTarget hstep', by simpa using hsource,
        by simpa [erase] using htarget⟩
  | sndTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.snd rustTarget, .sndTarget hstep', by simpa using hsource,
        by simpa [erase] using htarget⟩
  | sumRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.sumRec (reify _) (reify _) (reify _) rustTarget,
        .sumRecTarget hstep', by simpa using hsource, by simpa [erase] using htarget⟩
  | sigmaRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.sigmaRec (reify _) (reify _) (reify _) rustTarget,
        .sigmaRecTarget hstep', by simpa using hsource, by simpa [erase] using htarget⟩
  | unitRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.unitRec (reify _) (reify _) rustTarget, .unitRecTarget hstep',
        by simpa using hsource, by simpa [erase] using htarget⟩
  | emptyRecProof _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.emptyRec (reify _) rustTarget, .emptyRecProof hstep',
        by simpa using hsource, by simpa [erase] using htarget⟩

/-- Full recursive runtime evaluation steps reflect into Rust runtime steps,
including the exact local-context lookup rule, over canonical reifications. -/
theorem RustRuntimeWhnfStep.of_LeanRuntimeWhnfEvalStepIn
    {context : RustRuntimeContext} {environment : LeanEnvironment}
    {source target : MiniKernel.Term}
    (hstep : LeanRuntimeWhnfEvalStepIn context environment source target) :
    ∃ rustTarget,
      RustRuntimeWhnfStep context (reifyEnvironment environment)
        (reify source) rustTarget ∧ erase (reify source) = source ∧
          erase rustTarget = target := by
  induction hstep with
  | environment henv =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ :=
        RustEnvWhnfStep.of_LeanEnvWhnfEvalStep henv
      exact ⟨rustTarget, .environment hstep', hsource, htarget⟩
  | contextValue hvalue =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ :=
        RustContextValueStep.of_LeanContextValueStepIn hvalue
      exact ⟨rustTarget, .contextValue hstep', hsource, htarget⟩
  | appFunction _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.app rustTarget (reify _), .appFunction hstep', by simpa using hsource,
        by simpa [erase] using htarget⟩
  | natRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.natRec (reify _) (reify _) (reify _) rustTarget,
        .natRecTarget hstep', by simpa using hsource, by simpa [erase] using htarget⟩
  | eqRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.eqRec (reify _) (reify _) (reify _) (reify _) (reify _) rustTarget,
        .eqRecTarget hstep', by simpa using hsource, by simpa [erase] using htarget⟩
  | fstTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.fst rustTarget, .fstTarget hstep', by simpa using hsource,
        by simpa [erase] using htarget⟩
  | sndTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.snd rustTarget, .sndTarget hstep', by simpa using hsource,
        by simpa [erase] using htarget⟩
  | sumRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.sumRec (reify _) (reify _) (reify _) rustTarget,
        .sumRecTarget hstep', by simpa using hsource, by simpa [erase] using htarget⟩
  | sigmaRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.sigmaRec (reify _) (reify _) (reify _) rustTarget,
        .sigmaRecTarget hstep', by simpa using hsource, by simpa [erase] using htarget⟩
  | unitRecTarget _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.unitRec (reify _) (reify _) rustTarget, .unitRecTarget hstep',
        by simpa using hsource, by simpa [erase] using htarget⟩
  | emptyRecProof _ ih =>
      obtain ⟨rustTarget, hstep', hsource, htarget⟩ := ih
      exact ⟨.emptyRec (reify _) rustTarget, .emptyRecProof hstep',
        by simpa using hsource, by simpa [erase] using htarget⟩

/-- Every recursive Rust runtime WHNF step erases to the Lean evaluator
relation whose local rules are tied to the exact executable lookup context. -/
theorem erase_runtimeWhnfStepIn {context : RustRuntimeContext}
    {environment : RustEnvironment} {source target : RustTerm}
    (h : RustRuntimeWhnfStep context environment source target) :
    LeanRuntimeWhnfEvalStepIn context (eraseEnvironment environment)
      (erase source) (erase target) := by
  induction h with
  | environment hstep => exact .environment (erase_envWhnfStep_toEval hstep)
  | contextValue hstep => exact .contextValue (erase_contextValueStepIn hstep)
  | appFunction _ ih => simpa [erase] using LeanRuntimeWhnfEvalStepIn.appFunction ih
  | natRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfEvalStepIn.natRecTarget ih
  | eqRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfEvalStepIn.eqRecTarget ih
  | fstTarget _ ih => simpa [erase] using LeanRuntimeWhnfEvalStepIn.fstTarget ih
  | sndTarget _ ih => simpa [erase] using LeanRuntimeWhnfEvalStepIn.sndTarget ih
  | sumRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfEvalStepIn.sumRecTarget ih
  | sigmaRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfEvalStepIn.sigmaRecTarget ih
  | unitRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfEvalStepIn.unitRecTarget ih
  | emptyRecProof _ ih => simpa [erase] using LeanRuntimeWhnfEvalStepIn.emptyRecProof ih

/-- Every runtime WHNF step becomes a Lean step after instantiation, or an
equality when it unfolds a local definition. -/
theorem RustRuntimeWhnfStep.instantiation_step_or_eq
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (hstep : RustRuntimeWhnfStep context environment source target) :
    LeanRuntimeWhnfStep (instantiateLeanEnvironment context (eraseEnvironment environment))
        (instantiateRuntimeTerm context (erase source))
        (instantiateRuntimeTerm context (erase target)) ∨
      instantiateRuntimeTerm context (erase source) =
        instantiateRuntimeTerm context (erase target) := by
  induction hstep with
  | environment henv =>
      exact Or.inl (.environment
        (RustEnvWhnfStep.instantiate_preserves_LeanEnvWhnfStep henv))
  | contextValue hvalue =>
      exact Or.inr (RustContextValueStep.instantiation_eq hvalue)
  | appFunction _ ih =>
      rcases ih with hstep | heq
      · left
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_app]
          using LeanRuntimeWhnfStep.appFunction hstep
      · right
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_app] using heq
  | natRecTarget _ ih =>
      rcases ih with hstep | heq
      · left
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_natRec]
          using LeanRuntimeWhnfStep.natRecTarget hstep
      · right
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_natRec] using heq
  | eqRecTarget _ ih =>
      rcases ih with hstep | heq
      · left
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_eqRec]
          using LeanRuntimeWhnfStep.eqRecTarget hstep
      · right
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_eqRec] using heq
  | fstTarget _ ih =>
      rcases ih with hstep | heq
      · left
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_fst]
          using LeanRuntimeWhnfStep.fstTarget hstep
      · right
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_fst] using heq
  | sndTarget _ ih =>
      rcases ih with hstep | heq
      · left
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_snd]
          using LeanRuntimeWhnfStep.sndTarget hstep
      · right
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_snd] using heq
  | sumRecTarget _ ih =>
      rcases ih with hstep | heq
      · left
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sumRec]
          using LeanRuntimeWhnfStep.sumRecTarget hstep
      · right
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sumRec] using heq
  | sigmaRecTarget _ ih =>
      rcases ih with hstep | heq
      · left
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sigmaRec]
          using LeanRuntimeWhnfStep.sigmaRecTarget hstep
      · right
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sigmaRec] using heq
  | unitRecTarget _ ih =>
      rcases ih with hstep | heq
      · left
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_unitRec]
          using LeanRuntimeWhnfStep.unitRecTarget hstep
      · right
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_unitRec] using heq
  | emptyRecProof _ ih =>
      rcases ih with hstep | heq
      · left
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_emptyRec]
          using LeanRuntimeWhnfStep.emptyRecProof hstep
      · right
        simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_emptyRec] using heq

/-- Every runtime WHNF step becomes a step in the narrow Lean evaluator
relation after instantiation, or an equality for local let-value lookup. -/
theorem RustRuntimeWhnfStep.instantiation_step_or_eq_eval
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (hstep : RustRuntimeWhnfStep context environment source target) :
    LeanRuntimeWhnfEvalStep (instantiateLeanEnvironment context (eraseEnvironment environment))
        (instantiateRuntimeTerm context (erase source))
        (instantiateRuntimeTerm context (erase target)) ∨
      instantiateRuntimeTerm context (erase source) =
        instantiateRuntimeTerm context (erase target) := by
  induction hstep with
  | environment henv =>
      exact Or.inl (.environment
        (RustEnvWhnfStep.instantiate_preserves_LeanEnvWhnfEvalStep henv))
  | contextValue hvalue => exact Or.inr (RustContextValueStep.instantiation_eq hvalue)
  | appFunction _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_app] using
            LeanRuntimeWhnfEvalStep.appFunction hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_app] using heq)
  | natRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_natRec] using
            LeanRuntimeWhnfEvalStep.natRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_natRec] using heq)
  | eqRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_eqRec] using
            LeanRuntimeWhnfEvalStep.eqRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_eqRec] using heq)
  | fstTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_fst] using
            LeanRuntimeWhnfEvalStep.fstTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_fst] using heq)
  | sndTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_snd] using
            LeanRuntimeWhnfEvalStep.sndTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_snd] using heq)
  | sumRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sumRec] using
            LeanRuntimeWhnfEvalStep.sumRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sumRec] using heq)
  | sigmaRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sigmaRec] using
            LeanRuntimeWhnfEvalStep.sigmaRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sigmaRec] using heq)
  | unitRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_unitRec] using
            LeanRuntimeWhnfEvalStep.unitRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_unitRec] using heq)
  | emptyRecProof _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_emptyRec] using
            LeanRuntimeWhnfEvalStep.emptyRecProof hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_emptyRec] using heq)

/-- Runtime-step instantiation separates global/syntax reduction from local
let unfolding: the former is a Lean environment evaluation step, while the
latter becomes equality. -/
theorem RustRuntimeWhnfStep.instantiation_envStep_or_eq
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (hstep : RustRuntimeWhnfStep context environment source target) :
    LeanEnvWhnfEvalStep
        (instantiateLeanEnvironment context (eraseEnvironment environment))
        (instantiateRuntimeTerm context (erase source))
        (instantiateRuntimeTerm context (erase target)) ∨
      instantiateRuntimeTerm context (erase source) =
        instantiateRuntimeTerm context (erase target) := by
  induction hstep with
  | environment henv =>
      exact Or.inl (RustEnvWhnfStep.instantiate_preserves_LeanEnvWhnfEvalStep henv)
  | contextValue hvalue => exact Or.inr (RustContextValueStep.instantiation_eq hvalue)
  | appFunction _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_app] using
            LeanEnvWhnfEvalStep.appFunction hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_app] using heq)
  | natRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_natRec] using
            LeanEnvWhnfEvalStep.natRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_natRec] using heq)
  | eqRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_eqRec] using
            LeanEnvWhnfEvalStep.eqRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_eqRec] using heq)
  | fstTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_fst] using
            LeanEnvWhnfEvalStep.fstTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_fst] using heq)
  | sndTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_snd] using
            LeanEnvWhnfEvalStep.sndTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_snd] using heq)
  | sumRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sumRec] using
            LeanEnvWhnfEvalStep.sumRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sumRec] using heq)
  | sigmaRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sigmaRec] using
            LeanEnvWhnfEvalStep.sigmaRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_sigmaRec] using heq)
  | unitRecTarget _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_unitRec] using
            LeanEnvWhnfEvalStep.unitRecTarget hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_unitRec] using heq)
  | emptyRecProof _ ih =>
      rcases ih with hstep | heq
      · exact Or.inl (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_emptyRec] using
            LeanEnvWhnfEvalStep.emptyRecProof hstep)
      · exact Or.inr (by
          simpa [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_emptyRec] using heq)

/-- Erasure transports unified runtime WHNF steps, including local context
unfolding, into the corresponding Lean relation. -/
theorem erase_runtimeWhnfStep {context : RustRuntimeContext}
    {environment : RustEnvironment} {source target : RustTerm}
    (h : RustRuntimeWhnfStep context environment source target) :
    LeanRuntimeWhnfStep (eraseEnvironment environment) (erase source) (erase target) := by
  induction h with
  | environment hstep => exact .environment (erase_envWhnfStep hstep)
  | contextValue hstep => exact .contextValue (erase_contextValueStep hstep)
  | appFunction _ ih => simpa [erase] using LeanRuntimeWhnfStep.appFunction ih
  | natRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfStep.natRecTarget ih
  | eqRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfStep.eqRecTarget ih
  | fstTarget _ ih => simpa [erase] using LeanRuntimeWhnfStep.fstTarget ih
  | sndTarget _ ih => simpa [erase] using LeanRuntimeWhnfStep.sndTarget ih
  | sumRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfStep.sumRecTarget ih
  | sigmaRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfStep.sigmaRecTarget ih
  | unitRecTarget _ ih => simpa [erase] using LeanRuntimeWhnfStep.unitRecTarget ih
  | emptyRecProof _ ih => simpa [erase] using LeanRuntimeWhnfStep.emptyRecProof ih

inductive RustRuntimeWhnfMultiStep (context : RustRuntimeContext)
    (environment : RustEnvironment) : RustTerm → RustTerm → Prop where
  | refl (term : RustTerm) : RustRuntimeWhnfMultiStep context environment term term
  | tail {source middle target : RustTerm} :
      RustRuntimeWhnfStep context environment source middle →
      RustRuntimeWhnfMultiStep context environment middle target →
      RustRuntimeWhnfMultiStep context environment source target

/-- Finite global/syntax WHNF traces in a successful validation trace become
finite runtime traces over the resolved context. Every delta endpoint is now
aligned with its exact resolved target, so the sequence composes directly. -/
theorem SuccessfulValidationTrace.envWhnfMultiStep_resolves
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    {source target : RustTerm}
    (hsteps : RustEnvWhnfMultiStep environment source target) :
    RustRuntimeWhnfMultiStep (resolvedRuntimeContext environment) []
      (resolveGlobalNames environment 0 source)
      (resolveGlobalNames environment 0 target) := by
  induction hsteps with
  | refl term => exact .refl _
  | tail hstep _ ih =>
      exact .tail (htrace.envWhnfStep_resolves hstep) ih

/-- Every finite mixed local/global runtime WHNF trace becomes a trace in the
combined context containing resolved local entries followed by the certified
resolved globals. Exact targets make the sequence compose directly. -/
theorem SuccessfulValidationTrace.runtimeWhnfMultiStep_resolves_underLocals
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    (locals : RustRuntimeContext)
    {source target : RustTerm}
    (hsteps : RustRuntimeWhnfMultiStep locals environment source target) :
    RustRuntimeWhnfMultiStep
      (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment)
      []
      (resolveGlobalNames environment locals.length source)
      (resolveGlobalNames environment locals.length target) := by
  induction hsteps with
  | refl term => exact .refl _
  | tail hstep _ ih =>
      exact .tail
        (htrace.runtimeWhnfStep_resolves_underLocals locals hstep) ih

/-- With no global environment, a runtime trace becomes compatible reduction
after instantiating local definitions. Local let-unfolding steps become
stutters; all remaining evaluator steps become compatible Lean steps. -/
theorem RustRuntimeWhnfMultiStep.empty_instantiated_toCompatibleMulti
    {context : RustRuntimeContext} {source target : RustTerm}
    (htrace : RustRuntimeWhnfMultiStep context [] source target) :
    MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  induction htrace with
  | refl term => exact .refl _
  | tail hstep _ ih =>
      rcases hstep.instantiation_envStep_or_eq with hlean | heq
      · simp [instantiateLeanEnvironment, eraseEnvironment] at hlean
        exact .tail hlean.empty_toCompatibleStep ih
      · rw [heq]
        exact ih

/-- Even for unscoped inputs, an empty-environment runtime WHNF trace yields
Lean conversion after local-definition instantiation. Scope is needed only to
upgrade this conversion to `ScopedConv`. -/
theorem RustRuntimeWhnfMultiStep.empty_instantiated_conv
    {context : RustRuntimeContext} {source target : RustTerm}
    (htrace : RustRuntimeWhnfMultiStep context [] source target) :
    MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  exact htrace.empty_instantiated_toCompatibleMulti.toCompatibleConv.toConv

/-- Typed runtime WHNF traces preserve typing after local-definition
instantiation in the empty-global case. The explicit target context invariant
makes the preservation boundary visible to callers. -/
theorem RustRuntimeWhnfMultiStep.empty_instantiated_preserves_typing
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    {source target : RustTerm} {ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes context) (erase source) ty)
    (htrace : RustRuntimeWhnfMultiStep context [] source target) :
    MiniKernel.DependentPi.HasTypeSum (instantiatedRuntimeContext context)
      (instantiateRuntimeTerm context (erase target))
      (instantiateRuntimeTerm context ty) := by
  have hinstantiatedContext := hcontext.instantiated_contextOK
  have htyping' := hcontext.instantiation_preserves_typing htyping
  exact HasTypeSum.compatibleSteps_preserves_typing
    hinstantiatedContext htyping' htrace.empty_instantiated_toCompatibleMulti

/-- A scoped runtime WHNF source yields scoped conversion after local
instantiation, without requiring a typing derivation for the reduced source
itself. Scope is enough because instantiation turns the evaluator trace into
compatible reduction, which preserves scope. -/
theorem RustRuntimeWhnfMultiStep.empty_instantiated_scopedConv_ofSourceScope
    {context : RustRuntimeContext} {source target : RustTerm}
    (hsourceScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase source)))
    (htrace : RustRuntimeWhnfMultiStep context [] source target) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  have hsteps := htrace.empty_instantiated_toCompatibleMulti
  have htargetScoped := MiniKernel.DependentPi.CompatibleSteps.preserves_scoped
    hsteps (instantiatedRuntimeContext context).length hsourceScoped
  exact ⟨hsteps.toCompatibleConv.toConv, hsourceScoped, htargetScoped⟩

/-- A typed runtime WHNF trace yields scoped conversion after instantiating
its local definitions. Unlike the all-variable bridge, this covers let-valued
runtime contexts: unfolding a local value becomes a stutter after
instantiation, while every remaining evaluator step is compatible reduction. -/
theorem RustRuntimeWhnfMultiStep.empty_instantiated_scopedConv
    {context : RustRuntimeContext} (hcontext : RustRuntimeContextOK context)
    {source target : RustTerm} {ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes context) (erase source) ty)
    (htrace : RustRuntimeWhnfMultiStep context [] source target) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  have hsourceTyped := hcontext.instantiation_preserves_typing htyping
  have hctx := hcontext.instantiated_contextOK
  have hsourceScoped := (MiniKernel.DependentPi.HasTypeSum.scoped
    hsourceTyped hctx.scoped).1
  have hsourceScoped' : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase source)) := by
    simpa using hsourceScoped
  exact htrace.empty_instantiated_scopedConv_ofSourceScope hsourceScoped'

/-- Mixed local/global WHNF traces preserve typing once their resolved
combined runtime context is known to be well formed. -/
theorem SuccessfulValidationTrace.runtimeWhnfMultiStep_preserves_typing_underLocals
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    (locals : RustRuntimeContext)
    {source target : RustTerm} {ty : MiniKernel.Term}
    (hcontext : RustRuntimeContextOK
      (resolveLocalRuntimeContext environment locals ++
        resolvedRuntimeContext environment))
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes
        (resolveLocalRuntimeContext environment locals ++
          resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment locals.length source)) ty)
    (hsteps : RustRuntimeWhnfMultiStep locals environment source target) :
    MiniKernel.DependentPi.HasTypeSum
      (instantiatedRuntimeContext
        (resolveLocalRuntimeContext environment locals ++
          resolvedRuntimeContext environment))
      (instantiateRuntimeTerm
        (resolveLocalRuntimeContext environment locals ++
          resolvedRuntimeContext environment)
        (erase (resolveGlobalNames environment locals.length target)))
      (instantiateRuntimeTerm
        (resolveLocalRuntimeContext environment locals ++
          resolvedRuntimeContext environment) ty) := by
  exact RustRuntimeWhnfMultiStep.empty_instantiated_preserves_typing
    hcontext htyping
    (htrace.runtimeWhnfMultiStep_resolves_underLocals locals hsteps)

/-- Typed preservation for mixed traces with an explicit recursive certificate
that every local entry checked against the older locals and validated globals. -/
theorem SuccessfulValidationTrace.runtimeWhnfMultiStep_preserves_typing_of_certifiedLocals
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    {locals : RustRuntimeContext}
    (hlocals : CertifiedLocalRuntimeContext environment locals)
    {source target : RustTerm} {ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes
        (resolveLocalRuntimeContext environment locals ++
          resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment locals.length source)) ty)
    (hsteps : RustRuntimeWhnfMultiStep locals environment source target) :
    MiniKernel.DependentPi.HasTypeSum
      (instantiatedRuntimeContext
        (resolveLocalRuntimeContext environment locals ++
          resolvedRuntimeContext environment))
      (instantiateRuntimeTerm
        (resolveLocalRuntimeContext environment locals ++
          resolvedRuntimeContext environment)
        (erase (resolveGlobalNames environment locals.length target)))
      (instantiateRuntimeTerm
        (resolveLocalRuntimeContext environment locals ++
          resolvedRuntimeContext environment) ty) := by
  exact htrace.runtimeWhnfMultiStep_preserves_typing_underLocals locals
    hlocals.combined_contextOK htyping hsteps

/-- Complete WHNF traces over a certified global environment preserve typing
when globals have been resolved into the runtime context. The context stores
global definitions alongside local let values, so the trace runs with no
separate global environment and both kinds of value unfolding are covered. -/
theorem CertifiedGlobalEnvironment.resolvedContext_trace_preserves_typing
    {environment : RustEnvironment}
    (hcert : CertifiedGlobalEnvironment environment)
    {source target : RustTerm} {ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (erase source) ty)
    (htrace : RustRuntimeWhnfMultiStep (resolvedRuntimeContext environment)
      [] source target) :
    MiniKernel.DependentPi.HasTypeSum
      (instantiatedRuntimeContext (resolvedRuntimeContext environment))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment) (erase target))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment) ty) := by
  exact htrace.empty_instantiated_preserves_typing hcert.runtimeContextOK htyping

/-- Typing is preserved by complete global/syntax WHNF traces after resolving
global names into the certified runtime context. This packages exact raw
target alignment with the previously established trace preservation theorem. -/
theorem SuccessfulValidationTrace.envWhnfMultiStep_preserves_typing
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    {source target : RustTerm} {ty : MiniKernel.Term}
    (htyping : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes (resolvedRuntimeContext environment))
      (erase (resolveGlobalNames environment 0 source)) ty)
    (hsteps : RustEnvWhnfMultiStep environment source target) :
    MiniKernel.DependentPi.HasTypeSum
      (instantiatedRuntimeContext (resolvedRuntimeContext environment))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment)
        (erase (resolveGlobalNames environment 0 target)))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment) ty) := by
  exact htrace.certifiedEnvironment.resolvedContext_trace_preserves_typing
    htyping (htrace.envWhnfMultiStep_resolves hsteps)

/-- A global WHNF trace in a successfully validated environment resolves to a
Lean compatible-reduction trace after global definitions are represented as
runtime-context values. This composes global-name resolution with the existing
local-definition instantiation bridge. -/
theorem SuccessfulValidationTrace.envWhnfMultiStep_toCompatibleMulti
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    {source target : RustTerm}
    (hsteps : RustEnvWhnfMultiStep environment source target) :
    MiniKernel.DependentPi.MultiStep MiniKernel.DependentPi.CompatibleStep
      (instantiateRuntimeTerm (resolvedRuntimeContext environment)
        (erase (resolveGlobalNames environment 0 source)))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment)
        (erase (resolveGlobalNames environment 0 target))) := by
  exact (htrace.envWhnfMultiStep_resolves hsteps).empty_instantiated_toCompatibleMulti

/-- Scoped endpoints upgrade the resolved global WHNF simulation to scoped
conversion in Lean's conversion-closed typing relation. -/
theorem SuccessfulValidationTrace.envWhnfMultiStep_scopedConv
    {environment : RustEnvironment}
    (htrace : SuccessfulValidationTrace environment)
    {source target : RustTerm}
    (hsteps : RustEnvWhnfMultiStep environment source target)
    (hsourceScoped : MiniKernel.Scoped
      (instantiatedRuntimeContext (resolvedRuntimeContext environment)).length
      (instantiateRuntimeTerm (resolvedRuntimeContext environment)
        (erase (resolveGlobalNames environment 0 source)))) :
    MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext (resolvedRuntimeContext environment)).length
      (instantiateRuntimeTerm (resolvedRuntimeContext environment)
        (erase (resolveGlobalNames environment 0 source)))
      (instantiateRuntimeTerm (resolvedRuntimeContext environment)
        (erase (resolveGlobalNames environment 0 target))) := by
  exact (htrace.envWhnfMultiStep_resolves hsteps)
    |>.empty_instantiated_scopedConv_ofSourceScope hsourceScoped

/-- Finite executable runtime traces compose in the context-indexed Lean
relation without weakening its exact local lookup premise. -/
theorem RustRuntimeWhnfMultiStep.erase_toLeanEvalMultiStepIn
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment source target) :
    MiniKernel.DependentPi.MultiStep
      (LeanRuntimeWhnfEvalStepIn context (eraseEnvironment environment))
      (erase source) (erase target) := by
  induction h with
  | refl term => exact .refl (erase term)
  | tail hstep _ ih => exact .tail (erase_runtimeWhnfStepIn hstep) ih

/-- Full runtime WHNF traces become finite Lean runtime traces after
instantiation; local-value steps contribute reflexive Lean steps. -/
theorem RustRuntimeWhnfMultiStep.instantiate_toLeanMultiStep
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (htrace : RustRuntimeWhnfMultiStep context environment source target) :
    MiniKernel.DependentPi.MultiStep
      (LeanRuntimeWhnfStep (instantiateLeanEnvironment context
        (eraseEnvironment environment)))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  induction htrace with
  | refl term => exact .refl _
  | tail hstep _ ih =>
      rcases RustRuntimeWhnfStep.instantiation_step_or_eq hstep with hlean | heq
      · exact .tail hlean ih
      · rw [heq]
        exact ih

/-- Full runtime WHNF traces transport through the root-only Lean evaluator
relation; context-value steps remain reflexive after instantiation. -/
theorem RustRuntimeWhnfMultiStep.instantiate_toLeanEvalMultiStep
    {context : RustRuntimeContext} {environment : RustEnvironment}
    {source target : RustTerm}
    (htrace : RustRuntimeWhnfMultiStep context environment source target) :
    MiniKernel.DependentPi.MultiStep
      (LeanRuntimeWhnfEvalStep (instantiateLeanEnvironment context
        (eraseEnvironment environment)))
      (instantiateRuntimeTerm context (erase source))
      (instantiateRuntimeTerm context (erase target)) := by
  induction htrace with
  | refl term => exact .refl _
  | tail hstep _ ih =>
      rcases RustRuntimeWhnfStep.instantiation_step_or_eq_eval hstep with hlean | heq
      · exact .tail hlean ih
      · rw [heq]
        exact ih

/-- Unified runtime WHNF sequences erase to Lean sequences with both global
and context-dependent unfolding. -/
theorem erase_runtimeWhnfMultiStep {context : RustRuntimeContext}
    {environment : RustEnvironment} {source target : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment source target) :
    MiniKernel.DependentPi.MultiStep
      (LeanRuntimeWhnfStep (eraseEnvironment environment)) (erase source) (erase target) := by
  induction h with
  | refl term => exact .refl (erase term)
  | tail hstep _ ih => exact .tail (erase_runtimeWhnfStep hstep) ih

theorem RustRuntimeWhnfMultiStep.trans {context : RustRuntimeContext}
    {environment : RustEnvironment} {source middle target : RustTerm}
    (first : RustRuntimeWhnfMultiStep context environment source middle)
    (second : RustRuntimeWhnfMultiStep context environment middle target) :
    RustRuntimeWhnfMultiStep context environment source target := by
  induction first with
  | refl => exact second
  | tail hstep _ ih => exact .tail hstep (ih second)

/-- Compose any root branch with the evaluator's continuation sequence. -/
theorem RustRuntimeWhnfMultiStep.rootBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {source middle target : RustTerm}
    (hroot : RustRuntimeRootStep context environment source middle)
    (hcontinue : RustRuntimeWhnfMultiStep context environment middle target) :
    RustRuntimeWhnfMultiStep context environment source target := by
  have hstep : RustRuntimeWhnfStep context environment source middle := by
    cases hroot with
    | environment h => exact .environment (.root h)
    | contextValue h => exact .contextValue h
  exact .tail hstep hcontinue

/-- Compose a successful Bound-value lookup with normalization of its lifted
stored value, matching the local-variable WHNF branch. -/
theorem RustRuntimeWhnfMultiStep.contextValueBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {index : Nat} {stored result : RustTerm}
    (hlookup : lookupRuntimeValue context index = some stored)
    (hcontinue : RustRuntimeWhnfMultiStep context environment
      (lift stored 0 (index + 1)) result) :
    RustRuntimeWhnfMultiStep context environment (.bound index) result :=
  RustRuntimeWhnfMultiStep.rootBranch (.contextValue (.value index stored hlookup)) hcontinue

/-- Lift a function-head trace through application. -/
theorem RustRuntimeWhnfMultiStep.appFunction {context : RustRuntimeContext}
    {environment : RustEnvironment} {fn fn' arg : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment fn fn') :
    RustRuntimeWhnfMultiStep context environment (.app fn arg) (.app fn' arg) := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.appFunction hstep) ih

/-- Application control flow under a runtime context: normalize the function,
contract a lambda head, and normalize the substituted body. -/
theorem RustRuntimeWhnfMultiStep.appLambdaBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {fn arg result : RustTerm}
    (name : String) (domain body : RustTerm)
    (hfn : RustRuntimeWhnfMultiStep context environment fn (.lam name domain body))
    (hbody : RustRuntimeWhnfMultiStep context environment (substTop arg body) result) :
    RustRuntimeWhnfMultiStep context environment (.app fn arg) result := by
  have hfunction := RustRuntimeWhnfMultiStep.appFunction (arg := arg) hfn
  have hbeta := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.beta name domain body arg))) hbody
  exact hfunction.trans hbeta

/-- The non-lambda application branch returns the application with its
normalized function head and leaves the argument unevaluated. -/
theorem RustRuntimeWhnfMultiStep.appStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {fn fn' arg : RustTerm}
    (_hnotLam : ∀ name domain body, fn' ≠ .lam name domain body)
    (hfn : RustRuntimeWhnfMultiStep context environment fn fn') :
    RustRuntimeWhnfMultiStep context environment (.app fn arg) (.app fn' arg) :=
  RustRuntimeWhnfMultiStep.appFunction (arg := arg) hfn

theorem RustRuntimeWhnfMultiStep.natRecTarget {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive base step target target' : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment target target') :
    RustRuntimeWhnfMultiStep context environment (.natRec motive base step target)
      (.natRec motive base step target') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.natRecTarget hstep) ih

theorem RustRuntimeWhnfMultiStep.eqRecTarget {context : RustRuntimeContext}
    {environment : RustEnvironment}
    {type left motive proof value equation equation' : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment equation equation') :
    RustRuntimeWhnfMultiStep context environment
      (.eqRec type left motive proof value equation)
      (.eqRec type left motive proof value equation') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.eqRecTarget hstep) ih

theorem RustRuntimeWhnfMultiStep.fstTarget {context : RustRuntimeContext}
    {environment : RustEnvironment} {pair pair' : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment pair pair') :
    RustRuntimeWhnfMultiStep context environment (.fst pair) (.fst pair') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.fstTarget hstep) ih

theorem RustRuntimeWhnfMultiStep.sndTarget {context : RustRuntimeContext}
    {environment : RustEnvironment} {pair pair' : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment pair pair') :
    RustRuntimeWhnfMultiStep context environment (.snd pair) (.snd pair') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.sndTarget hstep) ih

theorem RustRuntimeWhnfMultiStep.sumRecTarget {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive left right target target' : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment target target') :
    RustRuntimeWhnfMultiStep context environment
      (.sumRec motive left right target) (.sumRec motive left right target') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.sumRecTarget hstep) ih

theorem RustRuntimeWhnfMultiStep.sigmaRecTarget {context : RustRuntimeContext}
    {environment : RustEnvironment} {sigmaTy motive branch target target' : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment target target') :
    RustRuntimeWhnfMultiStep context environment
      (.sigmaRec sigmaTy motive branch target) (.sigmaRec sigmaTy motive branch target') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.sigmaRecTarget hstep) ih

theorem RustRuntimeWhnfMultiStep.unitRecTarget {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive proof target target' : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment target target') :
    RustRuntimeWhnfMultiStep context environment
      (.unitRec motive proof target) (.unitRec motive proof target') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.unitRecTarget hstep) ih

theorem RustRuntimeWhnfMultiStep.emptyRecProof {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive proof proof' : RustTerm}
    (h : RustRuntimeWhnfMultiStep context environment proof proof') :
    RustRuntimeWhnfMultiStep context environment
      (.emptyRec motive proof) (.emptyRec motive proof') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.emptyRecProof hstep) ih

/-- Runtime NatRec control flow: normalize the demanded target, contract the
zero equation, then normalize the base result. -/
theorem RustRuntimeWhnfMultiStep.natRecZeroBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive base step target result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target .zero)
    (hbase : RustRuntimeWhnfMultiStep context environment base result) :
    RustRuntimeWhnfMultiStep context environment (.natRec motive base step target) result := by
  have htarget' := RustRuntimeWhnfMultiStep.natRecTarget
    (motive := motive) (base := base) (step := step) htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.natRecZero motive base step))) hbase
  exact htarget'.trans hcontract

theorem RustRuntimeWhnfMultiStep.natRecSuccBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive base step target number result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target (.succ number))
    (hcontinue : RustRuntimeWhnfMultiStep context environment
      (.app (.app step number) (.natRec motive base step number)) result) :
    RustRuntimeWhnfMultiStep context environment (.natRec motive base step target) result := by
  have htarget' := RustRuntimeWhnfMultiStep.natRecTarget
    (motive := motive) (base := base) (step := step) htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.natRecSucc motive base step number))) hcontinue
  exact htarget'.trans hcontract

theorem RustRuntimeWhnfMultiStep.natRecNumeralZeroBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive base step target result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target (.natLit 0))
    (hbase : RustRuntimeWhnfMultiStep context environment base result) :
    RustRuntimeWhnfMultiStep context environment (.natRec motive base step target) result := by
  have htarget' := RustRuntimeWhnfMultiStep.natRecTarget
    (motive := motive) (base := base) (step := step) htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.natRecNumeralZero motive base step))) hbase
  exact htarget'.trans hcontract

theorem RustRuntimeWhnfMultiStep.natRecNumeralSuccBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive base step target : RustTerm}
    (number : Nat) {result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target (.natLit (number + 1)))
    (hcontinue : RustRuntimeWhnfMultiStep context environment
      (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number))) result) :
    RustRuntimeWhnfMultiStep context environment (.natRec motive base step target) result := by
  have htarget' := RustRuntimeWhnfMultiStep.natRecTarget
    (motive := motive) (base := base) (step := step) htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.natRecNumeralSucc motive base step number))) hcontinue
  exact htarget'.trans hcontract

/-- Runtime let and definition branches contract/unfold once and continue. -/
theorem RustRuntimeWhnfMultiStep.letBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {name : String} {ty value body result : RustTerm}
    (hcontinue : RustRuntimeWhnfMultiStep context environment (substTop value body) result) :
    RustRuntimeWhnfMultiStep context environment (.letE name ty value body) result :=
  RustRuntimeWhnfMultiStep.rootBranch
    (.environment (.core (.letE name ty value body))) hcontinue

theorem RustRuntimeWhnfMultiStep.definitionBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {name : String} {value result : RustTerm}
    (hdelta : deltaValue environment name = some value)
    (hcontinue : RustRuntimeWhnfMultiStep context environment value result) :
    RustRuntimeWhnfMultiStep context environment (.const name) result :=
  RustRuntimeWhnfMultiStep.rootBranch (.environment (.delta name value hdelta)) hcontinue

theorem RustRuntimeWhnfMultiStep.eqRecReflBranch {context : RustRuntimeContext}
    {environment : RustEnvironment}
    {type left motive proof value equation result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment equation
      (.refl reflType reflValue))
    (hcontinue : RustRuntimeWhnfMultiStep context environment proof result) :
    RustRuntimeWhnfMultiStep context environment
      (.eqRec type left motive proof value equation) result := by
  have htarget' := RustRuntimeWhnfMultiStep.eqRecTarget
    (type := type) (left := left) (motive := motive) (proof := proof) (value := value) htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.eqRecRefl type left motive proof value reflType reflValue)))
    hcontinue
  exact htarget'.trans hcontract

theorem RustRuntimeWhnfMultiStep.fstPairBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {pair first second result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment pair
      (.pair sigmaType first second))
    (hcontinue : RustRuntimeWhnfMultiStep context environment first result) :
    RustRuntimeWhnfMultiStep context environment (.fst pair) result := by
  have htarget' := RustRuntimeWhnfMultiStep.fstTarget htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.fstPair sigmaType first second))) hcontinue
  exact htarget'.trans hcontract

theorem RustRuntimeWhnfMultiStep.sndPairBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {pair first second result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment pair
      (.pair sigmaType first second))
    (hcontinue : RustRuntimeWhnfMultiStep context environment second result) :
    RustRuntimeWhnfMultiStep context environment (.snd pair) result := by
  have htarget' := RustRuntimeWhnfMultiStep.sndTarget htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.sndPair sigmaType first second))) hcontinue
  exact htarget'.trans hcontract

theorem RustRuntimeWhnfMultiStep.sumRecInlBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive left right target sumType value result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target (.inl sumType value))
    (hcontinue : RustRuntimeWhnfMultiStep context environment (.app left value) result) :
    RustRuntimeWhnfMultiStep context environment (.sumRec motive left right target) result := by
  have htarget' := RustRuntimeWhnfMultiStep.sumRecTarget
    (motive := motive) (left := left) (right := right) htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.sumRecInl motive left right sumType value))) hcontinue
  exact htarget'.trans hcontract

theorem RustRuntimeWhnfMultiStep.sigmaRecPairBranch {context : RustRuntimeContext}
    {environment : RustEnvironment}
    {sigmaTy motive branch target pairTy first second result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target
      (.pair pairTy first second))
    (hcontinue : RustRuntimeWhnfMultiStep context environment
      (.app (.app branch first) second) result) :
    RustRuntimeWhnfMultiStep context environment (.sigmaRec sigmaTy motive branch target)
      result := by
  have htarget' := RustRuntimeWhnfMultiStep.sigmaRecTarget
    (sigmaTy := sigmaTy) (motive := motive) (branch := branch) htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.sigmaRecPair sigmaTy motive branch pairTy first second))) hcontinue
  exact htarget'.trans hcontract

theorem RustRuntimeWhnfMultiStep.sigmaRecStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {sigmaTy motive branch target target' : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target target')
    (hstop : rustRuntimeRootContract context environment
      (.sigmaRec sigmaTy motive branch target') = none) :
    RustRuntimeWhnfMultiStep context environment (.sigmaRec sigmaTy motive branch target)
      (.sigmaRec sigmaTy motive branch target') ∧
      ∀ next, ¬ RustRuntimeRootStep context environment
        (.sigmaRec sigmaTy motive branch target') next :=
  ⟨RustRuntimeWhnfMultiStep.sigmaRecTarget
      (sigmaTy := sigmaTy) (motive := motive) (branch := branch) htarget,
    (RustRuntimeRootStep.none_iff_noStep _).mp hstop⟩

theorem RustRuntimeWhnfMultiStep.sumRecInrBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive left right target sumType value result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target (.inr sumType value))
    (hcontinue : RustRuntimeWhnfMultiStep context environment (.app right value) result) :
    RustRuntimeWhnfMultiStep context environment (.sumRec motive left right target) result := by
  have htarget' := RustRuntimeWhnfMultiStep.sumRecTarget
    (motive := motive) (left := left) (right := right) htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.sumRecInr motive left right sumType value))) hcontinue
  exact htarget'.trans hcontract

theorem RustRuntimeWhnfMultiStep.unitRecStarBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive proof target result : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target .star)
    (hcontinue : RustRuntimeWhnfMultiStep context environment proof result) :
    RustRuntimeWhnfMultiStep context environment (.unitRec motive proof target) result := by
  have htarget' := RustRuntimeWhnfMultiStep.unitRecTarget
    (motive := motive) (proof := proof) htarget
  have hcontract := RustRuntimeWhnfMultiStep.rootBranch
    (context := context) (environment := environment)
    (.environment (.core (.unitRecStar motive proof))) hcontinue
  exact htarget'.trans hcontract

/-- EmptyRec evaluates only its proof to WHNF, then returns the eliminator
with that normalized proof because the empty case has no contraction. -/
theorem RustRuntimeWhnfMultiStep.emptyRecProofBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive proof proof' : RustTerm}
    (hproof : RustRuntimeWhnfMultiStep context environment proof proof') :
    RustRuntimeWhnfMultiStep context environment (.emptyRec motive proof)
      (.emptyRec motive proof') :=
  RustRuntimeWhnfMultiStep.emptyRecProof hproof

/-- Package a WHNF trace ending at a term whose root contract fails with the
corresponding no-step fact for that result. -/
theorem RustRuntimeWhnfMultiStep.endsAtStuckRoot {context : RustRuntimeContext}
    {environment : RustEnvironment} {source result : RustTerm}
    (htrace : RustRuntimeWhnfMultiStep context environment source result)
    (hstop : rustRuntimeRootContract context environment result = none) :
    RustRuntimeWhnfMultiStep context environment source result ∧
      ∀ next, ¬ RustRuntimeRootStep context environment result next := by
  exact ⟨htrace, (RustRuntimeRootStep.none_iff_noStep result).mp hstop⟩

/-- Neutral recursors, projections, and casts return after normalizing their
demanded target when the resulting head has no root contraction. -/
theorem RustRuntimeWhnfMultiStep.natRecStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive base step target target' : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target target')
    (hstop : rustRuntimeRootContract context environment
      (.natRec motive base step target') = none) :
    RustRuntimeWhnfMultiStep context environment (.natRec motive base step target)
      (.natRec motive base step target') ∧
      ∀ next, ¬ RustRuntimeRootStep context environment
        (.natRec motive base step target') next :=
  RustRuntimeWhnfMultiStep.endsAtStuckRoot
    (RustRuntimeWhnfMultiStep.natRecTarget
      (motive := motive) (base := base) (step := step) htarget) hstop

theorem RustRuntimeWhnfMultiStep.eqRecStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment}
    {type left motive proof value equation equation' : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment equation equation')
    (hstop : rustRuntimeRootContract context environment
      (.eqRec type left motive proof value equation') = none) :
    RustRuntimeWhnfMultiStep context environment
      (.eqRec type left motive proof value equation)
      (.eqRec type left motive proof value equation') ∧
      ∀ next, ¬ RustRuntimeRootStep context environment
        (.eqRec type left motive proof value equation') next :=
  RustRuntimeWhnfMultiStep.endsAtStuckRoot
    (RustRuntimeWhnfMultiStep.eqRecTarget
      (type := type) (left := left) (motive := motive) (proof := proof)
      (value := value) htarget) hstop

theorem RustRuntimeWhnfMultiStep.fstStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {pair pair' : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment pair pair')
    (hstop : rustRuntimeRootContract context environment (.fst pair') = none) :
    RustRuntimeWhnfMultiStep context environment (.fst pair) (.fst pair') ∧
      ∀ next, ¬ RustRuntimeRootStep context environment (.fst pair') next :=
  RustRuntimeWhnfMultiStep.endsAtStuckRoot
    (RustRuntimeWhnfMultiStep.fstTarget htarget) hstop

theorem RustRuntimeWhnfMultiStep.sndStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {pair pair' : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment pair pair')
    (hstop : rustRuntimeRootContract context environment (.snd pair') = none) :
    RustRuntimeWhnfMultiStep context environment (.snd pair) (.snd pair') ∧
      ∀ next, ¬ RustRuntimeRootStep context environment (.snd pair') next :=
  RustRuntimeWhnfMultiStep.endsAtStuckRoot
    (RustRuntimeWhnfMultiStep.sndTarget htarget) hstop

theorem RustRuntimeWhnfMultiStep.sumRecStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive left right target target' : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target target')
    (hstop : rustRuntimeRootContract context environment
      (.sumRec motive left right target') = none) :
    RustRuntimeWhnfMultiStep context environment (.sumRec motive left right target)
      (.sumRec motive left right target') ∧
      ∀ next, ¬ RustRuntimeRootStep context environment
        (.sumRec motive left right target') next :=
  RustRuntimeWhnfMultiStep.endsAtStuckRoot
    (RustRuntimeWhnfMultiStep.sumRecTarget
      (motive := motive) (left := left) (right := right) htarget) hstop

theorem RustRuntimeWhnfMultiStep.unitRecStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive proof target target' : RustTerm}
    (htarget : RustRuntimeWhnfMultiStep context environment target target')
    (hstop : rustRuntimeRootContract context environment
      (.unitRec motive proof target') = none) :
    RustRuntimeWhnfMultiStep context environment (.unitRec motive proof target)
      (.unitRec motive proof target') ∧
      ∀ next, ¬ RustRuntimeRootStep context environment
        (.unitRec motive proof target') next :=
  RustRuntimeWhnfMultiStep.endsAtStuckRoot
    (RustRuntimeWhnfMultiStep.unitRecTarget
      (motive := motive) (proof := proof) htarget) hstop

theorem RustRuntimeWhnfMultiStep.appStuckResult {context : RustRuntimeContext}
    {environment : RustEnvironment} {fn fn' arg : RustTerm}
    (hnotLam : ∀ name domain body, fn' ≠ .lam name domain body)
    (hfn : RustRuntimeWhnfMultiStep context environment fn fn') :
    RustRuntimeWhnfMultiStep context environment (.app fn arg) (.app fn' arg) ∧
      ∀ next, ¬ RustRuntimeRootStep context environment (.app fn' arg) next := by
  have hstop : rustRuntimeRootContract context environment (.app fn' arg) = none := by
    cases fn' with
    | lam name domain body => exact False.elim (hnotLam name domain body rfl)
    | _ => rfl
  exact RustRuntimeWhnfMultiStep.endsAtStuckRoot
    (RustRuntimeWhnfMultiStep.appFunction (arg := arg) hfn) hstop

theorem RustRuntimeWhnfMultiStep.boundStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {index : Nat}
    (hlookup : lookupRuntimeValue context index = none) :
    RustRuntimeWhnfMultiStep context environment (.bound index) (.bound index) ∧
      ∀ next, ¬ RustRuntimeRootStep context environment (.bound index) next := by
  have hstop : rustRuntimeRootContract context environment (.bound index) = none := by
    simp [rustRuntimeRootContract, liftedRuntimeValue, hlookup]
  exact RustRuntimeWhnfMultiStep.endsAtStuckRoot (.refl _) hstop

theorem RustRuntimeWhnfMultiStep.axiomStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {name : String} {ty : RustTerm}
    (haxiom : lookupDeclaration environment name = some (.axiom ty)) :
    RustRuntimeWhnfMultiStep context environment (.const name) (.const name) ∧
      ∀ next, ¬ RustRuntimeRootStep context environment (.const name) next := by
  have hstop : rustRuntimeRootContract context environment (.const name) = none := by
    change deltaValue environment name = none
    exact deltaValue_axiom_stuck haxiom
  exact RustRuntimeWhnfMultiStep.endsAtStuckRoot (.refl _) hstop

theorem RustRuntimeWhnfMultiStep.emptyRecStuckBranch {context : RustRuntimeContext}
    {environment : RustEnvironment} {motive proof proof' : RustTerm}
    (hproof : RustRuntimeWhnfMultiStep context environment proof proof') :
    RustRuntimeWhnfMultiStep context environment (.emptyRec motive proof)
      (.emptyRec motive proof') ∧
      ∀ next, ¬ RustRuntimeRootStep context environment (.emptyRec motive proof') next := by
  have hstop : rustRuntimeRootContract context environment (.emptyRec motive proof') = none := by
    simp [rustRuntimeRootContract, rustRootContract]
  exact RustRuntimeWhnfMultiStep.endsAtStuckRoot
    (RustRuntimeWhnfMultiStep.emptyRecProof hproof) hstop

theorem RustEnvWhnfMultiStep.trans {environment : RustEnvironment}
    {source middle target : RustTerm}
    (first : RustEnvWhnfMultiStep environment source middle)
    (second : RustEnvWhnfMultiStep environment middle target) :
    RustEnvWhnfMultiStep environment source target := by
  induction first with
  | refl => exact second
  | tail hstep _ ih => exact .tail hstep (ih second)

/-- Lift a finite function-head reduction through an application, matching
the recursive `Whnf` call in Rust's application case. -/
theorem RustEnvWhnfMultiStep.appFunction {environment : RustEnvironment}
    {fn fn' arg : RustTerm}
    (h : RustEnvWhnfMultiStep environment fn fn') :
    RustEnvWhnfMultiStep environment (.app fn arg) (.app fn' arg) := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.appFunction hstep) ih

/-- Simulation of Rust's beta application control flow: normalize the function,
contract when it is a lambda, then continue with the substituted body. -/
theorem RustEnvWhnfMultiStep.appLambdaBranch {environment : RustEnvironment}
    {fn arg result : RustTerm} (name : String) (domain body : RustTerm)
    (hfn : RustEnvWhnfMultiStep environment fn (.lam name domain body))
    (hbody : RustEnvWhnfMultiStep environment (substTop arg body) result) :
    RustEnvWhnfMultiStep environment (.app fn arg) result := by
  have hfunction := RustEnvWhnfMultiStep.appFunction (arg := arg) hfn
  have hbeta : RustEnvWhnfMultiStep environment
      (.app (.lam name domain body) arg) result :=
    .tail (.root (.core (.beta name domain body arg))) hbody
  exact hfunction.trans hbeta

/-- Simulation of Rust's stuck-application return: after function WHNF, a
non-lambda head is returned in function position without reducing the argument.
The caller supplies `fn'` as the resulting head, which may be a neutral term. -/
theorem RustEnvWhnfMultiStep.appStuckBranch {environment : RustEnvironment}
    {fn fn' arg : RustTerm}
    (_hnotLam : ∀ name domain body, fn' ≠ .lam name domain body)
    (hfn : RustEnvWhnfMultiStep environment fn fn') :
    RustEnvWhnfMultiStep environment (.app fn arg) (.app fn' arg) :=
  RustEnvWhnfMultiStep.appFunction hfn

/-- Lift a finite target computation through a natural-number recursor. -/
theorem RustEnvWhnfMultiStep.natRecTarget {environment : RustEnvironment}
    {motive base step target target' : RustTerm}
    (h : RustEnvWhnfMultiStep environment target target') :
    RustEnvWhnfMultiStep environment (.natRec motive base step target)
      (.natRec motive base step target') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.natRecTarget hstep) ih

/-- Simulation of the zero branch of Rust's NatRec WHNF control flow: first
normalize the target, contract the recursor, and continue with its base. -/
theorem RustEnvWhnfMultiStep.natRecZeroBranch {environment : RustEnvironment}
    {motive base step target result : RustTerm}
    (htarget : RustEnvWhnfMultiStep environment target .zero)
    (hbase : RustEnvWhnfMultiStep environment base result) :
    RustEnvWhnfMultiStep environment (.natRec motive base step target) result := by
  have htarget' := RustEnvWhnfMultiStep.natRecTarget
    (motive := motive) (base := base) (step := step) htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.natRec motive base step .zero) result :=
    .tail (.root (.core (.natRecZero motive base step))) hbase
  exact htarget'.trans hcontract

/-- Simulation of the unary-successor NatRec branch. The caller supplies the
remaining WHNF sequence from the generated step application. -/
theorem RustEnvWhnfMultiStep.natRecSuccBranch {environment : RustEnvironment}
    {motive base step target number result : RustTerm}
    (htarget : RustEnvWhnfMultiStep environment target (.succ number))
    (hcontinue : RustEnvWhnfMultiStep environment
      (.app (.app step number) (.natRec motive base step number)) result) :
    RustEnvWhnfMultiStep environment (.natRec motive base step target) result := by
  have htarget' := RustEnvWhnfMultiStep.natRecTarget
    (motive := motive) (base := base) (step := step) htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.natRec motive base step (.succ number)) result :=
    .tail (.root (.core (.natRecSucc motive base step number))) hcontinue
  exact htarget'.trans hcontract

/-- Compact numeral zero follows the separate NatLit control-flow arm, which
has the same recursive result as literal zero after its root contraction. -/
theorem RustEnvWhnfMultiStep.natRecNumeralZeroBranch {environment : RustEnvironment}
    {motive base step target result : RustTerm}
    (htarget : RustEnvWhnfMultiStep environment target (.natLit 0))
    (hbase : RustEnvWhnfMultiStep environment base result) :
    RustEnvWhnfMultiStep environment (.natRec motive base step target) result := by
  have htarget' := RustEnvWhnfMultiStep.natRecTarget
    (motive := motive) (base := base) (step := step) htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.natRec motive base step (.natLit 0)) result :=
    .tail (.root (.core (.natRecNumeralZero motive base step))) hbase
  exact htarget'.trans hcontract

/-- Compact positive numerals contract to the predecessor step application;
the caller supplies the subsequent WHNF sequence. -/
theorem RustEnvWhnfMultiStep.natRecNumeralSuccBranch {environment : RustEnvironment}
    {motive base step target result : RustTerm} (number : Nat)
    (htarget : RustEnvWhnfMultiStep environment target (.natLit (number + 1)))
    (hcontinue : RustEnvWhnfMultiStep environment
      (.app (.app step (.natLit number))
        (.natRec motive base step (.natLit number))) result) :
    RustEnvWhnfMultiStep environment (.natRec motive base step target) result := by
  have htarget' := RustEnvWhnfMultiStep.natRecTarget
    (motive := motive) (base := base) (step := step) htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.natRec motive base step (.natLit (number + 1))) result :=
    .tail (.root (.core (.natRecNumeralSucc motive base step number))) hcontinue
  exact htarget'.trans hcontract

/-- Simulation of let WHNF: contract by top substitution, then continue with
the evaluator's sequence for the substituted body. -/
theorem RustEnvWhnfMultiStep.letBranch {environment : RustEnvironment}
    {name : String} {ty value body result : RustTerm}
    (hcontinue : RustEnvWhnfMultiStep environment (substTop value body) result) :
    RustEnvWhnfMultiStep environment (.letE name ty value body) result :=
  .tail (.root (.core (.letE name ty value body))) hcontinue

/-- Simulation of global definition unfolding: the environment lookup delta
step is followed by the evaluator's sequence for the stored value. -/
theorem RustEnvWhnfMultiStep.definitionBranch {environment : RustEnvironment}
    {name : String} {value result : RustTerm}
    (hdelta : deltaValue environment name = some value)
    (hcontinue : RustEnvWhnfMultiStep environment value result) :
    RustEnvWhnfMultiStep environment (.const name) result :=
  .tail (.root (.delta name value hdelta)) hcontinue

/-- An axiom has no delta transition, so its constant is a WHNF result. -/
theorem RustEnvWhnfMultiStep.axiomStuckBranch {environment : RustEnvironment}
    {name : String} {ty : RustTerm}
    (haxiom : lookupDeclaration environment name = some (.axiom ty)) :
    deltaValue environment name = none :=
  deltaValue_axiom_stuck haxiom

theorem RustEnvWhnfMultiStep.eqRecTarget {environment : RustEnvironment}
    {type left motive proof value equation equation' : RustTerm}
    (h : RustEnvWhnfMultiStep environment equation equation') :
    RustEnvWhnfMultiStep environment (.eqRec type left motive proof value equation)
      (.eqRec type left motive proof value equation') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.eqRecTarget hstep) ih

/-- EqRec WHNF normalizes the equation, contracts on reflexivity, then
continues with the stored proof term. -/
theorem RustEnvWhnfMultiStep.eqRecReflBranch {environment : RustEnvironment}
    {type left motive proof value equation reflType reflValue result : RustTerm}
    (htarget : RustEnvWhnfMultiStep environment equation (.refl reflType reflValue))
    (hcontinue : RustEnvWhnfMultiStep environment proof result) :
    RustEnvWhnfMultiStep environment (.eqRec type left motive proof value equation) result := by
  have htarget' := RustEnvWhnfMultiStep.eqRecTarget
    (type := type) (left := left) (motive := motive) (proof := proof)
    (value := value) htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.eqRec type left motive proof value (.refl reflType reflValue)) result :=
    .tail (.root (.core (.eqRecRefl type left motive proof value reflType reflValue))) hcontinue
  exact htarget'.trans hcontract

theorem RustEnvWhnfMultiStep.fstTarget {environment : RustEnvironment}
    {pair pair' : RustTerm}
    (h : RustEnvWhnfMultiStep environment pair pair') :
    RustEnvWhnfMultiStep environment (.fst pair) (.fst pair') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.fstTarget hstep) ih

/-- Projection WHNF normalizes the pair expression, selects its first field,
then continues with that field's WHNF sequence. -/
theorem RustEnvWhnfMultiStep.fstPairBranch {environment : RustEnvironment}
    {pair sigmaTy first second result : RustTerm}
    (htarget : RustEnvWhnfMultiStep environment pair (.pair sigmaTy first second))
    (hcontinue : RustEnvWhnfMultiStep environment first result) :
    RustEnvWhnfMultiStep environment (.fst pair) result := by
  have htarget' := RustEnvWhnfMultiStep.fstTarget htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.fst (.pair sigmaTy first second)) result :=
    .tail (.root (.core (.fstPair sigmaTy first second))) hcontinue
  exact htarget'.trans hcontract

theorem RustEnvWhnfMultiStep.sndTarget {environment : RustEnvironment}
    {pair pair' : RustTerm}
    (h : RustEnvWhnfMultiStep environment pair pair') :
    RustEnvWhnfMultiStep environment (.snd pair) (.snd pair') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.sndTarget hstep) ih

/-- Second projection WHNF follows the same target-normalize, contract,
continue sequence as the first projection. -/
theorem RustEnvWhnfMultiStep.sndPairBranch {environment : RustEnvironment}
    {pair sigmaTy first second result : RustTerm}
    (htarget : RustEnvWhnfMultiStep environment pair (.pair sigmaTy first second))
    (hcontinue : RustEnvWhnfMultiStep environment second result) :
    RustEnvWhnfMultiStep environment (.snd pair) result := by
  have htarget' := RustEnvWhnfMultiStep.sndTarget htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.snd (.pair sigmaTy first second)) result :=
    .tail (.root (.core (.sndPair sigmaTy first second))) hcontinue
  exact htarget'.trans hcontract

theorem RustEnvWhnfMultiStep.sumRecTarget {environment : RustEnvironment}
    {motive left right target target' : RustTerm}
    (h : RustEnvWhnfMultiStep environment target target') :
    RustEnvWhnfMultiStep environment (.sumRec motive left right target)
      (.sumRec motive left right target') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.sumRecTarget hstep) ih

/-- SumRec on an inl target contracts to the left handler application and
continues with its WHNF sequence. -/
theorem RustEnvWhnfMultiStep.sumRecInlBranch {environment : RustEnvironment}
    {motive left right target sumTy value result : RustTerm}
    (htarget : RustEnvWhnfMultiStep environment target (.inl sumTy value))
    (hcontinue : RustEnvWhnfMultiStep environment (.app left value) result) :
    RustEnvWhnfMultiStep environment (.sumRec motive left right target) result := by
  have htarget' := RustEnvWhnfMultiStep.sumRecTarget
    (motive := motive) (left := left) (right := right) htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.sumRec motive left right (.inl sumTy value)) result :=
    .tail (.root (.core (.sumRecInl motive left right sumTy value))) hcontinue
  exact htarget'.trans hcontract

/-- SumRec on an inr target contracts to the right handler application. -/
theorem RustEnvWhnfMultiStep.sumRecInrBranch {environment : RustEnvironment}
    {motive left right target sumTy value result : RustTerm}
    (htarget : RustEnvWhnfMultiStep environment target (.inr sumTy value))
    (hcontinue : RustEnvWhnfMultiStep environment (.app right value) result) :
    RustEnvWhnfMultiStep environment (.sumRec motive left right target) result := by
  have htarget' := RustEnvWhnfMultiStep.sumRecTarget
    (motive := motive) (left := left) (right := right) htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.sumRec motive left right (.inr sumTy value)) result :=
    .tail (.root (.core (.sumRecInr motive left right sumTy value))) hcontinue
  exact htarget'.trans hcontract

theorem RustEnvWhnfMultiStep.unitRecTarget {environment : RustEnvironment}
    {motive proof target target' : RustTerm}
    (h : RustEnvWhnfMultiStep environment target target') :
    RustEnvWhnfMultiStep environment (.unitRec motive proof target)
      (.unitRec motive proof target') := by
  induction h with
  | refl => exact .refl _
  | tail hstep _ ih => exact .tail (.unitRecTarget hstep) ih

/-- UnitRec on star contracts to its branch and continues normalizing it. -/
theorem RustEnvWhnfMultiStep.unitRecStarBranch {environment : RustEnvironment}
    {motive proof target result : RustTerm}
    (htarget : RustEnvWhnfMultiStep environment target .star)
    (hcontinue : RustEnvWhnfMultiStep environment proof result) :
    RustEnvWhnfMultiStep environment (.unitRec motive proof target) result := by
  have htarget' := RustEnvWhnfMultiStep.unitRecTarget
    (motive := motive) (proof := proof) htarget
  have hcontract : RustEnvWhnfMultiStep environment
      (.unitRec motive proof .star) result :=
    .tail (.root (.core (.unitRecStar motive proof))) hcontinue
  exact htarget'.trans hcontract

end MiniKernel.PortCorrespondence
