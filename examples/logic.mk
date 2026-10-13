; Propositional logic in the minimal core: there are no built-in connectives,
; so each one is built from what the kernel provides. Implication `A -> B` is
; (pi (_ : A) B); negation `~A` is (pi (_ : A) Empty); conjunction is Sigma
; (a dependent pair); disjunction is Sum. Proving a proposition means writing
; a term whose type is that proposition — that is the entire game.

; Identity: from any proof of any proposition, that proposition.
; Note the two binders share nothing; the body (h : p) is Bound(0).
(def idProp (pi (p : Prop) (pi (h : p) p))
  (lam (p : Prop) (lam (h : p) h)))

; The K combinator: given proofs of p and q, return the proof of p.
; Anonymous (check) rather than named (def) — nothing later needs its name.
(check (lam (p : Prop) (lam (q : Prop) (lam (h : p) h)))
       (pi (p : Prop) (pi (q : Prop) (pi (h : p) p))))

; Explosion (ex falso): from a proof of Empty, a proof of anything.
; (emptyRec p h) says "eliminate h : Empty into motive p". This is checked
; under two binders, so it also exercises de Bruijn lookup at depth.
(check (lam (p : Prop) (lam (h : Empty) (emptyRec p h)))
       (pi (p : Prop) (pi (h : Empty) p)))

; Universe levels matter even for connectives. (Sigma (a : Prop) a) still
; lives in Prop: Sigma is impredicative when its codomain is, exactly like Pi.
; (Sum Prop Prop) instead lives one level up in (Type 0): each payload is
; a proposition itself, not evidence for a fixed proposition. Sum of two
; particular propositions stays in Prop. Change either claim and watch it fail.
(check (Sigma (a : Prop) a) Prop)
(check (Sum Prop Prop) (Type 0))

; First projection, stated for conjunctions of propositions.
(def fstProp (pi (p : (Sigma (a : Prop) a)) Prop)
  (lam (p : (Sigma (a : Prop) a)) (fst p)))

; Disjunction introduction: (refl Nat zero) proves (Eq Nat zero zero), and
; (inl S ...) injects it into the sum. The annotation S is required because
; from the proof alone the checker cannot guess which sum you meant.
(check (inl (Sum (Eq Nat zero zero) Prop) (refl Nat zero))
       (Sum (Eq Nat zero zero) Prop))

; Symmetry of equality, the payoff for the dependent eliminator. Read the
; eqRec call argument by argument: A is the type; x is the fixed left
; endpoint; the motive (lam (y : A) (lam (e : ...) ...)) says "for any right
; endpoint y and any proof e of x = y, I will produce a proof of y = x";
; (refl A x) handles the reflexive case (x = x becomes x = x, trivially);
; y and e are the actual endpoint and proof. The kernel verifies the motive
; has the J shape — Pi over the endpoint, Pi over the proof, into a Sort —
; and then lets the iota rule fire: had e been (refl ..), the whole eqRec
; would compute to (refl A x). This example caught a real substitution bug
; during development (see `subst` in src/kernel.rs).
(def eqSymm (pi (A : (Type 0)) (pi (x : A) (pi (y : A) (pi (e : (Eq A x y)) (Eq A y x)))))
  (lam (A : (Type 0))
    (lam (x : A)
      (lam (y : A)
        (lam (e : (Eq A x y))
          (eqRec A x
                 (lam (y : A) (lam (e : (Eq A x y)) (Eq A y x)))
                 (refl A x)
                 y e))))))

; Case analysis computes: the target (inl ... 3) is a left injection, so
; sumRec picks the left branch (lam (a : Nat) a) applied to 3, giving Nat.
; Replace inl with inr and the right branch fires instead.
(check (sumRec (lam (_ : (Sum Nat Nat)) Nat)
               (lam (a : Nat) a)
               (lam (b : Nat) b)
               (inl (Sum Nat Nat) 3))
       Nat)

; Unit elimination computes on the single constructor star: the motive
; (lam (_ : Unit) Nat) applied to star is Nat, matching zero's type.
(check (unitRec (lam (_ : Unit) Nat) zero star) Nat)
