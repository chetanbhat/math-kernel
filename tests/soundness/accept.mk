; Universe rules: Pi stays impredicative; projected witnesses do not.
(check +2 Nat)
(check (Sort +0) (Sort +1))
; A semicolon begins a comment even immediately after an atom.
(check zero; inline comment
  Nat)
(check (pi (A : (Type 7)) Empty) Prop)
(check (Sigma (A : (Type 7)) (Eq Nat zero zero)) (Type 8))
(check (Sigma (A : Prop) (Eq Nat zero zero)) (Type 0))
(check (Sigma (n : Nat) (Eq Nat n n)) (Type 0))
(check (Sigma (h : (Eq Nat zero zero)) (Eq Nat zero zero)) Prop)
(check (Sigma (h : Empty) (Type 3)) (Type 4))
(check (Sum Empty Empty) Prop)
(check (Sum Empty Nat) (Type 0))

; Valid claims may still reduce through let, beta, projections, and recursors.
(check zero (let (A : (Type 0) := Nat) A))
(check zero ((lam (x : Nat) Nat) zero))
(check zero (fst (pair (Sigma (A : (Type 0)) Nat) Nat zero)))
(check zero (natRec (lam (_ : Nat) (Type 0)) Nat
  (lam (n : Nat) (lam (A : (Type 0)) A)) zero))

; A dependent pair exposes a type and a value of that type.
(def package (Sigma (A : (Type 0)) A)
  (pair (Sigma (A : (Type 0)) A) Nat 2))
(check (fst package) (Type 0))
(check (snd package) Nat)
(check (refl Nat (snd package)) (Eq Nat (snd package) 2))

; Global definition unfolding in application domains and expected types.
(def NatAlias (Type 0) Nat)
(def idNatAlias (pi (n : NatAlias) NatAlias) (lam (n : NatAlias) n))
(check (idNatAlias zero) NatAlias)

; Open substitution: a beta/let step must not capture the outer variable.
(check (lam (A : (Type 0)) (lam (x : A)
  ((lam (y : A) (lam (z : Unit) y)) x)))
  (pi (A : (Type 0)) (pi (x : A) (pi (z : Unit) A))))
(check (lam (A : (Type 0)) (lam (x : A)
  (let (y : A := x) (lam (z : Unit) y))))
  (pi (A : (Type 0)) (pi (x : A) (pi (z : Unit) A))))
(check (lam (A : (Type 0)) (lam (x : A)
  (refl (pi (_ : Unit) A)
    ((lam (y : A) (lam (_ : Unit) y)) x))))
  (pi (A : (Type 0)) (pi (x : A)
    (Eq (pi (_ : Unit) A) (lam (_ : Unit) x) (lam (_ : Unit) x)))))

; Dependent induction and elimination under an open context.
(check (lam (A : (Type 0)) (lam (x : A)
  (natRec (lam (_ : Nat) A) x
    (lam (n : Nat) (lam (ih : A) ih)) 2)))
  (pi (A : (Type 0)) (pi (x : A) A)))
(check (lam (A : (Type 0)) (lam (x : A)
  (eqRec A x (lam (y : A) (lam (e : (Eq A x y)) (Eq A y x)))
    (refl A x) x (refl A x))))
  (pi (A : (Type 0)) (pi (x : A) (Eq A x x))))
(check (lam (A : (Type 0)) (lam (x : A)
  (sumRec (lam (_ : (Sum A Unit)) A)
    (lam (a : A) a) (lam (_ : Unit) x) (inr (Sum A Unit) star))))
  (pi (A : (Type 0)) (pi (x : A) A)))
(check (refl Nat (sumRec (lam (_ : (Sum Nat Unit)) Nat)
  (lam (n : Nat) n) (lam (_ : Unit) 2) (inr (Sum Nat Unit) star)))
  (Eq Nat 2 2))
(check (refl Nat (unitRec (lam (_ : Unit) Nat) 2 star)) (Eq Nat 2 2))
(check (refl Nat (eqRec Nat zero
  (lam (x : Nat) (lam (e : (Eq Nat zero x)) Nat)) 2 zero (refl Nat zero)))
  (Eq Nat 2 2))
(check (lam (h : Empty) (emptyRec (Type 0) h))
  (pi (h : Empty) (Type 0)))

; Sum conversion must not introduce a binder around either summand.
(check (let (A : (Type 0) := Unit)
  (let (B : (Type 0) := Nat) (inr (Sum Nat B) zero))) (Sum Nat Nat))

; Large elimination from a Prop sum into data is well-typed here (Prop is
; proof-relevant): either empty proof computes to its own branch.
(check (lam (s : (Sum Empty Empty)) (sumRec (lam (_ : (Sum Empty Empty)) Nat)
  (lam (e : Empty) zero) (lam (e : Empty) 1) s))
  (pi (s : (Sum Empty Empty)) Nat))

; A natRec step need only have the right type; ignoring the hypothesis is fine.
(check (lam (n : Nat) (natRec (lam (_ : Nat) Nat) zero
  (lam (n : Nat) (lam (ih : Nat) n)) zero))
  (pi (n : Nat) Nat))

; The motive mentions its index, and the step must produce reflexivity at
; succ n. This exercises both binder lifts in the dependent NatRec step type.
(check (natRec (lam (n : Nat) (Eq Nat n n))
  (refl Nat zero)
  (lam (n : Nat) (lam (ih : (Eq Nat n n)) (refl Nat (succ n))))
  2)
  (Eq Nat 2 2))

; Equality conversion must respect alpha-renaming in both Pi types and lambdas.
(check (refl (pi (x : Nat) Nat) (lam (x : Nat) x))
  (Eq (pi (y : Nat) Nat) (lam (y : Nat) y) (lam (y : Nat) y)))
