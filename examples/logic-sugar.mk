; Common proposition notation elaborates to the existing trusted core.

; Prop.True is Empty -> Empty; Prop.False is Empty.
(check (lam (e : Empty) e) Prop.True)
(check (lam (f : Prop.False) (emptyRec Nat f)) (Prop.Forall (f : Prop.False) Nat))

; Forall and Exists elaborate to dependent Pi and Sigma.
(check (intro assumption) (pi (h : Nat) Nat))
(def NatAlias (Type 0) Nat)
(check (intro assumption) (pi (n : NatAlias) Nat))
(def EmptyAlias Prop Empty)
(check (intro contradiction) (pi (impossible : EmptyAlias) Nat))
(check
  (have (n : Nat) 0
    (have (h : (Eq Nat n 0)) rfl assumption))
  (Eq Nat 0 0))
(def useZeroEquality (pi (h : (Eq Nat 0 0)) Nat)
  (lam (h : (Eq Nat 0 0)) 0))
(check
  (have (n : Nat) 0
    (have (h : (Eq Nat n 0)) rfl (apply useZeroEquality)))
  Nat)
(check (intro (intro (intro assumption)))
  (pi (P : Prop) (pi (hp : P) (pi (n : Nat) P))))
(check (lam (n : Nat) (refl Nat n))
  (Prop.Forall (n : Nat) (Eq Nat n n)))
(def reflexiveEquality
  (Prop.Forall (n : Nat) (Eq Nat n n))
  (lam (n : Nat) (refl Nat n)))
; apply infers the parameter from the equality goal and emits a checked term.
(check (apply reflexiveEquality) (Eq Nat 4 4))
(def identityNat (pi (n : Nat) Nat) (lam (n : Nat) n))
(def identityNatAlias (pi (n : Nat) Nat) identityNat)
(def identityAliasEq
  (pi (n : Nat) (Eq Nat (app identityNatAlias n) n))
  (lam (n : Nat) (refl Nat n)))
(check (apply identityAliasEq) (Eq Nat (app identityNat 3) 3))
(def andDiagonal
(pi (P : Prop) (pi (h : P) (Prop.And P P)))
  (lam (P : Prop) (lam (h : P) (pair (Prop.And P P) h h))))
(def equalityEvidenceZero (Eq Nat 0 0) (refl Nat 0))
(check (auto) Nat)
(def trueEvidence Prop.True (lam (e : Empty) e))
(check (auto) Prop.True)
(check (auto) (Prop.Or Prop.True Prop.False))
(check (auto) (Prop.And Prop.True Prop.True))
(check (auto) (pi (h : Prop.True) Prop.True))
(check (auto) Unit)
(def autoUsesLocalFact
  (pi (n : Nat) (pi (h : (Eq Nat n n)) (Eq Nat n n)))
  (intro (intro (auto))))
(check (apply andDiagonal)
  (Prop.And (Eq Nat 0 0) (Eq Nat 0 0)))
(check (intro (intro (apply andDiagonal)))
  (pi (P : Prop) (pi (h : P) (Prop.And P P))))
(def recursorEquality
  (pi (n : Nat)
    (Eq Nat
      (natRec (lam (_ : Nat) Nat) zero (lam (p : Nat) (lam (r : Nat) (succ r))) n)
      (natRec (lam (_ : Nat) Nat) zero (lam (p : Nat) (lam (r : Nat) (succ r))) n)))
  (lam (n : Nat)
    (refl Nat (natRec (lam (_ : Nat) Nat) zero (lam (p : Nat) (lam (r : Nat) (succ r))) n))))
(check (apply recursorEquality)
  (Eq Nat
    (natRec (lam (_ : Nat) Nat) zero (lam (p : Nat) (lam (r : Nat) (succ r))) 3)
    (natRec (lam (_ : Nat) Nat) zero (lam (p : Nat) (lam (r : Nat) (succ r))) 3)))
(def requiresReflexivity
  (pi (h : (Eq Nat 4 4)) (Eq Nat 5 5))
  (lam (h : (Eq Nat 4 4)) (refl Nat 5)))
(check (apply requiresReflexivity) (Eq Nat 5 5))
(def equalityUsesEvidence
  (pi (n : Nat) (pi (h : (Eq Nat n n)) (Eq Nat n n)))
  (lam (n : Nat) (lam (h : (Eq Nat n n)) h)))
(check (intro (intro (apply equalityUsesEvidence)))
  (pi (n : Nat) (pi (h : (Eq Nat n n)) (Eq Nat n n))))
(def equalityEvidenceFour (Eq Nat 4 4) (refl Nat 4))
(check (apply equalityUsesEvidence) (Eq Nat 4 4))
(def equalityBridge
  (pi (h : (Eq Nat 1 1)) (Eq Nat 0 0))
  (lam (h : (Eq Nat 1 1)) (refl Nat 0)))
(def equalityEvidenceOne (Eq Nat 1 1) (refl Nat 1))
(def equalityUsesBridge
  (pi (h : (Eq Nat 0 0)) (Eq Nat 2 2))
  (lam (h : (Eq Nat 0 0)) (refl Nat 2)))
(check (apply equalityUsesBridge) (Eq Nat 2 2))
(check (intro (intro (intro (apply main))))
  (pi (r : (Eq Nat 1 1))
    (pi (bridge : (pi (h : (Eq Nat 1 1)) (Eq Nat 0 0)))
      (pi (main : (pi (h : (Eq Nat 0 0)) (Eq Nat 2 2)))
        (Eq Nat 2 2)))))
(check (exists 2 (refl Nat 2))
  (Prop.Exists (n : Nat) (Eq Nat n n)))
(check (constructor 2 rfl)
  (Sigma (n : Nat) (Eq Nat n n)))
(check (constructor (lam (e : Empty) e) (lam (e : Empty) e))
  (Prop.And Prop.True Prop.True))

; And and Or elaborate to Sigma and Sum. The And codomain is shifted beneath
; its anonymous binder, including when it refers to surrounding variables.
(check (lam (P : Prop) (lam (hp : P)
  (pair (Prop.And P P) hp hp)))
  (Prop.Forall (P : Prop) (Prop.Forall (hp : P) (Prop.And P P))))
(check (inl (Prop.Or Prop.True Prop.False) (lam (e : Empty) e)) (Prop.Or Prop.True Prop.False))
(check (lam (e : Empty) e) (Prop.Not Empty))

; Implication and equivalence use binder-shifted Pi types and a Sigma pair.
(check (lam (P : Prop) (pair (Prop.Iff P P)
  (lam (hp : P) hp) (lam (hp : P) hp)))
  (Prop.Forall (P : Prop) (Prop.Iff P P)))

; Disjunction elimination uses the dependent SumRec kernel rule.
(check
  (lam (P : Prop)
    (lam (Q : Prop)
      (lam (R : Prop)
        (lam (hP : (Prop.Imp P R))
          (lam (hQ : (Prop.Imp Q R))
            (lam (hOr : (Prop.Or P Q))
              (sumRec (lam (s : (Prop.Or P Q)) R) hP hQ hOr)))))))
  (Prop.Forall (P : Prop)
    (Prop.Forall (Q : Prop)
      (Prop.Forall (R : Prop)
        (Prop.Forall (hP : (Prop.Imp P R))
          (Prop.Forall (hQ : (Prop.Imp Q R))
            (Prop.Forall (hOr : (Prop.Or P Q)) R)))))))

; The split proof form builds the existing dependent pair for Prop.And.
(def andSplit
  (Prop.Forall (P : Prop) (Prop.Forall (hp : P) (Prop.And P P)))
  (intro (intro (split hp hp))))
(check (app (app andSplit Prop.True) (lam (e : Empty) e))
  (Prop.And Prop.True Prop.True))
(check (have (h : (Eq Nat 4 4)) rfl assumption) (Eq Nat 4 4))
(check
  (change (Sigma (ignored : Prop.True) Prop.True)
    (pair (Prop.And Prop.True Prop.True)
      (lam (e : Empty) e) (lam (e : Empty) e)))
  (Prop.And Prop.True Prop.True))

; Dependent-pair elimination uses only the existing projections and Let.
(def andLeftByObtain
  (pi (p : Prop) (pi (q : Prop) (pi (h : (Prop.And p q)) p)))
  (intro (intro (intro (obtain (hp : p) (hq : q) h assumption)))))
(def andLeftByExplicitApply
  (pi (p : Prop) (pi (q : Prop) (pi (h : (Prop.And p q)) p)))
  (intro (intro (intro (apply andLeftByObtain p q h)))))
(def andLeftByAutoApply
  (pi (p : Prop) (pi (q : Prop) (pi (h : (Prop.And p q)) p)))
  (intro (intro (intro (apply andLeftByObtain)))))
(check
  (intro (intro (intro (intro (intro (intro (apply h)))))))
  (pi (P : Prop) (pi (Q : Prop) (pi (R : Prop)
    (pi (h : (Prop.Imp P (Prop.Imp Q R)))
      (pi (hp : P) (pi (hq : Q) R)))))))
(check
  (intro (intro (intro (apply f))))
  (pi (n : Nat)
    (pi (f : (pi (x : Nat) (pi (h : (Eq Nat x x)) (Eq Nat x x))))
      (pi (hEq : (Eq Nat n n)) (Eq Nat n n)))))
(def existsRepackByObtain
  (pi (P : (pi (n : Nat) Prop))
    (pi (h : (Prop.Exists (n : Nat) (app P n)))
      (Prop.Exists (n : Nat) (app P n))))
  (intro (intro (obtain (w : Nat) (hw : (app P w)) h (exists w assumption)))))

; Equality rewriting can transport an arbitrary proposition, not only Eq goals.
(def rewritePredicate
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y))
      (pi (hy : (app P y)) (app P x))))))
  (intro (intro (intro (intro (intro (rewrite (Eq Nat x y) h hy)))))))

; A rewrite chain lowers to nested checked EqRec transport steps.
(def rewriteChain
  (pi (f : (pi (n : Nat) Nat)) (pi (x : Nat) (pi (y : Nat) (pi (z : Nat)
    (pi (hxy : (Eq Nat x y)) (pi (hyz : (Eq Nat y z))
      (Eq Nat (app f x) (app f z))))))))
  (intro
    (intro
      (intro
        (intro
          (intro
            (intro
              (rw ((Eq Nat x y) hxy) ((Eq Nat y z) hyz) rfl))))))))
(check (app (app (app (app (app (app rewriteChain (lam (n : Nat) n)) 1) 1) 1)
        (refl Nat 1)) (refl Nat 1))
  (Eq Nat 1 1))
(def rewriteChainRight
  (pi (f : (pi (n : Nat) Nat)) (pi (x : Nat) (pi (y : Nat) (pi (z : Nat)
    (pi (hxy : (Eq Nat x y)) (pi (hyz : (Eq Nat y z))
      (Eq Nat (app f z) (app f x))))))))
  (intro
    (intro
      (intro
        (intro
          (intro
            (intro
              (rw-rhs ((Eq Nat x y) hxy) ((Eq Nat y z) hyz) rfl))))))))
(check (app (app (app (app (app (app rewriteChainRight (lam (n : Nat) n)) 1) 1) 1)
        (refl Nat 1)) (refl Nat 1))
  (Eq Nat 1 1))

; Local equality facts can drive rewriting without repeating their Eq type.
(def rewriteByLocalName
  (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (Eq Nat x y))))
  (intro (intro (intro (rw h rfl)))))
(def rewriteRhsByLocalName
  (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (Eq Nat x x))))
  (intro (intro (intro (rw-rhs h h)))))
(check (app (app (app rewriteByLocalName 1) 1) (refl Nat 1)) (Eq Nat 1 1))
(check (app (app (app rewriteRhsByLocalName 1) 1) (refl Nat 1)) (Eq Nat 1 1))
(def simpRewriteChain
  (pi (x : Nat) (pi (y : Nat) (pi (z : Nat)
    (pi (hxy : (Eq Nat x y)) (pi (hyz : (Eq Nat y z)) (Eq Nat x z))))))
  (intro (intro (intro (intro (intro (simp hxy hyz)))))))
(check (app (app (app (app (app simpRewriteChain 1) 1) 1)
        (refl Nat 1)) (refl Nat 1))
  (Eq Nat 1 1))
(check (simp) (Eq Nat (succ 1) 2))
(def simpRewriteByAssumption
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y))
      (pi (hy : (app P y)) (app P x))))))
  (intro (intro (intro (intro (intro (simp h)))))))
(def simpByAssumption
  (pi (P : Prop) (pi (h : P) P))
  (intro (intro (simp))))
(def simpByContradiction
  (pi (h : Empty) Nat)
  (intro (simp)))
(def simpClosesByAuto
  (pi (P : Prop) (pi (h : P) (Prop.And P P)))
  (intro (intro (simp))))
(def simpUsesLocalRewrite
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (hxy : (Eq Nat x y))
      (pi (hy : (app P y)) (app P x))))))
  (intro (intro (intro (intro (intro (simp)))))))
(def simpRepeatsContextPasses
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (z : Nat)
      (pi (hxy : (Eq Nat x y)) (pi (hyz : (Eq Nat y z))
        (pi (hz : (app P z)) (app P x))))))))
  (intro (intro (intro (intro (intro (intro (intro (simp)))))))))
(def simpReversesEqualityWhenNeeded
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (hxy : (Eq Nat x y))
      (pi (hx : (app P x)) (app P y))))))
  (intro (intro (intro (intro (intro (simp)))))))
(def simpCombinesExplicitAndLocalRewrites
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (z : Nat)
      (pi (hxy : (Eq Nat x y)) (pi (hyz : (Eq Nat y z))
        (pi (hz : (app P z)) (app P x))))))))
  (intro (intro (intro (intro (intro (intro (intro (simp hxy)))))))))
(def haveWithInferredType
  (pi (n : Nat) (Eq Nat n n))
  (intro (have (h := (refl Nat n)) assumption)))
(def specializeLocalFunction
  (pi (P : Prop) (pi (Q : Prop) (pi (R : Prop)
    (pi (h : (pi (p : P) (pi (q : Q) R)))
      (pi (hp : P) (pi (hq : Q) R))))))
  (intro (intro (intro (intro (intro (intro (specialize h hp hq h))))))))
(def specializeDependentFunction
  (pi (P : Prop) (pi (Q : (pi (p : P) Prop))
    (pi (h : (pi (p : P) (app Q p)))
      (pi (hp : P) (app Q hp)))))
  (intro (intro (intro (intro (specialize h hp h))))))
(def rwInHypothesis
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (hxy : (Eq Nat x y))
      (pi (hy : (app P y)) (app P x))))))
  (intro (intro (intro (intro (intro (rw-in hy hxy assumption)))))))
(def rwInHypothesisReverse
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (hxy : (Eq Nat x y))
      (pi (hx : (app P x)) (app P y))))))
  (intro (intro (intro (intro (intro (rw-in hx hxy assumption)))))))
(def simpInHypothesis
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (z : Nat)
      (pi (hxy : (Eq Nat x y)) (pi (hyz : (Eq Nat y z))
        (pi (hx : (app P x)) (app P z))))))))
  (intro (intro (intro (intro (intro (intro (intro (simp-in hx assumption)))))))))
(def simpInHypothesisReverse
  (pi (P : (pi (n : Nat) Prop))
    (pi (x : Nat) (pi (y : Nat) (pi (hxy : (Eq Nat x y))
      (pi (hx : (app P x)) (app P y))))))
  (intro (intro (intro (intro (intro (simp-in hx assumption)))))))
(def natNoZeroSucc
  (pi (n : Nat) (pi (h : (Eq Nat zero (succ n))) Empty))
  (intro (intro
    (eqRec Nat zero
      (lam (x : Nat)
        (lam (e : (Eq Nat zero x))
          (natRec (lam (_ : Nat) Prop) Prop.True
            (lam (k : Nat) (lam (ih : Prop) Empty)) x)))
      (lam (e : Empty) e)
      (succ n)
      h))))
(def natNoSuccZero
  (pi (n : Nat) (pi (h : (Eq Nat (succ n) zero)) Empty))
  (intro (intro
    (eqRec Nat (succ n)
      (lam (x : Nat)
        (lam (e : (Eq Nat (succ n) x))
          (natRec (lam (_ : Nat) Prop) Empty
            (lam (k : Nat) (lam (ih : Prop) Prop.True)) x)))
      (lam (e : Empty) e)
      zero
      h))))
(check (intro (intro contradiction))
  (pi (n : Nat) (pi (h : (Eq Nat zero (succ n))) Empty)))
(check (intro (intro contradiction))
  (pi (n : Nat) (pi (h : (Eq Nat (succ n) zero)) Empty)))

; Disjunction introductions elaborate to the existing Sum injections.
(def orLeft
  (pi (P : Prop) (pi (Q : Prop) (pi (hp : P) (Prop.Or P Q))))
  (intro (intro (intro (left hp)))))
(def orRight
  (pi (P : Prop) (pi (Q : Prop) (pi (hq : Q) (Prop.Or P Q))))
  (intro (intro (intro (right hq)))))
(check (app (app (app orLeft Prop.True) Prop.False)
            (lam (e : Empty) e))
       (Prop.Or Prop.True Prop.False))
(check (app (app (app orRight Prop.True) Prop.True)
            (lam (e : Empty) e))
       (Prop.Or Prop.True Prop.True))

; Sum cases elaborate to the dependent SumRec eliminator.
(def orElimSurface
  (pi (P : Prop) (pi (Q : Prop) (pi (R : Prop)
    (pi (leftCase : (pi (hp : P) R))
      (pi (rightCase : (pi (hq : Q) R))
        (pi (h : (Prop.Or P Q)) R))))))
  (intro (intro (intro (intro (intro (cases leftCase rightCase)))))))

; Sum cases can recursively introduce each branch argument and apply a proof.
(def orElimByCases
  (pi (P : Prop) (pi (Q : Prop) (pi (R : Prop)
    (pi (leftCase : (pi (hp : P) R))
      (pi (rightCase : (pi (hq : Q) R))
        (pi (h : (Prop.Or P Q)) R))))))
  (intro (intro (intro (intro (intro
    (cases
      (intro (apply leftCase h))
      (intro (apply rightCase h)))))))))
(check
  (cases (intro rfl) (intro rfl))
  (pi (s : (Sum Nat Nat)) (Eq (Sum Nat Nat) s s)))
(check
  (cases (intro zero) (intro zero))
  (pi (h : (Sum (pi (h : Nat) Nat) Nat)) Nat))
(check (cases (refl Unit star))
  (Prop.Forall (u : Unit) (Eq Unit u star)))
(def unitFactCases
  (pi (u : Unit) (Eq Unit u star))
  (intro (cases u rfl)))
(def unitCasesGeneralizesDependentFact
  (pi (u : Unit) (pi (h : (Eq Unit u star)) (Eq (Eq Unit u star) h h)))
  (intro (intro (cases u (generalize h) (intro rfl)))))
(def natFactCases
  (pi (n : Nat) (Eq Nat n n))
  (intro (cases n rfl (intro rfl))))
(def succCong
  (pi (a : Nat) (pi (b : Nat) (pi (h : (Eq Nat a b)) (Eq Nat (succ a) (succ b)))))
  (intro (intro (intro (rewrite (Eq Nat a b) h rfl)))))
(def natFactInduction
  (pi (n : Nat) (Eq Nat n n))
  (intro (induction n rfl (intro (intro (apply succCong n n ih))))))
(def natInductionGeneralizesDependentFact
  (pi (n : Nat) (pi (h : (Eq Nat n n)) (Eq (Eq Nat n n) h h)))
  (intro (intro (induction n (generalize h) (intro rfl) (intro (intro (intro rfl)))))))
(def natInductionGeneralizesDependentFactChain
  (pi (n : Nat)
    (pi (h : (Eq Nat n n))
      (pi (k : (Eq (Eq Nat n n) h h)) (Eq (Eq (Eq Nat n n) h h) k k))))
  (intro (intro (intro
    (induction n (generalize h k) (intro (intro rfl))
      (intro (intro (intro (intro rfl)))))))))
(def nestedSigmaObtain
  (pi (p : (Sigma (x : Nat) (Sigma (y : Nat) (Eq Nat x y))))
    (Eq Nat (fst p) (fst (snd p))))
  (intro (obtain (x : Nat) (y : Nat) (h : (Eq Nat x y)) p h)))
(def tripleNestedSigmaObtain
  (pi (p : (Sigma (x : Nat) (Sigma (y : Nat) (Sigma (z : Nat) (Eq Nat y z)))))
    (Eq Nat (fst (snd p)) (fst (snd (snd p)))))
  (intro (obtain (x : Nat) (y : Nat) (z : Nat) (h : (Eq Nat y z)) p h)))
(def inductionGeneralizesObtainedSigmaFacts
  (pi (n : Nat)
    (pi (p : (Sigma (m : Nat) (Eq Nat m n)))
      (Eq (Eq Nat (fst p) n) (snd p) (snd p))))
  (intro (intro
    (obtain (m : Nat) (h : (Eq Nat m n)) p
      (induction n (generalize p m h) (intro (intro (intro rfl)))
        (intro (intro (intro (intro (intro rfl))))))))))
(def casesGeneralizesObtainedSigmaFacts
  (pi (n : Nat)
    (pi (p : (Sigma (m : Nat) (Eq Nat m n)))
      (Eq (Eq Nat (fst p) n) (snd p) (snd p))))
  (intro (intro
    (obtain (m : Nat) (h : (Eq Nat m n)) p
      (cases n (generalize p m h) (intro (intro (intro rfl)))
        (intro (intro (intro (intro rfl)))))))))
(check (cases) (pi (e : Empty) Nat))
(def equalityCases
  (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (Eq Nat x y))))
  (intro (intro (intro (cases h rfl)))))
(def equalityCasesProofDependent
  (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y))
    (Eq (Eq Nat x y) h h))))
  (intro (intro (intro (cases h rfl)))))
(def equalityCasesGeneralizesDependentFact
  (pi (x : Nat) (pi (y : Nat)
    (pi (h : (Eq Nat x y)) (pi (k : (Eq Nat y y)) (Eq (Eq Nat y y) k k)))) )
  (intro (intro (intro (intro (casesEq h (generalize k) (intro rfl)))))))
(def equalityCasesGeneralizesProofDependentFact
  (pi (x : Nat) (pi (y : Nat)
    (pi (h : (Eq Nat x y))
      (pi (k : (Eq (Eq Nat x y) h h)) (Eq (Eq (Eq Nat x y) h h) k k)))))
  (intro (intro (intro (intro (casesEq h (generalize k) (intro rfl)))))))
(def equalityCasesIntoNat
  (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) Nat)))
  (intro (intro (intro (cases h zero)))))
(def equalityCasesPi
  (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (pi (n : Nat) Nat))))
  (intro (intro (intro (casesEq h (intro zero))))))
(def sumFactCases
  (pi (s : (Sum Nat Nat)) Nat)
  (intro (cases s (intro zero) (intro zero))))
(def sumFactCasesDependent
  (pi (s : (Sum Nat Nat)) (Eq (Sum Nat Nat) s s))
  (intro (cases s (intro rfl) (intro rfl))))
(def namedIntroInSumCases
  (pi (s : (Sum Nat Nat)) Nat)
  (intro (cases s (intro zero) (intro rightValue rightValue))))
(def sumCasesGeneralizesDependentFact
  (pi (s : (Sum Nat Nat))
    (pi (h : (Eq (Sum Nat Nat) s s)) (Eq (Eq (Sum Nat Nat) s s) h h)))
  (intro (intro
    (cases s (generalize h) (intro (intro rfl)) (intro (intro rfl))))))
(def sigmaFactEvidence
  (pi (p : (Sigma (n : Nat) (Eq Nat n n)))
    (Eq Nat (fst p) (fst p)))
  (intro (obtain (x : Nat) (h : (Eq Nat x x)) p h)))
(check (app (app (app equalityCases 1) 1) (refl Nat 1)) (Eq Nat 1 1))
(check (app (app (app equalityCasesProofDependent 1) 1) (refl Nat 1))
  (Eq (Eq Nat 1 1) (refl Nat 1) (refl Nat 1)))
(check (app sumFactCases (inl (Sum Nat Nat) 2)) Nat)
(check (app sumFactCasesDependent (inr (Sum Nat Nat) 2))
  (Eq (Sum Nat Nat) (inr (Sum Nat Nat) 2) (inr (Sum Nat Nat) 2)))

; Empty elimination is available as proof sugar for any expected proposition.
(def falseElim
  (pi (P : Prop) (pi (e : Empty) P))
  (intro (intro (absurd e))))
(def emptyElimData
  (pi (A : (Type 0)) (pi (e : Empty) A))
  (intro (intro (absurd e))))

; Simplify the local predicate evidence through two equality hypotheses.
(def simpAllRewritesLocalHypotheses
  (pi (P : (pi (n : Nat) Prop)) (pi (x : Nat) (pi (y : Nat)
    (pi (hxy : (Eq Nat x y)) (pi (h : (app P x)) (app P y))))))
  (intro (intro (intro (intro (intro (simp_all)))))))
(def simpAllUsesUpdatedHypothesis
  (pi (P : (pi (n : Nat) Prop)) (pi (Q : Prop) (pi (x : Nat) (pi (y : Nat)
    (pi (hxy : (Eq Nat x y))
      (pi (h : (app P x)) (pi (next : (pi (py : (app P y)) Q)) Q)))))))
  (intro (intro (intro (intro (intro (intro (intro (simp_all)))))))))
