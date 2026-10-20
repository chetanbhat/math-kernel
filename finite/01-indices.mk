; Finite indices represented as a number together with proof that it is below n.
; This is ordinary kernel language: no new trusted type or axiom is introduced.
(def Fin (pi (n : Nat) (Type 0))
  (lam (n : Nat) (Sigma (i : Nat) (Lt i n))))

(def finValue (pi (n : Nat) (pi (i : (Fin n)) Nat))
  (lam (n : Nat) (lam (i : (Fin n)) (fst i))))

(def finBelow (pi (n : Nat) (pi (i : (Fin n)) (Lt (finValue n i) n)))
  (lam (n : Nat) (lam (i : (Fin n)) (snd i))))

(def finIntro
  (pi (n : Nat) (pi (i : Nat) (pi (bound : (Lt i n)) (Fin n))))
  (lam (n : Nat) (lam (i : Nat) (lam (bound : (Lt i n))
    (pair (Fin n) i bound)))))

; The final element of Fin (n+1) is represented by the natural number n.
(def finLast (pi (n : Nat) (Fin (succ n)))
  (lam (n : Nat)
    (finIntro (succ n) n (leRefl (succ n)))))

(def finLastValue (pi (n : Nat) (Eq Nat (finValue (succ n) (finLast n)) n))
  (lam (n : Nat) (refl Nat n)))

; Carry an existing index into the next larger finite type.
(def finWeaken (pi (n : Nat) (pi (i : (Fin n)) (Fin (succ n))))
  (lam (n : Nat)
    (lam (i : (Fin n))
      (finIntro (succ n) (finValue n i)
        (leTrans (succ (finValue n i)) n (succ n)
          (finBelow n i)
          (pair (Le n (succ n)) 1 (refl Nat (succ n))))))))

(def finWeakenValue
  (pi (n : Nat) (pi (i : (Fin n))
    (Eq Nat (finValue (succ n) (finWeaken n i)) (finValue n i))))
  (lam (n : Nat) (lam (i : (Fin n)) (refl Nat (finValue n i)))))

; Weakening preserves identity: equal lifted values came from equal values.
(def finWeakenInjective
  (pi (n : Nat) (pi (i : (Fin n)) (pi (j : (Fin n))
    (pi (same : (Eq Nat
      (finValue (succ n) (finWeaken n i))
      (finValue (succ n) (finWeaken n j))))
      (Eq Nat (finValue n i) (finValue n j))))))
  (lam (n : Nat) (lam (i : (Fin n)) (lam (j : (Fin n))
    (lam (same : (Eq Nat
      (finValue (succ n) (finWeaken n i))
      (finValue (succ n) (finWeaken n j))))
      (eqTrans Nat (finValue n i)
        (finValue (succ n) (finWeaken n i)) (finValue n j)
        (eqSymm Nat (finValue (succ n) (finWeaken n i)) (finValue n i)
          (finWeakenValue n i))
        (eqTrans Nat (finValue (succ n) (finWeaken n i))
          (finValue (succ n) (finWeaken n j)) (finValue n j)
          same (finWeakenValue n j))))))))

; The lifted earlier indices never become the final index.
(def finWeakenNotLast
  (pi (n : Nat) (pi (i : (Fin n))
    (Not (Eq Nat (finValue (succ n) (finWeaken n i)) n))))
  (lam (n : Nat) (lam (i : (Fin n))
    (lam (same : (Eq Nat (finValue (succ n) (finWeaken n i)) n))
      (ltIrrefl n
        (transportData (lam (k : Nat) (Lt k n))
          (finValue n i) n
          (eqTrans Nat (finValue (succ n) (finWeaken n i))
            (finValue n i) n (finWeakenValue n i) same)
          (finBelow n i)))))))

; Turn a non-strict bound into a strict one when equality is impossible.
(def finLeNeLt
  (pi (a : Nat) (pi (b : Nat) (pi (bound : (Le a b))
    (pi (different : (Not (Eq Nat a b))) (Lt a b)))))
  (lam (a : Nat) (lam (b : Nat) (lam (bound : (Le a b))
    (lam (different : (Not (Eq Nat a b)))
      (sumRec
        (lam (_case :
          (Sum (Eq Nat (fst bound) zero)
               (Sigma (w : Nat) (Eq Nat (fst bound) (succ w)))))
          (Lt a b))
        (lam (isZero : (Eq Nat (fst bound) zero))
          (emptyRec (Lt a b)
            (different
              (eqTrans Nat a (add a zero) b
                (eqSymm Nat (add a zero) a (addZeroRight a))
                (eqTrans Nat (add a zero) (add a (fst bound)) b
                  (eqSymm Nat (add a (fst bound)) (add a zero)
                    (addCongRight (fst bound) zero a isZero))
                  (snd bound))))))
        (lam (isSucc :
          (Sigma (w : Nat) (Eq Nat (fst bound) (succ w))))
          (pair (Lt a b) (fst isSucc)
            (eqTrans Nat
              (add (succ a) (fst isSucc))
              (add a (succ (fst isSucc))) b
              (eqTrans Nat
                (add (succ a) (fst isSucc))
                (succ (add a (fst isSucc)))
                (add a (succ (fst isSucc)))
                (addSuccLeft a (fst isSucc))
                (refl Nat (succ (add a (fst isSucc)))))
              (eqTrans Nat
                (add a (succ (fst isSucc)))
                (add a (fst bound)) b
                (eqSymm Nat
                  (add a (fst bound))
                  (add a (succ (fst isSucc)))
                  (congr Nat Nat (lam (k : Nat) (add a k))
                    (fst bound) (succ (fst isSucc)) (snd isSucc)))
                (snd bound)))))
        (natCases (fst bound))))))))

; Finite indices can be compared: equal, strictly smaller, or strictly larger.
(def finValueTrichotomy
  (pi (n : Nat) (pi (i : (Fin n)) (pi (j : (Fin n))
    (Sum
      (Eq Nat (finValue n i) (finValue n j))
      (Sum (Lt (finValue n i) (finValue n j))
           (Lt (finValue n j) (finValue n i)))))))
  (lam (n : Nat) (lam (i : (Fin n)) (lam (j : (Fin n))
    (sumRec
      (lam (_order :
        (Sum (Le (finValue n i) (finValue n j))
             (Lt (finValue n j) (finValue n i))))
        (Sum
          (Eq Nat (finValue n i) (finValue n j))
          (Sum (Lt (finValue n i) (finValue n j))
               (Lt (finValue n j) (finValue n i)))))
      (lam (ordered : (Le (finValue n i) (finValue n j)))
        (sumRec
          (lam (_equality :
            (Sum
              (Eq Nat (finValue n i) (finValue n j))
              (Not (Eq Nat (finValue n i) (finValue n j)))))
            (Sum
              (Eq Nat (finValue n i) (finValue n j))
              (Sum (Lt (finValue n i) (finValue n j))
                   (Lt (finValue n j) (finValue n i)))))
          (lam (same : (Eq Nat (finValue n i) (finValue n j)))
            (inl
              (Sum
                (Eq Nat (finValue n i) (finValue n j))
                (Sum (Lt (finValue n i) (finValue n j))
                     (Lt (finValue n j) (finValue n i))))
              same))
          (lam (different : (Not (Eq Nat (finValue n i) (finValue n j))))
            (inr
              (Sum
                (Eq Nat (finValue n i) (finValue n j))
                (Sum (Lt (finValue n i) (finValue n j))
                     (Lt (finValue n j) (finValue n i))))
              (inl
                (Sum (Lt (finValue n i) (finValue n j))
                     (Lt (finValue n j) (finValue n i)))
                (finLeNeLt (finValue n i) (finValue n j) ordered different))))
          (eqDec (finValue n i) (finValue n j))))
      (lam (reverse : (Lt (finValue n j) (finValue n i)))
        (inr
          (Sum
            (Eq Nat (finValue n i) (finValue n j))
            (Sum (Lt (finValue n i) (finValue n j))
                 (Lt (finValue n j) (finValue n i))))
          (inr
            (Sum (Lt (finValue n i) (finValue n j))
                 (Lt (finValue n j) (finValue n i)))
            reverse)))
      (leOrGt (finValue n i) (finValue n j)))))))

(def FinFunction
  (pi (n : Nat) (pi (A : (Type 0)) (Type 0)))
  (lam (n : Nat) (lam (A : (Type 0)) (pi (i : (Fin n)) A))))

(def finZero (Fin (succ zero))
  (finIntro (succ zero) zero
    (pair (Le (succ zero) (succ zero)) zero (refl Nat (succ zero)))))

; There is no index below zero: its strict bound would give a successor <= 0.
(def finZeroEmpty (pi (i : (Fin zero)) Empty)
  (lam (i : (Fin zero))
    (notSuccLeZero (finValue zero i) (finBelow zero i))))

; Any index below n+1 is either below n or is exactly the final index n.
(def finSuccSplit
  (pi (n : Nat)
    (pi (i : (Fin (succ n)))
      (Sum
        (Sigma (j : (Fin n))
          (Eq Nat (finValue n j) (finValue (succ n) i)))
        (Eq Nat (finValue (succ n) i) n))))
  (lam (n : Nat)
    (lam (i : (Fin (succ n)))
      (sumRec
        (lam (_case : (Sum (Lt (finValue (succ n) i) n)
                        (Eq Nat (succ (finValue (succ n) i)) (succ n))))
          (Sum
            (Sigma (j : (Fin n))
              (Eq Nat (finValue n j) (finValue (succ n) i)))
            (Eq Nat (finValue (succ n) i) n)))
        (lam (below : (Lt (finValue (succ n) i) n))
          (inl
            (Sum
              (Sigma (j : (Fin n))
                (Eq Nat (finValue n j) (finValue (succ n) i)))
              (Eq Nat (finValue (succ n) i) n))
            (pair
              (Sigma (j : (Fin n))
                (Eq Nat (finValue n j) (finValue (succ n) i)))
              (finIntro n (finValue (succ n) i) below)
              (refl Nat (finValue (succ n) i)))))
        (lam (last : (Eq Nat (succ (finValue (succ n) i)) (succ n)))
          (inr
            (Sum
              (Sigma (j : (Fin n))
                (Eq Nat (finValue n j) (finValue (succ n) i)))
              (Eq Nat (finValue (succ n) i) n))
            (succInjective (finValue (succ n) i) n last)))
        (leSuccCases (succ (finValue (succ n) i)) n
          (finBelow (succ n) i))))))

; If an index is not the final one, recover an index below n with the same value.
(def finSuccPred
  (pi (n : Nat) (pi (i : (Fin (succ n)))
    (pi (notLast : (Not (Eq Nat (finValue (succ n) i) n)))
      (Sigma (j : (Fin n))
        (Eq Nat (finValue n j) (finValue (succ n) i))))))
  (lam (n : Nat) (lam (i : (Fin (succ n)))
    (lam (notLast : (Not (Eq Nat (finValue (succ n) i) n)))
      (sumRec
        (lam (_case :
          (Sum
            (Sigma (j : (Fin n))
              (Eq Nat (finValue n j) (finValue (succ n) i)))
            (Eq Nat (finValue (succ n) i) n)))
          (Sigma (j : (Fin n))
            (Eq Nat (finValue n j) (finValue (succ n) i))))
        (lam (earlier :
          (Sigma (j : (Fin n))
            (Eq Nat (finValue n j) (finValue (succ n) i))))
          earlier)
        (lam (atLast : (Eq Nat (finValue (succ n) i) n))
          (emptyRec
            (Sigma (j : (Fin n))
              (Eq Nat (finValue n j) (finValue (succ n) i)))
            (notLast atLast)))
        (finSuccSplit n i))))))

(def finSuccPredIndex
  (pi (n : Nat) (pi (i : (Fin (succ n)))
    (pi (notLast : (Not (Eq Nat (finValue (succ n) i) n))) (Fin n))))
  (lam (n : Nat) (lam (i : (Fin (succ n)))
    (lam (notLast : (Not (Eq Nat (finValue (succ n) i) n)))
      (fst (finSuccPred n i notLast))))))

(def finSuccPredValue
  (pi (n : Nat) (pi (i : (Fin (succ n)))
    (pi (notLast : (Not (Eq Nat (finValue (succ n) i) n)))
      (Eq Nat (finValue n (finSuccPredIndex n i notLast))
        (finValue (succ n) i)))))
  (lam (n : Nat) (lam (i : (Fin (succ n)))
    (lam (notLast : (Not (Eq Nat (finValue (succ n) i) n)))
      (sumRec
        (lam (_case :
          (Sum
            (Sigma (j : (Fin n))
              (Eq Nat (finValue n j) (finValue (succ n) i)))
            (Eq Nat (finValue (succ n) i) n)))
          (Eq Nat (finValue n (finSuccPredIndex n i notLast))
            (finValue (succ n) i)))
        (lam (earlier :
          (Sigma (j : (Fin n))
            (Eq Nat (finValue n j) (finValue (succ n) i))))
          (snd (finSuccPred n i notLast)))
        (lam (atLast : (Eq Nat (finValue (succ n) i) n))
          (emptyRec
            (Eq Nat (finValue n (finSuccPredIndex n i notLast))
              (finValue (succ n) i))
            (notLast atLast)))
        (finSuccSplit n i))))))

; A function that avoids the final output can be viewed as taking values below m.
(def finDropLastMap
  (pi (n : Nat) (pi (m : Nat)
    (pi (f : (pi (i : (Fin (succ n))) (Fin (succ m))))
      (pi (avoids : (pi (i : (Fin (succ n)))
        (Not (Eq Nat (finValue (succ m) (f i)) m))))
        (pi (i : (Fin (succ n))) (Fin m))))))
  (lam (n : Nat) (lam (m : Nat)
    (lam (f : (pi (i : (Fin (succ n))) (Fin (succ m))))
      (lam (avoids : (pi (i : (Fin (succ n)))
        (Not (Eq Nat (finValue (succ m) (f i)) m))))
        (lam (i : (Fin (succ n)))
          (finSuccPredIndex m (f i) (avoids i))))))))

(def finDropLastMapValue
  (pi (n : Nat) (pi (m : Nat)
    (pi (f : (pi (i : (Fin (succ n))) (Fin (succ m))))
      (pi (avoids : (pi (i : (Fin (succ n)))
        (Not (Eq Nat (finValue (succ m) (f i)) m))))
        (pi (i : (Fin (succ n)))
          (Eq Nat
            (finValue m (finDropLastMap n m f avoids i))
            (finValue (succ m) (f i))))))))
  (lam (n : Nat) (lam (m : Nat)
    (lam (f : (pi (i : (Fin (succ n))) (Fin (succ m))))
      (lam (avoids : (pi (i : (Fin (succ n)))
        (Not (Eq Nat (finValue (succ m) (f i)) m))))
        (lam (i : (Fin (succ n)))
          (finSuccPredValue m (f i) (avoids i))))))))

; If x is a successor and x < n+1, its predecessor is below n.
(def finSuccPredBound
  (pi (n : Nat) (pi (x : Nat) (pi (p : Nat)
    (pi (isSucc : (Eq Nat x (succ p)))
      (pi (bound : (Lt x (succ n))) (Lt p n))))))
  (lam (n : Nat) (lam (x : Nat) (lam (p : Nat)
    (lam (isSucc : (Eq Nat x (succ p)))
      (lam (bound : (Lt x (succ n)))
        (lePred (succ p) n
          (transportData (lam (k : Nat) (Lt k (succ n)))
            x (succ p) isSucc bound))))))))

; Deletion preserves an index known to lie before the removed position.
(def finDeleteBelow
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (x : (Fin (succ n)))
    (pi (below : (Lt (finValue (succ n) x) (finValue (succ n) y)))
      (Fin n)))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (below : (Lt (finValue (succ n) x) (finValue (succ n) y)))
      (finIntro n (finValue (succ n) x)
        (leTrans
          (succ (finValue (succ n) x))
          (finValue (succ n) y) n below
          (lePred (finValue (succ n) y) n
            (finBelow (succ n) y)))))))))

; The earlier branch keeps the original numerical value exactly.
(def finDeleteBelowValue
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (x : (Fin (succ n)))
    (pi (below : (Lt (finValue (succ n) x) (finValue (succ n) y)))
      (Eq Nat (finValue n (finDeleteBelow n y x below))
        (finValue (succ n) x))))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (below : (Lt (finValue (succ n) x) (finValue (succ n) y)))
      (refl Nat (finValue (succ n) x)))))))

; Deletion shifts an index known to lie after the removed position and
; retains the equation explaining that shift.
(def finDeleteAboveData
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (x : (Fin (succ n)))
    (pi (above : (Lt (finValue (succ n) y) (finValue (succ n) x)))
      (Sigma (z : (Fin n))
        (Eq Nat (succ (finValue n z)) (finValue (succ n) x)))))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (above : (Lt (finValue (succ n) y) (finValue (succ n) x)))
      (sumRec
        (lam (_shape :
          (Sum
            (Eq Nat (finValue (succ n) x) zero)
            (Sigma (p : Nat)
              (Eq Nat (finValue (succ n) x) (succ p)))))
          (Sigma (z : (Fin n))
            (Eq Nat (succ (finValue n z)) (finValue (succ n) x))))
        (lam (xZero : (Eq Nat (finValue (succ n) x) zero))
          (emptyRec
            (Sigma (z : (Fin n))
              (Eq Nat (succ (finValue n z)) (finValue (succ n) x)))
            (notSuccLeZero (finValue (succ n) y)
              (transportData
                (lam (v : Nat) (Le (succ (finValue (succ n) y)) v))
                (finValue (succ n) x) zero xZero above))))
        (lam (xSucc :
          (Sigma (p : Nat) (Eq Nat (finValue (succ n) x) (succ p))))
          (let (z : (Fin n) :=
            (finIntro n (fst xSucc)
              (finSuccPredBound n (finValue (succ n) x)
                (fst xSucc) (snd xSucc) (finBelow (succ n) x))))
            (pair
              (Sigma (z : (Fin n))
                (Eq Nat (succ (finValue n z)) (finValue (succ n) x)))
              z
              (eqSymm Nat (finValue (succ n) x) (succ (fst xSucc))
                (snd xSucc)))))
        (natCases (finValue (succ n) x))))))))

; Project the smaller index from the proof-carrying above branch.
(def finDeleteAbove
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (x : (Fin (succ n)))
    (pi (above : (Lt (finValue (succ n) y) (finValue (succ n) x)))
      (Fin n)))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (above : (Lt (finValue (succ n) y) (finValue (succ n) x)))
      (fst (finDeleteAboveData n y x above)))))))

; The above branch certifies that shifting down and then adding one recovers x.
(def finDeleteAboveValue
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (x : (Fin (succ n)))
    (pi (above : (Lt (finValue (succ n) y) (finValue (succ n) x)))
      (Eq Nat
        (succ (finValue n (finDeleteAbove n y x above)))
        (finValue (succ n) x))))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (above : (Lt (finValue (succ n) y) (finValue (succ n) x)))
      (snd (finDeleteAboveData n y x above)))))))

; The certificate records the order case and the output's value equation.
(def FinDeleteValueCert
  (pi (n : Nat) (pi (y : (Fin (succ n)))
    (pi (x : (Fin (succ n))) (pi (z : (Fin n)) (Type 0)))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (z : (Fin n))
      (Sum
        (Sigma (below : (Lt (finValue (succ n) x) (finValue (succ n) y)))
          (Eq Nat (finValue n z) (finValue (succ n) x)))
        (Sigma (above : (Lt (finValue (succ n) y) (finValue (succ n) x)))
          (Eq Nat (succ (finValue n z)) (finValue (succ n) x)))))))))

(def FinDeletePackage
  (pi (n : Nat) (pi (y : (Fin (succ n)))
    (pi (x : (Fin (succ n))) (Type 0))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (Sigma (z : (Fin n)) (FinDeleteValueCert n y x z))))))

(def finDeleteIndexData
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (x : (Fin (succ n)))
    (pi (different :
      (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))))
      (FinDeletePackage n y x)))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (different :
      (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))))
      (sumRec
        (lam (_comparison :
          (Sum
            (Eq Nat (finValue (succ n) x) (finValue (succ n) y))
            (Sum
              (Lt (finValue (succ n) x) (finValue (succ n) y))
              (Lt (finValue (succ n) y) (finValue (succ n) x)))))
          (FinDeletePackage n y x))
        (lam (same :
          (Eq Nat (finValue (succ n) x) (finValue (succ n) y)))
          (emptyRec (FinDeletePackage n y x) (different same)))
        (lam (strict :
          (Sum
            (Lt (finValue (succ n) x) (finValue (succ n) y))
            (Lt (finValue (succ n) y) (finValue (succ n) x))))
          (sumRec
            (lam (_direction :
              (Sum
                (Lt (finValue (succ n) x) (finValue (succ n) y))
                (Lt (finValue (succ n) y) (finValue (succ n) x))))
              (FinDeletePackage n y x))
            (lam (below :
              (Lt (finValue (succ n) x) (finValue (succ n) y)))
              (let (z : (Fin n) := (finDeleteBelow n y x below))
                (pair (FinDeletePackage n y x) z
                  (inl (FinDeleteValueCert n y x z)
                    (pair
                      (Sigma (below :
                        (Lt (finValue (succ n) x) (finValue (succ n) y)))
                        (Eq Nat (finValue n z) (finValue (succ n) x)))
                      below (finDeleteBelowValue n y x below))))))
            (lam (above :
              (Lt (finValue (succ n) y) (finValue (succ n) x)))
              (let (deleted :
                (Sigma (z : (Fin n))
                  (Eq Nat (succ (finValue n z)) (finValue (succ n) x))) :=
                  (finDeleteAboveData n y x above))
                (pair (FinDeletePackage n y x) (fst deleted)
                  (inr (FinDeleteValueCert n y x (fst deleted))
                    (pair
                      (Sigma (above :
                        (Lt (finValue (succ n) y) (finValue (succ n) x)))
                        (Eq Nat
                          (succ (finValue n (fst deleted)))
                          (finValue (succ n) x)))
                      above (snd deleted))))))
            strict))
        (finValueTrichotomy (succ n) x y)))))))

; The deletion package pairs its output with the proof explaining its value.
(def finDeleteIndex
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (x : (Fin (succ n)))
    (pi (different :
      (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))))
      (Fin n)))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (different :
      (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))))
      (fst (finDeleteIndexData n y x different)))))))

(def finDeleteIndexCertificate
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (x : (Fin (succ n)))
    (pi (different :
      (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))))
      (FinDeleteValueCert n y x
        (finDeleteIndex n y x different))))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (different :
      (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))))
      (snd (finDeleteIndexData n y x different)))))))

; A natural number cannot be at least its own successor.
(def finNoSuccLeSelf
  (pi (n : Nat) (pi (impossible : (Le (succ n) n)) Empty))
  (lam (n : Nat)
    (natRec
      (lam (k : Nat) (pi (impossible : (Le (succ k) k)) Empty))
      (lam (impossible : (Le (succ zero) zero))
        (notSuccLeZero zero impossible))
      (lam (p : Nat)
        (lam (ih : (pi (impossible : (Le (succ p) p)) Empty))
          (lam (impossible : (Le (succ (succ p)) (succ p)))
            (ih (lePred (succ p) p impossible)))))
      n)))

; Every natural number is at most its successor.
(def finLeSelfSucc
  (pi (n : Nat) (Le n (succ n)))
  (lam (n : Nat)
    (pair (Le n (succ n)) (succ zero)
      (succCong (add n zero) n (addZeroRight n)))))

; Strict inequalities in both directions force an impossible self-successor bound.
(def finLtNoCycle
  (pi (a : Nat) (pi (b : Nat)
    (pi (ab : (Lt a b)) (pi (ba : (Lt b a)) Empty))))
  (lam (a : Nat) (lam (b : Nat)
    (lam (ab : (Lt a b)) (lam (ba : (Lt b a))
      (finNoSuccLeSelf a
        (leTrans (succ a) (succ b) a
          (leTrans (succ a) b (succ b) ab (finLeSelfSucc b))
          ba)))))))

; A strict inequality rules out equality of its endpoints.
(def finLtNe
  (pi (a : Nat) (pi (b : Nat)
    (pi (ab : (Lt a b)) (pi (same : (Eq Nat a b)) Empty))))
  (lam (a : Nat) (lam (b : Nat)
    (lam (ab : (Lt a b)) (lam (same : (Eq Nat a b))
      (finNoSuccLeSelf a
        (transportData (lam (v : Nat) (Le (succ a) v))
          b a (eqSymm Nat a b same) ab)))))))

; Opposite-side values cannot agree after decrementing the upper side.
(def finDeleteNoCrossValues
  (pi (low : Nat) (pi (middle : Nat) (pi (high : Nat)
    (pi (lowOut : Nat) (pi (highOut : Nat)
      (pi (lowBelow : (Lt low middle))
        (pi (highAbove : (Lt middle high))
          (pi (lowValue : (Eq Nat lowOut low))
            (pi (highValue : (Eq Nat (succ highOut) high))
              (pi (sameOutput : (Eq Nat lowOut highOut)) Empty))))))))))
  (lam (low : Nat) (lam (middle : Nat) (lam (high : Nat)
    (lam (lowOut : Nat) (lam (highOut : Nat)
      (lam (lowBelow : (Lt low middle))
        (lam (highAbove : (Lt middle high))
          (lam (lowValue : (Eq Nat lowOut low))
            (lam (highValue : (Eq Nat (succ highOut) high))
              (lam (sameOutput : (Eq Nat lowOut highOut))
                (finNoSuccLeSelf low
                  (leTrans (succ low) middle low lowBelow
                    (lePred middle low
                      (transportData
                        (lam (endpoint : Nat) (Le (succ middle) endpoint))
                        high (succ low)
                        (eqTrans Nat high (succ highOut) (succ low)
                          (eqSymm Nat (succ highOut) high highValue)
                          (succCong highOut low
                            (eqTrans Nat highOut lowOut low
                              (eqSymm Nat lowOut highOut sameOutput)
                              lowValue)))
                        highAbove)))))))))))))))

; On the before branch, equal deletion results imply equal original values.
(def finDeleteBelowInjective
  (pi (n : Nat) (pi (y : (Fin (succ n)))
    (pi (x1 : (Fin (succ n))) (pi (x2 : (Fin (succ n)))
      (pi (below1 :
        (Lt (finValue (succ n) x1) (finValue (succ n) y)))
        (pi (below2 :
          (Lt (finValue (succ n) x2) (finValue (succ n) y)))
          (pi (same :
            (Eq Nat
              (finValue n (finDeleteBelow n y x1 below1))
              (finValue n (finDeleteBelow n y x2 below2))))
            (Eq Nat (finValue (succ n) x1) (finValue (succ n) x2)))))))))
  (lam (n : Nat) (lam (y : (Fin (succ n)))
    (lam (x1 : (Fin (succ n))) (lam (x2 : (Fin (succ n)))
      (lam (below1 :
        (Lt (finValue (succ n) x1) (finValue (succ n) y)))
        (lam (below2 :
          (Lt (finValue (succ n) x2) (finValue (succ n) y)))
          (lam (same :
            (Eq Nat
              (finValue n (finDeleteBelow n y x1 below1))
              (finValue n (finDeleteBelow n y x2 below2))))
            (eqTrans Nat
              (finValue (succ n) x1)
              (finValue n (finDeleteBelow n y x1 below1))
              (finValue (succ n) x2)
              (eqSymm Nat
                (finValue n (finDeleteBelow n y x1 below1))
                (finValue (succ n) x1)
                (finDeleteBelowValue n y x1 below1))
              (eqTrans Nat
                (finValue n (finDeleteBelow n y x1 below1))
                (finValue n (finDeleteBelow n y x2 below2))
                (finValue (succ n) x2)
                same
                (finDeleteBelowValue n y x2 below2)))))))))))

; On the after branch, equal deletion results imply equal original values.
(def finDeleteAboveInjective
  (pi (n : Nat) (pi (y : (Fin (succ n)))
    (pi (x1 : (Fin (succ n))) (pi (x2 : (Fin (succ n)))
      (pi (above1 :
        (Lt (finValue (succ n) y) (finValue (succ n) x1)))
        (pi (above2 :
          (Lt (finValue (succ n) y) (finValue (succ n) x2)))
          (pi (same :
            (Eq Nat
              (finValue n (finDeleteAbove n y x1 above1))
              (finValue n (finDeleteAbove n y x2 above2))))
            (Eq Nat (finValue (succ n) x1) (finValue (succ n) x2)))))))))
  (lam (n : Nat) (lam (y : (Fin (succ n)))
    (lam (x1 : (Fin (succ n))) (lam (x2 : (Fin (succ n)))
      (lam (above1 :
        (Lt (finValue (succ n) y) (finValue (succ n) x1)))
        (lam (above2 :
          (Lt (finValue (succ n) y) (finValue (succ n) x2)))
          (lam (same :
            (Eq Nat
              (finValue n (finDeleteAbove n y x1 above1))
              (finValue n (finDeleteAbove n y x2 above2))))
            (eqTrans Nat
              (finValue (succ n) x1)
              (succ (finValue n (finDeleteAbove n y x1 above1)))
              (finValue (succ n) x2)
              (eqSymm Nat
                (succ (finValue n (finDeleteAbove n y x1 above1)))
                (finValue (succ n) x1)
                (finDeleteAboveValue n y x1 above1))
              (eqTrans Nat
                (succ (finValue n (finDeleteAbove n y x1 above1)))
                (succ (finValue n (finDeleteAbove n y x2 above2)))
                (finValue (succ n) x2)
                (succCong
                  (finValue n (finDeleteAbove n y x1 above1))
                  (finValue n (finDeleteAbove n y x2 above2))
                  same)
                (finDeleteAboveValue n y x2 above2)))))))))))

; Two deletion certificates plus equal outputs determine equal input values.
(def finDeleteCertsInjective
  (pi (n : Nat) (pi (y : (Fin (succ n)))
    (pi (x1 : (Fin (succ n))) (pi (x2 : (Fin (succ n)))
      (pi (out1 : (Fin n)) (pi (out2 : (Fin n))
        (pi (cert1 : (FinDeleteValueCert n y x1 out1))
          (pi (cert2 : (FinDeleteValueCert n y x2 out2))
            (pi (same : (Eq Nat (finValue n out1) (finValue n out2)))
              (Eq Nat (finValue (succ n) x1) (finValue (succ n) x2)))))))))))
  (lam (n : Nat) (lam (y : (Fin (succ n)))
    (lam (x1 : (Fin (succ n))) (lam (x2 : (Fin (succ n)))
      (lam (out1 : (Fin n)) (lam (out2 : (Fin n))
        (lam (cert1 : (FinDeleteValueCert n y x1 out1))
          (lam (cert2 : (FinDeleteValueCert n y x2 out2))
            (lam (same :
              (Eq Nat (finValue n out1) (finValue n out2)))
              (sumRec
                (lam (_cert1 : (FinDeleteValueCert n y x1 out1))
                  (Eq Nat (finValue (succ n) x1) (finValue (succ n) x2)))
                (lam (before1 :
                  (Sigma (below :
                    (Lt (finValue (succ n) x1) (finValue (succ n) y)))
                    (Eq Nat (finValue n out1) (finValue (succ n) x1))))
                  (sumRec
                    (lam (_cert2 : (FinDeleteValueCert n y x2 out2))
                      (Eq Nat (finValue (succ n) x1) (finValue (succ n) x2)))
                    (lam (before2 :
                      (Sigma (below :
                        (Lt (finValue (succ n) x2) (finValue (succ n) y)))
                        (Eq Nat (finValue n out2) (finValue (succ n) x2))))
                      (eqTrans Nat
                        (finValue (succ n) x1)
                        (finValue n out1)
                        (finValue (succ n) x2)
                        (eqSymm Nat (finValue n out1)
                          (finValue (succ n) x1) (snd before1))
                        (eqTrans Nat
                          (finValue n out1) (finValue n out2)
                          (finValue (succ n) x2)
                          same (snd before2))))
                    (lam (after2 :
                      (Sigma (above :
                        (Lt (finValue (succ n) y) (finValue (succ n) x2)))
                        (Eq Nat (succ (finValue n out2))
                          (finValue (succ n) x2))))
                      (emptyRec
                        (Eq Nat (finValue (succ n) x1)
                          (finValue (succ n) x2))
                        (finDeleteNoCrossValues
                          (finValue (succ n) x1)
                          (finValue (succ n) y)
                          (finValue (succ n) x2)
                          (finValue n out1) (finValue n out2)
                          (fst before1) (fst after2)
                          (snd before1) (snd after2) same)))
                    cert2))
                (lam (after1 :
                  (Sigma (above :
                    (Lt (finValue (succ n) y) (finValue (succ n) x1)))
                    (Eq Nat (succ (finValue n out1))
                      (finValue (succ n) x1))))
                  (sumRec
                    (lam (_cert2 : (FinDeleteValueCert n y x2 out2))
                      (Eq Nat (finValue (succ n) x1) (finValue (succ n) x2)))
                    (lam (before2 :
                      (Sigma (below :
                        (Lt (finValue (succ n) x2) (finValue (succ n) y)))
                        (Eq Nat (finValue n out2) (finValue (succ n) x2))))
                      (emptyRec
                        (Eq Nat (finValue (succ n) x1)
                          (finValue (succ n) x2))
                        (finDeleteNoCrossValues
                          (finValue (succ n) x2)
                          (finValue (succ n) y)
                          (finValue (succ n) x1)
                          (finValue n out2) (finValue n out1)
                          (fst before2) (fst after1)
                          (snd before2) (snd after1)
                          (eqSymm Nat (finValue n out1)
                            (finValue n out2) same))))
                    (lam (after2 :
                      (Sigma (above :
                        (Lt (finValue (succ n) y) (finValue (succ n) x2)))
                        (Eq Nat (succ (finValue n out2))
                          (finValue (succ n) x2))))
                      (eqTrans Nat
                        (finValue (succ n) x1)
                        (succ (finValue n out1))
                        (finValue (succ n) x2)
                        (eqSymm Nat (succ (finValue n out1))
                          (finValue (succ n) x1) (snd after1))
                        (eqTrans Nat
                          (succ (finValue n out1))
                          (succ (finValue n out2))
                          (finValue (succ n) x2)
                          (succCong (finValue n out1)
                            (finValue n out2) same)
                          (snd after2))))
                    cert2))
                cert1)))))))))))

(def finDeleteIndexInjective
  (pi (n : Nat) (pi (y : (Fin (succ n)))
    (pi (x1 : (Fin (succ n))) (pi (x2 : (Fin (succ n)))
      (pi (different1 :
        (Not (Eq Nat (finValue (succ n) x1) (finValue (succ n) y))))
        (pi (different2 :
          (Not (Eq Nat (finValue (succ n) x2) (finValue (succ n) y))))
          (pi (same :
            (Eq Nat
              (finValue n (finDeleteIndex n y x1 different1))
              (finValue n (finDeleteIndex n y x2 different2))))
            (Eq Nat (finValue (succ n) x1) (finValue (succ n) x2)))))))))
  (lam (n : Nat) (lam (y : (Fin (succ n)))
    (lam (x1 : (Fin (succ n))) (lam (x2 : (Fin (succ n)))
      (lam (different1 :
        (Not (Eq Nat (finValue (succ n) x1) (finValue (succ n) y))))
        (lam (different2 :
          (Not (Eq Nat (finValue (succ n) x2) (finValue (succ n) y))))
          (lam (same :
            (Eq Nat
              (finValue n (finDeleteIndex n y x1 different1))
              (finValue n (finDeleteIndex n y x2 different2))))
            (finDeleteCertsInjective n y x1 x2
              (finDeleteIndex n y x1 different1)
              (finDeleteIndex n y x2 different2)
              (finDeleteIndexCertificate n y x1 different1)
              (finDeleteIndexCertificate n y x2 different2)
              same)))))))))

; Expose the before/after case selected by arbitrary-index deletion.
(def finDeleteIndexOrder
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (x : (Fin (succ n)))
    (pi (different :
      (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))))
      (Sum
        (Lt (finValue (succ n) x) (finValue (succ n) y))
        (Lt (finValue (succ n) y) (finValue (succ n) x)))))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (x : (Fin (succ n)))
    (lam (different :
      (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))))
      (sumRec
        (lam (_comparison :
          (Sum
            (Eq Nat (finValue (succ n) x) (finValue (succ n) y))
            (Sum
              (Lt (finValue (succ n) x) (finValue (succ n) y))
              (Lt (finValue (succ n) y) (finValue (succ n) x)))))
          (Sum
            (Lt (finValue (succ n) x) (finValue (succ n) y))
            (Lt (finValue (succ n) y) (finValue (succ n) x))))
        (lam (same :
          (Eq Nat (finValue (succ n) x) (finValue (succ n) y)))
          (emptyRec
            (Sum
              (Lt (finValue (succ n) x) (finValue (succ n) y))
              (Lt (finValue (succ n) y) (finValue (succ n) x)))
            (different same)))
        (lam (strict :
          (Sum
            (Lt (finValue (succ n) x) (finValue (succ n) y))
            (Lt (finValue (succ n) y) (finValue (succ n) x))))
          strict)
        (finValueTrichotomy (succ n) x y)))))))

; A preimage carries its proof of avoiding y and the value equation.
(def FinDeletePreimage
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (z : (Fin n)) (Type 0))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (z : (Fin n))
    (Sigma (x : (Fin (succ n)))
      (Sigma (different :
        (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))))
        (Eq Nat
          (finValue n (finDeleteIndex n y x different))
          (finValue n z))))))))

; Raise an index by one while keeping it inside Fin (n+1).
(def finDeleteRaise
  (pi (n : Nat) (pi (z : (Fin n)) (Fin (succ n))))
  (lam (n : Nat) (lam (z : (Fin n))
    (finIntro (succ n) (succ (finValue n z))
      (leSucc (succ (finValue n z)) n (finBelow n z))))))

(def finDeleteRaiseValue
  (pi (n : Nat) (pi (z : (Fin n))
    (Eq Nat (finValue (succ n) (finDeleteRaise n z))
      (succ (finValue n z)))))
  (lam (n : Nat) (lam (z : (Fin n))
    (refl Nat (succ (finValue n z))))))

; If z is below y, z itself is a preimage after deleting y.
(def finDeletePreimageBelow
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (z : (Fin n))
    (pi (below : (Lt (finValue n z) (finValue (succ n) y)))
      (FinDeletePreimage n y z)))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (z : (Fin n))
    (lam (below : (Lt (finValue n z) (finValue (succ n) y)))
      (let (x : (Fin (succ n)) := (finWeaken n z))
        (let (different :
          (Not (Eq Nat (finValue (succ n) x) (finValue (succ n) y))) :=
            (lam (same :
              (Eq Nat (finValue (succ n) x) (finValue (succ n) y)))
              (finLtNe (finValue n z) (finValue (succ n) y) below
                (eqTrans Nat
                  (finValue n z) (finValue (succ n) x)
                  (finValue (succ n) y)
                  (eqSymm Nat (finValue (succ n) x) (finValue n z)
                    (finWeakenValue n z))
                  same))))
          (pair (FinDeletePreimage n y z) x
            (pair
              (Sigma (different :
                (Not (Eq Nat
                  (finValue (succ n) x) (finValue (succ n) y))))
                (Eq Nat
                  (finValue n (finDeleteIndex n y x different))
                  (finValue n z)))
              different
              (sumRec
                (lam (_cert :
                  (FinDeleteValueCert n y x
                    (finDeleteIndex n y x different)))
                  (Eq Nat
                    (finValue n (finDeleteIndex n y x different))
                    (finValue n z)))
                (lam (before :
                  (Sigma (order :
                    (Lt (finValue (succ n) x) (finValue (succ n) y)))
                    (Eq Nat
                      (finValue n (finDeleteIndex n y x different))
                      (finValue (succ n) x))))
                  (eqTrans Nat
                    (finValue n (finDeleteIndex n y x different))
                    (finValue (succ n) x)
                    (finValue n z)
                    (snd before) (finWeakenValue n z)))
                (lam (after :
                  (Sigma (order :
                    (Lt (finValue (succ n) y) (finValue (succ n) x)))
                    (Eq Nat
                      (succ (finValue n (finDeleteIndex n y x different)))
                      (finValue (succ n) x))))
                  (emptyRec
                    (Eq Nat
                      (finValue n (finDeleteIndex n y x different))
                      (finValue n z))
                    (finLtNoCycle
                      (finValue n z) (finValue (succ n) y) below
                      (transportData
                        (lam (v : Nat)
                          (Lt (finValue (succ n) y) v))
                        (finValue (succ n) x) (finValue n z)
                        (finWeakenValue n z) (fst after)))))
                (finDeleteIndexCertificate n y x different)))))))))))

; If y is below the raised value, raising z gives a preimage.
(def finDeletePreimageAbove
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (z : (Fin n))
    (pi (above : (Lt (finValue (succ n) y) (succ (finValue n z))))
      (pi (different :
        (Not (Eq Nat (succ (finValue n z)) (finValue (succ n) y))))
        (FinDeletePreimage n y z))))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (z : (Fin n))
    (lam (above : (Lt (finValue (succ n) y) (succ (finValue n z))))
      (lam (different :
        (Not (Eq Nat (succ (finValue n z)) (finValue (succ n) y))))
        (let (x : (Fin (succ n)) := (finDeleteRaise n z))
          (pair (FinDeletePreimage n y z) x
            (pair
              (Sigma (different :
                (Not (Eq Nat
                  (finValue (succ n) x) (finValue (succ n) y))))
                (Eq Nat
                  (finValue n (finDeleteIndex n y x different))
                  (finValue n z)))
              different
              (sumRec
                (lam (_cert :
                  (FinDeleteValueCert n y x
                    (finDeleteIndex n y x different)))
                  (Eq Nat
                    (finValue n (finDeleteIndex n y x different))
                    (finValue n z)))
                (lam (before :
                  (Sigma (order :
                    (Lt (finValue (succ n) x) (finValue (succ n) y)))
                    (Eq Nat
                      (finValue n (finDeleteIndex n y x different))
                      (finValue (succ n) x))))
                  (emptyRec
                    (Eq Nat
                      (finValue n (finDeleteIndex n y x different))
                      (finValue n z))
                    (finLtNoCycle
                      (succ (finValue n z)) (finValue (succ n) y)
                      (transportData
                        (lam (v : Nat)
                          (Lt v (finValue (succ n) y)))
                        (finValue (succ n) x) (succ (finValue n z))
                        (finDeleteRaiseValue n z) (fst before))
                      above)))
                (lam (after :
                  (Sigma (order :
                    (Lt (finValue (succ n) y) (finValue (succ n) x)))
                    (Eq Nat
                      (succ (finValue n (finDeleteIndex n y x different)))
                      (finValue (succ n) x))))
                  (succInjective
                    (finValue n (finDeleteIndex n y x different))
                    (finValue n z) (snd after)))
                (finDeleteIndexCertificate n y x different)))))))))))

; When z equals y, the next value above it is a preimage.
(def finDeletePreimageEqual
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (z : (Fin n))
    (pi (same :
      (Eq Nat (finValue n z) (finValue (succ n) y)))
      (FinDeletePreimage n y z)))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (z : (Fin n))
    (lam (same :
      (Eq Nat (finValue n z) (finValue (succ n) y)))
      (finDeletePreimageAbove n y z
        (transportData
          (lam (v : Nat) (Lt v (succ (finValue n z))))
          (finValue n z) (finValue (succ n) y) same
          (leRefl (succ (finValue n z))))
        (lam (sameRaised :
          (Eq Nat (succ (finValue n z)) (finValue (succ n) y)))
          (finNoSuccLeSelf (finValue n z)
            (transportData
              (lam (v : Nat) (Le (succ (finValue n z)) v))
              (succ (finValue n z)) (finValue n z)
              (eqTrans Nat
                (succ (finValue n z))
                (finValue (succ n) y)
                (finValue n z)
                (eqTrans Nat
                  (succ (finValue n z))
                  (finValue (succ n) (finDeleteRaise n z))
                  (finValue (succ n) y)
                  (eqSymm Nat
                    (finValue (succ n) (finDeleteRaise n z))
                    (succ (finValue n z)) (finDeleteRaiseValue n z))
                  sameRaised)
                (eqSymm Nat
                  (finValue n z)
                  (finValue (succ n) y) same))
              (leRefl (succ (finValue n z))))))))))))

; When y is below z, a value one greater than z is a preimage.
(def finDeletePreimageStrictAbove
  (pi (n : Nat) (pi (y : (Fin (succ n))) (pi (z : (Fin n))
    (pi (above : (Lt (finValue (succ n) y) (finValue n z)))
      (FinDeletePreimage n y z)))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (z : (Fin n))
    (lam (above : (Lt (finValue (succ n) y) (finValue n z)))
      (finDeletePreimageAbove n y z
        (leTrans
          (succ (finValue (succ n) y))
          (finValue n z) (succ (finValue n z))
          above (finLeSelfSucc (finValue n z)))
        (lam (sameRaised :
          (Eq Nat (succ (finValue n z)) (finValue (succ n) y)))
          (finLtNe
            (finValue (succ n) y) (succ (finValue n z))
            (leTrans
              (succ (finValue (succ n) y))
              (finValue n z) (succ (finValue n z))
              above (finLeSelfSucc (finValue n z)))
            (eqSymm Nat
              (succ (finValue n z))
              (finValue (succ n) y) sameRaised)))))))))

; Every value below n is reached after deleting any selected index.
(def finDeleteIndexSurjective
  (pi (n : Nat) (pi (y : (Fin (succ n)))
    (pi (z : (Fin n)) (FinDeletePreimage n y z))))
  (lam (n : Nat) (lam (y : (Fin (succ n))) (lam (z : (Fin n))
    (sumRec
      (lam (_comparison :
        (Sum
          (Eq Nat (finValue n z) (finValue (succ n) y))
          (Sum
            (Lt (finValue n z) (finValue (succ n) y))
            (Lt (finValue (succ n) y) (finValue n z)))))
        (FinDeletePreimage n y z))
      (lam (same :
        (Eq Nat (finValue n z) (finValue (succ n) y)))
        (finDeletePreimageEqual n y z same))
      (lam (strict :
        (Sum
          (Lt (finValue n z) (finValue (succ n) y))
          (Lt (finValue (succ n) y) (finValue n z))))
        (sumRec
          (lam (_order :
            (Sum
              (Lt (finValue n z) (finValue (succ n) y))
              (Lt (finValue (succ n) y) (finValue n z))))
            (FinDeletePreimage n y z))
          (lam (below :
            (Lt (finValue n z) (finValue (succ n) y)))
            (finDeletePreimageBelow n y z below))
          (lam (above :
            (Lt (finValue (succ n) y) (finValue n z)))
            (finDeletePreimageStrictAbove n y z above))
          strict))
      (finValueTrichotomy (succ n) (finWeaken n z) y))))))

; Extend a property over all indices below n by checking its value at n.
(def finSuccAll
  (pi (n : Nat)
    (pi (P : (pi (k : Nat) Prop))
      (pi (old : (pi (i : (Fin n)) (P (finValue n i))))
        (pi (last : (P n))
          (pi (i : (Fin (succ n))) (P (finValue (succ n) i)))))))
  (lam (n : Nat)
    (lam (P : (pi (k : Nat) Prop))
      (lam (old : (pi (i : (Fin n)) (P (finValue n i))))
        (lam (last : (P n))
          (lam (i : (Fin (succ n)))
            (sumRec
              (lam (_case :
                (Sum
                  (Sigma (j : (Fin n))
                    (Eq Nat (finValue n j) (finValue (succ n) i)))
                  (Eq Nat (finValue (succ n) i) n)))
                (P (finValue (succ n) i)))
              (lam (prior :
                (Sigma (j : (Fin n))
                  (Eq Nat (finValue n j) (finValue (succ n) i))))
                (transport P (finValue n (fst prior))
                  (finValue (succ n) i) (snd prior) (old (fst prior))))
              (lam (atLast : (Eq Nat (finValue (succ n) i) n))
                (transport P n (finValue (succ n) i)
                  (eqSymm Nat (finValue (succ n) i) n atLast) last))
              (finSuccSplit n i))))))))
