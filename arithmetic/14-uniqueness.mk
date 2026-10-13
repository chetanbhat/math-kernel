; Unique prime multiplicities, hence uniqueness up to reordering. No axioms.

; Removing p from one prime entry leaves either one or a different prime; p divides neither.
(def residualFactorNotDivisible
  (pi (p : Nat)
    (pi (a : Nat)
      (pi (hp : (Prime p))
        (pi (ha : (Prime a)) (pi (_proof : (Divides p (ChooseEq a p 1 a))) Empty)))))
  (lam (p : Nat)
    (lam (a : Nat)
      (lam (hp : (Prime p))
        (lam (ha : (Prime a))
          (sumRec
            (lam (_case : (Sum (Eq Nat a p) (pi (_proof : (Eq Nat a p)) Empty)))
              (pi (_proof : (Divides p (ChooseEq a p 1 a))) Empty))
            (lam (ap : (Eq Nat a p))
              (lam (div : (Divides p (ChooseEq a p 1 a)))
                (primeNotDividesOne
                  p
                  hp
                  (transportData
                    (lam (w : Nat) (Divides p w))
                    (ChooseEq a p 1 a)
                    1
                    (chooseEqual a p 1 a ap)
                    div))))
            (lam (ap_ne : (pi (_proof : (Eq Nat a p)) Empty))
              (lam (div : (Divides p (ChooseEq a p 1 a)))
                (differentPrimesNotDivides
                  p
                  a
                  hp
                  ha
                  ap_ne
                  (transportData
                    (lam (w : Nat) (Divides p w))
                    (ChooseEq a p 1 a)
                    a
                    (chooseUnequal a p 1 a ap_ne)
                    div))))
            (eqDec a p)))))))

; Every prefix of a prime sequence is a prime sequence.
(def allPrimePrefix
  (pi (m : Nat)
    (pi (n : Nat)
      (pi (f : Sequence) (pi (bound : (Le m n)) (pi (all : (AllPrime n f)) (AllPrime m f))))))
  (lam (m : Nat)
    (lam (n : Nat)
      (lam (f : Sequence)
        (lam (bound : (Le m n))
          (lam (all : (AllPrime n f))
            (lam (i : Nat) (lam (im : (Lt i m)) (all i (ltLeTrans i m n im bound))))))))))

; Euclid's lemma proves p never divides the product left after removing all copies of p.
(def residualNotDivisible
  (pi (len : Nat)
    (pi (f : Sequence)
      (pi (p : Nat)
        (pi (hp : (Prime p))
          (pi (all : (AllPrime len f)) (pi (_proof : (Divides p (Residual len f p))) Empty))))))
  (lam (len : Nat)
    (lam (f : Sequence)
      (lam (p : Nat)
        (lam (hp : (Prime p))
          (natRec
            (lam (v : Nat)
              (pi (all : (AllPrime v f)) (pi (_proof : (Divides p (Residual v f p))) Empty)))
            (lam (all : (AllPrime zero f)) (primeNotDividesOne p hp))
            (lam (i : Nat)
              (lam
                (ih
                  :
                  (pi (all : (AllPrime i f)) (pi (_proof : (Divides p (Residual i f p))) Empty)))
                (lam (all : (AllPrime (succ i) f))
                  (lam (div : (Divides p (mul (Residual i f p) (ChooseEq (f i) p 1 (f i)))))
                    (sumRec
                      (lam
                        (_case
                          :
                          (Sum
                            (Divides p (Residual i f p))
                            (Divides p (ChooseEq (f i) p 1 (f i)))))
                        Empty)
                      (lam (pR : (Divides p (Residual i f p)))
                        (ih
                          (allPrimePrefix i (succ i) f (ltToLe i (succ i) (ltSuccSelf i)) all)
                          pR))
                      (lam (pF : (Divides p (ChooseEq (f i) p 1 (f i))))
                        (residualFactorNotDivisible p (f i) hp (all i (ltSuccSelf i)) pF))
                      (euclidLemma p (Residual i f p) (ChooseEq (f i) p 1 (f i)) hp div))))))
            len))))))

; If p^c*r=p^d*s and p divides neither residual, then c=d; induct and cancel p.
(def primePowerCancel
  (pi (p : Nat)
    (pi (hp : (Prime p))
      (pi (c : Nat)
        (pi (d : Nat)
          (pi (r : Nat)
            (pi (s : Nat)
              (pi (hr : (pi (_proof : (Divides p r)) Empty))
                (pi (hs : (pi (_proof : (Divides p s)) Empty))
                  (pi (e : (Eq Nat (mul (Pow p c) r) (mul (Pow p d) s))) (Eq Nat c d))))))))))
  (lam (p : Nat)
    (lam (hp : (Prime p))
      (lam (c : Nat)
        (natRec
          (lam (v : Nat)
            (pi (d : Nat)
              (pi (r : Nat)
                (pi (s : Nat)
                  (pi (hr : (pi (_proof : (Divides p r)) Empty))
                    (pi (hs : (pi (_proof : (Divides p s)) Empty))
                      (pi (e : (Eq Nat (mul (Pow p v) r) (mul (Pow p d) s))) (Eq Nat v d))))))))
          (lam (d : Nat)
            (natRec
              (lam (w : Nat)
                (pi (r : Nat)
                  (pi (s : Nat)
                    (pi (hr : (pi (_proof : (Divides p r)) Empty))
                      (pi (hs : (pi (_proof : (Divides p s)) Empty))
                        (pi (e : (Eq Nat (mul (Pow p zero) r) (mul (Pow p w) s)))
                          (Eq Nat zero w)))))))
              (lam (r : Nat)
                (lam (s : Nat)
                  (lam (hr : (pi (_proof : (Divides p r)) Empty))
                    (lam (hs : (pi (_proof : (Divides p s)) Empty))
                      (lam (e : (Eq Nat (mul (Pow p zero) r) (mul (Pow p zero) s)))
                        (refl Nat zero))))))
              (lam (j : Nat)
                (lam
                  (ih
                    :
                    (pi (r : Nat)
                      (pi (s : Nat)
                        (pi (hr : (pi (_proof : (Divides p r)) Empty))
                          (pi (hs : (pi (_proof : (Divides p s)) Empty))
                            (pi (e : (Eq Nat (mul (Pow p zero) r) (mul (Pow p j) s)))
                              (Eq Nat zero j)))))))
                  (lam (r : Nat)
                    (lam (s : Nat)
                      (lam (hr : (pi (_proof : (Divides p r)) Empty))
                        (lam (hs : (pi (_proof : (Divides p s)) Empty))
                          (lam (e : (Eq Nat (mul (Pow p zero) r) (mul (Pow p (succ j)) s)))
                            (emptyRec
                              (Eq Nat zero (succ j))
                              (hr
                                (transportData
                                  (lam (w : Nat) (Divides p w))
                                  (mul (Pow p (succ j)) s)
                                  r
                                  (eqTrans
                                    Nat
                                    (mul (Pow p (succ j)) s)
                                    (mul 1 r)
                                    r
                                    (eqSymm Nat (mul 1 r) (mul (Pow p (succ j)) s) e)
                                    (mulOneLeft r))
                                  (dividesMul
                                    p
                                    (mul p (Pow p j))
                                    s
                                    (dividesMul p p (Pow p j) (dividesRefl p)))))))))))))
              d))
          (lam (ci : Nat)
            (lam
              (ih
                :
                (pi (d : Nat)
                  (pi (r : Nat)
                    (pi (s : Nat)
                      (pi (hr : (pi (_proof : (Divides p r)) Empty))
                        (pi (hs : (pi (_proof : (Divides p s)) Empty))
                          (pi (e : (Eq Nat (mul (Pow p ci) r) (mul (Pow p d) s))) (Eq Nat ci d))))))))
              (lam (d : Nat)
                (natRec
                  (lam (w : Nat)
                    (pi (r : Nat)
                      (pi (s : Nat)
                        (pi (hr : (pi (_proof : (Divides p r)) Empty))
                          (pi (hs : (pi (_proof : (Divides p s)) Empty))
                            (pi (e : (Eq Nat (mul (Pow p (succ ci)) r) (mul (Pow p w) s)))
                              (Eq Nat (succ ci) w)))))))
                  (lam (r : Nat)
                    (lam (s : Nat)
                      (lam (hr : (pi (_proof : (Divides p r)) Empty))
                        (lam (hs : (pi (_proof : (Divides p s)) Empty))
                          (lam (e : (Eq Nat (mul (Pow p (succ ci)) r) (mul (Pow p zero) s)))
                            (emptyRec
                              (Eq Nat (succ ci) zero)
                              (hs
                                (transportData
                                  (lam (w : Nat) (Divides p w))
                                  (mul (Pow p (succ ci)) r)
                                  s
                                  (eqTrans
                                    Nat
                                    (mul (Pow p (succ ci)) r)
                                    (mul 1 s)
                                    s
                                    e
                                    (mulOneLeft s))
                                  (dividesMul
                                    p
                                    (mul p (Pow p ci))
                                    r
                                    (dividesMul p p (Pow p ci) (dividesRefl p)))))))))))
                  (lam (j : Nat)
                    (lam
                      (unused
                        :
                        (pi (r : Nat)
                          (pi (s : Nat)
                            (pi (hr : (pi (_proof : (Divides p r)) Empty))
                              (pi (hs : (pi (_proof : (Divides p s)) Empty))
                                (pi (e : (Eq Nat (mul (Pow p (succ ci)) r) (mul (Pow p j) s)))
                                  (Eq Nat (succ ci) j)))))))
                      (lam (r : Nat)
                        (lam (s : Nat)
                          (lam (hr : (pi (_proof : (Divides p r)) Empty))
                            (lam (hs : (pi (_proof : (Divides p s)) Empty))
                              (lam
                                (e
                                  :
                                  (Eq Nat (mul (Pow p (succ ci)) r) (mul (Pow p (succ j)) s)))
                                (succCong
                                  ci
                                  j
                                  (ih
                                    j
                                    r
                                    s
                                    hr
                                    hs
                                    (mulCancel
                                      (mul (Pow p ci) r)
                                      (mul (Pow p j) s)
                                      p
                                      (primePositive p hp)
                                      (eqTrans
                                        Nat
                                        (mul p (mul (Pow p ci) r))
                                        (mul (mul p (Pow p ci)) r)
                                        (mul p (mul (Pow p j) s))
                                        (eqSymm
                                          Nat
                                          (mul (mul p (Pow p ci)) r)
                                          (mul p (mul (Pow p ci) r))
                                          (mulAssoc p (Pow p ci) r))
                                        (eqTrans
                                          Nat
                                          (mul (mul p (Pow p ci)) r)
                                          (mul (mul p (Pow p j)) s)
                                          (mul p (mul (Pow p j) s))
                                          e
                                          (mulAssoc p (Pow p j) s)))))))))))))
                  d))))
          c)))))

; Any two finite prime products with the same value contain every prime equally often.
(def primeMultiplicityUnique
  (pi (L : Nat)
    (pi (F : Sequence)
      (pi (M : Nat)
        (pi (G : Sequence)
          (pi (allF : (AllPrime L F))
            (pi (allG : (AllPrime M G))
              (pi (e : (Eq Nat (Prod L F) (Prod M G)))
                (pi (p : Nat) (pi (hp : (Prime p)) (Eq Nat (Count L F p) (Count M G p)))))))))))
  (lam (L : Nat)
    (lam (F : Sequence)
      (lam (M : Nat)
        (lam (G : Sequence)
          (lam (allF : (AllPrime L F))
            (lam (allG : (AllPrime M G))
              (lam (e : (Eq Nat (Prod L F) (Prod M G)))
                (lam (p : Nat)
                  (lam (hp : (Prime p))
                    (primePowerCancel
                      p
                      hp
                      (Count L F p)
                      (Count M G p)
                      (Residual L F p)
                      (Residual M G p)
                      (residualNotDivisible L F p hp allF)
                      (residualNotDivisible M G p hp allG)
                      (eqTrans
                        Nat
                        (mul (Pow p (Count L F p)) (Residual L F p))
                        (Prod L F)
                        (mul (Pow p (Count M G p)) (Residual M G p))
                        (eqSymm
                          Nat
                          (Prod L F)
                          (mul (Pow p (Count L F p)) (Residual L F p))
                          (productMultiplicity L F p))
                        (eqTrans
                          Nat
                          (Prod L F)
                          (Prod M G)
                          (mul (Pow p (Count M G p)) (Residual M G p))
                          e
                          (productMultiplicity M G p))))))))))))))

