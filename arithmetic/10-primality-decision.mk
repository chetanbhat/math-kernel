; Constructive primality decision and proper-factor witnesses. No axioms.

; A non-strict comparison of unequal naturals is strict.
(def leNeLt
  (pi (a : Nat)
    (pi (b : Nat) (pi (h : (Le a b)) (pi (ne : (pi (_proof : (Eq Nat a b)) Empty)) (Lt a b)))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (h : (Le a b))
        (lam (ne : (pi (_proof : (Eq Nat a b)) Empty))
          (sumRec
            (lam
              (_case : (Sum (Eq Nat (fst h) zero) (Sigma (w : Nat) (Eq Nat (fst h) (succ w)))))
              (Lt a b))
            (lam (d0 : (Eq Nat (fst h) zero))
              (emptyRec
                (Lt a b)
                (ne
                  (eqTrans
                    Nat
                    a
                    (add a (fst h))
                    b
                    (eqSymm Nat (add a (fst h)) a (addCongRight (fst h) zero a d0))
                    (snd h)))))
            (lam (ds : (Sigma (w : Nat) (Eq Nat (fst h) (succ w))))
              (pair
                (Lt a b)
                (fst ds)
                (eqTrans
                  Nat
                  (add (succ a) (fst ds))
                  (add a (fst h))
                  b
                  (eqTrans
                    Nat
                    (add (succ a) (fst ds))
                    (add a (succ (fst ds)))
                    (add a (fst h))
                    (eqTrans
                      Nat
                      (add (succ a) (fst ds))
                      (add 1 (add (fst ds) a))
                      (add a (succ (fst ds)))
                      (eqTrans
                        Nat
                        (add (succ a) (fst ds))
                        (add (add 1 a) (fst ds))
                        (add 1 (add (fst ds) a))
                        (addCongLeft
                          (succ a)
                          (add 1 a)
                          (fst ds)
                          (eqTrans
                            Nat
                            (succ a)
                            (add a 1)
                            (add 1 a)
                            (addCongLeft a a 1 (refl Nat a))
                            (addComm a 1)))
                        (eqTrans
                          Nat
                          (add (add 1 a) (fst ds))
                          (add (add 1 a) (fst ds))
                          (add 1 (add (fst ds) a))
                          (addCongRight (fst ds) (fst ds) (add 1 a) (refl Nat (fst ds)))
                          (eqTrans
                            Nat
                            (add (add 1 a) (fst ds))
                            (add 1 (add a (fst ds)))
                            (add 1 (add (fst ds) a))
                            (addAssoc 1 a (fst ds))
                            (eqTrans
                              Nat
                              (add 1 (add a (fst ds)))
                              (add 1 (add (fst ds) a))
                              (add 1 (add (fst ds) a))
                              (addCongRight
                                (add a (fst ds))
                                (add (fst ds) a)
                                1
                                (addComm a (fst ds)))
                              (refl Nat (add 1 (add (fst ds) a)))))))
                      (eqSymm
                        Nat
                        (add a (succ (fst ds)))
                        (add 1 (add (fst ds) a))
                        (eqTrans
                          Nat
                          (add a (succ (fst ds)))
                          (add a (succ (fst ds)))
                          (add 1 (add (fst ds) a))
                          (addCongLeft a a (succ (fst ds)) (refl Nat a))
                          (eqTrans
                            Nat
                            (add a (succ (fst ds)))
                            (add a (add 1 (fst ds)))
                            (add 1 (add (fst ds) a))
                            (addCongRight
                              (succ (fst ds))
                              (add 1 (fst ds))
                              a
                              (eqTrans
                                Nat
                                (succ (fst ds))
                                (add (fst ds) 1)
                                (add 1 (fst ds))
                                (addCongLeft (fst ds) (fst ds) 1 (refl Nat (fst ds)))
                                (addComm (fst ds) 1)))
                            (eqTrans
                              Nat
                              (add a (add 1 (fst ds)))
                              (add 1 (add a (fst ds)))
                              (add 1 (add (fst ds) a))
                              (eqTrans
                                Nat
                                (add a (add 1 (fst ds)))
                                (add (add a 1) (fst ds))
                                (add 1 (add a (fst ds)))
                                (eqSymm
                                  Nat
                                  (add (add a 1) (fst ds))
                                  (add a (add 1 (fst ds)))
                                  (addAssoc a 1 (fst ds)))
                                (eqTrans
                                  Nat
                                  (add (add a 1) (fst ds))
                                  (add (add 1 a) (fst ds))
                                  (add 1 (add a (fst ds)))
                                  (addCongLeft (add a 1) (add 1 a) (fst ds) (addComm a 1))
                                  (addAssoc 1 a (fst ds))))
                              (addCongRight
                                (add a (fst ds))
                                (add (fst ds) a)
                                1
                                (addComm a (fst ds))))))))
                    (addCongRight
                      (succ (fst ds))
                      (fst h)
                      a
                      (eqSymm Nat (fst h) (succ (fst ds)) (snd ds))))
                  (snd h))))
            (natCases (fst h))))))))

; Decide divisibility by a positive divisor, with evidence in both branches.
(def positiveDividesDec
  (pi (d : Nat)
    (pi (positive : (Le 1 d))
      (pi (n : Nat) (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty)))))
  (lam (d : Nat)
    (lam (positive : (Le 1 d))
      (lam (n : Nat)
        (let (dm : (DivMod d n) := (division d positive n))
          (let (q : Nat := (fst dm))
            (let (r : Nat := (fst (snd dm)))
              (sumRec
                (lam (_case : (Sum (Eq Nat r zero) (pi (_proof : (Eq Nat r zero)) Empty)))
                  (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty)))
                (lam (r0 : (Eq Nat r zero))
                  (inl
                    (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty))
                    (pair
                      (Divides d n)
                      q
                      (eqTrans
                        Nat
                        (mul d q)
                        (add (mul d q) r)
                        n
                        (eqSymm
                          Nat
                          (add (mul d q) r)
                          (mul d q)
                          (addCongRight r zero (mul d q) r0))
                        (fst (snd (snd dm)))))))
                (lam (r_nonzero : (pi (_proof : (Eq Nat r zero)) Empty))
                  (inr
                    (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty))
                    (lam (dn : (Divides d n))
                      (notLtLe
                        r
                        d
                        (snd (snd (snd dm)))
                        (divisorBound
                          d
                          r
                          (nonzeroPositive r r_nonzero)
                          (dividesDifference
                            d
                            positive
                            (mul d q)
                            r
                            (dividesMul d d q (dividesRefl d))
                            (transportData
                              (lam (w : Nat) (Divides d w))
                              n
                              (add (mul d q) r)
                              (eqSymm Nat (add (mul d q) r) n (fst (snd (snd dm))))
                              dn)))))))
                (eqDec r zero)))))))))

; Zero divides exactly zero.
(def zeroDividesDec
  (pi (n : Nat) (Sum (Divides zero n) (pi (_proof : (Divides zero n)) Empty)))
  (lam (n : Nat)
    (sumRec
      (lam (_case : (Sum (Eq Nat n zero) (pi (_proof : (Eq Nat n zero)) Empty)))
        (Sum (Divides zero n) (pi (_proof : (Divides zero n)) Empty)))
      (lam (n0 : (Eq Nat n zero))
        (inl
          (Sum (Divides zero n) (pi (_proof : (Divides zero n)) Empty))
          (pair
            (Divides zero n)
            zero
            (eqTrans Nat zero n n (eqSymm Nat n zero n0) (refl Nat n)))))
      (lam (ne : (pi (_proof : (Eq Nat n zero)) Empty))
        (inr
          (Sum (Divides zero n) (pi (_proof : (Divides zero n)) Empty))
          (lam (zn : (Divides zero n))
            (ne
              (eqTrans
                Nat
                n
                (mul zero (fst zn))
                zero
                (eqSymm Nat (mul zero (fst zn)) n (snd zn))
                (mulZeroLeft (fst zn)))))))
      (eqDec n zero))))

; Decide divisibility for every divisor, including zero.
(def dividesDec
  (pi (d : Nat) (pi (n : Nat) (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty))))
  (lam (d : Nat)
    (lam (n : Nat)
      (natRec
        (lam (w : Nat) (Sum (Divides w n) (pi (_proof : (Divides w n)) Empty)))
        (zeroDividesDec n)
        (lam (p : Nat)
          (lam (unused : (Sum (Divides p n) (pi (_proof : (Divides p n)) Empty)))
            (positiveDividesDec (succ p) (leSucc zero p (zeroLe p)) n)))
        d))))

; Combine finitely many witnessed alternatives into a bounded universal or a counterexample.
(def boundedAlternatives
  (pi (P : (pi (i : Nat) Prop))
    (pi (Q : (pi (i : Nat) (Type 0)))
      (pi (decide : (pi (i : Nat) (Sum (P i) (Q i))))
        (pi (n : Nat)
          (Sum (pi (i : Nat) (pi (bound : (Le i n)) (P i))) (Sigma (w : Nat) (Q w)))))))
  (lam (P : (pi (i : Nat) Prop))
    (lam (Q : (pi (i : Nat) (Type 0)))
      (lam (decide : (pi (i : Nat) (Sum (P i) (Q i))))
        (lam (n : Nat)
          (natRec
            (lam (v : Nat)
              (Sum (pi (i : Nat) (pi (bound : (Le i v)) (P i))) (Sigma (w : Nat) (Q w))))
            (sumRec
              (lam (_case : (Sum (P zero) (Q zero)))
                (Sum (pi (i : Nat) (pi (bound : (Le i zero)) (P i))) (Sigma (w : Nat) (Q w))))
              (lam (p0 : (P zero))
                (inl
                  (Sum (pi (i : Nat) (pi (bound : (Le i zero)) (P i))) (Sigma (w : Nat) (Q w)))
                  (lam (i : Nat)
                    (lam (bound : (Le i zero))
                      (transport P zero i (eqSymm Nat i zero (leZeroEq i bound)) p0)))))
              (lam (q0 : (Q zero))
                (inr
                  (Sum (pi (i : Nat) (pi (bound : (Le i zero)) (P i))) (Sigma (w : Nat) (Q w)))
                  (pair (Sigma (w : Nat) (Q w)) zero q0)))
              (decide zero))
            (lam (p : Nat)
              (lam
                (ih
                  :
                  (Sum (pi (i : Nat) (pi (bound : (Le i p)) (P i))) (Sigma (w : Nat) (Q w))))
                (sumRec
                  (lam
                    (_case
                      :
                      (Sum (pi (i : Nat) (pi (bound : (Le i p)) (P i))) (Sigma (w : Nat) (Q w))))
                    (Sum
                      (pi (i : Nat) (pi (bound : (Le i (succ p))) (P i)))
                      (Sigma (w : Nat) (Q w))))
                  (lam (previous : (pi (i : Nat) (pi (bound : (Le i p)) (P i))))
                    (sumRec
                      (lam (_case : (Sum (P (succ p)) (Q (succ p))))
                        (Sum
                          (pi (i : Nat) (pi (bound : (Le i (succ p))) (P i)))
                          (Sigma (w : Nat) (Q w))))
                      (lam (ps : (P (succ p)))
                        (inl
                          (Sum
                            (pi (i : Nat) (pi (bound : (Le i (succ p))) (P i)))
                            (Sigma (w : Nat) (Q w)))
                          (lam (i : Nat)
                            (lam (bound : (Le i (succ p)))
                              (sumRec
                                (lam (_case : (Sum (Le i p) (Eq Nat i (succ p)))) (P i))
                                (lam (ip : (Le i p)) (previous i ip))
                                (lam (is : (Eq Nat i (succ p)))
                                  (transport P (succ p) i (eqSymm Nat i (succ p) is) ps))
                                (leSuccCases i p bound))))))
                      (lam (qs : (Q (succ p)))
                        (inr
                          (Sum
                            (pi (i : Nat) (pi (bound : (Le i (succ p))) (P i)))
                            (Sigma (w : Nat) (Q w)))
                          (pair (Sigma (w : Nat) (Q w)) (succ p) qs)))
                      (decide (succ p))))
                  (lam (witness : (Sigma (w : Nat) (Q w)))
                    (inr
                      (Sum
                        (pi (i : Nat) (pi (bound : (Le i (succ p))) (P i)))
                        (Sigma (w : Nat) (Q w)))
                      witness))
                  ih)))
            n))))))

