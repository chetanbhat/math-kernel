; Division with a bounded remainder and divisibility witnesses. No axioms.

(def Divides
  (pi (d : Nat) (pi (n : Nat) (Type 0)))
  (lam (d : Nat) (lam (n : Nat) (Sigma (q : Nat) (Eq Nat (mul d q) n)))))
(def DivMod
  (pi (d : Nat) (pi (n : Nat) (Type 0)))
  (lam (d : Nat)
    (lam (n : Nat)
      (Sigma (q : Nat)
        (Sigma (r : Nat) (Sigma (_proof : (Eq Nat (add (mul d q) r) n)) (Lt r d)))))))

; For d>0, construct q,r with n=d*q+r and 0<=r<d.
(def division
  (pi (d : Nat) (pi (positive : (Le 1 d)) (pi (n : Nat) (DivMod d n))))
  (lam (d : Nat)
    (lam (positive : (Le 1 d))
      (lam (n : Nat)
        (strongInduction
          (lam (v : Nat) (DivMod d v))
          (lam (n : Nat)
            (lam (rec : (pi (k : Nat) (pi (smaller : (Lt k n)) (DivMod d k))))
              (sumRec
                (lam (_case : (Sum (Le d n) (Lt n d))) (DivMod d n))
                (lam (dn : (Le d n))
                  (let (k : Nat := (fst dn))
                    (let
                      (previous
                        :
                        (DivMod d k)
                        :=
                        (rec
                          k
                          (transportData
                            (lam (v : Nat) (Lt k v))
                            (add k d)
                            n
                            (eqTrans Nat (add k d) (add d k) n (addComm k d) (snd dn))
                            (ltAddPositive k d positive))))
                      (pair
                        (DivMod d n)
                        (succ (fst previous))
                        (pair
                          (Sigma (r : Nat)
                            (Sigma (_proof : (Eq Nat (add (mul d (succ (fst previous))) r) n))
                              (Lt r d)))
                          (fst (snd previous))
                          (pair
                            (Sigma
                              (_proof
                                :
                                (Eq
                                  Nat
                                  (add (mul d (succ (fst previous))) (fst (snd previous)))
                                  n))
                              (Lt (fst (snd previous)) d))
                            (eqTrans
                              Nat
                              (add (mul d (succ (fst previous))) (fst (snd previous)))
                              (add d (add (mul d (fst previous)) (fst (snd previous))))
                              n
                              (eqTrans
                                Nat
                                (add (mul d (succ (fst previous))) (fst (snd previous)))
                                (add (fst (snd previous)) (add (mul (fst previous) d) d))
                                (add d (add (mul d (fst previous)) (fst (snd previous))))
                                (eqTrans
                                  Nat
                                  (add (mul d (succ (fst previous))) (fst (snd previous)))
                                  (add (add (mul (fst previous) d) d) (fst (snd previous)))
                                  (add (fst (snd previous)) (add (mul (fst previous) d) d))
                                  (addCongLeft
                                    (mul d (succ (fst previous)))
                                    (add (mul (fst previous) d) d)
                                    (fst (snd previous))
                                    (eqTrans
                                      Nat
                                      (mul d (succ (fst previous)))
                                      (mul d (succ (fst previous)))
                                      (add (mul (fst previous) d) d)
                                      (mulCongLeft d d (succ (fst previous)) (refl Nat d))
                                      (eqTrans
                                        Nat
                                        (mul d (succ (fst previous)))
                                        (mul d (add 1 (fst previous)))
                                        (add (mul (fst previous) d) d)
                                        (mulCongRight
                                          (succ (fst previous))
                                          (add 1 (fst previous))
                                          d
                                          (eqTrans
                                            Nat
                                            (succ (fst previous))
                                            (add (fst previous) 1)
                                            (add 1 (fst previous))
                                            (addCongLeft
                                              (fst previous)
                                              (fst previous)
                                              1
                                              (refl Nat (fst previous)))
                                            (addComm (fst previous) 1)))
                                        (eqTrans
                                          Nat
                                          (mul d (add 1 (fst previous)))
                                          (add (mul d 1) (mul d (fst previous)))
                                          (add (mul (fst previous) d) d)
                                          (mulAddRight d 1 (fst previous))
                                          (eqTrans
                                            Nat
                                            (add (mul d 1) (mul d (fst previous)))
                                            (add d (mul d (fst previous)))
                                            (add (mul (fst previous) d) d)
                                            (addCongLeft
                                              (mul d 1)
                                              d
                                              (mul d (fst previous))
                                              (mulOneRight d))
                                            (eqTrans
                                              Nat
                                              (add d (mul d (fst previous)))
                                              (add d (mul (fst previous) d))
                                              (add (mul (fst previous) d) d)
                                              (addCongRight
                                                (mul d (fst previous))
                                                (mul (fst previous) d)
                                                d
                                                (mulComm d (fst previous)))
                                              (addComm d (mul (fst previous) d))))))))
                                  (eqTrans
                                    Nat
                                    (add (add (mul (fst previous) d) d) (fst (snd previous)))
                                    (add (add (mul (fst previous) d) d) (fst (snd previous)))
                                    (add (fst (snd previous)) (add (mul (fst previous) d) d))
                                    (addCongRight
                                      (fst (snd previous))
                                      (fst (snd previous))
                                      (add (mul (fst previous) d) d)
                                      (refl Nat (fst (snd previous))))
                                    (eqTrans
                                      Nat
                                      (add (add (mul (fst previous) d) d) (fst (snd previous)))
                                      (add (mul (fst previous) d) (add d (fst (snd previous))))
                                      (add (fst (snd previous)) (add (mul (fst previous) d) d))
                                      (addAssoc (mul (fst previous) d) d (fst (snd previous)))
                                      (eqTrans
                                        Nat
                                        (add
                                          (mul (fst previous) d)
                                          (add d (fst (snd previous))))
                                        (add
                                          (mul (fst previous) d)
                                          (add (fst (snd previous)) d))
                                        (add
                                          (fst (snd previous))
                                          (add (mul (fst previous) d) d))
                                        (addCongRight
                                          (add d (fst (snd previous)))
                                          (add (fst (snd previous)) d)
                                          (mul (fst previous) d)
                                          (addComm d (fst (snd previous))))
                                        (eqTrans
                                          Nat
                                          (add
                                            (mul (fst previous) d)
                                            (add (fst (snd previous)) d))
                                          (add
                                            (fst (snd previous))
                                            (add (mul (fst previous) d) d))
                                          (add
                                            (fst (snd previous))
                                            (add (mul (fst previous) d) d))
                                          (eqTrans
                                            Nat
                                            (add
                                              (mul (fst previous) d)
                                              (add (fst (snd previous)) d))
                                            (add
                                              (add (mul (fst previous) d) (fst (snd previous)))
                                              d)
                                            (add
                                              (fst (snd previous))
                                              (add (mul (fst previous) d) d))
                                            (eqSymm
                                              Nat
                                              (add
                                                (add
                                                  (mul (fst previous) d)
                                                  (fst (snd previous)))
                                                d)
                                              (add
                                                (mul (fst previous) d)
                                                (add (fst (snd previous)) d))
                                              (addAssoc
                                                (mul (fst previous) d)
                                                (fst (snd previous))
                                                d))
                                            (eqTrans
                                              Nat
                                              (add
                                                (add
                                                  (mul (fst previous) d)
                                                  (fst (snd previous)))
                                                d)
                                              (add
                                                (add
                                                  (fst (snd previous))
                                                  (mul (fst previous) d))
                                                d)
                                              (add
                                                (fst (snd previous))
                                                (add (mul (fst previous) d) d))
                                              (addCongLeft
                                                (add
                                                  (mul (fst previous) d)
                                                  (fst (snd previous)))
                                                (add
                                                  (fst (snd previous))
                                                  (mul (fst previous) d))
                                                d
                                                (addComm
                                                  (mul (fst previous) d)
                                                  (fst (snd previous))))
                                              (addAssoc
                                                (fst (snd previous))
                                                (mul (fst previous) d)
                                                d)))
                                          (addCongRight
                                            (add (mul (fst previous) d) d)
                                            (add (mul (fst previous) d) d)
                                            (fst (snd previous))
                                            (refl Nat (add (mul (fst previous) d) d))))))))
                                (eqSymm
                                  Nat
                                  (add d (add (mul d (fst previous)) (fst (snd previous))))
                                  (add (fst (snd previous)) (add (mul (fst previous) d) d))
                                  (eqTrans
                                    Nat
                                    (add d (add (mul d (fst previous)) (fst (snd previous))))
                                    (add d (add (mul d (fst previous)) (fst (snd previous))))
                                    (add (fst (snd previous)) (add (mul (fst previous) d) d))
                                    (addCongLeft
                                      d
                                      d
                                      (add (mul d (fst previous)) (fst (snd previous)))
                                      (refl Nat d))
                                    (eqTrans
                                      Nat
                                      (add d (add (mul d (fst previous)) (fst (snd previous))))
                                      (add d (add (fst (snd previous)) (mul (fst previous) d)))
                                      (add (fst (snd previous)) (add (mul (fst previous) d) d))
                                      (addCongRight
                                        (add (mul d (fst previous)) (fst (snd previous)))
                                        (add (fst (snd previous)) (mul (fst previous) d))
                                        d
                                        (eqTrans
                                          Nat
                                          (add (mul d (fst previous)) (fst (snd previous)))
                                          (add (mul (fst previous) d) (fst (snd previous)))
                                          (add (fst (snd previous)) (mul (fst previous) d))
                                          (addCongLeft
                                            (mul d (fst previous))
                                            (mul (fst previous) d)
                                            (fst (snd previous))
                                            (eqTrans
                                              Nat
                                              (mul d (fst previous))
                                              (mul d (fst previous))
                                              (mul (fst previous) d)
                                              (mulCongLeft d d (fst previous) (refl Nat d))
                                              (eqTrans
                                                Nat
                                                (mul d (fst previous))
                                                (mul d (fst previous))
                                                (mul (fst previous) d)
                                                (mulCongRight
                                                  (fst previous)
                                                  (fst previous)
                                                  d
                                                  (refl Nat (fst previous)))
                                                (mulComm d (fst previous)))))
                                          (eqTrans
                                            Nat
                                            (add (mul (fst previous) d) (fst (snd previous)))
                                            (add (mul (fst previous) d) (fst (snd previous)))
                                            (add (fst (snd previous)) (mul (fst previous) d))
                                            (addCongRight
                                              (fst (snd previous))
                                              (fst (snd previous))
                                              (mul (fst previous) d)
                                              (refl Nat (fst (snd previous))))
                                            (addComm
                                              (mul (fst previous) d)
                                              (fst (snd previous))))))
                                      (eqTrans
                                        Nat
                                        (add
                                          d
                                          (add (fst (snd previous)) (mul (fst previous) d)))
                                        (add
                                          (fst (snd previous))
                                          (add d (mul (fst previous) d)))
                                        (add
                                          (fst (snd previous))
                                          (add (mul (fst previous) d) d))
                                        (eqTrans
                                          Nat
                                          (add
                                            d
                                            (add (fst (snd previous)) (mul (fst previous) d)))
                                          (add
                                            (add d (fst (snd previous)))
                                            (mul (fst previous) d))
                                          (add
                                            (fst (snd previous))
                                            (add d (mul (fst previous) d)))
                                          (eqSymm
                                            Nat
                                            (add
                                              (add d (fst (snd previous)))
                                              (mul (fst previous) d))
                                            (add
                                              d
                                              (add (fst (snd previous)) (mul (fst previous) d)))
                                            (addAssoc
                                              d
                                              (fst (snd previous))
                                              (mul (fst previous) d)))
                                          (eqTrans
                                            Nat
                                            (add
                                              (add d (fst (snd previous)))
                                              (mul (fst previous) d))
                                            (add
                                              (add (fst (snd previous)) d)
                                              (mul (fst previous) d))
                                            (add
                                              (fst (snd previous))
                                              (add d (mul (fst previous) d)))
                                            (addCongLeft
                                              (add d (fst (snd previous)))
                                              (add (fst (snd previous)) d)
                                              (mul (fst previous) d)
                                              (addComm d (fst (snd previous))))
                                            (addAssoc
                                              (fst (snd previous))
                                              d
                                              (mul (fst previous) d))))
                                        (addCongRight
                                          (add d (mul (fst previous) d))
                                          (add (mul (fst previous) d) d)
                                          (fst (snd previous))
                                          (addComm d (mul (fst previous) d))))))))
                              (eqTrans
                                Nat
                                (add d (add (mul d (fst previous)) (fst (snd previous))))
                                (add d k)
                                n
                                (addCongRight
                                  (add (mul d (fst previous)) (fst (snd previous)))
                                  k
                                  d
                                  (fst (snd (snd previous))))
                                (snd dn)))
                            (snd (snd (snd previous)))))))))
                (lam (nd : (Lt n d))
                  (pair
                    (DivMod d n)
                    zero
                    (pair
                      (Sigma (r : Nat)
                        (Sigma (_proof : (Eq Nat (add (mul d zero) r) n)) (Lt r d)))
                      n
                      (pair
                        (Sigma (_proof : (Eq Nat (add (mul d zero) n) n)) (Lt n d))
                        (addZeroLeft n)
                        nd))))
                (leOrGt d n))))
          n)))))

; Every number divides itself.
(def dividesRefl
  (pi (a : Nat) (Divides a a))
  (lam (a : Nat) (pair (Divides a a) 1 (mulOneRight a))))

; One divides every number.
(def oneDivides
  (pi (a : Nat) (Divides 1 a))
  (lam (a : Nat) (pair (Divides 1 a) a (mulOneLeft a))))

; Every number divides zero.
(def dividesZero
  (pi (a : Nat) (Divides a zero))
  (lam (a : Nat) (pair (Divides a zero) zero (refl Nat zero))))

; Divisibility is transitive; multiply the witnesses.
(def dividesTrans
  (pi (a : Nat)
    (pi (b : Nat)
      (pi (c : Nat) (pi (ab : (Divides a b)) (pi (bc : (Divides b c)) (Divides a c))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (ab : (Divides a b))
          (lam (bc : (Divides b c))
            (pair
              (Divides a c)
              (mul (fst ab) (fst bc))
              (eqTrans
                Nat
                (mul a (mul (fst ab) (fst bc)))
                (mul (mul a (fst ab)) (fst bc))
                c
                (eqSymm
                  Nat
                  (mul (mul a (fst ab)) (fst bc))
                  (mul a (mul (fst ab) (fst bc)))
                  (mulAssoc a (fst ab) (fst bc)))
                (eqTrans
                  Nat
                  (mul (mul a (fst ab)) (fst bc))
                  (mul b (fst bc))
                  c
                  (mulCongLeft (mul a (fst ab)) b (fst bc) (snd ab))
                  (snd bc))))))))))

; A common divisor divides the sum.
(def dividesAdd
  (pi (d : Nat)
    (pi (a : Nat)
      (pi (b : Nat) (pi (da : (Divides d a)) (pi (db : (Divides d b)) (Divides d (add a b)))))))
  (lam (d : Nat)
    (lam (a : Nat)
      (lam (b : Nat)
        (lam (da : (Divides d a))
          (lam (db : (Divides d b))
            (pair
              (Divides d (add a b))
              (add (fst da) (fst db))
              (eqTrans
                Nat
                (mul d (add (fst da) (fst db)))
                (add (mul d (fst da)) (mul d (fst db)))
                (add a b)
                (mulAddRight d (fst da) (fst db))
                (eqTrans
                  Nat
                  (add (mul d (fst da)) (mul d (fst db)))
                  (add a (mul d (fst db)))
                  (add a b)
                  (addCongLeft (mul d (fst da)) a (mul d (fst db)) (snd da))
                  (addCongRight (mul d (fst db)) b a (snd db)))))))))))

; A divisor of a also divides a*b.
(def dividesMul
  (pi (d : Nat) (pi (a : Nat) (pi (b : Nat) (pi (da : (Divides d a)) (Divides d (mul a b))))))
  (lam (d : Nat)
    (lam (a : Nat)
      (lam (b : Nat)
        (lam (da : (Divides d a))
          (pair
            (Divides d (mul a b))
            (mul (fst da) b)
            (eqTrans
              Nat
              (mul d (mul (fst da) b))
              (mul (mul d (fst da)) b)
              (mul a b)
              (eqSymm
                Nat
                (mul (mul d (fst da)) b)
                (mul d (mul (fst da) b))
                (mulAssoc d (fst da) b))
              (mulCongLeft (mul d (fst da)) a b (snd da)))))))))

; If positive d divides a and a+b, then d divides b; subtract the quotient witnesses.
(def dividesDifference
  (pi (d : Nat)
    (pi (positive : (Le 1 d))
      (pi (a : Nat)
        (pi (b : Nat) (pi (da : (Divides d a)) (pi (ds : (Divides d (add a b))) (Divides d b)))))))
  (lam (d : Nat)
    (lam (positive : (Le 1 d))
      (lam (a : Nat)
        (lam (b : Nat)
          (lam (da : (Divides d a))
            (lam (ds : (Divides d (add a b)))
              (let
                (xy
                  :
                  (Le (fst da) (fst ds))
                  :=
                  (mulLeCancel
                    (fst da)
                    (fst ds)
                    d
                    positive
                    (transportData
                      (lam (v : Nat) (Le (mul d (fst da)) v))
                      (add a b)
                      (mul d (fst ds))
                      (eqSymm Nat (mul d (fst ds)) (add a b) (snd ds))
                      (transportData
                        (lam (v : Nat) (Le v (add a b)))
                        a
                        (mul d (fst da))
                        (eqSymm Nat (mul d (fst da)) a (snd da))
                        (leAddRight a b)))))
                (pair
                  (Divides d b)
                  (fst xy)
                  (addCancelLeft
                    a
                    (mul d (fst xy))
                    b
                    (eqTrans
                      Nat
                      (add a (mul d (fst xy)))
                      (add (mul d (fst da)) (mul d (fst xy)))
                      (add a b)
                      (addCongLeft
                        a
                        (mul d (fst da))
                        (mul d (fst xy))
                        (eqSymm Nat (mul d (fst da)) a (snd da)))
                      (eqTrans
                        Nat
                        (add (mul d (fst da)) (mul d (fst xy)))
                        (mul d (add (fst da) (fst xy)))
                        (add a b)
                        (eqTrans
                          Nat
                          (add (mul d (fst da)) (mul d (fst xy)))
                          (add (mul (fst da) d) (mul (fst xy) d))
                          (mul d (add (fst da) (fst xy)))
                          (eqTrans
                            Nat
                            (add (mul d (fst da)) (mul d (fst xy)))
                            (add (mul (fst da) d) (mul d (fst xy)))
                            (add (mul (fst da) d) (mul (fst xy) d))
                            (addCongLeft
                              (mul d (fst da))
                              (mul (fst da) d)
                              (mul d (fst xy))
                              (eqTrans
                                Nat
                                (mul d (fst da))
                                (mul d (fst da))
                                (mul (fst da) d)
                                (mulCongLeft d d (fst da) (refl Nat d))
                                (eqTrans
                                  Nat
                                  (mul d (fst da))
                                  (mul d (fst da))
                                  (mul (fst da) d)
                                  (mulCongRight (fst da) (fst da) d (refl Nat (fst da)))
                                  (mulComm d (fst da)))))
                            (eqTrans
                              Nat
                              (add (mul (fst da) d) (mul d (fst xy)))
                              (add (mul (fst da) d) (mul (fst xy) d))
                              (add (mul (fst da) d) (mul (fst xy) d))
                              (addCongRight
                                (mul d (fst xy))
                                (mul (fst xy) d)
                                (mul (fst da) d)
                                (eqTrans
                                  Nat
                                  (mul d (fst xy))
                                  (mul d (fst xy))
                                  (mul (fst xy) d)
                                  (mulCongLeft d d (fst xy) (refl Nat d))
                                  (eqTrans
                                    Nat
                                    (mul d (fst xy))
                                    (mul d (fst xy))
                                    (mul (fst xy) d)
                                    (mulCongRight (fst xy) (fst xy) d (refl Nat (fst xy)))
                                    (mulComm d (fst xy)))))
                              (refl Nat (add (mul (fst da) d) (mul (fst xy) d)))))
                          (eqSymm
                            Nat
                            (mul d (add (fst da) (fst xy)))
                            (add (mul (fst da) d) (mul (fst xy) d))
                            (eqTrans
                              Nat
                              (mul d (add (fst da) (fst xy)))
                              (mul d (add (fst da) (fst xy)))
                              (add (mul (fst da) d) (mul (fst xy) d))
                              (mulCongLeft d d (add (fst da) (fst xy)) (refl Nat d))
                              (eqTrans
                                Nat
                                (mul d (add (fst da) (fst xy)))
                                (mul d (add (fst da) (fst xy)))
                                (add (mul (fst da) d) (mul (fst xy) d))
                                (mulCongRight
                                  (add (fst da) (fst xy))
                                  (add (fst da) (fst xy))
                                  d
                                  (eqTrans
                                    Nat
                                    (add (fst da) (fst xy))
                                    (add (fst da) (fst xy))
                                    (add (fst da) (fst xy))
                                    (addCongLeft (fst da) (fst da) (fst xy) (refl Nat (fst da)))
                                    (eqTrans
                                      Nat
                                      (add (fst da) (fst xy))
                                      (add (fst da) (fst xy))
                                      (add (fst da) (fst xy))
                                      (addCongRight
                                        (fst xy)
                                        (fst xy)
                                        (fst da)
                                        (refl Nat (fst xy)))
                                      (refl Nat (add (fst da) (fst xy))))))
                                (eqTrans
                                  Nat
                                  (mul d (add (fst da) (fst xy)))
                                  (add (mul d (fst da)) (mul d (fst xy)))
                                  (add (mul (fst da) d) (mul (fst xy) d))
                                  (mulAddRight d (fst da) (fst xy))
                                  (eqTrans
                                    Nat
                                    (add (mul d (fst da)) (mul d (fst xy)))
                                    (add (mul (fst da) d) (mul d (fst xy)))
                                    (add (mul (fst da) d) (mul (fst xy) d))
                                    (addCongLeft
                                      (mul d (fst da))
                                      (mul (fst da) d)
                                      (mul d (fst xy))
                                      (mulComm d (fst da)))
                                    (eqTrans
                                      Nat
                                      (add (mul (fst da) d) (mul d (fst xy)))
                                      (add (mul (fst da) d) (mul (fst xy) d))
                                      (add (mul (fst da) d) (mul (fst xy) d))
                                      (addCongRight
                                        (mul d (fst xy))
                                        (mul (fst xy) d)
                                        (mul (fst da) d)
                                        (mulComm d (fst xy)))
                                      (refl Nat (add (mul (fst da) d) (mul (fst xy) d))))))))))
                        (eqTrans
                          Nat
                          (mul d (add (fst da) (fst xy)))
                          (mul d (fst ds))
                          (add a b)
                          (mulCongRight (add (fst da) (fst xy)) (fst ds) d (snd xy))
                          (snd ds))))))))))))))

; A positive natural cannot be zero.
(def positiveNeZero
  (pi (n : Nat) (pi (positive : (Le 1 n)) (pi (_proof : (Eq Nat n zero)) Empty)))
  (lam (n : Nat)
    (lam (positive : (Le 1 n))
      (lam (e : (Eq Nat n zero))
        (notSuccLeZero zero (transportData (lam (v : Nat) (Le 1 v)) n zero e positive))))))

; A nonzero natural has a predecessor, hence is positive.
(def nonzeroPositive
  (pi (n : Nat) (pi (nonzero : (pi (_proof : (Eq Nat n zero)) Empty)) (Le 1 n)))
  (lam (n : Nat)
    (lam (nonzero : (pi (_proof : (Eq Nat n zero)) Empty))
      (sumRec
        (lam (_case : (Sum (Eq Nat n zero) (Sigma (w : Nat) (Eq Nat n (succ w))))) (Le 1 n))
        (lam (n0 : (Eq Nat n zero)) (emptyRec (Le 1 n) (nonzero n0)))
        (lam (ns : (Sigma (w : Nat) (Eq Nat n (succ w))))
          (transportData
            (lam (v : Nat) (Le 1 v))
            (succ (fst ns))
            n
            (eqSymm Nat n (succ (fst ns)) (snd ns))
            (leSucc zero (fst ns) (zeroLe (fst ns)))))
        (natCases n)))))

; A quotient witnessing division of a positive number is positive.
(def dividesQuotientPositive
  (pi (d : Nat)
    (pi (n : Nat) (pi (positive : (Le 1 n)) (pi (dn : (Divides d n)) (Le 1 (fst dn))))))
  (lam (d : Nat)
    (lam (n : Nat)
      (lam (positive : (Le 1 n))
        (lam (dn : (Divides d n))
          (nonzeroPositive
            (fst dn)
            (lam (q0 : (Eq Nat (fst dn) zero))
              (positiveNeZero
                n
                positive
                (eqTrans
                  Nat
                  n
                  (mul d (fst dn))
                  zero
                  (eqSymm Nat (mul d (fst dn)) n (snd dn))
                  (mulCongRight (fst dn) zero d q0))))))))))

; A divisor of a positive number is positive.
(def divisorPositive
  (pi (d : Nat) (pi (n : Nat) (pi (positive : (Le 1 n)) (pi (dn : (Divides d n)) (Le 1 d)))))
  (lam (d : Nat)
    (lam (n : Nat)
      (lam (positive : (Le 1 n))
        (lam (dn : (Divides d n))
          (nonzeroPositive
            d
            (lam (d0 : (Eq Nat d zero))
              (positiveNeZero
                n
                positive
                (eqTrans
                  Nat
                  n
                  (mul d (fst dn))
                  zero
                  (eqSymm Nat (mul d (fst dn)) n (snd dn))
                  (eqTrans
                    Nat
                    (mul d (fst dn))
                    (mul zero (fst dn))
                    zero
                    (mulCongLeft d zero (fst dn) d0)
                    (mulZeroLeft (fst dn))))))))))))

; Every divisor of a positive n is <=n.
(def divisorBound
  (pi (d : Nat) (pi (n : Nat) (pi (positive : (Le 1 n)) (pi (dn : (Divides d n)) (Le d n)))))
  (lam (d : Nat)
    (lam (n : Nat)
      (lam (positive : (Le 1 n))
        (lam (dn : (Divides d n))
          (transportData
            (lam (v : Nat) (Le d v))
            (mul d (fst dn))
            n
            (snd dn)
            (leMulPositive d (fst dn) (dividesQuotientPositive d n positive dn))))))))

