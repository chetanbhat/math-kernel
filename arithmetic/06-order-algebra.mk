; Order under addition and multiplication. No axioms.

; a <= a+b.
(def leAddRight
  (pi (a : Nat) (pi (b : Nat) (Le a (add a b))))
  (lam (a : Nat) (lam (b : Nat) (pair (Le a (add a b)) b (refl Nat (add a b))))))

; b <= a+b.
(def leAddLeft
  (pi (a : Nat) (pi (b : Nat) (Le b (add a b))))
  (lam (a : Nat) (lam (b : Nat) (pair (Le b (add a b)) a (addComm b a)))))

; Strict order implies non-strict order.
(def ltToLe
  (pi (a : Nat) (pi (b : Nat) (pi (h : (Lt a b)) (Le a b))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (h : (Lt a b))
        (pair
          (Le a b)
          (succ (fst h))
          (eqTrans
            Nat
            (add a (succ (fst h)))
            (add (succ a) (fst h))
            b
            (eqTrans
              Nat
              (add a (succ (fst h)))
              (add 1 (add (fst h) a))
              (add (succ a) (fst h))
              (eqTrans
                Nat
                (add a (succ (fst h)))
                (add a (succ (fst h)))
                (add 1 (add (fst h) a))
                (addCongLeft a a (succ (fst h)) (refl Nat a))
                (eqTrans
                  Nat
                  (add a (succ (fst h)))
                  (add a (add 1 (fst h)))
                  (add 1 (add (fst h) a))
                  (addCongRight
                    (succ (fst h))
                    (add 1 (fst h))
                    a
                    (eqTrans
                      Nat
                      (succ (fst h))
                      (add (fst h) 1)
                      (add 1 (fst h))
                      (addCongLeft (fst h) (fst h) 1 (refl Nat (fst h)))
                      (addComm (fst h) 1)))
                  (eqTrans
                    Nat
                    (add a (add 1 (fst h)))
                    (add 1 (add a (fst h)))
                    (add 1 (add (fst h) a))
                    (eqTrans
                      Nat
                      (add a (add 1 (fst h)))
                      (add (add a 1) (fst h))
                      (add 1 (add a (fst h)))
                      (eqSymm
                        Nat
                        (add (add a 1) (fst h))
                        (add a (add 1 (fst h)))
                        (addAssoc a 1 (fst h)))
                      (eqTrans
                        Nat
                        (add (add a 1) (fst h))
                        (add (add 1 a) (fst h))
                        (add 1 (add a (fst h)))
                        (addCongLeft (add a 1) (add 1 a) (fst h) (addComm a 1))
                        (addAssoc 1 a (fst h))))
                    (addCongRight (add a (fst h)) (add (fst h) a) 1 (addComm a (fst h))))))
              (eqSymm
                Nat
                (add (succ a) (fst h))
                (add 1 (add (fst h) a))
                (eqTrans
                  Nat
                  (add (succ a) (fst h))
                  (add (add 1 a) (fst h))
                  (add 1 (add (fst h) a))
                  (addCongLeft
                    (succ a)
                    (add 1 a)
                    (fst h)
                    (eqTrans
                      Nat
                      (succ a)
                      (add a 1)
                      (add 1 a)
                      (addCongLeft a a 1 (refl Nat a))
                      (addComm a 1)))
                  (eqTrans
                    Nat
                    (add (add 1 a) (fst h))
                    (add (add 1 a) (fst h))
                    (add 1 (add (fst h) a))
                    (addCongRight (fst h) (fst h) (add 1 a) (refl Nat (fst h)))
                    (eqTrans
                      Nat
                      (add (add 1 a) (fst h))
                      (add 1 (add a (fst h)))
                      (add 1 (add (fst h) a))
                      (addAssoc 1 a (fst h))
                      (eqTrans
                        Nat
                        (add 1 (add a (fst h)))
                        (add 1 (add (fst h) a))
                        (add 1 (add (fst h) a))
                        (addCongRight (add a (fst h)) (add (fst h) a) 1 (addComm a (fst h)))
                        (refl Nat (add 1 (add (fst h) a)))))))))
            (snd h)))))))

; a < a+1.
(def ltSuccSelf (pi (a : Nat) (Lt a (succ a))) (lam (a : Nat) (leRefl (succ a))))

; Compose a strict and a non-strict comparison.
(def ltLeTrans
  (pi (a : Nat)
    (pi (b : Nat) (pi (c : Nat) (pi (ab : (Lt a b)) (pi (bc : (Le b c)) (Lt a c))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat) (lam (ab : (Lt a b)) (lam (bc : (Le b c)) (leTrans (succ a) b c ab bc)))))))

; Compose a non-strict and a strict comparison.
(def leLtTrans
  (pi (a : Nat)
    (pi (b : Nat) (pi (c : Nat) (pi (ab : (Le a b)) (pi (bc : (Lt b c)) (Lt a c))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (ab : (Le a b))
          (lam (bc : (Lt b c)) (leTrans (succ a) (succ b) c (leSucc a b ab) bc)))))))

; a<b and b<=a are incompatible.
(def notLtLe
  (pi (a : Nat) (pi (b : Nat) (pi (ab : (Lt a b)) (pi (ba : (Le b a)) Empty))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (ab : (Lt a b)) (lam (ba : (Le b a)) (ltIrrefl a (ltLeTrans a b a ab ba)))))))

; Adding c preserves order.
(def addLeMono
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (Le a b)) (Le (add c a) (add c b))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (h : (Le a b))
          (pair
            (Le (add c a) (add c b))
            (fst h)
            (eqTrans
              Nat
              (add (add c a) (fst h))
              (add c (add a (fst h)))
              (add c b)
              (addAssoc c a (fst h))
              (addCongRight (add a (fst h)) b c (snd h)))))))))

; Cancel a common addend in an order comparison.
(def addLeCancel
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (Le (add c a) (add c b))) (Le a b)))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (h : (Le (add c a) (add c b)))
          (pair
            (Le a b)
            (fst h)
            (addCancelLeft
              c
              (add a (fst h))
              b
              (eqTrans
                Nat
                (add c (add a (fst h)))
                (add (add c a) (fst h))
                (add c b)
                (eqSymm
                  Nat
                  (add (add c a) (fst h))
                  (add c (add a (fst h)))
                  (addAssoc c a (fst h)))
                (snd h)))))))))

; Adding a positive number strictly increases a number.
(def ltAddPositive
  (pi (a : Nat) (pi (b : Nat) (pi (positive : (Le 1 b)) (Lt a (add a b)))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (positive : (Le 1 b))
        (pair
          (Lt a (add a b))
          (fst positive)
          (eqTrans
            Nat
            (add (succ a) (fst positive))
            (add a (add 1 (fst positive)))
            (add a b)
            (eqTrans
              Nat
              (add (succ a) (fst positive))
              (add 1 (add (fst positive) a))
              (add a (add 1 (fst positive)))
              (eqTrans
                Nat
                (add (succ a) (fst positive))
                (add (add 1 a) (fst positive))
                (add 1 (add (fst positive) a))
                (addCongLeft
                  (succ a)
                  (add 1 a)
                  (fst positive)
                  (eqTrans
                    Nat
                    (succ a)
                    (add a 1)
                    (add 1 a)
                    (addCongLeft a a 1 (refl Nat a))
                    (addComm a 1)))
                (eqTrans
                  Nat
                  (add (add 1 a) (fst positive))
                  (add (add 1 a) (fst positive))
                  (add 1 (add (fst positive) a))
                  (addCongRight
                    (fst positive)
                    (fst positive)
                    (add 1 a)
                    (refl Nat (fst positive)))
                  (eqTrans
                    Nat
                    (add (add 1 a) (fst positive))
                    (add 1 (add a (fst positive)))
                    (add 1 (add (fst positive) a))
                    (addAssoc 1 a (fst positive))
                    (eqTrans
                      Nat
                      (add 1 (add a (fst positive)))
                      (add 1 (add (fst positive) a))
                      (add 1 (add (fst positive) a))
                      (addCongRight
                        (add a (fst positive))
                        (add (fst positive) a)
                        1
                        (addComm a (fst positive)))
                      (refl Nat (add 1 (add (fst positive) a)))))))
              (eqSymm
                Nat
                (add a (add 1 (fst positive)))
                (add 1 (add (fst positive) a))
                (eqTrans
                  Nat
                  (add a (add 1 (fst positive)))
                  (add a (add 1 (fst positive)))
                  (add 1 (add (fst positive) a))
                  (addCongLeft a a (add 1 (fst positive)) (refl Nat a))
                  (eqTrans
                    Nat
                    (add a (add 1 (fst positive)))
                    (add a (add 1 (fst positive)))
                    (add 1 (add (fst positive) a))
                    (addCongRight
                      (add 1 (fst positive))
                      (add 1 (fst positive))
                      a
                      (eqTrans
                        Nat
                        (add 1 (fst positive))
                        (add 1 (fst positive))
                        (add 1 (fst positive))
                        (addCongLeft 1 1 (fst positive) (refl Nat 1))
                        (eqTrans
                          Nat
                          (add 1 (fst positive))
                          (add 1 (fst positive))
                          (add 1 (fst positive))
                          (addCongRight
                            (fst positive)
                            (fst positive)
                            1
                            (refl Nat (fst positive)))
                          (refl Nat (add 1 (fst positive))))))
                    (eqTrans
                      Nat
                      (add a (add 1 (fst positive)))
                      (add 1 (add a (fst positive)))
                      (add 1 (add (fst positive) a))
                      (eqTrans
                        Nat
                        (add a (add 1 (fst positive)))
                        (add (add a 1) (fst positive))
                        (add 1 (add a (fst positive)))
                        (eqSymm
                          Nat
                          (add (add a 1) (fst positive))
                          (add a (add 1 (fst positive)))
                          (addAssoc a 1 (fst positive)))
                        (eqTrans
                          Nat
                          (add (add a 1) (fst positive))
                          (add (add 1 a) (fst positive))
                          (add 1 (add a (fst positive)))
                          (addCongLeft (add a 1) (add 1 a) (fst positive) (addComm a 1))
                          (addAssoc 1 a (fst positive))))
                      (addCongRight
                        (add a (fst positive))
                        (add (fst positive) a)
                        1
                        (addComm a (fst positive))))))))
            (addCongRight (add 1 (fst positive)) b a (snd positive))))))))

; Multiplication preserves non-strict order.
(def mulLeMono
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (Le a b)) (Le (mul c a) (mul c b))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (h : (Le a b))
          (pair
            (Le (mul c a) (mul c b))
            (mul c (fst h))
            (eqTrans
              Nat
              (add (mul c a) (mul c (fst h)))
              (mul c (add a (fst h)))
              (mul c b)
              (eqSymm
                Nat
                (mul c (add a (fst h)))
                (add (mul c a) (mul c (fst h)))
                (mulAddRight c a (fst h)))
              (mulCongRight (add a (fst h)) b c (snd h)))))))))

; A positive multiplier gives a<=a*b.
(def leMulPositive
  (pi (a : Nat) (pi (b : Nat) (pi (positive : (Le 1 b)) (Le a (mul a b)))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (positive : (Le 1 b))
        (pair
          (Le a (mul a b))
          (mul a (fst positive))
          (eqTrans
            Nat
            (add a (mul a (fst positive)))
            (mul a (add 1 (fst positive)))
            (mul a b)
            (eqTrans
              Nat
              (add a (mul a (fst positive)))
              (add (mul (fst positive) a) a)
              (mul a (add 1 (fst positive)))
              (eqTrans
                Nat
                (add a (mul a (fst positive)))
                (add a (mul a (fst positive)))
                (add (mul (fst positive) a) a)
                (addCongLeft a a (mul a (fst positive)) (refl Nat a))
                (eqTrans
                  Nat
                  (add a (mul a (fst positive)))
                  (add a (mul (fst positive) a))
                  (add (mul (fst positive) a) a)
                  (addCongRight
                    (mul a (fst positive))
                    (mul (fst positive) a)
                    a
                    (eqTrans
                      Nat
                      (mul a (fst positive))
                      (mul a (fst positive))
                      (mul (fst positive) a)
                      (mulCongLeft a a (fst positive) (refl Nat a))
                      (eqTrans
                        Nat
                        (mul a (fst positive))
                        (mul a (fst positive))
                        (mul (fst positive) a)
                        (mulCongRight (fst positive) (fst positive) a (refl Nat (fst positive)))
                        (mulComm a (fst positive)))))
                  (addComm a (mul (fst positive) a))))
              (eqSymm
                Nat
                (mul a (add 1 (fst positive)))
                (add (mul (fst positive) a) a)
                (eqTrans
                  Nat
                  (mul a (add 1 (fst positive)))
                  (mul a (add 1 (fst positive)))
                  (add (mul (fst positive) a) a)
                  (mulCongLeft a a (add 1 (fst positive)) (refl Nat a))
                  (eqTrans
                    Nat
                    (mul a (add 1 (fst positive)))
                    (mul a (add 1 (fst positive)))
                    (add (mul (fst positive) a) a)
                    (mulCongRight
                      (add 1 (fst positive))
                      (add 1 (fst positive))
                      a
                      (eqTrans
                        Nat
                        (add 1 (fst positive))
                        (add 1 (fst positive))
                        (add 1 (fst positive))
                        (addCongLeft 1 1 (fst positive) (refl Nat 1))
                        (eqTrans
                          Nat
                          (add 1 (fst positive))
                          (add 1 (fst positive))
                          (add 1 (fst positive))
                          (addCongRight
                            (fst positive)
                            (fst positive)
                            1
                            (refl Nat (fst positive)))
                          (refl Nat (add 1 (fst positive))))))
                    (eqTrans
                      Nat
                      (mul a (add 1 (fst positive)))
                      (add (mul a 1) (mul a (fst positive)))
                      (add (mul (fst positive) a) a)
                      (mulAddRight a 1 (fst positive))
                      (eqTrans
                        Nat
                        (add (mul a 1) (mul a (fst positive)))
                        (add a (mul a (fst positive)))
                        (add (mul (fst positive) a) a)
                        (addCongLeft (mul a 1) a (mul a (fst positive)) (mulOneRight a))
                        (eqTrans
                          Nat
                          (add a (mul a (fst positive)))
                          (add a (mul (fst positive) a))
                          (add (mul (fst positive) a) a)
                          (addCongRight
                            (mul a (fst positive))
                            (mul (fst positive) a)
                            a
                            (mulComm a (fst positive)))
                          (addComm a (mul (fst positive) a)))))))))
            (mulCongRight (add 1 (fst positive)) b a (snd positive))))))))

; A positive multiplier preserves strict order.
(def mulLtMono
  (pi (a : Nat)
    (pi (b : Nat)
      (pi (c : Nat) (pi (positive : (Le 1 c)) (pi (ab : (Lt a b)) (Lt (mul c a) (mul c b)))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (positive : (Le 1 c))
          (lam (ab : (Lt a b))
            (pair
              (Lt (mul c a) (mul c b))
              (add (fst positive) (mul c (fst ab)))
              (eqTrans
                Nat
                (add (succ (mul c a)) (add (fst positive) (mul c (fst ab))))
                (add (mul c a) (add (add 1 (fst positive)) (mul c (fst ab))))
                (mul c b)
                (eqTrans
                  Nat
                  (add (succ (mul c a)) (add (fst positive) (mul c (fst ab))))
                  (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                  (add (mul c a) (add (add 1 (fst positive)) (mul c (fst ab))))
                  (eqTrans
                    Nat
                    (add (succ (mul c a)) (add (fst positive) (mul c (fst ab))))
                    (add (add 1 (mul a c)) (add (fst positive) (mul c (fst ab))))
                    (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                    (addCongLeft
                      (succ (mul c a))
                      (add 1 (mul a c))
                      (add (fst positive) (mul c (fst ab)))
                      (eqTrans
                        Nat
                        (succ (mul c a))
                        (add (mul a c) 1)
                        (add 1 (mul a c))
                        (addCongLeft
                          (mul c a)
                          (mul a c)
                          1
                          (eqTrans
                            Nat
                            (mul c a)
                            (mul c a)
                            (mul a c)
                            (mulCongLeft c c a (refl Nat c))
                            (eqTrans
                              Nat
                              (mul c a)
                              (mul c a)
                              (mul a c)
                              (mulCongRight a a c (refl Nat a))
                              (mulComm c a))))
                        (addComm (mul a c) 1)))
                    (eqTrans
                      Nat
                      (add (add 1 (mul a c)) (add (fst positive) (mul c (fst ab))))
                      (add (add 1 (mul a c)) (add (mul (fst ab) c) (fst positive)))
                      (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                      (addCongRight
                        (add (fst positive) (mul c (fst ab)))
                        (add (mul (fst ab) c) (fst positive))
                        (add 1 (mul a c))
                        (eqTrans
                          Nat
                          (add (fst positive) (mul c (fst ab)))
                          (add (fst positive) (mul c (fst ab)))
                          (add (mul (fst ab) c) (fst positive))
                          (addCongLeft
                            (fst positive)
                            (fst positive)
                            (mul c (fst ab))
                            (refl Nat (fst positive)))
                          (eqTrans
                            Nat
                            (add (fst positive) (mul c (fst ab)))
                            (add (fst positive) (mul (fst ab) c))
                            (add (mul (fst ab) c) (fst positive))
                            (addCongRight
                              (mul c (fst ab))
                              (mul (fst ab) c)
                              (fst positive)
                              (eqTrans
                                Nat
                                (mul c (fst ab))
                                (mul c (fst ab))
                                (mul (fst ab) c)
                                (mulCongLeft c c (fst ab) (refl Nat c))
                                (eqTrans
                                  Nat
                                  (mul c (fst ab))
                                  (mul c (fst ab))
                                  (mul (fst ab) c)
                                  (mulCongRight (fst ab) (fst ab) c (refl Nat (fst ab)))
                                  (mulComm c (fst ab)))))
                            (addComm (fst positive) (mul (fst ab) c)))))
                      (eqTrans
                        Nat
                        (add (add 1 (mul a c)) (add (mul (fst ab) c) (fst positive)))
                        (add 1 (add (mul a c) (add (mul (fst ab) c) (fst positive))))
                        (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                        (addAssoc 1 (mul a c) (add (mul (fst ab) c) (fst positive)))
                        (eqTrans
                          Nat
                          (add 1 (add (mul a c) (add (mul (fst ab) c) (fst positive))))
                          (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                          (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                          (addCongRight
                            (add (mul a c) (add (mul (fst ab) c) (fst positive)))
                            (add (mul (fst ab) c) (add (fst positive) (mul a c)))
                            1
                            (eqTrans
                              Nat
                              (add (mul a c) (add (mul (fst ab) c) (fst positive)))
                              (add (mul (fst ab) c) (add (mul a c) (fst positive)))
                              (add (mul (fst ab) c) (add (fst positive) (mul a c)))
                              (eqTrans
                                Nat
                                (add (mul a c) (add (mul (fst ab) c) (fst positive)))
                                (add (add (mul a c) (mul (fst ab) c)) (fst positive))
                                (add (mul (fst ab) c) (add (mul a c) (fst positive)))
                                (eqSymm
                                  Nat
                                  (add (add (mul a c) (mul (fst ab) c)) (fst positive))
                                  (add (mul a c) (add (mul (fst ab) c) (fst positive)))
                                  (addAssoc (mul a c) (mul (fst ab) c) (fst positive)))
                                (eqTrans
                                  Nat
                                  (add (add (mul a c) (mul (fst ab) c)) (fst positive))
                                  (add (add (mul (fst ab) c) (mul a c)) (fst positive))
                                  (add (mul (fst ab) c) (add (mul a c) (fst positive)))
                                  (addCongLeft
                                    (add (mul a c) (mul (fst ab) c))
                                    (add (mul (fst ab) c) (mul a c))
                                    (fst positive)
                                    (addComm (mul a c) (mul (fst ab) c)))
                                  (addAssoc (mul (fst ab) c) (mul a c) (fst positive))))
                              (addCongRight
                                (add (mul a c) (fst positive))
                                (add (fst positive) (mul a c))
                                (mul (fst ab) c)
                                (addComm (mul a c) (fst positive)))))
                          (refl
                            Nat
                            (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c)))))))))
                  (eqSymm
                    Nat
                    (add (mul c a) (add (add 1 (fst positive)) (mul c (fst ab))))
                    (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                    (eqTrans
                      Nat
                      (add (mul c a) (add (add 1 (fst positive)) (mul c (fst ab))))
                      (add (mul a c) (add (add 1 (fst positive)) (mul c (fst ab))))
                      (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                      (addCongLeft
                        (mul c a)
                        (mul a c)
                        (add (add 1 (fst positive)) (mul c (fst ab)))
                        (eqTrans
                          Nat
                          (mul c a)
                          (mul c a)
                          (mul a c)
                          (mulCongLeft c c a (refl Nat c))
                          (eqTrans
                            Nat
                            (mul c a)
                            (mul c a)
                            (mul a c)
                            (mulCongRight a a c (refl Nat a))
                            (mulComm c a))))
                      (eqTrans
                        Nat
                        (add (mul a c) (add (add 1 (fst positive)) (mul c (fst ab))))
                        (add (mul a c) (add 1 (add (mul (fst ab) c) (fst positive))))
                        (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                        (addCongRight
                          (add (add 1 (fst positive)) (mul c (fst ab)))
                          (add 1 (add (mul (fst ab) c) (fst positive)))
                          (mul a c)
                          (eqTrans
                            Nat
                            (add (add 1 (fst positive)) (mul c (fst ab)))
                            (add (add 1 (fst positive)) (mul c (fst ab)))
                            (add 1 (add (mul (fst ab) c) (fst positive)))
                            (addCongLeft
                              (add 1 (fst positive))
                              (add 1 (fst positive))
                              (mul c (fst ab))
                              (eqTrans
                                Nat
                                (add 1 (fst positive))
                                (add 1 (fst positive))
                                (add 1 (fst positive))
                                (addCongLeft 1 1 (fst positive) (refl Nat 1))
                                (eqTrans
                                  Nat
                                  (add 1 (fst positive))
                                  (add 1 (fst positive))
                                  (add 1 (fst positive))
                                  (addCongRight
                                    (fst positive)
                                    (fst positive)
                                    1
                                    (refl Nat (fst positive)))
                                  (refl Nat (add 1 (fst positive))))))
                            (eqTrans
                              Nat
                              (add (add 1 (fst positive)) (mul c (fst ab)))
                              (add (add 1 (fst positive)) (mul (fst ab) c))
                              (add 1 (add (mul (fst ab) c) (fst positive)))
                              (addCongRight
                                (mul c (fst ab))
                                (mul (fst ab) c)
                                (add 1 (fst positive))
                                (eqTrans
                                  Nat
                                  (mul c (fst ab))
                                  (mul c (fst ab))
                                  (mul (fst ab) c)
                                  (mulCongLeft c c (fst ab) (refl Nat c))
                                  (eqTrans
                                    Nat
                                    (mul c (fst ab))
                                    (mul c (fst ab))
                                    (mul (fst ab) c)
                                    (mulCongRight (fst ab) (fst ab) c (refl Nat (fst ab)))
                                    (mulComm c (fst ab)))))
                              (eqTrans
                                Nat
                                (add (add 1 (fst positive)) (mul (fst ab) c))
                                (add 1 (add (fst positive) (mul (fst ab) c)))
                                (add 1 (add (mul (fst ab) c) (fst positive)))
                                (addAssoc 1 (fst positive) (mul (fst ab) c))
                                (eqTrans
                                  Nat
                                  (add 1 (add (fst positive) (mul (fst ab) c)))
                                  (add 1 (add (mul (fst ab) c) (fst positive)))
                                  (add 1 (add (mul (fst ab) c) (fst positive)))
                                  (addCongRight
                                    (add (fst positive) (mul (fst ab) c))
                                    (add (mul (fst ab) c) (fst positive))
                                    1
                                    (addComm (fst positive) (mul (fst ab) c)))
                                  (refl Nat (add 1 (add (mul (fst ab) c) (fst positive)))))))))
                        (eqTrans
                          Nat
                          (add (mul a c) (add 1 (add (mul (fst ab) c) (fst positive))))
                          (add 1 (add (mul a c) (add (mul (fst ab) c) (fst positive))))
                          (add 1 (add (mul (fst ab) c) (add (fst positive) (mul a c))))
                          (eqTrans
                            Nat
                            (add (mul a c) (add 1 (add (mul (fst ab) c) (fst positive))))
                            (add (add (mul a c) 1) (add (mul (fst ab) c) (fst positive)))
                            (add 1 (add (mul a c) (add (mul (fst ab) c) (fst positive))))
                            (eqSymm
                              Nat
                              (add (add (mul a c) 1) (add (mul (fst ab) c) (fst positive)))
                              (add (mul a c) (add 1 (add (mul (fst ab) c) (fst positive))))
                              (addAssoc (mul a c) 1 (add (mul (fst ab) c) (fst positive))))
                            (eqTrans
                              Nat
                              (add (add (mul a c) 1) (add (mul (fst ab) c) (fst positive)))
                              (add (add 1 (mul a c)) (add (mul (fst ab) c) (fst positive)))
                              (add 1 (add (mul a c) (add (mul (fst ab) c) (fst positive))))
                              (addCongLeft
                                (add (mul a c) 1)
                                (add 1 (mul a c))
                                (add (mul (fst ab) c) (fst positive))
                                (addComm (mul a c) 1))
                              (addAssoc 1 (mul a c) (add (mul (fst ab) c) (fst positive)))))
                          (addCongRight
                            (add (mul a c) (add (mul (fst ab) c) (fst positive)))
                            (add (mul (fst ab) c) (add (fst positive) (mul a c)))
                            1
                            (eqTrans
                              Nat
                              (add (mul a c) (add (mul (fst ab) c) (fst positive)))
                              (add (mul (fst ab) c) (add (mul a c) (fst positive)))
                              (add (mul (fst ab) c) (add (fst positive) (mul a c)))
                              (eqTrans
                                Nat
                                (add (mul a c) (add (mul (fst ab) c) (fst positive)))
                                (add (add (mul a c) (mul (fst ab) c)) (fst positive))
                                (add (mul (fst ab) c) (add (mul a c) (fst positive)))
                                (eqSymm
                                  Nat
                                  (add (add (mul a c) (mul (fst ab) c)) (fst positive))
                                  (add (mul a c) (add (mul (fst ab) c) (fst positive)))
                                  (addAssoc (mul a c) (mul (fst ab) c) (fst positive)))
                                (eqTrans
                                  Nat
                                  (add (add (mul a c) (mul (fst ab) c)) (fst positive))
                                  (add (add (mul (fst ab) c) (mul a c)) (fst positive))
                                  (add (mul (fst ab) c) (add (mul a c) (fst positive)))
                                  (addCongLeft
                                    (add (mul a c) (mul (fst ab) c))
                                    (add (mul (fst ab) c) (mul a c))
                                    (fst positive)
                                    (addComm (mul a c) (mul (fst ab) c)))
                                  (addAssoc (mul (fst ab) c) (mul a c) (fst positive))))
                              (addCongRight
                                (add (mul a c) (fst positive))
                                (add (fst positive) (mul a c))
                                (mul (fst ab) c)
                                (addComm (mul a c) (fst positive))))))))))
                (eqTrans
                  Nat
                  (add (mul c a) (add (add 1 (fst positive)) (mul c (fst ab))))
                  (add (mul c a) (add c (mul c (fst ab))))
                  (mul c b)
                  (congr
                    Nat
                    Nat
                    (lam (v : Nat) (add (mul c a) (add v (mul c (fst ab)))))
                    (add 1 (fst positive))
                    c
                    (snd positive))
                  (eqTrans
                    Nat
                    (add (mul c a) (add c (mul c (fst ab))))
                    (mul c (add (succ a) (fst ab)))
                    (mul c b)
                    (eqTrans
                      Nat
                      (add (mul c a) (add c (mul c (fst ab))))
                      (add (mul (fst ab) c) (add (mul a c) c))
                      (mul c (add (succ a) (fst ab)))
                      (eqTrans
                        Nat
                        (add (mul c a) (add c (mul c (fst ab))))
                        (add (mul a c) (add c (mul c (fst ab))))
                        (add (mul (fst ab) c) (add (mul a c) c))
                        (addCongLeft
                          (mul c a)
                          (mul a c)
                          (add c (mul c (fst ab)))
                          (eqTrans
                            Nat
                            (mul c a)
                            (mul c a)
                            (mul a c)
                            (mulCongLeft c c a (refl Nat c))
                            (eqTrans
                              Nat
                              (mul c a)
                              (mul c a)
                              (mul a c)
                              (mulCongRight a a c (refl Nat a))
                              (mulComm c a))))
                        (eqTrans
                          Nat
                          (add (mul a c) (add c (mul c (fst ab))))
                          (add (mul a c) (add (mul (fst ab) c) c))
                          (add (mul (fst ab) c) (add (mul a c) c))
                          (addCongRight
                            (add c (mul c (fst ab)))
                            (add (mul (fst ab) c) c)
                            (mul a c)
                            (eqTrans
                              Nat
                              (add c (mul c (fst ab)))
                              (add c (mul c (fst ab)))
                              (add (mul (fst ab) c) c)
                              (addCongLeft c c (mul c (fst ab)) (refl Nat c))
                              (eqTrans
                                Nat
                                (add c (mul c (fst ab)))
                                (add c (mul (fst ab) c))
                                (add (mul (fst ab) c) c)
                                (addCongRight
                                  (mul c (fst ab))
                                  (mul (fst ab) c)
                                  c
                                  (eqTrans
                                    Nat
                                    (mul c (fst ab))
                                    (mul c (fst ab))
                                    (mul (fst ab) c)
                                    (mulCongLeft c c (fst ab) (refl Nat c))
                                    (eqTrans
                                      Nat
                                      (mul c (fst ab))
                                      (mul c (fst ab))
                                      (mul (fst ab) c)
                                      (mulCongRight (fst ab) (fst ab) c (refl Nat (fst ab)))
                                      (mulComm c (fst ab)))))
                                (addComm c (mul (fst ab) c)))))
                          (eqTrans
                            Nat
                            (add (mul a c) (add (mul (fst ab) c) c))
                            (add (mul (fst ab) c) (add (mul a c) c))
                            (add (mul (fst ab) c) (add (mul a c) c))
                            (eqTrans
                              Nat
                              (add (mul a c) (add (mul (fst ab) c) c))
                              (add (add (mul a c) (mul (fst ab) c)) c)
                              (add (mul (fst ab) c) (add (mul a c) c))
                              (eqSymm
                                Nat
                                (add (add (mul a c) (mul (fst ab) c)) c)
                                (add (mul a c) (add (mul (fst ab) c) c))
                                (addAssoc (mul a c) (mul (fst ab) c) c))
                              (eqTrans
                                Nat
                                (add (add (mul a c) (mul (fst ab) c)) c)
                                (add (add (mul (fst ab) c) (mul a c)) c)
                                (add (mul (fst ab) c) (add (mul a c) c))
                                (addCongLeft
                                  (add (mul a c) (mul (fst ab) c))
                                  (add (mul (fst ab) c) (mul a c))
                                  c
                                  (addComm (mul a c) (mul (fst ab) c)))
                                (addAssoc (mul (fst ab) c) (mul a c) c)))
                            (addCongRight
                              (add (mul a c) c)
                              (add (mul a c) c)
                              (mul (fst ab) c)
                              (refl Nat (add (mul a c) c))))))
                      (eqSymm
                        Nat
                        (mul c (add (succ a) (fst ab)))
                        (add (mul (fst ab) c) (add (mul a c) c))
                        (eqTrans
                          Nat
                          (mul c (add (succ a) (fst ab)))
                          (mul c (add (succ a) (fst ab)))
                          (add (mul (fst ab) c) (add (mul a c) c))
                          (mulCongLeft c c (add (succ a) (fst ab)) (refl Nat c))
                          (eqTrans
                            Nat
                            (mul c (add (succ a) (fst ab)))
                            (mul c (add 1 (add (fst ab) a)))
                            (add (mul (fst ab) c) (add (mul a c) c))
                            (mulCongRight
                              (add (succ a) (fst ab))
                              (add 1 (add (fst ab) a))
                              c
                              (eqTrans
                                Nat
                                (add (succ a) (fst ab))
                                (add (add 1 a) (fst ab))
                                (add 1 (add (fst ab) a))
                                (addCongLeft
                                  (succ a)
                                  (add 1 a)
                                  (fst ab)
                                  (eqTrans
                                    Nat
                                    (succ a)
                                    (add a 1)
                                    (add 1 a)
                                    (addCongLeft a a 1 (refl Nat a))
                                    (addComm a 1)))
                                (eqTrans
                                  Nat
                                  (add (add 1 a) (fst ab))
                                  (add (add 1 a) (fst ab))
                                  (add 1 (add (fst ab) a))
                                  (addCongRight (fst ab) (fst ab) (add 1 a) (refl Nat (fst ab)))
                                  (eqTrans
                                    Nat
                                    (add (add 1 a) (fst ab))
                                    (add 1 (add a (fst ab)))
                                    (add 1 (add (fst ab) a))
                                    (addAssoc 1 a (fst ab))
                                    (eqTrans
                                      Nat
                                      (add 1 (add a (fst ab)))
                                      (add 1 (add (fst ab) a))
                                      (add 1 (add (fst ab) a))
                                      (addCongRight
                                        (add a (fst ab))
                                        (add (fst ab) a)
                                        1
                                        (addComm a (fst ab)))
                                      (refl Nat (add 1 (add (fst ab) a))))))))
                            (eqTrans
                              Nat
                              (mul c (add 1 (add (fst ab) a)))
                              (add (mul c 1) (mul c (add (fst ab) a)))
                              (add (mul (fst ab) c) (add (mul a c) c))
                              (mulAddRight c 1 (add (fst ab) a))
                              (eqTrans
                                Nat
                                (add (mul c 1) (mul c (add (fst ab) a)))
                                (add c (mul c (add (fst ab) a)))
                                (add (mul (fst ab) c) (add (mul a c) c))
                                (addCongLeft
                                  (mul c 1)
                                  c
                                  (mul c (add (fst ab) a))
                                  (mulOneRight c))
                                (eqTrans
                                  Nat
                                  (add c (mul c (add (fst ab) a)))
                                  (add c (add (mul (fst ab) c) (mul a c)))
                                  (add (mul (fst ab) c) (add (mul a c) c))
                                  (addCongRight
                                    (mul c (add (fst ab) a))
                                    (add (mul (fst ab) c) (mul a c))
                                    c
                                    (eqTrans
                                      Nat
                                      (mul c (add (fst ab) a))
                                      (add (mul c (fst ab)) (mul c a))
                                      (add (mul (fst ab) c) (mul a c))
                                      (mulAddRight c (fst ab) a)
                                      (eqTrans
                                        Nat
                                        (add (mul c (fst ab)) (mul c a))
                                        (add (mul (fst ab) c) (mul c a))
                                        (add (mul (fst ab) c) (mul a c))
                                        (addCongLeft
                                          (mul c (fst ab))
                                          (mul (fst ab) c)
                                          (mul c a)
                                          (mulComm c (fst ab)))
                                        (eqTrans
                                          Nat
                                          (add (mul (fst ab) c) (mul c a))
                                          (add (mul (fst ab) c) (mul a c))
                                          (add (mul (fst ab) c) (mul a c))
                                          (addCongRight
                                            (mul c a)
                                            (mul a c)
                                            (mul (fst ab) c)
                                            (mulComm c a))
                                          (refl Nat (add (mul (fst ab) c) (mul a c)))))))
                                  (eqTrans
                                    Nat
                                    (add c (add (mul (fst ab) c) (mul a c)))
                                    (add (mul (fst ab) c) (add c (mul a c)))
                                    (add (mul (fst ab) c) (add (mul a c) c))
                                    (eqTrans
                                      Nat
                                      (add c (add (mul (fst ab) c) (mul a c)))
                                      (add (add c (mul (fst ab) c)) (mul a c))
                                      (add (mul (fst ab) c) (add c (mul a c)))
                                      (eqSymm
                                        Nat
                                        (add (add c (mul (fst ab) c)) (mul a c))
                                        (add c (add (mul (fst ab) c) (mul a c)))
                                        (addAssoc c (mul (fst ab) c) (mul a c)))
                                      (eqTrans
                                        Nat
                                        (add (add c (mul (fst ab) c)) (mul a c))
                                        (add (add (mul (fst ab) c) c) (mul a c))
                                        (add (mul (fst ab) c) (add c (mul a c)))
                                        (addCongLeft
                                          (add c (mul (fst ab) c))
                                          (add (mul (fst ab) c) c)
                                          (mul a c)
                                          (addComm c (mul (fst ab) c)))
                                        (addAssoc (mul (fst ab) c) c (mul a c))))
                                    (addCongRight
                                      (add c (mul a c))
                                      (add (mul a c) c)
                                      (mul (fst ab) c)
                                      (addComm c (mul a c)))))))))))
                    (mulCongRight (add (succ a) (fst ab)) b c (snd ab))))))))))))

; Cancel a positive multiplier in a non-strict order comparison.
(def mulLeCancel
  (pi (a : Nat)
    (pi (b : Nat)
      (pi (c : Nat) (pi (positive : (Le 1 c)) (pi (h : (Le (mul c a) (mul c b))) (Le a b))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (positive : (Le 1 c))
          (lam (h : (Le (mul c a) (mul c b)))
            (sumRec
              (lam (_case : (Sum (Le a b) (Lt b a))) (Le a b))
              (lam (ab : (Le a b)) ab)
              (lam (ba : (Lt b a))
                (emptyRec
                  (Le a b)
                  (notLtLe (mul c b) (mul c a) (mulLtMono b a c positive ba) h)))
              (leOrGt a b))))))))

; Cancel a positive multiplier in an equality.
(def mulCancel
  (pi (a : Nat)
    (pi (b : Nat)
      (pi (c : Nat)
        (pi (positive : (Le 1 c)) (pi (e : (Eq Nat (mul c a) (mul c b))) (Eq Nat a b))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (positive : (Le 1 c))
          (lam (e : (Eq Nat (mul c a) (mul c b)))
            (leAntisymm
              a
              b
              (mulLeCancel
                a
                b
                c
                positive
                (transportData
                  (lam (v : Nat) (Le (mul c a) v))
                  (mul c a)
                  (mul c b)
                  e
                  (leRefl (mul c a))))
              (mulLeCancel
                b
                a
                c
                positive
                (transportData
                  (lam (v : Nat) (Le (mul c b) v))
                  (mul c b)
                  (mul c a)
                  (eqSymm Nat (mul c a) (mul c b) e)
                  (leRefl (mul c b)))))))))))

