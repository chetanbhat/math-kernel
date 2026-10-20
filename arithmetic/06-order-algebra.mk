; Order under addition and multiplication. No axioms.

; a <= a+b.
(def leAddRight
  (pi (a : Nat) (pi (b : Nat) (Le a (add a b))))
  (lam (a : Nat) (lam (b : Nat) (pair (Le a (add a b)) b (refl Nat (add a b))))))

; b <= a+b.
(def leAddLeft
  (pi (a : Nat) (pi (b : Nat) (Le b (add a b))))
  (lam (a : Nat) (lam (b : Nat) (pair (Le b (add a b)) a (addComm b a)))))

; Strict order implies non-strict order, using the checked ring tactic
; for the additive witness rearrangement.
(def ltToLe
  (pi (a : Nat) (pi (b : Nat) (pi (h : (Lt a b)) (Le a b))))
  (intro
    (intro
      (intro
        (change
          (Prop.Exists (k : Nat) (Eq Nat (add a k) b))
          (exists (succ (fst h)) (trans (add (succ a) (fst h)) ring (snd h))))))))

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

; A positive multiplier gives a<=a*b, with ring normalizing
; the witness equality before the checked congruence step.
(def leMulPositive
  (pi (a : Nat) (pi (b : Nat) (pi (positive : (Le 1 b)) (Le a (mul a b)))))
  (intro
    (intro
      (intro
        (change
          (Prop.Exists (k : Nat) (Eq Nat (add a k) (mul a b)))
          (exists
            (mul a (fst positive))
            (trans
              (mul a (add 1 (fst positive)))
              ring
              (mulCongRight (add 1 (fst positive)) b a (snd positive)))))))))

; A positive multiplier preserves strict order. Ring checks both
; polynomial rearrangements; congruence transports the supplied witnesses.
(def mulLtMono
  (pi (a : Nat)
    (pi (b : Nat)
      (pi (c : Nat) (pi (positive : (Le 1 c)) (pi (ab : (Lt a b)) (Lt (mul c a) (mul c b)))))))
  (intro
    (intro
      (intro
        (intro
          (intro
            (change
              (Prop.Exists (k : Nat) (Eq Nat (add (succ (mul c a)) k) (mul c b)))
              (exists
                (add (fst positive) (mul c (fst ab)))
                (trans
                  (add (mul c a) (add (add 1 (fst positive)) (mul c (fst ab))))
                  ring
                  (trans
                    (add (mul c a) (add c (mul c (fst ab))))
                    (congr
                      Nat
                      Nat
                      (lam (v : Nat) (add (mul c a) (add v (mul c (fst ab)))))
                      (add 1 (fst positive))
                      c
                      (snd positive))
                    (trans
                      (mul c (add (succ a) (fst ab)))
                      ring
                      (mulCongRight (add (succ a) (fst ab)) b c (snd ab)))))))))))))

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

