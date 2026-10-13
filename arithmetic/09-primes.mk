; Standard primality and Euclid's lemma, proved using Bezout. No axioms.

(def Prime
  (pi (p : Nat) (Type 0))
  (lam (p : Nat)
    (Sigma (_proof : (Lt 1 p))
      (pi (d : Nat) (pi (dp : (Divides d p)) (Sum (Eq Nat d 1) (Eq Nat d p)))))))

; Every prime is positive.
(def primePositive
  (pi (p : Nat) (pi (hp : (Prime p)) (Le 1 p)))
  (lam (p : Nat) (lam (hp : (Prime p)) (ltToLe 1 p (fst hp)))))

; One is not prime.
(def primeNotOne
  (pi (p : Nat) (pi (hp : (Prime p)) (pi (_proof : (Eq Nat p 1)) Empty)))
  (lam (p : Nat)
    (lam (hp : (Prime p))
      (lam (e : (Eq Nat p 1))
        (ltIrrefl 1 (transportData (lam (v : Nat) (Lt 1 v)) p 1 e (fst hp)))))))

; Euclid: a prime dividing a*b divides a or b, for all natural a,b.
(def euclidLemma
  (pi (p : Nat)
    (pi (a : Nat)
      (pi (b : Nat)
        (pi (hp : (Prime p))
          (pi (pab : (Divides p (mul a b))) (Sum (Divides p a) (Divides p b)))))))
  (lam (p : Nat)
    (lam (a : Nat)
      (lam (b : Nat)
        (lam (hp : (Prime p))
          (lam (pab : (Divides p (mul a b)))
            (let (gc : (GcdCertificate p a) := (gcdWitness p a))
              (let (g : Nat := (fst gc))
                (let (be : (Bezout p a g) := (snd (snd (snd gc))))
                  (let (u : Nat := (fst be))
                    (let (v : Nat := (fst (snd be)))
                      (let (x : Nat := (fst (snd (snd be))))
                        (let (y : Nat := (fst (snd (snd (snd be)))))
                          (let
                            (be_eq
                              :
                              (Eq
                                Nat
                                (add g (add (mul p u) (mul a v)))
                                (add (mul p x) (mul a y)))
                              :=
                              (snd (snd (snd (snd be)))))
                            (sumRec
                              (lam (_case : (Sum (Eq Nat g 1) (Eq Nat g p)))
                                (Sum (Divides p a) (Divides p b)))
                              (lam (g1 : (Eq Nat g 1))
                                (inr
                                  (Sum (Divides p a) (Divides p b))
                                  (dividesDifference
                                    p
                                    (primePositive p hp)
                                    (add (mul p (mul u b)) (mul (mul a b) v))
                                    b
                                    (dividesAdd
                                      p
                                      (mul p (mul u b))
                                      (mul (mul a b) v)
                                      (dividesMul p p (mul u b) (dividesRefl p))
                                      (dividesMul p (mul a b) v pab))
                                    (transportData
                                      (lam (w : Nat) (Divides p w))
                                      (add (mul p (mul x b)) (mul (mul a b) y))
                                      (add (add (mul p (mul u b)) (mul (mul a b) v)) b)
                                      (eqTrans
                                        Nat
                                        (add (mul p (mul x b)) (mul (mul a b) y))
                                        (add b (add (mul p (mul u b)) (mul (mul a b) v)))
                                        (add (add (mul p (mul u b)) (mul (mul a b) v)) b)
                                        (eqSymm
                                          Nat
                                          (add b (add (mul p (mul u b)) (mul (mul a b) v)))
                                          (add (mul p (mul x b)) (mul (mul a b) y))
                                          (eqTrans
                                            Nat
                                            (add b (add (mul p (mul u b)) (mul (mul a b) v)))
                                            (mul (add 1 (add (mul p u) (mul a v))) b)
                                            (add (mul p (mul x b)) (mul (mul a b) y))
                                            (eqTrans
                                              Nat
                                              (add b (add (mul p (mul u b)) (mul (mul a b) v)))
                                              (add (mul a (mul b v)) (add b (mul b (mul p u))))
                                              (mul (add 1 (add (mul p u) (mul a v))) b)
                                              (eqTrans
                                                Nat
                                                (add
                                                  b
                                                  (add (mul p (mul u b)) (mul (mul a b) v)))
                                                (add
                                                  b
                                                  (add (mul p (mul u b)) (mul (mul a b) v)))
                                                (add
                                                  (mul a (mul b v))
                                                  (add b (mul b (mul p u))))
                                                (addCongLeft
                                                  b
                                                  b
                                                  (add (mul p (mul u b)) (mul (mul a b) v))
                                                  (refl Nat b))
                                                (eqTrans
                                                  Nat
                                                  (add
                                                    b
                                                    (add (mul p (mul u b)) (mul (mul a b) v)))
                                                  (add
                                                    b
                                                    (add (mul a (mul b v)) (mul b (mul p u))))
                                                  (add
                                                    (mul a (mul b v))
                                                    (add b (mul b (mul p u))))
                                                  (addCongRight
                                                    (add (mul p (mul u b)) (mul (mul a b) v))
                                                    (add (mul a (mul b v)) (mul b (mul p u)))
                                                    b
                                                    (eqTrans
                                                      Nat
                                                      (add (mul p (mul u b)) (mul (mul a b) v))
                                                      (add (mul b (mul p u)) (mul (mul a b) v))
                                                      (add (mul a (mul b v)) (mul b (mul p u)))
                                                      (addCongLeft
                                                        (mul p (mul u b))
                                                        (mul b (mul p u))
                                                        (mul (mul a b) v)
                                                        (eqTrans
                                                          Nat
                                                          (mul p (mul u b))
                                                          (mul p (mul u b))
                                                          (mul b (mul p u))
                                                          (mulCongLeft
                                                            p
                                                            p
                                                            (mul u b)
                                                            (refl Nat p))
                                                          (eqTrans
                                                            Nat
                                                            (mul p (mul u b))
                                                            (mul p (mul b u))
                                                            (mul b (mul p u))
                                                            (mulCongRight
                                                              (mul u b)
                                                              (mul b u)
                                                              p
                                                              (eqTrans
                                                                Nat
                                                                (mul u b)
                                                                (mul u b)
                                                                (mul b u)
                                                                (mulCongLeft u u b (refl Nat u))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul u b)
                                                                  (mul u b)
                                                                  (mul b u)
                                                                  (mulCongRight
                                                                    b
                                                                    b
                                                                    u
                                                                    (refl Nat b))
                                                                  (mulComm u b))))
                                                            (eqTrans
                                                              Nat
                                                              (mul p (mul b u))
                                                              (mul b (mul p u))
                                                              (mul b (mul p u))
                                                              (eqTrans
                                                                Nat
                                                                (mul p (mul b u))
                                                                (mul (mul p b) u)
                                                                (mul b (mul p u))
                                                                (eqSymm
                                                                  Nat
                                                                  (mul (mul p b) u)
                                                                  (mul p (mul b u))
                                                                  (mulAssoc p b u))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul (mul p b) u)
                                                                  (mul (mul b p) u)
                                                                  (mul b (mul p u))
                                                                  (mulCongLeft
                                                                    (mul p b)
                                                                    (mul b p)
                                                                    u
                                                                    (mulComm p b))
                                                                  (mulAssoc b p u)))
                                                              (mulCongRight
                                                                (mul p u)
                                                                (mul p u)
                                                                b
                                                                (refl Nat (mul p u)))))))
                                                      (eqTrans
                                                        Nat
                                                        (add
                                                          (mul b (mul p u))
                                                          (mul (mul a b) v))
                                                        (add
                                                          (mul b (mul p u))
                                                          (mul a (mul b v)))
                                                        (add
                                                          (mul a (mul b v))
                                                          (mul b (mul p u)))
                                                        (addCongRight
                                                          (mul (mul a b) v)
                                                          (mul a (mul b v))
                                                          (mul b (mul p u))
                                                          (eqTrans
                                                            Nat
                                                            (mul (mul a b) v)
                                                            (mul (mul a b) v)
                                                            (mul a (mul b v))
                                                            (mulCongLeft
                                                              (mul a b)
                                                              (mul a b)
                                                              v
                                                              (eqTrans
                                                                Nat
                                                                (mul a b)
                                                                (mul a b)
                                                                (mul a b)
                                                                (mulCongLeft a a b (refl Nat a))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul a b)
                                                                  (mul a b)
                                                                  (mul a b)
                                                                  (mulCongRight
                                                                    b
                                                                    b
                                                                    a
                                                                    (refl Nat b))
                                                                  (refl Nat (mul a b)))))
                                                            (eqTrans
                                                              Nat
                                                              (mul (mul a b) v)
                                                              (mul (mul a b) v)
                                                              (mul a (mul b v))
                                                              (mulCongRight
                                                                v
                                                                v
                                                                (mul a b)
                                                                (refl Nat v))
                                                              (eqTrans
                                                                Nat
                                                                (mul (mul a b) v)
                                                                (mul a (mul b v))
                                                                (mul a (mul b v))
                                                                (mulAssoc a b v)
                                                                (eqTrans
                                                                  Nat
                                                                  (mul a (mul b v))
                                                                  (mul a (mul b v))
                                                                  (mul a (mul b v))
                                                                  (mulCongRight
                                                                    (mul b v)
                                                                    (mul b v)
                                                                    a
                                                                    (refl Nat (mul b v)))
                                                                  (refl Nat (mul a (mul b v))))))))
                                                        (addComm
                                                          (mul b (mul p u))
                                                          (mul a (mul b v))))))
                                                  (eqTrans
                                                    Nat
                                                    (add
                                                      b
                                                      (add (mul a (mul b v)) (mul b (mul p u))))
                                                    (add
                                                      (mul a (mul b v))
                                                      (add b (mul b (mul p u))))
                                                    (add
                                                      (mul a (mul b v))
                                                      (add b (mul b (mul p u))))
                                                    (eqTrans
                                                      Nat
                                                      (add
                                                        b
                                                        (add
                                                          (mul a (mul b v))
                                                          (mul b (mul p u))))
                                                      (add
                                                        (add b (mul a (mul b v)))
                                                        (mul b (mul p u)))
                                                      (add
                                                        (mul a (mul b v))
                                                        (add b (mul b (mul p u))))
                                                      (eqSymm
                                                        Nat
                                                        (add
                                                          (add b (mul a (mul b v)))
                                                          (mul b (mul p u)))
                                                        (add
                                                          b
                                                          (add
                                                            (mul a (mul b v))
                                                            (mul b (mul p u))))
                                                        (addAssoc
                                                          b
                                                          (mul a (mul b v))
                                                          (mul b (mul p u))))
                                                      (eqTrans
                                                        Nat
                                                        (add
                                                          (add b (mul a (mul b v)))
                                                          (mul b (mul p u)))
                                                        (add
                                                          (add (mul a (mul b v)) b)
                                                          (mul b (mul p u)))
                                                        (add
                                                          (mul a (mul b v))
                                                          (add b (mul b (mul p u))))
                                                        (addCongLeft
                                                          (add b (mul a (mul b v)))
                                                          (add (mul a (mul b v)) b)
                                                          (mul b (mul p u))
                                                          (addComm b (mul a (mul b v))))
                                                        (addAssoc
                                                          (mul a (mul b v))
                                                          b
                                                          (mul b (mul p u)))))
                                                    (addCongRight
                                                      (add b (mul b (mul p u)))
                                                      (add b (mul b (mul p u)))
                                                      (mul a (mul b v))
                                                      (refl Nat (add b (mul b (mul p u))))))))
                                              (eqSymm
                                                Nat
                                                (mul (add 1 (add (mul p u) (mul a v))) b)
                                                (add
                                                  (mul a (mul b v))
                                                  (add b (mul b (mul p u))))
                                                (eqTrans
                                                  Nat
                                                  (mul (add 1 (add (mul p u) (mul a v))) b)
                                                  (mul (add 1 (add (mul a v) (mul p u))) b)
                                                  (add
                                                    (mul a (mul b v))
                                                    (add b (mul b (mul p u))))
                                                  (mulCongLeft
                                                    (add 1 (add (mul p u) (mul a v)))
                                                    (add 1 (add (mul a v) (mul p u)))
                                                    b
                                                    (eqTrans
                                                      Nat
                                                      (add 1 (add (mul p u) (mul a v)))
                                                      (add 1 (add (mul p u) (mul a v)))
                                                      (add 1 (add (mul a v) (mul p u)))
                                                      (addCongLeft
                                                        1
                                                        1
                                                        (add (mul p u) (mul a v))
                                                        (refl Nat 1))
                                                      (eqTrans
                                                        Nat
                                                        (add 1 (add (mul p u) (mul a v)))
                                                        (add 1 (add (mul a v) (mul p u)))
                                                        (add 1 (add (mul a v) (mul p u)))
                                                        (addCongRight
                                                          (add (mul p u) (mul a v))
                                                          (add (mul a v) (mul p u))
                                                          1
                                                          (eqTrans
                                                            Nat
                                                            (add (mul p u) (mul a v))
                                                            (add (mul p u) (mul a v))
                                                            (add (mul a v) (mul p u))
                                                            (addCongLeft
                                                              (mul p u)
                                                              (mul p u)
                                                              (mul a v)
                                                              (eqTrans
                                                                Nat
                                                                (mul p u)
                                                                (mul p u)
                                                                (mul p u)
                                                                (mulCongLeft p p u (refl Nat p))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul p u)
                                                                  (mul p u)
                                                                  (mul p u)
                                                                  (mulCongRight
                                                                    u
                                                                    u
                                                                    p
                                                                    (refl Nat u))
                                                                  (refl Nat (mul p u)))))
                                                            (eqTrans
                                                              Nat
                                                              (add (mul p u) (mul a v))
                                                              (add (mul p u) (mul a v))
                                                              (add (mul a v) (mul p u))
                                                              (addCongRight
                                                                (mul a v)
                                                                (mul a v)
                                                                (mul p u)
                                                                (eqTrans
                                                                  Nat
                                                                  (mul a v)
                                                                  (mul a v)
                                                                  (mul a v)
                                                                  (mulCongLeft
                                                                    a
                                                                    a
                                                                    v
                                                                    (refl Nat a))
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul a v)
                                                                    (mul a v)
                                                                    (mul a v)
                                                                    (mulCongRight
                                                                      v
                                                                      v
                                                                      a
                                                                      (refl Nat v))
                                                                    (refl Nat (mul a v)))))
                                                              (addComm (mul p u) (mul a v)))))
                                                        (refl
                                                          Nat
                                                          (add 1 (add (mul a v) (mul p u)))))))
                                                  (eqTrans
                                                    Nat
                                                    (mul (add 1 (add (mul a v) (mul p u))) b)
                                                    (mul (add 1 (add (mul a v) (mul p u))) b)
                                                    (add
                                                      (mul a (mul b v))
                                                      (add b (mul b (mul p u))))
                                                    (mulCongRight
                                                      b
                                                      b
                                                      (add 1 (add (mul a v) (mul p u)))
                                                      (refl Nat b))
                                                    (eqTrans
                                                      Nat
                                                      (mul (add 1 (add (mul a v) (mul p u))) b)
                                                      (add
                                                        (mul 1 b)
                                                        (mul (add (mul a v) (mul p u)) b))
                                                      (add
                                                        (mul a (mul b v))
                                                        (add b (mul b (mul p u))))
                                                      (mulAddLeft 1 (add (mul a v) (mul p u)) b)
                                                      (eqTrans
                                                        Nat
                                                        (add
                                                          (mul 1 b)
                                                          (mul (add (mul a v) (mul p u)) b))
                                                        (add
                                                          b
                                                          (mul (add (mul a v) (mul p u)) b))
                                                        (add
                                                          (mul a (mul b v))
                                                          (add b (mul b (mul p u))))
                                                        (addCongLeft
                                                          (mul 1 b)
                                                          b
                                                          (mul (add (mul a v) (mul p u)) b)
                                                          (mulOneLeft b))
                                                        (eqTrans
                                                          Nat
                                                          (add
                                                            b
                                                            (mul (add (mul a v) (mul p u)) b))
                                                          (add
                                                            b
                                                            (add
                                                              (mul a (mul b v))
                                                              (mul b (mul p u))))
                                                          (add
                                                            (mul a (mul b v))
                                                            (add b (mul b (mul p u))))
                                                          (addCongRight
                                                            (mul (add (mul a v) (mul p u)) b)
                                                            (add
                                                              (mul a (mul b v))
                                                              (mul b (mul p u)))
                                                            b
                                                            (eqTrans
                                                              Nat
                                                              (mul (add (mul a v) (mul p u)) b)
                                                              (add
                                                                (mul (mul a v) b)
                                                                (mul (mul p u) b))
                                                              (add
                                                                (mul a (mul b v))
                                                                (mul b (mul p u)))
                                                              (mulAddLeft (mul a v) (mul p u) b)
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  (mul (mul a v) b)
                                                                  (mul (mul p u) b))
                                                                (add
                                                                  (mul a (mul b v))
                                                                  (mul (mul p u) b))
                                                                (add
                                                                  (mul a (mul b v))
                                                                  (mul b (mul p u)))
                                                                (addCongLeft
                                                                  (mul (mul a v) b)
                                                                  (mul a (mul b v))
                                                                  (mul (mul p u) b)
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul (mul a v) b)
                                                                    (mul a (mul v b))
                                                                    (mul a (mul b v))
                                                                    (mulAssoc a v b)
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul a (mul v b))
                                                                      (mul a (mul b v))
                                                                      (mul a (mul b v))
                                                                      (mulCongRight
                                                                        (mul v b)
                                                                        (mul b v)
                                                                        a
                                                                        (mulComm v b))
                                                                      (refl
                                                                        Nat
                                                                        (mul a (mul b v))))))
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    (mul a (mul b v))
                                                                    (mul (mul p u) b))
                                                                  (add
                                                                    (mul a (mul b v))
                                                                    (mul b (mul p u)))
                                                                  (add
                                                                    (mul a (mul b v))
                                                                    (mul b (mul p u)))
                                                                  (addCongRight
                                                                    (mul (mul p u) b)
                                                                    (mul b (mul p u))
                                                                    (mul a (mul b v))
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul (mul p u) b)
                                                                      (mul p (mul u b))
                                                                      (mul b (mul p u))
                                                                      (mulAssoc p u b)
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul p (mul u b))
                                                                        (mul p (mul b u))
                                                                        (mul b (mul p u))
                                                                        (mulCongRight
                                                                          (mul u b)
                                                                          (mul b u)
                                                                          p
                                                                          (mulComm u b))
                                                                        (eqTrans
                                                                          Nat
                                                                          (mul p (mul b u))
                                                                          (mul b (mul p u))
                                                                          (mul b (mul p u))
                                                                          (eqTrans
                                                                            Nat
                                                                            (mul p (mul b u))
                                                                            (mul (mul p b) u)
                                                                            (mul b (mul p u))
                                                                            (eqSymm
                                                                              Nat
                                                                              (mul (mul p b) u)
                                                                              (mul p (mul b u))
                                                                              (mulAssoc p b u))
                                                                            (eqTrans
                                                                              Nat
                                                                              (mul (mul p b) u)
                                                                              (mul (mul b p) u)
                                                                              (mul b (mul p u))
                                                                              (mulCongLeft
                                                                                (mul p b)
                                                                                (mul b p)
                                                                                u
                                                                                (mulComm p b))
                                                                              (mulAssoc b p u)))
                                                                          (mulCongRight
                                                                            (mul p u)
                                                                            (mul p u)
                                                                            b
                                                                            (refl Nat (mul p u)))))))
                                                                  (refl
                                                                    Nat
                                                                    (add
                                                                      (mul a (mul b v))
                                                                      (mul b (mul p u))))))))
                                                          (eqTrans
                                                            Nat
                                                            (add
                                                              b
                                                              (add
                                                                (mul a (mul b v))
                                                                (mul b (mul p u))))
                                                            (add
                                                              (mul a (mul b v))
                                                              (add b (mul b (mul p u))))
                                                            (add
                                                              (mul a (mul b v))
                                                              (add b (mul b (mul p u))))
                                                            (eqTrans
                                                              Nat
                                                              (add
                                                                b
                                                                (add
                                                                  (mul a (mul b v))
                                                                  (mul b (mul p u))))
                                                              (add
                                                                (add b (mul a (mul b v)))
                                                                (mul b (mul p u)))
                                                              (add
                                                                (mul a (mul b v))
                                                                (add b (mul b (mul p u))))
                                                              (eqSymm
                                                                Nat
                                                                (add
                                                                  (add b (mul a (mul b v)))
                                                                  (mul b (mul p u)))
                                                                (add
                                                                  b
                                                                  (add
                                                                    (mul a (mul b v))
                                                                    (mul b (mul p u))))
                                                                (addAssoc
                                                                  b
                                                                  (mul a (mul b v))
                                                                  (mul b (mul p u))))
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  (add b (mul a (mul b v)))
                                                                  (mul b (mul p u)))
                                                                (add
                                                                  (add (mul a (mul b v)) b)
                                                                  (mul b (mul p u)))
                                                                (add
                                                                  (mul a (mul b v))
                                                                  (add b (mul b (mul p u))))
                                                                (addCongLeft
                                                                  (add b (mul a (mul b v)))
                                                                  (add (mul a (mul b v)) b)
                                                                  (mul b (mul p u))
                                                                  (addComm b (mul a (mul b v))))
                                                                (addAssoc
                                                                  (mul a (mul b v))
                                                                  b
                                                                  (mul b (mul p u)))))
                                                            (addCongRight
                                                              (add b (mul b (mul p u)))
                                                              (add b (mul b (mul p u)))
                                                              (mul a (mul b v))
                                                              (refl
                                                                Nat
                                                                (add b (mul b (mul p u)))))))))))))
                                            (eqTrans
                                              Nat
                                              (mul (add 1 (add (mul p u) (mul a v))) b)
                                              (mul (add g (add (mul p u) (mul a v))) b)
                                              (add (mul p (mul x b)) (mul (mul a b) y))
                                              (congr
                                                Nat
                                                Nat
                                                (lam (w : Nat)
                                                  (mul (add w (add (mul p u) (mul a v))) b))
                                                1
                                                g
                                                (eqSymm Nat g 1 g1))
                                              (eqTrans
                                                Nat
                                                (mul (add g (add (mul p u) (mul a v))) b)
                                                (mul (add (mul p x) (mul a y)) b)
                                                (add (mul p (mul x b)) (mul (mul a b) y))
                                                (mulCongLeft
                                                  (add g (add (mul p u) (mul a v)))
                                                  (add (mul p x) (mul a y))
                                                  b
                                                  be_eq)
                                                (eqTrans
                                                  Nat
                                                  (mul (add (mul p x) (mul a y)) b)
                                                  (add (mul a (mul b y)) (mul b (mul p x)))
                                                  (add (mul p (mul x b)) (mul (mul a b) y))
                                                  (eqTrans
                                                    Nat
                                                    (mul (add (mul p x) (mul a y)) b)
                                                    (mul (add (mul a y) (mul p x)) b)
                                                    (add (mul a (mul b y)) (mul b (mul p x)))
                                                    (mulCongLeft
                                                      (add (mul p x) (mul a y))
                                                      (add (mul a y) (mul p x))
                                                      b
                                                      (eqTrans
                                                        Nat
                                                        (add (mul p x) (mul a y))
                                                        (add (mul p x) (mul a y))
                                                        (add (mul a y) (mul p x))
                                                        (addCongLeft
                                                          (mul p x)
                                                          (mul p x)
                                                          (mul a y)
                                                          (eqTrans
                                                            Nat
                                                            (mul p x)
                                                            (mul p x)
                                                            (mul p x)
                                                            (mulCongLeft p p x (refl Nat p))
                                                            (eqTrans
                                                              Nat
                                                              (mul p x)
                                                              (mul p x)
                                                              (mul p x)
                                                              (mulCongRight x x p (refl Nat x))
                                                              (refl Nat (mul p x)))))
                                                        (eqTrans
                                                          Nat
                                                          (add (mul p x) (mul a y))
                                                          (add (mul p x) (mul a y))
                                                          (add (mul a y) (mul p x))
                                                          (addCongRight
                                                            (mul a y)
                                                            (mul a y)
                                                            (mul p x)
                                                            (eqTrans
                                                              Nat
                                                              (mul a y)
                                                              (mul a y)
                                                              (mul a y)
                                                              (mulCongLeft a a y (refl Nat a))
                                                              (eqTrans
                                                                Nat
                                                                (mul a y)
                                                                (mul a y)
                                                                (mul a y)
                                                                (mulCongRight
                                                                  y
                                                                  y
                                                                  a
                                                                  (refl Nat y))
                                                                (refl Nat (mul a y)))))
                                                          (addComm (mul p x) (mul a y)))))
                                                    (eqTrans
                                                      Nat
                                                      (mul (add (mul a y) (mul p x)) b)
                                                      (mul (add (mul a y) (mul p x)) b)
                                                      (add (mul a (mul b y)) (mul b (mul p x)))
                                                      (mulCongRight
                                                        b
                                                        b
                                                        (add (mul a y) (mul p x))
                                                        (refl Nat b))
                                                      (eqTrans
                                                        Nat
                                                        (mul (add (mul a y) (mul p x)) b)
                                                        (add
                                                          (mul (mul a y) b)
                                                          (mul (mul p x) b))
                                                        (add
                                                          (mul a (mul b y))
                                                          (mul b (mul p x)))
                                                        (mulAddLeft (mul a y) (mul p x) b)
                                                        (eqTrans
                                                          Nat
                                                          (add
                                                            (mul (mul a y) b)
                                                            (mul (mul p x) b))
                                                          (add
                                                            (mul a (mul b y))
                                                            (mul (mul p x) b))
                                                          (add
                                                            (mul a (mul b y))
                                                            (mul b (mul p x)))
                                                          (addCongLeft
                                                            (mul (mul a y) b)
                                                            (mul a (mul b y))
                                                            (mul (mul p x) b)
                                                            (eqTrans
                                                              Nat
                                                              (mul (mul a y) b)
                                                              (mul a (mul y b))
                                                              (mul a (mul b y))
                                                              (mulAssoc a y b)
                                                              (eqTrans
                                                                Nat
                                                                (mul a (mul y b))
                                                                (mul a (mul b y))
                                                                (mul a (mul b y))
                                                                (mulCongRight
                                                                  (mul y b)
                                                                  (mul b y)
                                                                  a
                                                                  (mulComm y b))
                                                                (refl Nat (mul a (mul b y))))))
                                                          (eqTrans
                                                            Nat
                                                            (add
                                                              (mul a (mul b y))
                                                              (mul (mul p x) b))
                                                            (add
                                                              (mul a (mul b y))
                                                              (mul b (mul p x)))
                                                            (add
                                                              (mul a (mul b y))
                                                              (mul b (mul p x)))
                                                            (addCongRight
                                                              (mul (mul p x) b)
                                                              (mul b (mul p x))
                                                              (mul a (mul b y))
                                                              (eqTrans
                                                                Nat
                                                                (mul (mul p x) b)
                                                                (mul p (mul x b))
                                                                (mul b (mul p x))
                                                                (mulAssoc p x b)
                                                                (eqTrans
                                                                  Nat
                                                                  (mul p (mul x b))
                                                                  (mul p (mul b x))
                                                                  (mul b (mul p x))
                                                                  (mulCongRight
                                                                    (mul x b)
                                                                    (mul b x)
                                                                    p
                                                                    (mulComm x b))
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul p (mul b x))
                                                                    (mul b (mul p x))
                                                                    (mul b (mul p x))
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul p (mul b x))
                                                                      (mul (mul p b) x)
                                                                      (mul b (mul p x))
                                                                      (eqSymm
                                                                        Nat
                                                                        (mul (mul p b) x)
                                                                        (mul p (mul b x))
                                                                        (mulAssoc p b x))
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul (mul p b) x)
                                                                        (mul (mul b p) x)
                                                                        (mul b (mul p x))
                                                                        (mulCongLeft
                                                                          (mul p b)
                                                                          (mul b p)
                                                                          x
                                                                          (mulComm p b))
                                                                        (mulAssoc b p x)))
                                                                    (mulCongRight
                                                                      (mul p x)
                                                                      (mul p x)
                                                                      b
                                                                      (refl Nat (mul p x)))))))
                                                            (refl
                                                              Nat
                                                              (add
                                                                (mul a (mul b y))
                                                                (mul b (mul p x)))))))))
                                                  (eqSymm
                                                    Nat
                                                    (add (mul p (mul x b)) (mul (mul a b) y))
                                                    (add (mul a (mul b y)) (mul b (mul p x)))
                                                    (eqTrans
                                                      Nat
                                                      (add (mul p (mul x b)) (mul (mul a b) y))
                                                      (add (mul b (mul p x)) (mul (mul a b) y))
                                                      (add (mul a (mul b y)) (mul b (mul p x)))
                                                      (addCongLeft
                                                        (mul p (mul x b))
                                                        (mul b (mul p x))
                                                        (mul (mul a b) y)
                                                        (eqTrans
                                                          Nat
                                                          (mul p (mul x b))
                                                          (mul p (mul x b))
                                                          (mul b (mul p x))
                                                          (mulCongLeft
                                                            p
                                                            p
                                                            (mul x b)
                                                            (refl Nat p))
                                                          (eqTrans
                                                            Nat
                                                            (mul p (mul x b))
                                                            (mul p (mul b x))
                                                            (mul b (mul p x))
                                                            (mulCongRight
                                                              (mul x b)
                                                              (mul b x)
                                                              p
                                                              (eqTrans
                                                                Nat
                                                                (mul x b)
                                                                (mul x b)
                                                                (mul b x)
                                                                (mulCongLeft x x b (refl Nat x))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul x b)
                                                                  (mul x b)
                                                                  (mul b x)
                                                                  (mulCongRight
                                                                    b
                                                                    b
                                                                    x
                                                                    (refl Nat b))
                                                                  (mulComm x b))))
                                                            (eqTrans
                                                              Nat
                                                              (mul p (mul b x))
                                                              (mul b (mul p x))
                                                              (mul b (mul p x))
                                                              (eqTrans
                                                                Nat
                                                                (mul p (mul b x))
                                                                (mul (mul p b) x)
                                                                (mul b (mul p x))
                                                                (eqSymm
                                                                  Nat
                                                                  (mul (mul p b) x)
                                                                  (mul p (mul b x))
                                                                  (mulAssoc p b x))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul (mul p b) x)
                                                                  (mul (mul b p) x)
                                                                  (mul b (mul p x))
                                                                  (mulCongLeft
                                                                    (mul p b)
                                                                    (mul b p)
                                                                    x
                                                                    (mulComm p b))
                                                                  (mulAssoc b p x)))
                                                              (mulCongRight
                                                                (mul p x)
                                                                (mul p x)
                                                                b
                                                                (refl Nat (mul p x)))))))
                                                      (eqTrans
                                                        Nat
                                                        (add
                                                          (mul b (mul p x))
                                                          (mul (mul a b) y))
                                                        (add
                                                          (mul b (mul p x))
                                                          (mul a (mul b y)))
                                                        (add
                                                          (mul a (mul b y))
                                                          (mul b (mul p x)))
                                                        (addCongRight
                                                          (mul (mul a b) y)
                                                          (mul a (mul b y))
                                                          (mul b (mul p x))
                                                          (eqTrans
                                                            Nat
                                                            (mul (mul a b) y)
                                                            (mul (mul a b) y)
                                                            (mul a (mul b y))
                                                            (mulCongLeft
                                                              (mul a b)
                                                              (mul a b)
                                                              y
                                                              (eqTrans
                                                                Nat
                                                                (mul a b)
                                                                (mul a b)
                                                                (mul a b)
                                                                (mulCongLeft a a b (refl Nat a))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul a b)
                                                                  (mul a b)
                                                                  (mul a b)
                                                                  (mulCongRight
                                                                    b
                                                                    b
                                                                    a
                                                                    (refl Nat b))
                                                                  (refl Nat (mul a b)))))
                                                            (eqTrans
                                                              Nat
                                                              (mul (mul a b) y)
                                                              (mul (mul a b) y)
                                                              (mul a (mul b y))
                                                              (mulCongRight
                                                                y
                                                                y
                                                                (mul a b)
                                                                (refl Nat y))
                                                              (eqTrans
                                                                Nat
                                                                (mul (mul a b) y)
                                                                (mul a (mul b y))
                                                                (mul a (mul b y))
                                                                (mulAssoc a b y)
                                                                (eqTrans
                                                                  Nat
                                                                  (mul a (mul b y))
                                                                  (mul a (mul b y))
                                                                  (mul a (mul b y))
                                                                  (mulCongRight
                                                                    (mul b y)
                                                                    (mul b y)
                                                                    a
                                                                    (refl Nat (mul b y)))
                                                                  (refl Nat (mul a (mul b y))))))))
                                                        (addComm
                                                          (mul b (mul p x))
                                                          (mul a (mul b y)))))))))))
                                        (addComm b (add (mul p (mul u b)) (mul (mul a b) v))))
                                      (dividesAdd
                                        p
                                        (mul p (mul x b))
                                        (mul (mul a b) y)
                                        (dividesMul p p (mul x b) (dividesRefl p))
                                        (dividesMul p (mul a b) y pab))))))
                              (lam (gp : (Eq Nat g p))
                                (inl
                                  (Sum (Divides p a) (Divides p b))
                                  (transportData
                                    (lam (w : Nat) (Divides w a))
                                    g
                                    p
                                    gp
                                    (fst (snd (snd gc))))))
                              ((snd hp) g (fst (snd gc))))))))))))))))))

; A prime dividing another prime is equal to it.
(def primeDividesPrime
  (pi (p : Nat)
    (pi (q : Nat)
      (pi (hp : (Prime p)) (pi (hq : (Prime q)) (pi (pq : (Divides p q)) (Eq Nat p q))))))
  (lam (p : Nat)
    (lam (q : Nat)
      (lam (hp : (Prime p))
        (lam (hq : (Prime q))
          (lam (pq : (Divides p q))
            (sumRec
              (lam (_case : (Sum (Eq Nat p 1) (Eq Nat p q))) (Eq Nat p q))
              (lam (p1 : (Eq Nat p 1)) (emptyRec (Eq Nat p q) (primeNotOne p hp p1)))
              (lam (peqq : (Eq Nat p q)) peqq)
              ((snd hq) p pq))))))))

