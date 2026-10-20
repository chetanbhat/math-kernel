; Standard primality and Euclid's lemma, proved using Bezout. No axioms.

(def Prime
  (pi (p : Nat) (Type 0))
  (lam (p : Nat)
    (Sigma (_proof : (Lt 1 p))
      (pi (d : Nat) (pi (dp : (Divides d p)) (Sum (Eq Nat d 1) (Eq Nat d p)))))))

; Distribute the multiplier across the left Bezout expression.
(def euclidBezoutProductLeft
  (pi (p : Nat)
    (pi (a : Nat)
      (pi (b : Nat)
        (pi (u : Nat)
          (pi (v : Nat)
            (Eq
              Nat
              (add b (add (mul p (mul u b)) (mul (mul a b) v)))
              (mul (add 1 (add (mul p u) (mul a v))) b)))))))
  (intro (intro (intro (intro (intro (ring)))))))

; Distribute the multiplier across the right Bezout expression.
(def euclidBezoutProductRight
  (pi (p : Nat)
    (pi (a : Nat)
      (pi (b : Nat)
        (pi (x : Nat)
          (pi (y : Nat)
            (Eq Nat (mul (add (mul p x) (mul a y)) b) (add (mul p (mul x b)) (mul (mul a b) y))))))))
  (intro (intro (intro (intro (intro (ring)))))))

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
                                            (euclidBezoutProductLeft p a b u v)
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
                                                (euclidBezoutProductRight p a b x y)))))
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

