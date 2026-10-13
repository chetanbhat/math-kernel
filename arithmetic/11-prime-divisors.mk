; A witnessed prime/composite decision and the existence of prime divisors.

(def DivisorOkay
  (pi (d : Nat) (pi (n : Nat) Prop))
  (lam (d : Nat) (lam (n : Nat) (pi (dn : (Divides d n)) (Sum (Eq Nat d 1) (Eq Nat d n))))))
(def BadDivisor
  (pi (d : Nat) (pi (n : Nat) (Type 0)))
  (lam (d : Nat)
    (lam (n : Nat)
      (Sigma (_proof__ : (Divides d n))
        (Sigma (_proof_ : (pi (_proof : (Eq Nat d 1)) Empty))
          (pi (_proof : (Eq Nat d n)) Empty))))))
(def Composite
  (pi (n : Nat) (Type 0))
  (lam (n : Nat)
    (Sigma (d : Nat)
      (Sigma (k : Nat)
        (Sigma (_proof_ : (Lt 1 d)) (Sigma (_proof : (Lt 1 k)) (Eq Nat (mul d k) n)))))))

; A divisor is harmless (one or n), or an explicit proper divisor is found.
(def checkDivisor
  (pi (d : Nat) (pi (n : Nat) (Sum (DivisorOkay d n) (BadDivisor d n))))
  (lam (d : Nat)
    (lam (n : Nat)
      (sumRec
        (lam (_case : (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty)))
          (Sum (DivisorOkay d n) (BadDivisor d n)))
        (lam (dn : (Divides d n))
          (sumRec
            (lam (_case : (Sum (Eq Nat d 1) (pi (_proof : (Eq Nat d 1)) Empty)))
              (Sum (DivisorOkay d n) (BadDivisor d n)))
            (lam (d1 : (Eq Nat d 1))
              (inl
                (Sum (DivisorOkay d n) (BadDivisor d n))
                (lam (unused : (Divides d n)) (inl (Sum (Eq Nat d 1) (Eq Nat d n)) d1))))
            (lam (d1_ne : (pi (_proof : (Eq Nat d 1)) Empty))
              (sumRec
                (lam (_case : (Sum (Eq Nat d n) (pi (_proof : (Eq Nat d n)) Empty)))
                  (Sum (DivisorOkay d n) (BadDivisor d n)))
                (lam (dn_eq : (Eq Nat d n))
                  (inl
                    (Sum (DivisorOkay d n) (BadDivisor d n))
                    (lam (unused : (Divides d n)) (inr (Sum (Eq Nat d 1) (Eq Nat d n)) dn_eq))))
                (lam (dn_ne : (pi (_proof : (Eq Nat d n)) Empty))
                  (inr
                    (Sum (DivisorOkay d n) (BadDivisor d n))
                    (pair
                      (BadDivisor d n)
                      dn
                      (pair
                        (Sigma (_proof_ : (pi (_proof : (Eq Nat d 1)) Empty))
                          (pi (_proof : (Eq Nat d n)) Empty))
                        d1_ne
                        dn_ne))))
                (eqDec d n)))
            (eqDec d 1)))
        (lam (no_div : (pi (_proof : (Divides d n)) Empty))
          (inl
            (Sum (DivisorOkay d n) (BadDivisor d n))
            (lam (dn : (Divides d n)) (emptyRec (Sum (Eq Nat d 1) (Eq Nat d n)) (no_div dn)))))
        (dividesDec d n)))))

; A factor of a positive n is strictly smaller when its cofactor is not one.
(def factorProperBound
  (pi (d : Nat)
    (pi (k : Nat)
      (pi (n : Nat)
        (pi (positive : (Le 1 n))
          (pi (e : (Eq Nat (mul d k) n))
            (pi (k_ne_one : (pi (_proof : (Eq Nat k 1)) Empty)) (Lt d n)))))))
  (lam (d : Nat)
    (lam (k : Nat)
      (lam (n : Nat)
        (lam (positive : (Le 1 n))
          (lam (e : (Eq Nat (mul d k) n))
            (lam (k_ne_one : (pi (_proof : (Eq Nat k 1)) Empty))
              (leNeLt
                d
                n
                (divisorBound d n positive (pair (Divides d n) k e))
                (lam (dn_eq : (Eq Nat d n))
                  (k_ne_one
                    (mulCancel
                      k
                      1
                      d
                      (divisorPositive d n positive (pair (Divides d n) k e))
                      (eqTrans
                        Nat
                        (mul d k)
                        n
                        (mul d 1)
                        e
                        (eqTrans
                          Nat
                          n
                          d
                          (mul d 1)
                          (eqSymm Nat d n dn_eq)
                          (eqSymm Nat (mul d 1) d (mulOneRight d)))))))))))))))

; Every n>1 is prime or has a product decomposition into two factors greater than one.
(def primeOrComposite
  (pi (n : Nat) (pi (greater_one : (Lt 1 n)) (Sum (Prime n) (Composite n))))
  (lam (n : Nat)
    (lam (greater_one : (Lt 1 n))
      (sumRec
        (lam
          (_case
            :
            (Sum
              (pi (d : Nat) (pi (bound : (Le d n)) (DivisorOkay d n)))
              (Sigma (d : Nat) (BadDivisor d n))))
          (Sum (Prime n) (Composite n)))
        (lam (all : (pi (d : Nat) (pi (bound : (Le d n)) (DivisorOkay d n))))
          (inl
            (Sum (Prime n) (Composite n))
            (pair
              (Prime n)
              greater_one
              (lam (d : Nat)
                (lam (dn : (Divides d n))
                  (all d (divisorBound d n (ltToLe 1 n greater_one) dn) dn))))))
        (lam (witness : (Sigma (d : Nat) (BadDivisor d n)))
          (let (d : Nat := (fst witness))
            (let (bad : (BadDivisor d n) := (snd witness))
              (let (k : Nat := (fst (fst bad)))
                (inr
                  (Sum (Prime n) (Composite n))
                  (pair
                    (Composite n)
                    d
                    (pair
                      (Sigma (ck : Nat)
                        (Sigma (_proof_ : (Lt 1 d))
                          (Sigma (_proof : (Lt 1 ck)) (Eq Nat (mul d ck) n))))
                      k
                      (pair
                        (Sigma (_proof_ : (Lt 1 d))
                          (Sigma (_proof : (Lt 1 k)) (Eq Nat (mul d k) n)))
                        (leNeLt
                          1
                          d
                          (divisorPositive d n (ltToLe 1 n greater_one) (fst bad))
                          (lam (one_d : (Eq Nat 1 d)) ((fst (snd bad)) (eqSymm Nat 1 d one_d))))
                        (pair
                          (Sigma (_proof : (Lt 1 k)) (Eq Nat (mul d k) n))
                          (leNeLt
                            1
                            k
                            (dividesQuotientPositive d n (ltToLe 1 n greater_one) (fst bad))
                            (lam (one_k : (Eq Nat 1 k))
                              ((lam (k1 : (Eq Nat k 1)) ((snd (snd bad)) (eqTrans Nat d (mul d 1) n (eqSymm Nat (mul d 1) d (mulOneRight d)) (eqTrans Nat (mul d 1) (mul d k) n (mulCongRight 1 k d (eqSymm Nat k 1 k1)) (snd (fst bad))))))
                                (eqSymm Nat 1 k one_k))))
                          (snd (fst bad)))))))))))
        (boundedAlternatives
          (lam (d : Nat) (DivisorOkay d n))
          (lam (d : Nat) (BadDivisor d n))
          (lam (d : Nat) (checkDivisor d n))
          n)))))

; Every natural n>1 has a prime divisor, with no assumed prime-existence axiom.
(def existsPrimeDivisor
  (pi (n : Nat)
    (pi (gt : (Lt 1 n)) (Sigma (p : Nat) (Sigma (_proof : (Prime p)) (Divides p n)))))
  (lam (n : Nat)
    (strongInduction
      (lam (w : Nat)
        (pi (gt : (Lt 1 w)) (Sigma (p : Nat) (Sigma (_proof : (Prime p)) (Divides p w)))))
      (lam (n : Nat)
        (lam
          (rec
            :
            (pi (j : Nat)
              (pi (smaller : (Lt j n))
                (pi (gt : (Lt 1 j))
                  (Sigma (p : Nat) (Sigma (_proof : (Prime p)) (Divides p j)))))))
          (lam (gt : (Lt 1 n))
            (sumRec
              (lam (_case : (Sum (Prime n) (Composite n)))
                (Sigma (p : Nat) (Sigma (_proof : (Prime p)) (Divides p n))))
              (lam (hn : (Prime n))
                (pair
                  (Sigma (p : Nat) (Sigma (_proof : (Prime p)) (Divides p n)))
                  n
                  (pair (Sigma (_proof : (Prime n)) (Divides n n)) hn (dividesRefl n))))
              (lam (cn : (Composite n))
                (let (d : Nat := (fst cn))
                  (let
                    (composite
                      :
                      (Sigma (k : Nat)
                        (Sigma (_proof_ : (Lt 1 d))
                          (Sigma (_proof : (Lt 1 k)) (Eq Nat (mul d k) n))))
                      :=
                      (snd cn))
                    (let (k : Nat := (fst composite))
                      (let
                        (smaller_prime
                          :
                          (Sigma (p : Nat) (Sigma (_proof : (Prime p)) (Divides p d)))
                          :=
                          (rec
                            d
                            (factorProperBound
                              d
                              k
                              n
                              (ltToLe 1 n gt)
                              (snd (snd (snd composite)))
                              (lam (k1 : (Eq Nat k 1))
                                (ltIrrefl
                                  1
                                  (transportData
                                    (lam (w : Nat) (Lt 1 w))
                                    k
                                    1
                                    k1
                                    (fst (snd (snd composite)))))))
                            (fst (snd composite))))
                        (pair
                          (Sigma (p : Nat) (Sigma (_proof : (Prime p)) (Divides p n)))
                          (fst smaller_prime)
                          (pair
                            (Sigma (_proof : (Prime (fst smaller_prime)))
                              (Divides (fst smaller_prime) n))
                            (fst (snd smaller_prime))
                            (dividesTrans
                              (fst smaller_prime)
                              d
                              n
                              (snd (snd smaller_prime))
                              (pair (Divides d n) k (snd (snd (snd composite))))))))))))
              (primeOrComposite n gt)))))
      n)))

