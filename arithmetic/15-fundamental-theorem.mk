; The complete fundamental theorem of arithmetic in this kernel.
; Existence supplies prime factors; uniqueness means equal multiplicities
; for every prime, allowing factor order to differ. No axioms.

(def UniqueFactorization
  (pi (n : Nat) Prop)
  (lam (n : Nat)
    (Sigma (len : Nat)
      (Sigma (f : Sequence)
        (And
          (AllPrime len f)
          (And
            (Eq Nat (Prod len f) n)
            (pi (otherLen : Nat)
              (pi (other : Sequence)
                (pi (otherPrime : (AllPrime otherLen other))
                  (pi (otherProduct : (Eq Nat (Prod otherLen other) n))
                    (pi (p : Nat)
                      (pi (hp : (Prime p)) (Eq Nat (Count len f p) (Count otherLen other p))))))))))))))

; Every natural greater than one has a prime factorization, and every other prime factorization has exactly the same multiplicities.
(def fundamentalTheoremArithmetic
  (pi (n : Nat) (pi (greater_one : (Lt 1 n)) (UniqueFactorization n)))
  (lam (n : Nat)
    (lam (greater_one : (Lt 1 n))
      (let (factorization : (Factorization n) := (primeFactorizationExists n greater_one))
        (let (L : Nat := (fst factorization))
          (let (F : Sequence := (fst (snd factorization)))
            (pair
              (UniqueFactorization n)
              L
              (pair
                (Sigma (sf : Sequence)
                  (And
                    (AllPrime L sf)
                    (And
                      (Eq Nat (Prod L sf) n)
                      (pi (M : Nat)
                        (pi (G : Sequence)
                          (pi (allG : (AllPrime M G))
                            (pi (prodG : (Eq Nat (Prod M G) n))
                              (pi (p : Nat)
                                (pi (hp : (Prime p)) (Eq Nat (Count L sf p) (Count M G p)))))))))))
                F
                (pair
                  (And
                    (AllPrime L F)
                    (And
                      (Eq Nat (Prod L F) n)
                      (pi (M : Nat)
                        (pi (G : Sequence)
                          (pi (allG : (AllPrime M G))
                            (pi (prodG : (Eq Nat (Prod M G) n))
                              (pi (p : Nat)
                                (pi (hp : (Prime p)) (Eq Nat (Count L F p) (Count M G p))))))))))
                  (fst (snd (snd factorization)))
                  (pair
                    (And
                      (Eq Nat (Prod L F) n)
                      (pi (M : Nat)
                        (pi (G : Sequence)
                          (pi (allG : (AllPrime M G))
                            (pi (prodG : (Eq Nat (Prod M G) n))
                              (pi (p : Nat)
                                (pi (hp : (Prime p)) (Eq Nat (Count L F p) (Count M G p)))))))))
                    (snd (snd (snd factorization)))
                    (lam (M : Nat)
                      (lam (G : Sequence)
                        (lam (allG : (AllPrime M G))
                          (lam (prodG : (Eq Nat (Prod M G) n))
                            (lam (p : Nat)
                              (lam (hp : (Prime p))
                                (primeMultiplicityUnique
                                  L
                                  F
                                  M
                                  G
                                  (fst (snd (snd factorization)))
                                  allG
                                  (eqTrans
                                    Nat
                                    (Prod L F)
                                    n
                                    (Prod M G)
                                    (snd (snd (snd factorization)))
                                    (eqSymm Nat (Prod M G) n prodG))
                                  p
                                  hp)))))))))))))))))

; Specialize the universal theorem to 12.
(def fundamentalTheoremFor12
  (UniqueFactorization 12)
  (fundamentalTheoremArithmetic 12 (pair (Lt 1 12) 10 (refl Nat 12))))

; Specialize the universal theorem to 60.
(def fundamentalTheoremFor60
  (UniqueFactorization 60)
  (fundamentalTheoremArithmetic 60 (pair (Lt 1 60) 58 (refl Nat 60))))

