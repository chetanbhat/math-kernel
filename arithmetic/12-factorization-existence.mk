; Finite sequences are a length and a Nat->Nat function; no new datatype.
; Values outside the declared length do not contribute to a product.

(def Sequence (Type 0) (pi (i : Nat) Nat))
(def Cons
  (pi (p : Nat) (pi (f : Sequence) Sequence))
  (lam (p : Nat)
    (lam (f : Sequence)
      (lam (i : Nat)
        (natRec (lam (_ : Nat) Nat) p (lam (j : Nat) (lam (unused : Nat) (f j))) i)))))
(def Prod
  (pi (len : Nat) (pi (f : Sequence) Nat))
  (lam (len : Nat)
    (lam (f : Sequence)
      (natRec (lam (_ : Nat) Nat) 1 (lam (i : Nat) (lam (r : Nat) (mul r (f i)))) len))))
(def AllPrime
  (pi (len : Nat) (pi (f : Sequence) (Type 0)))
  (lam (len : Nat) (lam (f : Sequence) (pi (i : Nat) (pi (bound : (Lt i len)) (Prime (f i)))))))
(def Factorization
  (pi (n : Nat) (Type 0))
  (lam (n : Nat)
    (Sigma (len : Nat)
      (Sigma (f : Sequence) (Sigma (_proof : (AllPrime len f)) (Eq Nat (Prod len f) n))))))

; The empty sequence has no non-prime entries.
(def allPrimeEmpty
  (pi (f : Sequence) (AllPrime zero f))
  (lam (f : Sequence)
    (lam (i : Nat) (lam (bound : (Lt i zero)) (emptyRec (Prime (f i)) (notSuccLeZero i bound))))))

; The empty product is the factorization of one.
(def factorizationOne
  (Factorization 1)
  (pair
    (Factorization 1)
    zero
    (pair
      (Sigma (sf : Sequence) (Sigma (_proof : (AllPrime zero sf)) (Eq Nat (Prod zero sf) 1)))
      (lam (i : Nat) zero)
      (pair
        (Sigma (_proof : (AllPrime zero (lam (i : Nat) zero)))
          (Eq Nat (Prod zero (lam (i : Nat) zero)) 1))
        (allPrimeEmpty (lam (i : Nat) zero))
        (refl Nat 1)))))

; Prepending p multiplies a finite sequence product by p.
(def prodCons
  (pi (len : Nat)
    (pi (p : Nat)
      (pi (f : Sequence) (Eq Nat (Prod (succ len) (Cons p f)) (mul p (Prod len f))))))
  (lam (len : Nat)
    (lam (p : Nat)
      (lam (f : Sequence)
        (natRec
          (lam (v : Nat) (Eq Nat (Prod (succ v) (Cons p f)) (mul p (Prod v f))))
          (eqTrans
            Nat
            (mul 1 p)
            p
            (mul p 1)
            (mulOneLeft p)
            (eqSymm Nat (mul p 1) p (mulOneRight p)))
          (lam (k : Nat)
            (lam (ih : (Eq Nat (Prod (succ k) (Cons p f)) (mul p (Prod k f))))
              (eqTrans
                Nat
                (mul (Prod (succ k) (Cons p f)) (f k))
                (mul (mul p (Prod k f)) (f k))
                (mul p (mul (Prod k f) (f k)))
                (mulCongLeft (Prod (succ k) (Cons p f)) (mul p (Prod k f)) (f k) ih)
                (mulAssoc p (Prod k f) (f k)))))
          len)))))

; Prepending a prime preserves primality of every in-range entry.
(def allPrimeCons
  (pi (len : Nat)
    (pi (p : Nat)
      (pi (f : Sequence)
        (pi (hp : (Prime p)) (pi (all : (AllPrime len f)) (AllPrime (succ len) (Cons p f)))))))
  (lam (len : Nat)
    (lam (p : Nat)
      (lam (f : Sequence)
        (lam (hp : (Prime p))
          (lam (all : (AllPrime len f))
            (lam (i : Nat)
              (natRec
                (lam (v : Nat) (pi (bound : (Lt v (succ len))) (Prime ((Cons p f) v))))
                (lam (bound : (Lt zero (succ len))) hp)
                (lam (j : Nat)
                  (lam (ih : (pi (bound : (Lt j (succ len))) (Prime ((Cons p f) j))))
                    (lam (bound : (Lt (succ j) (succ len))) (all j (lePred (succ j) len bound)))))
                i))))))))

; Extend a checked factorization of k to a checked factorization of p*k.
(def factorizationCons
  (pi (p : Nat)
    (pi (k : Nat)
      (pi (n : Nat)
        (pi (hp : (Prime p))
          (pi (fk : (Factorization k)) (pi (e : (Eq Nat (mul p k) n)) (Factorization n)))))))
  (lam (p : Nat)
    (lam (k : Nat)
      (lam (n : Nat)
        (lam (hp : (Prime p))
          (lam (fk : (Factorization k))
            (lam (e : (Eq Nat (mul p k) n))
              (let (L : Nat := (fst fk))
                (let (F : Sequence := (fst (snd fk)))
                  (pair
                    (Factorization n)
                    (succ L)
                    (pair
                      (Sigma (sf : Sequence)
                        (Sigma (_proof : (AllPrime (succ L) sf)) (Eq Nat (Prod (succ L) sf) n)))
                      (Cons p F)
                      (pair
                        (Sigma (_proof : (AllPrime (succ L) (Cons p F)))
                          (Eq Nat (Prod (succ L) (Cons p F)) n))
                        (allPrimeCons L p F hp (fst (snd (snd fk))))
                        (eqTrans
                          Nat
                          (Prod (succ L) (Cons p F))
                          (mul p (Prod L F))
                          n
                          (prodCons L p F)
                          (eqTrans
                            Nat
                            (mul p (Prod L F))
                            (mul p k)
                            n
                            (mulCongRight (Prod L F) k p (snd (snd (snd fk))))
                            e))))))))))))))

; Every positive natural admits a finite prime factorization; one has the empty product.
(def factorizationExistsPositive
  (pi (n : Nat) (pi (positive : (Le 1 n)) (Factorization n)))
  (lam (n : Nat)
    (strongInduction
      (lam (v : Nat) (pi (positive : (Le 1 v)) (Factorization v)))
      (lam (n : Nat)
        (lam
          (rec
            :
            (pi (j : Nat)
              (pi (smaller : (Lt j n)) (pi (positive : (Le 1 j)) (Factorization j)))))
          (lam (positive : (Le 1 n))
            (sumRec
              (lam (_case : (Sum (Eq Nat n 1) (pi (_proof : (Eq Nat n 1)) Empty)))
                (Factorization n))
              (lam (n1 : (Eq Nat n 1))
                (transportData
                  (lam (v : Nat) (Factorization v))
                  1
                  n
                  (eqSymm Nat n 1 n1)
                  factorizationOne))
              (lam (ne_one : (pi (_proof : (Eq Nat n 1)) Empty))
                (let
                  (pd
                    :
                    (Sigma (w : Nat) (Sigma (_proof : (Prime w)) (Divides w n)))
                    :=
                    (existsPrimeDivisor
                      n
                      (leNeLt
                        1
                        n
                        positive
                        (lam (one_n : (Eq Nat 1 n)) (ne_one (eqSymm Nat 1 n one_n))))))
                  (let (p : Nat := (fst pd))
                    (let (k : Nat := (fst (snd (snd pd))))
                      (factorizationCons
                        p
                        k
                        n
                        (fst (snd pd))
                        (rec
                          k
                          (factorProperBound
                            k
                            p
                            n
                            positive
                            (eqTrans
                              Nat
                              (mul k p)
                              (mul p k)
                              n
                              (mulComm k p)
                              (snd (snd (snd pd))))
                            (primeNotOne p (fst (snd pd))))
                          (dividesQuotientPositive p n positive (snd (snd pd))))
                        (snd (snd (snd pd))))))))
              (eqDec n 1)))))
      n)))

; Existence half of the fundamental theorem of arithmetic, for every n>1.
(def primeFactorizationExists
  (pi (n : Nat) (pi (greater_one : (Lt 1 n)) (Factorization n)))
  (lam (n : Nat)
    (lam (greater_one : (Lt 1 n)) (factorizationExistsPositive n (ltToLe 1 n greater_one)))))

