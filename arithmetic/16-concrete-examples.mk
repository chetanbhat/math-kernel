; Concrete prime factorizations, certified against the same universal definitions.

(def DividesCheck
  (pi (d : Nat) (pi (n : Nat) Nat))
  (lam (d : Nat)
    (lam (n : Nat)
      (sumRec
        (lam (_ : (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty))) Nat)
        (lam (yes : (Divides d n)) 1)
        (lam (no : (pi (_proof : (Divides d n)) Empty)) zero)
        (dividesDec d n)))))

; A computed zero from DividesCheck yields a full proof that d does not divide n.
(def notDividesCheckSound
  (pi (d : Nat)
    (pi (n : Nat)
      (pi (h : (Eq Nat (DividesCheck d n) zero)) (pi (_proof : (Divides d n)) Empty))))
  (lam (d : Nat)
    (lam (n : Nat)
      (sumRec
        (lam (choice : (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty)))
          (pi
            (h
              :
              (Eq
                Nat
                (sumRec
                  (lam (_case : (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty))) Nat)
                  (lam (yes : (Divides d n)) 1)
                  (lam (no : (pi (_proof : (Divides d n)) Empty)) zero)
                  choice)
                zero))
            (pi (_proof : (Divides d n)) Empty)))
        (lam (dn : (Divides d n))
          (lam (h : (Eq Nat 1 zero))
            (emptyRec (pi (_proof : (Divides d n)) Empty) (succNotZero zero h))))
        (lam (not_dn : (pi (_proof : (Divides d n)) Empty))
          (lam (h : (Eq Nat zero zero)) not_dn))
        (dividesDec d n)))))

; A computed one from DividesCheck yields a full divisibility witness.
(def dividesCheckSound
  (pi (d : Nat) (pi (n : Nat) (pi (h : (Eq Nat (DividesCheck d n) 1)) (Divides d n))))
  (lam (d : Nat)
    (lam (n : Nat)
      (sumRec
        (lam (choice : (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty)))
          (pi
            (h
              :
              (Eq
                Nat
                (sumRec
                  (lam (_case : (Sum (Divides d n) (pi (_proof : (Divides d n)) Empty))) Nat)
                  (lam (yes : (Divides d n)) 1)
                  (lam (no : (pi (_proof : (Divides d n)) Empty)) zero)
                  choice)
                1))
            (Divides d n)))
        (lam (dn : (Divides d n)) (lam (h : (Eq Nat 1 1)) dn))
        (lam (not_dn : (pi (_proof : (Divides d n)) Empty))
          (lam (h : (Eq Nat zero 1)) (emptyRec (Divides d n) (zeroNotSucc zero h))))
        (dividesDec d n)))))

; Primality of 2 proved by bounded divisor cases; proper divisors are rejected by checked division.
(def primeTwo
  (Prime 2)
  (pair
    (Prime 2)
    (pair (Lt 1 2) 0 (refl Nat 2))
    (lam (divisor : Nat)
      (lam (division_witness : (Divides divisor 2))
        (let
          (bound2
            :
            (Le divisor 2)
            :=
            (divisorBound divisor 2 (pair (Le 1 2) 1 (refl Nat 2)) division_witness))
          (sumRec
            (lam (_case : (Sum (Le divisor 1) (Eq Nat divisor 2)))
              (Sum (Eq Nat divisor 1) (Eq Nat divisor 2)))
            (lam (bound1 : (Le divisor 1))
              (sumRec
                (lam (_case : (Sum (Le divisor 0) (Eq Nat divisor 1)))
                  (Sum (Eq Nat divisor 1) (Eq Nat divisor 2)))
                (lam (bound0 : (Le divisor 0))
                  (emptyRec
                    (Sum (Eq Nat divisor 1) (Eq Nat divisor 2))
                    (positiveNeZero
                      divisor
                      (divisorPositive
                        divisor
                        2
                        (pair (Le 1 2) 1 (refl Nat 2))
                        division_witness)
                      (leZeroEq divisor bound0))))
                (lam (divisor_eq : (Eq Nat divisor 1))
                  (inl (Sum (Eq Nat divisor 1) (Eq Nat divisor 2)) divisor_eq))
                (leSuccCases divisor 0 bound1)))
            (lam (divisor_eq : (Eq Nat divisor 2))
              (inr (Sum (Eq Nat divisor 1) (Eq Nat divisor 2)) divisor_eq))
            (leSuccCases divisor 1 bound2)))))))

; Primality of 3 proved by bounded divisor cases; proper divisors are rejected by checked division.
(def primeThree
  (Prime 3)
  (pair
    (Prime 3)
    (pair (Lt 1 3) 1 (refl Nat 3))
    (lam (divisor : Nat)
      (lam (division_witness : (Divides divisor 3))
        (let
          (bound3
            :
            (Le divisor 3)
            :=
            (divisorBound divisor 3 (pair (Le 1 3) 2 (refl Nat 3)) division_witness))
          (sumRec
            (lam (_case : (Sum (Le divisor 2) (Eq Nat divisor 3)))
              (Sum (Eq Nat divisor 1) (Eq Nat divisor 3)))
            (lam (bound2 : (Le divisor 2))
              (sumRec
                (lam (_case : (Sum (Le divisor 1) (Eq Nat divisor 2)))
                  (Sum (Eq Nat divisor 1) (Eq Nat divisor 3)))
                (lam (bound1 : (Le divisor 1))
                  (sumRec
                    (lam (_case : (Sum (Le divisor 0) (Eq Nat divisor 1)))
                      (Sum (Eq Nat divisor 1) (Eq Nat divisor 3)))
                    (lam (bound0 : (Le divisor 0))
                      (emptyRec
                        (Sum (Eq Nat divisor 1) (Eq Nat divisor 3))
                        (positiveNeZero
                          divisor
                          (divisorPositive
                            divisor
                            3
                            (pair (Le 1 3) 2 (refl Nat 3))
                            division_witness)
                          (leZeroEq divisor bound0))))
                    (lam (divisor_eq : (Eq Nat divisor 1))
                      (inl (Sum (Eq Nat divisor 1) (Eq Nat divisor 3)) divisor_eq))
                    (leSuccCases divisor 0 bound1)))
                (lam (divisor_eq : (Eq Nat divisor 2))
                  (emptyRec
                    (Sum (Eq Nat divisor 1) (Eq Nat divisor 3))
                    ((notDividesCheckSound 2 3 (refl Nat zero))
                      (transportData
                        (lam (w : Nat) (Divides w 3))
                        divisor
                        2
                        divisor_eq
                        division_witness))))
                (leSuccCases divisor 1 bound2)))
            (lam (divisor_eq : (Eq Nat divisor 3))
              (inr (Sum (Eq Nat divisor 1) (Eq Nat divisor 3)) divisor_eq))
            (leSuccCases divisor 2 bound3)))))))

; Primality of 5 proved by bounded divisor cases; proper divisors are rejected by checked division.
(def primeFive
  (Prime 5)
  (pair
    (Prime 5)
    (pair (Lt 1 5) 3 (refl Nat 5))
    (lam (divisor : Nat)
      (lam (division_witness : (Divides divisor 5))
        (let
          (bound5
            :
            (Le divisor 5)
            :=
            (divisorBound divisor 5 (pair (Le 1 5) 4 (refl Nat 5)) division_witness))
          (sumRec
            (lam (_case : (Sum (Le divisor 4) (Eq Nat divisor 5)))
              (Sum (Eq Nat divisor 1) (Eq Nat divisor 5)))
            (lam (bound4 : (Le divisor 4))
              (sumRec
                (lam (_case : (Sum (Le divisor 3) (Eq Nat divisor 4)))
                  (Sum (Eq Nat divisor 1) (Eq Nat divisor 5)))
                (lam (bound3 : (Le divisor 3))
                  (sumRec
                    (lam (_case : (Sum (Le divisor 2) (Eq Nat divisor 3)))
                      (Sum (Eq Nat divisor 1) (Eq Nat divisor 5)))
                    (lam (bound2 : (Le divisor 2))
                      (sumRec
                        (lam (_case : (Sum (Le divisor 1) (Eq Nat divisor 2)))
                          (Sum (Eq Nat divisor 1) (Eq Nat divisor 5)))
                        (lam (bound1 : (Le divisor 1))
                          (sumRec
                            (lam (_case : (Sum (Le divisor 0) (Eq Nat divisor 1)))
                              (Sum (Eq Nat divisor 1) (Eq Nat divisor 5)))
                            (lam (bound0 : (Le divisor 0))
                              (emptyRec
                                (Sum (Eq Nat divisor 1) (Eq Nat divisor 5))
                                (positiveNeZero
                                  divisor
                                  (divisorPositive
                                    divisor
                                    5
                                    (pair (Le 1 5) 4 (refl Nat 5))
                                    division_witness)
                                  (leZeroEq divisor bound0))))
                            (lam (divisor_eq : (Eq Nat divisor 1))
                              (inl (Sum (Eq Nat divisor 1) (Eq Nat divisor 5)) divisor_eq))
                            (leSuccCases divisor 0 bound1)))
                        (lam (divisor_eq : (Eq Nat divisor 2))
                          (emptyRec
                            (Sum (Eq Nat divisor 1) (Eq Nat divisor 5))
                            ((notDividesCheckSound 2 5 (refl Nat zero))
                              (transportData
                                (lam (w : Nat) (Divides w 5))
                                divisor
                                2
                                divisor_eq
                                division_witness))))
                        (leSuccCases divisor 1 bound2)))
                    (lam (divisor_eq : (Eq Nat divisor 3))
                      (emptyRec
                        (Sum (Eq Nat divisor 1) (Eq Nat divisor 5))
                        ((notDividesCheckSound 3 5 (refl Nat zero))
                          (transportData
                            (lam (w : Nat) (Divides w 5))
                            divisor
                            3
                            divisor_eq
                            division_witness))))
                    (leSuccCases divisor 2 bound3)))
                (lam (divisor_eq : (Eq Nat divisor 4))
                  (emptyRec
                    (Sum (Eq Nat divisor 1) (Eq Nat divisor 5))
                    ((notDividesCheckSound 4 5 (refl Nat zero))
                      (transportData
                        (lam (w : Nat) (Divides w 5))
                        divisor
                        4
                        divisor_eq
                        division_witness))))
                (leSuccCases divisor 3 bound4)))
            (lam (divisor_eq : (Eq Nat divisor 5))
              (inr (Sum (Eq Nat divisor 1) (Eq Nat divisor 5)) divisor_eq))
            (leSuccCases divisor 4 bound5)))))))

; 12 = 2 * 2 * 3.
(def twelveFactors Sequence (Cons 2 (Cons 2 (Cons 3 (lam (i : Nat) zero)))))
; Every in-range entry is a prime, including repeated entries.
(def twelveAllPrime
  (AllPrime 3 twelveFactors)
  (allPrimeCons
    2
    2
    (Cons 2 (Cons 3 (lam (i : Nat) zero)))
    primeTwo
    (allPrimeCons
      1
      2
      (Cons 3 (lam (i : Nat) zero))
      primeTwo
      (allPrimeCons 0 3 (lam (i : Nat) zero) primeThree (allPrimeEmpty (lam (i : Nat) zero))))))

(check (refl Nat (Prod 3 twelveFactors)) (Eq Nat (Prod 3 twelveFactors) 12))
; 12 = 3 * 2 * 2.
(def twelveReorderedFactors Sequence (Cons 3 (Cons 2 (Cons 2 (lam (i : Nat) zero)))))
; Every in-range entry is a prime, including repeated entries.
(def twelveReorderedAllPrime
  (AllPrime 3 twelveReorderedFactors)
  (allPrimeCons
    2
    3
    (Cons 2 (Cons 2 (lam (i : Nat) zero)))
    primeThree
    (allPrimeCons
      1
      2
      (Cons 2 (lam (i : Nat) zero))
      primeTwo
      (allPrimeCons 0 2 (lam (i : Nat) zero) primeTwo (allPrimeEmpty (lam (i : Nat) zero))))))

(check (refl Nat (Prod 3 twelveReorderedFactors)) (Eq Nat (Prod 3 twelveReorderedFactors) 12))
; 60 = 2 * 2 * 3 * 5.
(def sixtyFactors Sequence (Cons 2 (Cons 2 (Cons 3 (Cons 5 (lam (i : Nat) zero))))))
; Every in-range entry is a prime, including repeated entries.
(def sixtyAllPrime
  (AllPrime 4 sixtyFactors)
  (allPrimeCons
    3
    2
    (Cons 2 (Cons 3 (Cons 5 (lam (i : Nat) zero))))
    primeTwo
    (allPrimeCons
      2
      2
      (Cons 3 (Cons 5 (lam (i : Nat) zero)))
      primeTwo
      (allPrimeCons
        1
        3
        (Cons 5 (lam (i : Nat) zero))
        primeThree
        (allPrimeCons 0 5 (lam (i : Nat) zero) primeFive (allPrimeEmpty (lam (i : Nat) zero)))))))

(check (refl Nat (Prod 4 sixtyFactors)) (Eq Nat (Prod 4 sixtyFactors) 60))
; Specialize uniqueness: reordering 2,2,3 does not change the multiplicity of 2.
(def twelveSameMultiplicityOfTwo
  (Eq Nat (Count 3 twelveFactors 2) (Count 3 twelveReorderedFactors 2))
  (primeMultiplicityUnique
    3
    twelveFactors
    3
    twelveReorderedFactors
    twelveAllPrime
    twelveReorderedAllPrime
    (eqTrans
      Nat
      (Prod 3 twelveFactors)
      12
      (Prod 3 twelveReorderedFactors)
      (refl Nat 12)
      (refl Nat 12))
    2
    primeTwo))

(check (refl Nat (Count 3 twelveFactors 2)) (Eq Nat (Count 3 twelveFactors 2) 2))
(check (refl Nat (Count 3 twelveFactors 3)) (Eq Nat (Count 3 twelveFactors 3) 1))
(check (refl Nat (Count 3 twelveFactors 5)) (Eq Nat (Count 3 twelveFactors 5) zero))
