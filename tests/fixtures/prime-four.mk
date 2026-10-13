; Deliberately invalid primality certificate: 2 divides 4. The kernels must reject it.
; Primality of 4 proved by bounded divisor cases; proper divisors are rejected by checked division.
(def fourIsPrime
  (Prime 4)
  (pair
    (Prime 4)
    (pair (Lt 1 4) 2 (refl Nat 4))
    (lam (divisor : Nat)
      (lam (division_witness : (Divides divisor 4))
        (let
          (bound4
            :
            (Le divisor 4)
            :=
            (divisorBound divisor 4 (pair (Le 1 4) 3 (refl Nat 4)) division_witness))
          (sumRec
            (lam (_case : (Sum (Le divisor 3) (Eq Nat divisor 4)))
              (Sum (Eq Nat divisor 1) (Eq Nat divisor 4)))
            (lam (bound3 : (Le divisor 3))
              (sumRec
                (lam (_case : (Sum (Le divisor 2) (Eq Nat divisor 3)))
                  (Sum (Eq Nat divisor 1) (Eq Nat divisor 4)))
                (lam (bound2 : (Le divisor 2))
                  (sumRec
                    (lam (_case : (Sum (Le divisor 1) (Eq Nat divisor 2)))
                      (Sum (Eq Nat divisor 1) (Eq Nat divisor 4)))
                    (lam (bound1 : (Le divisor 1))
                      (sumRec
                        (lam (_case : (Sum (Le divisor 0) (Eq Nat divisor 1)))
                          (Sum (Eq Nat divisor 1) (Eq Nat divisor 4)))
                        (lam (bound0 : (Le divisor 0))
                          (emptyRec
                            (Sum (Eq Nat divisor 1) (Eq Nat divisor 4))
                            (positiveNeZero
                              divisor
                              (divisorPositive
                                divisor
                                4
                                (pair (Le 1 4) 3 (refl Nat 4))
                                division_witness)
                              (leZeroEq divisor bound0))))
                        (lam (divisor_eq : (Eq Nat divisor 1))
                          (inl (Sum (Eq Nat divisor 1) (Eq Nat divisor 4)) divisor_eq))
                        (leSuccCases divisor 0 bound1)))
                    (lam (divisor_eq : (Eq Nat divisor 2))
                      (emptyRec
                        (Sum (Eq Nat divisor 1) (Eq Nat divisor 4))
                        ((notDividesCheckSound 2 4 (refl Nat zero))
                          (transportData
                            (lam (w : Nat) (Divides w 4))
                            divisor
                            2
                            divisor_eq
                            division_witness))))
                    (leSuccCases divisor 1 bound2)))
                (lam (divisor_eq : (Eq Nat divisor 3))
                  (emptyRec
                    (Sum (Eq Nat divisor 1) (Eq Nat divisor 4))
                    ((notDividesCheckSound 3 4 (refl Nat zero))
                      (transportData
                        (lam (w : Nat) (Divides w 4))
                        divisor
                        3
                        divisor_eq
                        division_witness))))
                (leSuccCases divisor 2 bound3)))
            (lam (divisor_eq : (Eq Nat divisor 4))
              (inr (Sum (Eq Nat divisor 1) (Eq Nat divisor 4)) divisor_eq))
            (leSuccCases divisor 3 bound4)))))))

