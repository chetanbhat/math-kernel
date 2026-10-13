; Prime multiplicities and products with a selected prime removed.

(def ChooseEq
  (pi (a : Nat) (pi (b : Nat) (pi (x : Nat) (pi (y : Nat) Nat))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (x : Nat)
        (lam (y : Nat)
          (sumRec
            (lam (_ : (Sum (Eq Nat a b) (pi (_proof : (Eq Nat a b)) Empty))) Nat)
            (lam (h : (Eq Nat a b)) x)
            (lam (h : (pi (_proof : (Eq Nat a b)) Empty)) y)
            (eqDec a b)))))))
(def Pow
  (pi (p : Nat) (pi (k : Nat) Nat))
  (lam (p : Nat)
    (lam (k : Nat) (natRec (lam (_ : Nat) Nat) 1 (lam (i : Nat) (lam (r : Nat) (mul p r))) k))))
(def Count
  (pi (len : Nat) (pi (f : Sequence) (pi (p : Nat) Nat)))
  (lam (len : Nat)
    (lam (f : Sequence)
      (lam (p : Nat)
        (natRec
          (lam (_ : Nat) Nat)
          zero
          (lam (i : Nat) (lam (r : Nat) (add r (ChooseEq (f i) p 1 zero))))
          len)))))
(def Residual
  (pi (len : Nat) (pi (f : Sequence) (pi (p : Nat) Nat)))
  (lam (len : Nat)
    (lam (f : Sequence)
      (lam (p : Nat)
        (natRec
          (lam (_ : Nat) Nat)
          1
          (lam (i : Nat) (lam (r : Nat) (mul r (ChooseEq (f i) p 1 (f i)))))
          len)))))

; An equality witness certifies which branch ChooseEq takes.
(def chooseEqual
  (pi (a : Nat)
    (pi (b : Nat)
      (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat a b)) (Eq Nat (ChooseEq a b x y) x))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (x : Nat)
        (lam (y : Nat)
          (lam (h : (Eq Nat a b))
            (sumRec
              (lam (choice : (Sum (Eq Nat a b) (pi (_proof : (Eq Nat a b)) Empty)))
                (Eq
                  Nat
                  (sumRec
                    (lam (_case : (Sum (Eq Nat a b) (pi (_proof : (Eq Nat a b)) Empty))) Nat)
                    (lam (eq_proof : (Eq Nat a b)) x)
                    (lam (ne_proof : (pi (_proof : (Eq Nat a b)) Empty)) y)
                    choice)
                  x))
              (lam (e : (Eq Nat a b)) (refl Nat x))
              (lam (ne : (pi (_proof : (Eq Nat a b)) Empty)) (emptyRec (Eq Nat y x) (ne h)))
              (eqDec a b))))))))

; An inequality witness certifies the other branch of ChooseEq.
(def chooseUnequal
  (pi (a : Nat)
    (pi (b : Nat)
      (pi (x : Nat)
        (pi (y : Nat)
          (pi (h : (pi (_proof : (Eq Nat a b)) Empty)) (Eq Nat (ChooseEq a b x y) y))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (x : Nat)
        (lam (y : Nat)
          (lam (h : (pi (_proof : (Eq Nat a b)) Empty))
            (sumRec
              (lam (choice : (Sum (Eq Nat a b) (pi (_proof : (Eq Nat a b)) Empty)))
                (Eq
                  Nat
                  (sumRec
                    (lam (_case : (Sum (Eq Nat a b) (pi (_proof : (Eq Nat a b)) Empty))) Nat)
                    (lam (eq_proof : (Eq Nat a b)) x)
                    (lam (ne_proof : (pi (_proof : (Eq Nat a b)) Empty)) y)
                    choice)
                  y))
              (lam (e : (Eq Nat a b)) (emptyRec (Eq Nat x y) (h e)))
              (lam (ne : (pi (_proof : (Eq Nat a b)) Empty)) (refl Nat y))
              (eqDec a b))))))))

; Every finite product equals p^Count times the product with all copies of p removed.
(def productMultiplicity
  (pi (len : Nat)
    (pi (f : Sequence)
      (pi (p : Nat) (Eq Nat (Prod len f) (mul (Pow p (Count len f p)) (Residual len f p))))))
  (lam (len : Nat)
    (lam (f : Sequence)
      (lam (p : Nat)
        (natRec
          (lam (v : Nat) (Eq Nat (Prod v f) (mul (Pow p (Count v f p)) (Residual v f p))))
          (refl Nat 1)
          (lam (i : Nat)
            (lam (ih : (Eq Nat (Prod i f) (mul (Pow p (Count i f p)) (Residual i f p))))
              (sumRec
                (lam (_case : (Sum (Eq Nat (f i) p) (pi (_proof : (Eq Nat (f i) p)) Empty)))
                  (Eq
                    Nat
                    (Prod (succ i) f)
                    (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))))
                (lam (eq_fp : (Eq Nat (f i) p))
                  (eqTrans
                    Nat
                    (Prod (succ i) f)
                    (mul (mul (Pow p (Count i f p)) (Residual i f p)) (f i))
                    (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                    (mulCongLeft
                      (Prod i f)
                      (mul (Pow p (Count i f p)) (Residual i f p))
                      (f i)
                      ih)
                    (eqTrans
                      Nat
                      (mul (mul (Pow p (Count i f p)) (Residual i f p)) (f i))
                      (mul (mul (Pow p (Count i f p)) (Residual i f p)) p)
                      (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                      (mulCongRight (f i) p (mul (Pow p (Count i f p)) (Residual i f p)) eq_fp)
                      (eqTrans
                        Nat
                        (mul (mul (Pow p (Count i f p)) (Residual i f p)) p)
                        (mul (mul p (Pow p (Count i f p))) (Residual i f p))
                        (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                        (eqTrans
                          Nat
                          (mul (mul (Pow p (Count i f p)) (Residual i f p)) p)
                          (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                          (mul (mul p (Pow p (Count i f p))) (Residual i f p))
                          (eqTrans
                            Nat
                            (mul (mul (Pow p (Count i f p)) (Residual i f p)) p)
                            (mul (mul (Pow p (Count i f p)) (Residual i f p)) p)
                            (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                            (mulCongLeft
                              (mul (Pow p (Count i f p)) (Residual i f p))
                              (mul (Pow p (Count i f p)) (Residual i f p))
                              p
                              (eqTrans
                                Nat
                                (mul (Pow p (Count i f p)) (Residual i f p))
                                (mul (Pow p (Count i f p)) (Residual i f p))
                                (mul (Pow p (Count i f p)) (Residual i f p))
                                (mulCongLeft
                                  (Pow p (Count i f p))
                                  (Pow p (Count i f p))
                                  (Residual i f p)
                                  (refl Nat (Pow p (Count i f p))))
                                (eqTrans
                                  Nat
                                  (mul (Pow p (Count i f p)) (Residual i f p))
                                  (mul (Pow p (Count i f p)) (Residual i f p))
                                  (mul (Pow p (Count i f p)) (Residual i f p))
                                  (mulCongRight
                                    (Residual i f p)
                                    (Residual i f p)
                                    (Pow p (Count i f p))
                                    (refl Nat (Residual i f p)))
                                  (refl Nat (mul (Pow p (Count i f p)) (Residual i f p))))))
                            (eqTrans
                              Nat
                              (mul (mul (Pow p (Count i f p)) (Residual i f p)) p)
                              (mul (mul (Pow p (Count i f p)) (Residual i f p)) p)
                              (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                              (mulCongRight
                                p
                                p
                                (mul (Pow p (Count i f p)) (Residual i f p))
                                (refl Nat p))
                              (eqTrans
                                Nat
                                (mul (mul (Pow p (Count i f p)) (Residual i f p)) p)
                                (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                                (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                                (mulAssoc (Pow p (Count i f p)) (Residual i f p) p)
                                (eqTrans
                                  Nat
                                  (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                                  (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                                  (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                                  (mulCongRight
                                    (mul (Residual i f p) p)
                                    (mul (Residual i f p) p)
                                    (Pow p (Count i f p))
                                    (refl Nat (mul (Residual i f p) p)))
                                  (refl
                                    Nat
                                    (mul (Pow p (Count i f p)) (mul (Residual i f p) p)))))))
                          (eqSymm
                            Nat
                            (mul (mul p (Pow p (Count i f p))) (Residual i f p))
                            (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                            (eqTrans
                              Nat
                              (mul (mul p (Pow p (Count i f p))) (Residual i f p))
                              (mul (mul (Pow p (Count i f p)) p) (Residual i f p))
                              (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                              (mulCongLeft
                                (mul p (Pow p (Count i f p)))
                                (mul (Pow p (Count i f p)) p)
                                (Residual i f p)
                                (eqTrans
                                  Nat
                                  (mul p (Pow p (Count i f p)))
                                  (mul p (Pow p (Count i f p)))
                                  (mul (Pow p (Count i f p)) p)
                                  (mulCongLeft p p (Pow p (Count i f p)) (refl Nat p))
                                  (eqTrans
                                    Nat
                                    (mul p (Pow p (Count i f p)))
                                    (mul p (Pow p (Count i f p)))
                                    (mul (Pow p (Count i f p)) p)
                                    (mulCongRight
                                      (Pow p (Count i f p))
                                      (Pow p (Count i f p))
                                      p
                                      (refl Nat (Pow p (Count i f p))))
                                    (mulComm p (Pow p (Count i f p))))))
                              (eqTrans
                                Nat
                                (mul (mul (Pow p (Count i f p)) p) (Residual i f p))
                                (mul (mul (Pow p (Count i f p)) p) (Residual i f p))
                                (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                                (mulCongRight
                                  (Residual i f p)
                                  (Residual i f p)
                                  (mul (Pow p (Count i f p)) p)
                                  (refl Nat (Residual i f p)))
                                (eqTrans
                                  Nat
                                  (mul (mul (Pow p (Count i f p)) p) (Residual i f p))
                                  (mul (Pow p (Count i f p)) (mul p (Residual i f p)))
                                  (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                                  (mulAssoc (Pow p (Count i f p)) p (Residual i f p))
                                  (eqTrans
                                    Nat
                                    (mul (Pow p (Count i f p)) (mul p (Residual i f p)))
                                    (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                                    (mul (Pow p (Count i f p)) (mul (Residual i f p) p))
                                    (mulCongRight
                                      (mul p (Residual i f p))
                                      (mul (Residual i f p) p)
                                      (Pow p (Count i f p))
                                      (mulComm p (Residual i f p)))
                                    (refl
                                      Nat
                                      (mul (Pow p (Count i f p)) (mul (Residual i f p) p)))))))))
                        (eqTrans
                          Nat
                          (mul (mul p (Pow p (Count i f p))) (Residual i f p))
                          (mul (Pow p (add (Count i f p) 1)) (mul (Residual i f p) 1))
                          (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                          (eqSymm
                            Nat
                            (mul (Pow p (add (Count i f p) 1)) (mul (Residual i f p) 1))
                            (mul (mul p (Pow p (Count i f p))) (Residual i f p))
                            (mulCongRight
                              (mul (Residual i f p) 1)
                              (Residual i f p)
                              (mul p (Pow p (Count i f p)))
                              (mulOneRight (Residual i f p))))
                          (eqSymm
                            Nat
                            (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                            (mul (Pow p (add (Count i f p) 1)) (mul (Residual i f p) 1))
                            (eqTrans
                              Nat
                              (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                              (mul
                                (Pow p (add (Count i f p) 1))
                                (mul (Residual i f p) (ChooseEq (f i) p 1 (f i))))
                              (mul (Pow p (add (Count i f p) 1)) (mul (Residual i f p) 1))
                              (congr
                                Nat
                                Nat
                                (lam (v : Nat)
                                  (mul
                                    (Pow p (add (Count i f p) v))
                                    (mul (Residual i f p) (ChooseEq (f i) p 1 (f i)))))
                                (ChooseEq (f i) p 1 zero)
                                1
                                (chooseEqual (f i) p 1 zero eq_fp))
                              (congr
                                Nat
                                Nat
                                (lam (v : Nat)
                                  (mul (Pow p (add (Count i f p) 1)) (mul (Residual i f p) v)))
                                (ChooseEq (f i) p 1 (f i))
                                1
                                (chooseEqual (f i) p 1 (f i) eq_fp)))))))))
                (lam (ne_fp : (pi (_proof : (Eq Nat (f i) p)) Empty))
                  (eqTrans
                    Nat
                    (Prod (succ i) f)
                    (mul (mul (Pow p (Count i f p)) (Residual i f p)) (f i))
                    (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                    (mulCongLeft
                      (Prod i f)
                      (mul (Pow p (Count i f p)) (Residual i f p))
                      (f i)
                      ih)
                    (eqTrans
                      Nat
                      (mul (mul (Pow p (Count i f p)) (Residual i f p)) (f i))
                      (mul (Pow p (add (Count i f p) zero)) (mul (Residual i f p) (f i)))
                      (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                      (mulAssoc (Pow p (Count i f p)) (Residual i f p) (f i))
                      (eqSymm
                        Nat
                        (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                        (mul (Pow p (add (Count i f p) zero)) (mul (Residual i f p) (f i)))
                        (eqTrans
                          Nat
                          (mul (Pow p (Count (succ i) f p)) (Residual (succ i) f p))
                          (mul
                            (Pow p (add (Count i f p) zero))
                            (mul (Residual i f p) (ChooseEq (f i) p 1 (f i))))
                          (mul (Pow p (add (Count i f p) zero)) (mul (Residual i f p) (f i)))
                          (congr
                            Nat
                            Nat
                            (lam (v : Nat)
                              (mul
                                (Pow p (add (Count i f p) v))
                                (mul (Residual i f p) (ChooseEq (f i) p 1 (f i)))))
                            (ChooseEq (f i) p 1 zero)
                            zero
                            (chooseUnequal (f i) p 1 zero ne_fp))
                          (congr
                            Nat
                            Nat
                            (lam (v : Nat)
                              (mul (Pow p (add (Count i f p) zero)) (mul (Residual i f p) v)))
                            (ChooseEq (f i) p 1 (f i))
                            (f i)
                            (chooseUnequal (f i) p 1 (f i) ne_fp)))))))
                (eqDec (f i) p))))
          len)))))

; A prime does not divide the empty product one.
(def primeNotDividesOne
  (pi (p : Nat) (pi (hp : (Prime p)) (pi (_proof : (Divides p 1)) Empty)))
  (lam (p : Nat)
    (lam (hp : (Prime p))
      (lam (p1 : (Divides p 1)) (notLtLe 1 p (fst hp) (divisorBound p 1 (leRefl 1) p1))))))

; Distinct primes cannot divide one another.
(def differentPrimesNotDivides
  (pi (p : Nat)
    (pi (q : Nat)
      (pi (hp : (Prime p))
        (pi (hq : (Prime q))
          (pi (ne : (pi (_proof : (Eq Nat q p)) Empty)) (pi (_proof : (Divides p q)) Empty))))))
  (lam (p : Nat)
    (lam (q : Nat)
      (lam (hp : (Prime p))
        (lam (hq : (Prime q))
          (lam (ne : (pi (_proof : (Eq Nat q p)) Empty))
            (lam (pq : (Divides p q)) (ne (eqSymm Nat p q (primeDividesPrime p q hp hq pq))))))))))

