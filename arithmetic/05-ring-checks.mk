; An automatically expanded semiring proof, checked by the kernel.
(def ringExample0
  (pi (a : Nat)
    (pi (b : Nat) (pi (c : Nat) (pi (d : Nat) (Eq Nat (add a (succ b)) (succ (add b a)))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (d : Nat)
          (eqTrans
            Nat
            (add a (succ b))
            (add 1 (add a b))
            (succ (add b a))
            (eqTrans
              Nat
              (add a (succ b))
              (add a (succ b))
              (add 1 (add a b))
              (addCongLeft a a (succ b) (refl Nat a))
              (eqTrans
                Nat
                (add a (succ b))
                (add a (add 1 b))
                (add 1 (add a b))
                (addCongRight
                  (succ b)
                  (add 1 b)
                  a
                  (eqTrans
                    Nat
                    (succ b)
                    (add b 1)
                    (add 1 b)
                    (addCongLeft b b 1 (refl Nat b))
                    (addComm b 1)))
                (eqTrans
                  Nat
                  (add a (add 1 b))
                  (add 1 (add a b))
                  (add 1 (add a b))
                  (eqTrans
                    Nat
                    (add a (add 1 b))
                    (add (add a 1) b)
                    (add 1 (add a b))
                    (eqSymm Nat (add (add a 1) b) (add a (add 1 b)) (addAssoc a 1 b))
                    (eqTrans
                      Nat
                      (add (add a 1) b)
                      (add (add 1 a) b)
                      (add 1 (add a b))
                      (addCongLeft (add a 1) (add 1 a) b (addComm a 1))
                      (addAssoc 1 a b)))
                  (addCongRight (add a b) (add a b) 1 (refl Nat (add a b))))))
            (eqSymm
              Nat
              (succ (add b a))
              (add 1 (add a b))
              (eqTrans
                Nat
                (succ (add b a))
                (add (add a b) 1)
                (add 1 (add a b))
                (addCongLeft
                  (add b a)
                  (add a b)
                  1
                  (eqTrans
                    Nat
                    (add b a)
                    (add b a)
                    (add a b)
                    (addCongLeft b b a (refl Nat b))
                    (eqTrans
                      Nat
                      (add b a)
                      (add b a)
                      (add a b)
                      (addCongRight a a b (refl Nat a))
                      (addComm b a))))
                (eqTrans
                  Nat
                  (add (add a b) 1)
                  (add a (add b 1))
                  (add 1 (add a b))
                  (addAssoc a b 1)
                  (eqTrans
                    Nat
                    (add a (add b 1))
                    (add a (add 1 b))
                    (add 1 (add a b))
                    (addCongRight (add b 1) (add 1 b) a (addComm b 1))
                    (eqTrans
                      Nat
                      (add a (add 1 b))
                      (add 1 (add a b))
                      (add 1 (add a b))
                      (eqTrans
                        Nat
                        (add a (add 1 b))
                        (add (add a 1) b)
                        (add 1 (add a b))
                        (eqSymm Nat (add (add a 1) b) (add a (add 1 b)) (addAssoc a 1 b))
                        (eqTrans
                          Nat
                          (add (add a 1) b)
                          (add (add 1 a) b)
                          (add 1 (add a b))
                          (addCongLeft (add a 1) (add 1 a) b (addComm a 1))
                          (addAssoc 1 a b)))
                      (addCongRight (add a b) (add a b) 1 (refl Nat (add a b))))))))))))))

; An automatically expanded semiring proof, checked by the kernel.
(def ringExample1
  (pi (a : Nat)
    (pi (b : Nat)
      (pi (c : Nat)
        (pi (d : Nat)
          (Eq
            Nat
            (mul (add a b) (add c d))
            (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d))))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (d : Nat)
          (eqTrans
            Nat
            (mul (add a b) (add c d))
            (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
            (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d)))
            (eqTrans
              Nat
              (mul (add a b) (add c d))
              (mul (add a b) (add c d))
              (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
              (mulCongLeft
                (add a b)
                (add a b)
                (add c d)
                (eqTrans
                  Nat
                  (add a b)
                  (add a b)
                  (add a b)
                  (addCongLeft a a b (refl Nat a))
                  (eqTrans
                    Nat
                    (add a b)
                    (add a b)
                    (add a b)
                    (addCongRight b b a (refl Nat b))
                    (refl Nat (add a b)))))
              (eqTrans
                Nat
                (mul (add a b) (add c d))
                (mul (add a b) (add c d))
                (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                (mulCongRight
                  (add c d)
                  (add c d)
                  (add a b)
                  (eqTrans
                    Nat
                    (add c d)
                    (add c d)
                    (add c d)
                    (addCongLeft c c d (refl Nat c))
                    (eqTrans
                      Nat
                      (add c d)
                      (add c d)
                      (add c d)
                      (addCongRight d d c (refl Nat d))
                      (refl Nat (add c d)))))
                (eqTrans
                  Nat
                  (mul (add a b) (add c d))
                  (add (mul a (add c d)) (mul b (add c d)))
                  (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                  (mulAddLeft a b (add c d))
                  (eqTrans
                    Nat
                    (add (mul a (add c d)) (mul b (add c d)))
                    (add (add (mul a c) (mul a d)) (mul b (add c d)))
                    (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                    (addCongLeft
                      (mul a (add c d))
                      (add (mul a c) (mul a d))
                      (mul b (add c d))
                      (eqTrans
                        Nat
                        (mul a (add c d))
                        (add (mul a c) (mul a d))
                        (add (mul a c) (mul a d))
                        (mulAddRight a c d)
                        (eqTrans
                          Nat
                          (add (mul a c) (mul a d))
                          (add (mul a c) (mul a d))
                          (add (mul a c) (mul a d))
                          (addCongLeft (mul a c) (mul a c) (mul a d) (refl Nat (mul a c)))
                          (eqTrans
                            Nat
                            (add (mul a c) (mul a d))
                            (add (mul a c) (mul a d))
                            (add (mul a c) (mul a d))
                            (addCongRight (mul a d) (mul a d) (mul a c) (refl Nat (mul a d)))
                            (refl Nat (add (mul a c) (mul a d)))))))
                    (eqTrans
                      Nat
                      (add (add (mul a c) (mul a d)) (mul b (add c d)))
                      (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d)))
                      (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                      (addCongRight
                        (mul b (add c d))
                        (add (mul b c) (mul b d))
                        (add (mul a c) (mul a d))
                        (eqTrans
                          Nat
                          (mul b (add c d))
                          (add (mul b c) (mul b d))
                          (add (mul b c) (mul b d))
                          (mulAddRight b c d)
                          (eqTrans
                            Nat
                            (add (mul b c) (mul b d))
                            (add (mul b c) (mul b d))
                            (add (mul b c) (mul b d))
                            (addCongLeft (mul b c) (mul b c) (mul b d) (refl Nat (mul b c)))
                            (eqTrans
                              Nat
                              (add (mul b c) (mul b d))
                              (add (mul b c) (mul b d))
                              (add (mul b c) (mul b d))
                              (addCongRight (mul b d) (mul b d) (mul b c) (refl Nat (mul b d)))
                              (refl Nat (add (mul b c) (mul b d)))))))
                      (eqTrans
                        Nat
                        (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d)))
                        (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                        (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                        (addAssoc (mul a c) (mul a d) (add (mul b c) (mul b d)))
                        (eqTrans
                          Nat
                          (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                          (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                          (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                          (addCongRight
                            (add (mul a d) (add (mul b c) (mul b d)))
                            (add (mul a d) (add (mul b c) (mul b d)))
                            (mul a c)
                            (refl Nat (add (mul a d) (add (mul b c) (mul b d)))))
                          (refl Nat (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))))))))))
            (eqSymm
              Nat
              (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d)))
              (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
              (eqTrans
                Nat
                (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d)))
                (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d)))
                (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                (addCongLeft
                  (add (mul a c) (mul a d))
                  (add (mul a c) (mul a d))
                  (add (mul b c) (mul b d))
                  (eqTrans
                    Nat
                    (add (mul a c) (mul a d))
                    (add (mul a c) (mul a d))
                    (add (mul a c) (mul a d))
                    (addCongLeft
                      (mul a c)
                      (mul a c)
                      (mul a d)
                      (eqTrans
                        Nat
                        (mul a c)
                        (mul a c)
                        (mul a c)
                        (mulCongLeft a a c (refl Nat a))
                        (eqTrans
                          Nat
                          (mul a c)
                          (mul a c)
                          (mul a c)
                          (mulCongRight c c a (refl Nat c))
                          (refl Nat (mul a c)))))
                    (eqTrans
                      Nat
                      (add (mul a c) (mul a d))
                      (add (mul a c) (mul a d))
                      (add (mul a c) (mul a d))
                      (addCongRight
                        (mul a d)
                        (mul a d)
                        (mul a c)
                        (eqTrans
                          Nat
                          (mul a d)
                          (mul a d)
                          (mul a d)
                          (mulCongLeft a a d (refl Nat a))
                          (eqTrans
                            Nat
                            (mul a d)
                            (mul a d)
                            (mul a d)
                            (mulCongRight d d a (refl Nat d))
                            (refl Nat (mul a d)))))
                      (refl Nat (add (mul a c) (mul a d))))))
                (eqTrans
                  Nat
                  (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d)))
                  (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d)))
                  (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                  (addCongRight
                    (add (mul b c) (mul b d))
                    (add (mul b c) (mul b d))
                    (add (mul a c) (mul a d))
                    (eqTrans
                      Nat
                      (add (mul b c) (mul b d))
                      (add (mul b c) (mul b d))
                      (add (mul b c) (mul b d))
                      (addCongLeft
                        (mul b c)
                        (mul b c)
                        (mul b d)
                        (eqTrans
                          Nat
                          (mul b c)
                          (mul b c)
                          (mul b c)
                          (mulCongLeft b b c (refl Nat b))
                          (eqTrans
                            Nat
                            (mul b c)
                            (mul b c)
                            (mul b c)
                            (mulCongRight c c b (refl Nat c))
                            (refl Nat (mul b c)))))
                      (eqTrans
                        Nat
                        (add (mul b c) (mul b d))
                        (add (mul b c) (mul b d))
                        (add (mul b c) (mul b d))
                        (addCongRight
                          (mul b d)
                          (mul b d)
                          (mul b c)
                          (eqTrans
                            Nat
                            (mul b d)
                            (mul b d)
                            (mul b d)
                            (mulCongLeft b b d (refl Nat b))
                            (eqTrans
                              Nat
                              (mul b d)
                              (mul b d)
                              (mul b d)
                              (mulCongRight d d b (refl Nat d))
                              (refl Nat (mul b d)))))
                        (refl Nat (add (mul b c) (mul b d))))))
                  (eqTrans
                    Nat
                    (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d)))
                    (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                    (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                    (addAssoc (mul a c) (mul a d) (add (mul b c) (mul b d)))
                    (eqTrans
                      Nat
                      (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                      (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                      (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))
                      (addCongRight
                        (add (mul a d) (add (mul b c) (mul b d)))
                        (add (mul a d) (add (mul b c) (mul b d)))
                        (mul a c)
                        (refl Nat (add (mul a d) (add (mul b c) (mul b d)))))
                      (refl Nat (add (mul a c) (add (mul a d) (add (mul b c) (mul b d))))))))))))))))

; An automatically expanded semiring proof, checked by the kernel.
(def ringExample2
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat) (Eq Nat (mul 2 a) (add a a))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (d : Nat)
          (eqTrans
            Nat
            (mul 2 a)
            (add a a)
            (add a a)
            (eqTrans
              Nat
              (mul 2 a)
              (mul (add 1 1) a)
              (add a a)
              (mulCongLeft
                2
                (add 1 1)
                a
                (eqTrans
                  Nat
                  (succ 1)
                  (add 1 1)
                  (add 1 1)
                  (addCongLeft 1 1 1 (refl Nat 1))
                  (refl Nat (add 1 1))))
              (eqTrans
                Nat
                (mul (add 1 1) a)
                (mul (add 1 1) a)
                (add a a)
                (mulCongRight a a (add 1 1) (refl Nat a))
                (eqTrans
                  Nat
                  (mul (add 1 1) a)
                  (add (mul 1 a) (mul 1 a))
                  (add a a)
                  (mulAddLeft 1 1 a)
                  (eqTrans
                    Nat
                    (add (mul 1 a) (mul 1 a))
                    (add a (mul 1 a))
                    (add a a)
                    (addCongLeft (mul 1 a) a (mul 1 a) (mulOneLeft a))
                    (eqTrans
                      Nat
                      (add a (mul 1 a))
                      (add a a)
                      (add a a)
                      (addCongRight (mul 1 a) a a (mulOneLeft a))
                      (refl Nat (add a a)))))))
            (eqSymm
              Nat
              (add a a)
              (add a a)
              (eqTrans
                Nat
                (add a a)
                (add a a)
                (add a a)
                (addCongLeft a a a (refl Nat a))
                (eqTrans
                  Nat
                  (add a a)
                  (add a a)
                  (add a a)
                  (addCongRight a a a (refl Nat a))
                  (refl Nat (add a a)))))))))))

