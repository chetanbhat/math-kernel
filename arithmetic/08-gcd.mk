; Euclidean algorithm with a natural-coefficient Bezout certificate.
; No integers, general inductive declarations, or extra axioms are needed.

; g + a*u + b*v = a*x + b*y is a signed Bezout identity encoded
; using four natural coefficients: g = a*(x-u) + b*(y-v).
(def Bezout
  (pi (a : Nat) (pi (b : Nat) (pi (g : Nat) (Type 0))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (g : Nat)
        (Sigma (u : Nat)
          (Sigma (v : Nat)
            (Sigma (x : Nat)
              (Sigma (y : Nat)
                (Eq Nat (add g (add (mul a u) (mul b v))) (add (mul a x) (mul b y)))))))))))
(def GcdCertificate
  (pi (a : Nat) (pi (b : Nat) (Type 0)))
  (lam (a : Nat)
    (lam (b : Nat)
      (Sigma (g : Nat)
        (Sigma (_proof_ : (Divides g a)) (Sigma (_proof : (Divides g b)) (Bezout a b g)))))))

; Polynomial rearrangement for the left side of the Euclidean Bezout step.
(def gcdBezoutLeftArithmetic
  (pi (a : Nat)
    (pi (q : Nat)
      (pi (r : Nat)
        (pi (g : Nat)
          (pi (u : Nat)
            (pi (v : Nat)
              (pi (x : Nat)
                (Eq
                  Nat
                  (add g (add (mul a (add v (mul q x))) (mul (add (mul a q) r) u)))
                  (add
                    (add g (add (mul r u) (mul a v)))
                    (add (mul (mul a q) u) (mul (mul a q) x)))))))))))
  (intro (intro (intro (intro (intro (intro (intro (ring)))))))))

; Polynomial rearrangement for the right side of the Euclidean Bezout step.
(def gcdBezoutRightArithmetic
  (pi (a : Nat)
    (pi (q : Nat)
      (pi (r : Nat)
        (pi (u : Nat)
          (pi (x : Nat)
            (pi (y : Nat)
              (Eq
                Nat
                (add (add (mul r x) (mul a y)) (add (mul (mul a q) u) (mul (mul a q) x)))
                (add (mul a (add y (mul q u))) (mul (add (mul a q) r) x)))))))))
  (intro (intro (intro (intro (intro (intro (ring))))))))

; gcd(0,b)=b with an explicit Bezout certificate.
(def gcdZero
  (pi (b : Nat) (GcdCertificate zero b))
  (lam (b : Nat)
    (pair
      (GcdCertificate zero b)
      b
      (pair
        (Sigma (_proof_ : (Divides b zero)) (Sigma (_proof : (Divides b b)) (Bezout zero b b)))
        (dividesZero b)
        (pair
          (Sigma (_proof : (Divides b b)) (Bezout zero b b))
          (dividesRefl b)
          (pair
            (Bezout zero b b)
            zero
            (pair
              (Sigma (cv : Nat)
                (Sigma (cx : Nat)
                  (Sigma (cy : Nat)
                    (Eq
                      Nat
                      (add b (add (mul zero zero) (mul b cv)))
                      (add (mul zero cx) (mul b cy))))))
              zero
              (pair
                (Sigma (cx : Nat)
                  (Sigma (cy : Nat)
                    (Eq
                      Nat
                      (add b (add (mul zero zero) (mul b zero)))
                      (add (mul zero cx) (mul b cy)))))
                zero
                (pair
                  (Sigma (cy : Nat)
                    (Eq
                      Nat
                      (add b (add (mul zero zero) (mul b zero)))
                      (add (mul zero zero) (mul b cy))))
                  1
                  (eqTrans
                    Nat
                    (add b (add (mul zero zero) (mul b zero)))
                    b
                    (add (mul zero zero) (mul b 1))
                    (eqTrans
                      Nat
                      (add b (add (mul zero zero) (mul b zero)))
                      (add b (add (mul zero zero) (mul b zero)))
                      b
                      (addCongLeft b b (add (mul zero zero) (mul b zero)) (refl Nat b))
                      (eqTrans
                        Nat
                        (add b (add (mul zero zero) (mul b zero)))
                        (add b zero)
                        b
                        (addCongRight
                          (add (mul zero zero) (mul b zero))
                          zero
                          b
                          (eqTrans
                            Nat
                            (add (mul zero zero) (mul b zero))
                            (add zero (mul b zero))
                            zero
                            (addCongLeft
                              (mul zero zero)
                              zero
                              (mul b zero)
                              (eqTrans
                                Nat
                                (mul zero zero)
                                (mul zero zero)
                                zero
                                (mulCongLeft zero zero zero (refl Nat zero))
                                (eqTrans
                                  Nat
                                  (mul zero zero)
                                  (mul zero zero)
                                  zero
                                  (mulCongRight zero zero zero (refl Nat zero))
                                  (mulZeroLeft zero))))
                            (eqTrans
                              Nat
                              (add zero (mul b zero))
                              (add zero zero)
                              zero
                              (addCongRight
                                (mul b zero)
                                zero
                                zero
                                (eqTrans
                                  Nat
                                  (mul b zero)
                                  (mul b zero)
                                  zero
                                  (mulCongLeft b b zero (refl Nat b))
                                  (eqTrans
                                    Nat
                                    (mul b zero)
                                    (mul b zero)
                                    zero
                                    (mulCongRight zero zero b (refl Nat zero))
                                    (refl Nat zero))))
                              (addZeroLeft zero))))
                        (refl Nat b)))
                    (eqSymm
                      Nat
                      (add (mul zero zero) (mul b 1))
                      b
                      (eqTrans
                        Nat
                        (add (mul zero zero) (mul b 1))
                        (add zero (mul b 1))
                        b
                        (addCongLeft
                          (mul zero zero)
                          zero
                          (mul b 1)
                          (eqTrans
                            Nat
                            (mul zero zero)
                            (mul zero zero)
                            zero
                            (mulCongLeft zero zero zero (refl Nat zero))
                            (eqTrans
                              Nat
                              (mul zero zero)
                              (mul zero zero)
                              zero
                              (mulCongRight zero zero zero (refl Nat zero))
                              (mulZeroLeft zero))))
                        (eqTrans
                          Nat
                          (add zero (mul b 1))
                          (add zero b)
                          b
                          (addCongRight
                            (mul b 1)
                            b
                            zero
                            (eqTrans
                              Nat
                              (mul b 1)
                              (mul b 1)
                              b
                              (mulCongLeft b b 1 (refl Nat b))
                              (eqTrans
                                Nat
                                (mul b 1)
                                (mul b 1)
                                b
                                (mulCongRight 1 1 b (refl Nat 1))
                                (mulOneRight b))))
                          (addZeroLeft b))))))))))))))

; Euclidean step: recurse on the smaller remainder and transform the Bezout identity.
(def gcdPositiveStep
  (pi (a : Nat)
    (pi (positive : (Le 1 a))
      (pi (rec : (pi (k : Nat) (pi (smaller : (Lt k a)) (pi (b : Nat) (GcdCertificate k b)))))
        (pi (b : Nat) (GcdCertificate a b)))))
  (lam (a : Nat)
    (lam (positive : (Le 1 a))
      (lam (rec : (pi (k : Nat) (pi (smaller : (Lt k a)) (pi (b : Nat) (GcdCertificate k b)))))
        (lam (b : Nat)
          (let (dm : (DivMod a b) := (division a positive b))
            (let (q : Nat := (fst dm))
              (let (r : Nat := (fst (snd dm)))
                (let (old : (GcdCertificate r a) := (rec r (snd (snd (snd dm))) a))
                  (let (g : Nat := (fst old))
                    (let (be : (Bezout r a g) := (snd (snd (snd old))))
                      (let (u : Nat := (fst be))
                        (let (v : Nat := (fst (snd be)))
                          (let (x : Nat := (fst (snd (snd be))))
                            (let (y : Nat := (fst (snd (snd (snd be)))))
                              (let
                                (old_e
                                  :
                                  (Eq
                                    Nat
                                    (add g (add (mul r u) (mul a v)))
                                    (add (mul r x) (mul a y)))
                                  :=
                                  (snd (snd (snd (snd be)))))
                                (pair
                                  (GcdCertificate a b)
                                  g
                                  (pair
                                    (Sigma (_proof_ : (Divides g a))
                                      (Sigma (_proof : (Divides g b)) (Bezout a b g)))
                                    (fst (snd (snd old)))
                                    (pair
                                      (Sigma (_proof : (Divides g b)) (Bezout a b g))
                                      (transportData
                                        (lam (w : Nat) (Divides g w))
                                        (add (mul a q) r)
                                        b
                                        (fst (snd (snd dm)))
                                        (dividesAdd
                                          g
                                          (mul a q)
                                          r
                                          (dividesMul g a q (fst (snd (snd old))))
                                          (fst (snd old))))
                                      (pair
                                        (Bezout a b g)
                                        (add v (mul q x))
                                        (pair
                                          (Sigma (cv : Nat)
                                            (Sigma (cx : Nat)
                                              (Sigma (cy : Nat)
                                                (Eq
                                                  Nat
                                                  (add
                                                    g
                                                    (add (mul a (add v (mul q x))) (mul b cv)))
                                                  (add (mul a cx) (mul b cy))))))
                                          u
                                          (pair
                                            (Sigma (cx : Nat)
                                              (Sigma (cy : Nat)
                                                (Eq
                                                  Nat
                                                  (add
                                                    g
                                                    (add (mul a (add v (mul q x))) (mul b u)))
                                                  (add (mul a cx) (mul b cy)))))
                                            (add y (mul q u))
                                            (pair
                                              (Sigma (cy : Nat)
                                                (Eq
                                                  Nat
                                                  (add
                                                    g
                                                    (add (mul a (add v (mul q x))) (mul b u)))
                                                  (add (mul a (add y (mul q u))) (mul b cy))))
                                              x
                                              (eqTrans
                                                Nat
                                                (add
                                                  g
                                                  (add (mul a (add v (mul q x))) (mul b u)))
                                                (add
                                                  g
                                                  (add
                                                    (mul a (add v (mul q x)))
                                                    (mul (add (mul a q) r) u)))
                                                (add (mul a (add y (mul q u))) (mul b x))
                                                (congr
                                                  Nat
                                                  Nat
                                                  (lam (w : Nat)
                                                    (add
                                                      g
                                                      (add (mul a (add v (mul q x))) (mul w u))))
                                                  b
                                                  (add (mul a q) r)
                                                  (eqSymm
                                                    Nat
                                                    (add (mul a q) r)
                                                    b
                                                    (fst (snd (snd dm)))))
                                                (eqTrans
                                                  Nat
                                                  (add
                                                    g
                                                    (add
                                                      (mul a (add v (mul q x)))
                                                      (mul (add (mul a q) r) u)))
                                                  (add
                                                    (add g (add (mul r u) (mul a v)))
                                                    (add (mul (mul a q) u) (mul (mul a q) x)))
                                                  (add (mul a (add y (mul q u))) (mul b x))
                                                  (gcdBezoutLeftArithmetic a q r g u v x)
                                                  (eqTrans
                                                    Nat
                                                    (add
                                                      (add g (add (mul r u) (mul a v)))
                                                      (add (mul (mul a q) u) (mul (mul a q) x)))
                                                    (add
                                                      (add (mul r x) (mul a y))
                                                      (add (mul (mul a q) u) (mul (mul a q) x)))
                                                    (add (mul a (add y (mul q u))) (mul b x))
                                                    (addCongLeft
                                                      (add g (add (mul r u) (mul a v)))
                                                      (add (mul r x) (mul a y))
                                                      (add (mul (mul a q) u) (mul (mul a q) x))
                                                      old_e)
                                                    (eqTrans
                                                      Nat
                                                      (add
                                                        (add (mul r x) (mul a y))
                                                        (add
                                                          (mul (mul a q) u)
                                                          (mul (mul a q) x)))
                                                      (add
                                                        (mul a (add y (mul q u)))
                                                        (mul (add (mul a q) r) x))
                                                      (add (mul a (add y (mul q u))) (mul b x))
                                                      (gcdBezoutRightArithmetic a q r u x y)
                                                      (congr
                                                        Nat
                                                        Nat
                                                        (lam (w : Nat)
                                                          (add
                                                            (mul a (add y (mul q u)))
                                                            (mul w x)))
                                                        (add (mul a q) r)
                                                        b
                                                        (fst (snd (snd dm)))))))))))))))))))))))))))))))

; Every pair of naturals has a common divisor with a Bezout certificate.
(def gcdWitness
  (pi (a : Nat) (pi (b : Nat) (GcdCertificate a b)))
  (lam (a : Nat)
    (strongInduction
      (lam (w : Nat) (pi (b : Nat) (GcdCertificate w b)))
      (lam (a : Nat)
        (lam
          (rec : (pi (k : Nat) (pi (smaller : (Lt k a)) (pi (b : Nat) (GcdCertificate k b)))))
          (sumRec
            (lam (_case : (Sum (Eq Nat a zero) (Sigma (w : Nat) (Eq Nat a (succ w)))))
              (pi (b : Nat) (GcdCertificate a b)))
            (lam (a0 : (Eq Nat a zero))
              (transportData
                (lam (w : Nat) (pi (b : Nat) (GcdCertificate w b)))
                zero
                a
                (eqSymm Nat a zero a0)
                (lam (b : Nat) (gcdZero b))))
            (lam (as : (Sigma (w : Nat) (Eq Nat a (succ w))))
              (lam (b : Nat)
                (gcdPositiveStep
                  a
                  (transportData
                    (lam (w : Nat) (Le 1 w))
                    (succ (fst as))
                    a
                    (eqSymm Nat a (succ (fst as)) (snd as))
                    (leSucc zero (fst as) (zeroLe (fst as))))
                  rec
                  b)))
            (natCases a))))
      a)))

