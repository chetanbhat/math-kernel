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
                                                  (eqTrans
                                                    Nat
                                                    (add
                                                      g
                                                      (add
                                                        (mul a (add v (mul q x)))
                                                        (mul (add (mul a q) r) u)))
                                                    (add
                                                      (mul a (mul q u))
                                                      (add
                                                        (mul a (mul q x))
                                                        (add (mul a v) (add g (mul r u)))))
                                                    (add
                                                      (add g (add (mul r u) (mul a v)))
                                                      (add (mul (mul a q) u) (mul (mul a q) x)))
                                                    (eqTrans
                                                      Nat
                                                      (add
                                                        g
                                                        (add
                                                          (mul a (add v (mul q x)))
                                                          (mul (add (mul a q) r) u)))
                                                      (add
                                                        g
                                                        (add
                                                          (mul a (add v (mul q x)))
                                                          (mul (add (mul a q) r) u)))
                                                      (add
                                                        (mul a (mul q u))
                                                        (add
                                                          (mul a (mul q x))
                                                          (add (mul a v) (add g (mul r u)))))
                                                      (addCongLeft
                                                        g
                                                        g
                                                        (add
                                                          (mul a (add v (mul q x)))
                                                          (mul (add (mul a q) r) u))
                                                        (refl Nat g))
                                                      (eqTrans
                                                        Nat
                                                        (add
                                                          g
                                                          (add
                                                            (mul a (add v (mul q x)))
                                                            (mul (add (mul a q) r) u)))
                                                        (add
                                                          g
                                                          (add
                                                            (mul a (mul q u))
                                                            (add
                                                              (mul a (mul q x))
                                                              (add (mul a v) (mul r u)))))
                                                        (add
                                                          (mul a (mul q u))
                                                          (add
                                                            (mul a (mul q x))
                                                            (add (mul a v) (add g (mul r u)))))
                                                        (addCongRight
                                                          (add
                                                            (mul a (add v (mul q x)))
                                                            (mul (add (mul a q) r) u))
                                                          (add
                                                            (mul a (mul q u))
                                                            (add
                                                              (mul a (mul q x))
                                                              (add (mul a v) (mul r u))))
                                                          g
                                                          (eqTrans
                                                            Nat
                                                            (add
                                                              (mul a (add v (mul q x)))
                                                              (mul (add (mul a q) r) u))
                                                            (add
                                                              (add (mul a (mul q x)) (mul a v))
                                                              (mul (add (mul a q) r) u))
                                                            (add
                                                              (mul a (mul q u))
                                                              (add
                                                                (mul a (mul q x))
                                                                (add (mul a v) (mul r u))))
                                                            (addCongLeft
                                                              (mul a (add v (mul q x)))
                                                              (add (mul a (mul q x)) (mul a v))
                                                              (mul (add (mul a q) r) u)
                                                              (eqTrans
                                                                Nat
                                                                (mul a (add v (mul q x)))
                                                                (mul a (add v (mul q x)))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (mul a v))
                                                                (mulCongLeft
                                                                  a
                                                                  a
                                                                  (add v (mul q x))
                                                                  (refl Nat a))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul a (add v (mul q x)))
                                                                  (mul a (add (mul q x) v))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (mul a v))
                                                                  (mulCongRight
                                                                    (add v (mul q x))
                                                                    (add (mul q x) v)
                                                                    a
                                                                    (eqTrans
                                                                      Nat
                                                                      (add v (mul q x))
                                                                      (add v (mul q x))
                                                                      (add (mul q x) v)
                                                                      (addCongLeft
                                                                        v
                                                                        v
                                                                        (mul q x)
                                                                        (refl Nat v))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add v (mul q x))
                                                                        (add v (mul q x))
                                                                        (add (mul q x) v)
                                                                        (addCongRight
                                                                          (mul q x)
                                                                          (mul q x)
                                                                          v
                                                                          (eqTrans
                                                                            Nat
                                                                            (mul q x)
                                                                            (mul q x)
                                                                            (mul q x)
                                                                            (mulCongLeft
                                                                              q
                                                                              q
                                                                              x
                                                                              (refl Nat q))
                                                                            (eqTrans
                                                                              Nat
                                                                              (mul q x)
                                                                              (mul q x)
                                                                              (mul q x)
                                                                              (mulCongRight
                                                                                x
                                                                                x
                                                                                q
                                                                                (refl Nat x))
                                                                              (refl
                                                                                Nat
                                                                                (mul q x)))))
                                                                        (addComm v (mul q x)))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul a (add (mul q x) v))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (mul a v))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (mul a v))
                                                                    (mulAddRight a (mul q x) v)
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul a v))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul a v))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul a v))
                                                                      (addCongLeft
                                                                        (mul a (mul q x))
                                                                        (mul a (mul q x))
                                                                        (mul a v)
                                                                        (refl
                                                                          Nat
                                                                          (mul a (mul q x))))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul a v))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul a v))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul a v))
                                                                        (addCongRight
                                                                          (mul a v)
                                                                          (mul a v)
                                                                          (mul a (mul q x))
                                                                          (refl Nat (mul a v)))
                                                                        (refl
                                                                          Nat
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul a v)))))))))
                                                            (eqTrans
                                                              Nat
                                                              (add
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (mul a v))
                                                                (mul (add (mul a q) r) u))
                                                              (add
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (mul a v))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul r u)))
                                                              (add
                                                                (mul a (mul q u))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u))))
                                                              (addCongRight
                                                                (mul (add (mul a q) r) u)
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul r u))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (mul a v))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul (add (mul a q) r) u)
                                                                  (mul (add (mul a q) r) u)
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul r u))
                                                                  (mulCongLeft
                                                                    (add (mul a q) r)
                                                                    (add (mul a q) r)
                                                                    u
                                                                    (eqTrans
                                                                      Nat
                                                                      (add (mul a q) r)
                                                                      (add (mul a q) r)
                                                                      (add (mul a q) r)
                                                                      (addCongLeft
                                                                        (mul a q)
                                                                        (mul a q)
                                                                        r
                                                                        (eqTrans
                                                                          Nat
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mulCongLeft
                                                                            a
                                                                            a
                                                                            q
                                                                            (refl Nat a))
                                                                          (eqTrans
                                                                            Nat
                                                                            (mul a q)
                                                                            (mul a q)
                                                                            (mul a q)
                                                                            (mulCongRight
                                                                              q
                                                                              q
                                                                              a
                                                                              (refl Nat q))
                                                                            (refl Nat (mul a q)))))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add (mul a q) r)
                                                                        (add (mul a q) r)
                                                                        (add (mul a q) r)
                                                                        (addCongRight
                                                                          r
                                                                          r
                                                                          (mul a q)
                                                                          (refl Nat r))
                                                                        (refl
                                                                          Nat
                                                                          (add (mul a q) r)))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul (add (mul a q) r) u)
                                                                    (mul (add (mul a q) r) u)
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (mul r u))
                                                                    (mulCongRight
                                                                      u
                                                                      u
                                                                      (add (mul a q) r)
                                                                      (refl Nat u))
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul (add (mul a q) r) u)
                                                                      (add
                                                                        (mul (mul a q) u)
                                                                        (mul r u))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul r u))
                                                                      (mulAddLeft (mul a q) r u)
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (mul (mul a q) u)
                                                                          (mul r u))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul r u))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul r u))
                                                                        (addCongLeft
                                                                          (mul (mul a q) u)
                                                                          (mul a (mul q u))
                                                                          (mul r u)
                                                                          (eqTrans
                                                                            Nat
                                                                            (mul (mul a q) u)
                                                                            (mul a (mul q u))
                                                                            (mul a (mul q u))
                                                                            (mulAssoc a q u)
                                                                            (eqTrans
                                                                              Nat
                                                                              (mul a (mul q u))
                                                                              (mul a (mul q u))
                                                                              (mul a (mul q u))
                                                                              (mulCongRight
                                                                                (mul q u)
                                                                                (mul q u)
                                                                                a
                                                                                (refl
                                                                                  Nat
                                                                                  (mul q u)))
                                                                              (refl
                                                                                Nat
                                                                                (mul
                                                                                  a
                                                                                  (mul q u))))))
                                                                        (eqTrans
                                                                          Nat
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul r u))
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul r u))
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul r u))
                                                                          (addCongRight
                                                                            (mul r u)
                                                                            (mul r u)
                                                                            (mul a (mul q u))
                                                                            (refl Nat (mul r u)))
                                                                          (refl
                                                                            Nat
                                                                            (add
                                                                              (mul a (mul q u))
                                                                              (mul r u)))))))))
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (mul a v))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul r u)))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add
                                                                    (mul a v)
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (mul r u))))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add (mul a v) (mul r u))))
                                                                (addAssoc
                                                                  (mul a (mul q x))
                                                                  (mul a v)
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul r u)))
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add
                                                                      (mul a v)
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul r u))))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add (mul a v) (mul r u))))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add (mul a v) (mul r u))))
                                                                  (addCongRight
                                                                    (add
                                                                      (mul a v)
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul r u)))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add (mul a v) (mul r u)))
                                                                    (mul a (mul q x))
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (mul a v)
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul r u)))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u)))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u)))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (mul a v)
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul r u)))
                                                                        (add
                                                                          (add
                                                                            (mul a v)
                                                                            (mul a (mul q u)))
                                                                          (mul r u))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u)))
                                                                        (eqSymm
                                                                          Nat
                                                                          (add
                                                                            (add
                                                                              (mul a v)
                                                                              (mul a (mul q u)))
                                                                            (mul r u))
                                                                          (add
                                                                            (mul a v)
                                                                            (add
                                                                              (mul a (mul q u))
                                                                              (mul r u)))
                                                                          (addAssoc
                                                                            (mul a v)
                                                                            (mul a (mul q u))
                                                                            (mul r u)))
                                                                        (eqTrans
                                                                          Nat
                                                                          (add
                                                                            (add
                                                                              (mul a v)
                                                                              (mul a (mul q u)))
                                                                            (mul r u))
                                                                          (add
                                                                            (add
                                                                              (mul a (mul q u))
                                                                              (mul a v))
                                                                            (mul r u))
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (add
                                                                              (mul a v)
                                                                              (mul r u)))
                                                                          (addCongLeft
                                                                            (add
                                                                              (mul a v)
                                                                              (mul a (mul q u)))
                                                                            (add
                                                                              (mul a (mul q u))
                                                                              (mul a v))
                                                                            (mul r u)
                                                                            (addComm
                                                                              (mul a v)
                                                                              (mul a (mul q u))))
                                                                          (addAssoc
                                                                            (mul a (mul q u))
                                                                            (mul a v)
                                                                            (mul r u))))
                                                                      (addCongRight
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u))
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u))
                                                                        (mul a (mul q u))
                                                                        (refl
                                                                          Nat
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u))))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u))))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u))))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u))))
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u))))
                                                                      (add
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul a (mul q u)))
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u)))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u))))
                                                                      (eqSymm
                                                                        Nat
                                                                        (add
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul a (mul q u)))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u)))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (add
                                                                              (mul a v)
                                                                              (mul r u))))
                                                                        (addAssoc
                                                                          (mul a (mul q x))
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u))))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul a (mul q u)))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u)))
                                                                        (add
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul a (mul q x)))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u)))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (add
                                                                              (mul a v)
                                                                              (mul r u))))
                                                                        (addCongLeft
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul a (mul q u)))
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul a (mul q x)))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u))
                                                                          (addComm
                                                                            (mul a (mul q x))
                                                                            (mul a (mul q u))))
                                                                        (addAssoc
                                                                          (mul a (mul q u))
                                                                          (mul a (mul q x))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u)))))
                                                                    (addCongRight
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u)))
                                                                      (mul a (mul q u))
                                                                      (refl
                                                                        Nat
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add
                                                                            (mul a v)
                                                                            (mul r u)))))))))))
                                                        (eqTrans
                                                          Nat
                                                          (add
                                                            g
                                                            (add
                                                              (mul a (mul q u))
                                                              (add
                                                                (mul a (mul q x))
                                                                (add (mul a v) (mul r u)))))
                                                          (add
                                                            (mul a (mul q u))
                                                            (add
                                                              g
                                                              (add
                                                                (mul a (mul q x))
                                                                (add (mul a v) (mul r u)))))
                                                          (add
                                                            (mul a (mul q u))
                                                            (add
                                                              (mul a (mul q x))
                                                              (add (mul a v) (add g (mul r u)))))
                                                          (eqTrans
                                                            Nat
                                                            (add
                                                              g
                                                              (add
                                                                (mul a (mul q u))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u)))))
                                                            (add
                                                              (add g (mul a (mul q u)))
                                                              (add
                                                                (mul a (mul q x))
                                                                (add (mul a v) (mul r u))))
                                                            (add
                                                              (mul a (mul q u))
                                                              (add
                                                                g
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u)))))
                                                            (eqSymm
                                                              Nat
                                                              (add
                                                                (add g (mul a (mul q u)))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u))))
                                                              (add
                                                                g
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add (mul a v) (mul r u)))))
                                                              (addAssoc
                                                                g
                                                                (mul a (mul q u))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u)))))
                                                            (eqTrans
                                                              Nat
                                                              (add
                                                                (add g (mul a (mul q u)))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u))))
                                                              (add
                                                                (add (mul a (mul q u)) g)
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u))))
                                                              (add
                                                                (mul a (mul q u))
                                                                (add
                                                                  g
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add (mul a v) (mul r u)))))
                                                              (addCongLeft
                                                                (add g (mul a (mul q u)))
                                                                (add (mul a (mul q u)) g)
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u)))
                                                                (addComm g (mul a (mul q u))))
                                                              (addAssoc
                                                                (mul a (mul q u))
                                                                g
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u))))))
                                                          (addCongRight
                                                            (add
                                                              g
                                                              (add
                                                                (mul a (mul q x))
                                                                (add (mul a v) (mul r u))))
                                                            (add
                                                              (mul a (mul q x))
                                                              (add (mul a v) (add g (mul r u))))
                                                            (mul a (mul q u))
                                                            (eqTrans
                                                              Nat
                                                              (add
                                                                g
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a v) (mul r u))))
                                                              (add
                                                                (mul a (mul q x))
                                                                (add
                                                                  g
                                                                  (add (mul a v) (mul r u))))
                                                              (add
                                                                (mul a (mul q x))
                                                                (add
                                                                  (mul a v)
                                                                  (add g (mul r u))))
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  g
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add (mul a v) (mul r u))))
                                                                (add
                                                                  (add g (mul a (mul q x)))
                                                                  (add (mul a v) (mul r u)))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add
                                                                    g
                                                                    (add (mul a v) (mul r u))))
                                                                (eqSymm
                                                                  Nat
                                                                  (add
                                                                    (add g (mul a (mul q x)))
                                                                    (add (mul a v) (mul r u)))
                                                                  (add
                                                                    g
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add (mul a v) (mul r u))))
                                                                  (addAssoc
                                                                    g
                                                                    (mul a (mul q x))
                                                                    (add (mul a v) (mul r u))))
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    (add g (mul a (mul q x)))
                                                                    (add (mul a v) (mul r u)))
                                                                  (add
                                                                    (add (mul a (mul q x)) g)
                                                                    (add (mul a v) (mul r u)))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add
                                                                      g
                                                                      (add (mul a v) (mul r u))))
                                                                  (addCongLeft
                                                                    (add g (mul a (mul q x)))
                                                                    (add (mul a (mul q x)) g)
                                                                    (add (mul a v) (mul r u))
                                                                    (addComm
                                                                      g
                                                                      (mul a (mul q x))))
                                                                  (addAssoc
                                                                    (mul a (mul q x))
                                                                    g
                                                                    (add (mul a v) (mul r u)))))
                                                              (addCongRight
                                                                (add
                                                                  g
                                                                  (add (mul a v) (mul r u)))
                                                                (add
                                                                  (mul a v)
                                                                  (add g (mul r u)))
                                                                (mul a (mul q x))
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    g
                                                                    (add (mul a v) (mul r u)))
                                                                  (add
                                                                    (mul a v)
                                                                    (add g (mul r u)))
                                                                  (add
                                                                    (mul a v)
                                                                    (add g (mul r u)))
                                                                  (eqTrans
                                                                    Nat
                                                                    (add
                                                                      g
                                                                      (add (mul a v) (mul r u)))
                                                                    (add
                                                                      (add g (mul a v))
                                                                      (mul r u))
                                                                    (add
                                                                      (mul a v)
                                                                      (add g (mul r u)))
                                                                    (eqSymm
                                                                      Nat
                                                                      (add
                                                                        (add g (mul a v))
                                                                        (mul r u))
                                                                      (add
                                                                        g
                                                                        (add
                                                                          (mul a v)
                                                                          (mul r u)))
                                                                      (addAssoc
                                                                        g
                                                                        (mul a v)
                                                                        (mul r u)))
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (add g (mul a v))
                                                                        (mul r u))
                                                                      (add
                                                                        (add (mul a v) g)
                                                                        (mul r u))
                                                                      (add
                                                                        (mul a v)
                                                                        (add g (mul r u)))
                                                                      (addCongLeft
                                                                        (add g (mul a v))
                                                                        (add (mul a v) g)
                                                                        (mul r u)
                                                                        (addComm g (mul a v)))
                                                                      (addAssoc
                                                                        (mul a v)
                                                                        g
                                                                        (mul r u))))
                                                                  (addCongRight
                                                                    (add g (mul r u))
                                                                    (add g (mul r u))
                                                                    (mul a v)
                                                                    (refl Nat (add g (mul r u)))))))))))
                                                    (eqSymm
                                                      Nat
                                                      (add
                                                        (add g (add (mul r u) (mul a v)))
                                                        (add
                                                          (mul (mul a q) u)
                                                          (mul (mul a q) x)))
                                                      (add
                                                        (mul a (mul q u))
                                                        (add
                                                          (mul a (mul q x))
                                                          (add (mul a v) (add g (mul r u)))))
                                                      (eqTrans
                                                        Nat
                                                        (add
                                                          (add g (add (mul r u) (mul a v)))
                                                          (add
                                                            (mul (mul a q) u)
                                                            (mul (mul a q) x)))
                                                        (add
                                                          (add (mul a v) (add g (mul r u)))
                                                          (add
                                                            (mul (mul a q) u)
                                                            (mul (mul a q) x)))
                                                        (add
                                                          (mul a (mul q u))
                                                          (add
                                                            (mul a (mul q x))
                                                            (add (mul a v) (add g (mul r u)))))
                                                        (addCongLeft
                                                          (add g (add (mul r u) (mul a v)))
                                                          (add (mul a v) (add g (mul r u)))
                                                          (add
                                                            (mul (mul a q) u)
                                                            (mul (mul a q) x))
                                                          (eqTrans
                                                            Nat
                                                            (add g (add (mul r u) (mul a v)))
                                                            (add g (add (mul r u) (mul a v)))
                                                            (add (mul a v) (add g (mul r u)))
                                                            (addCongLeft
                                                              g
                                                              g
                                                              (add (mul r u) (mul a v))
                                                              (refl Nat g))
                                                            (eqTrans
                                                              Nat
                                                              (add g (add (mul r u) (mul a v)))
                                                              (add g (add (mul a v) (mul r u)))
                                                              (add (mul a v) (add g (mul r u)))
                                                              (addCongRight
                                                                (add (mul r u) (mul a v))
                                                                (add (mul a v) (mul r u))
                                                                g
                                                                (eqTrans
                                                                  Nat
                                                                  (add (mul r u) (mul a v))
                                                                  (add (mul r u) (mul a v))
                                                                  (add (mul a v) (mul r u))
                                                                  (addCongLeft
                                                                    (mul r u)
                                                                    (mul r u)
                                                                    (mul a v)
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul r u)
                                                                      (mul r u)
                                                                      (mul r u)
                                                                      (mulCongLeft
                                                                        r
                                                                        r
                                                                        u
                                                                        (refl Nat r))
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul r u)
                                                                        (mul r u)
                                                                        (mul r u)
                                                                        (mulCongRight
                                                                          u
                                                                          u
                                                                          r
                                                                          (refl Nat u))
                                                                        (refl Nat (mul r u)))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (add (mul r u) (mul a v))
                                                                    (add (mul r u) (mul a v))
                                                                    (add (mul a v) (mul r u))
                                                                    (addCongRight
                                                                      (mul a v)
                                                                      (mul a v)
                                                                      (mul r u)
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
                                                                    (addComm
                                                                      (mul r u)
                                                                      (mul a v)))))
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  g
                                                                  (add (mul a v) (mul r u)))
                                                                (add
                                                                  (mul a v)
                                                                  (add g (mul r u)))
                                                                (add
                                                                  (mul a v)
                                                                  (add g (mul r u)))
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    g
                                                                    (add (mul a v) (mul r u)))
                                                                  (add
                                                                    (add g (mul a v))
                                                                    (mul r u))
                                                                  (add
                                                                    (mul a v)
                                                                    (add g (mul r u)))
                                                                  (eqSymm
                                                                    Nat
                                                                    (add
                                                                      (add g (mul a v))
                                                                      (mul r u))
                                                                    (add
                                                                      g
                                                                      (add (mul a v) (mul r u)))
                                                                    (addAssoc
                                                                      g
                                                                      (mul a v)
                                                                      (mul r u)))
                                                                  (eqTrans
                                                                    Nat
                                                                    (add
                                                                      (add g (mul a v))
                                                                      (mul r u))
                                                                    (add
                                                                      (add (mul a v) g)
                                                                      (mul r u))
                                                                    (add
                                                                      (mul a v)
                                                                      (add g (mul r u)))
                                                                    (addCongLeft
                                                                      (add g (mul a v))
                                                                      (add (mul a v) g)
                                                                      (mul r u)
                                                                      (addComm g (mul a v)))
                                                                    (addAssoc
                                                                      (mul a v)
                                                                      g
                                                                      (mul r u))))
                                                                (addCongRight
                                                                  (add g (mul r u))
                                                                  (add g (mul r u))
                                                                  (mul a v)
                                                                  (refl Nat (add g (mul r u))))))))
                                                        (eqTrans
                                                          Nat
                                                          (add
                                                            (add (mul a v) (add g (mul r u)))
                                                            (add
                                                              (mul (mul a q) u)
                                                              (mul (mul a q) x)))
                                                          (add
                                                            (add (mul a v) (add g (mul r u)))
                                                            (add
                                                              (mul a (mul q u))
                                                              (mul a (mul q x))))
                                                          (add
                                                            (mul a (mul q u))
                                                            (add
                                                              (mul a (mul q x))
                                                              (add (mul a v) (add g (mul r u)))))
                                                          (addCongRight
                                                            (add
                                                              (mul (mul a q) u)
                                                              (mul (mul a q) x))
                                                            (add
                                                              (mul a (mul q u))
                                                              (mul a (mul q x)))
                                                            (add (mul a v) (add g (mul r u)))
                                                            (eqTrans
                                                              Nat
                                                              (add
                                                                (mul (mul a q) u)
                                                                (mul (mul a q) x))
                                                              (add
                                                                (mul a (mul q u))
                                                                (mul (mul a q) x))
                                                              (add
                                                                (mul a (mul q u))
                                                                (mul a (mul q x)))
                                                              (addCongLeft
                                                                (mul (mul a q) u)
                                                                (mul a (mul q u))
                                                                (mul (mul a q) x)
                                                                (eqTrans
                                                                  Nat
                                                                  (mul (mul a q) u)
                                                                  (mul (mul a q) u)
                                                                  (mul a (mul q u))
                                                                  (mulCongLeft
                                                                    (mul a q)
                                                                    (mul a q)
                                                                    u
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul a q)
                                                                      (mul a q)
                                                                      (mul a q)
                                                                      (mulCongLeft
                                                                        a
                                                                        a
                                                                        q
                                                                        (refl Nat a))
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul a q)
                                                                        (mul a q)
                                                                        (mul a q)
                                                                        (mulCongRight
                                                                          q
                                                                          q
                                                                          a
                                                                          (refl Nat q))
                                                                        (refl Nat (mul a q)))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul (mul a q) u)
                                                                    (mul (mul a q) u)
                                                                    (mul a (mul q u))
                                                                    (mulCongRight
                                                                      u
                                                                      u
                                                                      (mul a q)
                                                                      (refl Nat u))
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul (mul a q) u)
                                                                      (mul a (mul q u))
                                                                      (mul a (mul q u))
                                                                      (mulAssoc a q u)
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul a (mul q u))
                                                                        (mul a (mul q u))
                                                                        (mul a (mul q u))
                                                                        (mulCongRight
                                                                          (mul q u)
                                                                          (mul q u)
                                                                          a
                                                                          (refl Nat (mul q u)))
                                                                        (refl
                                                                          Nat
                                                                          (mul a (mul q u))))))))
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul (mul a q) x))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a (mul q x)))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a (mul q x)))
                                                                (addCongRight
                                                                  (mul (mul a q) x)
                                                                  (mul a (mul q x))
                                                                  (mul a (mul q u))
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul (mul a q) x)
                                                                    (mul (mul a q) x)
                                                                    (mul a (mul q x))
                                                                    (mulCongLeft
                                                                      (mul a q)
                                                                      (mul a q)
                                                                      x
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul a q)
                                                                        (mul a q)
                                                                        (mul a q)
                                                                        (mulCongLeft
                                                                          a
                                                                          a
                                                                          q
                                                                          (refl Nat a))
                                                                        (eqTrans
                                                                          Nat
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mulCongRight
                                                                            q
                                                                            q
                                                                            a
                                                                            (refl Nat q))
                                                                          (refl Nat (mul a q)))))
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul (mul a q) x)
                                                                      (mul (mul a q) x)
                                                                      (mul a (mul q x))
                                                                      (mulCongRight
                                                                        x
                                                                        x
                                                                        (mul a q)
                                                                        (refl Nat x))
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul (mul a q) x)
                                                                        (mul a (mul q x))
                                                                        (mul a (mul q x))
                                                                        (mulAssoc a q x)
                                                                        (eqTrans
                                                                          Nat
                                                                          (mul a (mul q x))
                                                                          (mul a (mul q x))
                                                                          (mul a (mul q x))
                                                                          (mulCongRight
                                                                            (mul q x)
                                                                            (mul q x)
                                                                            a
                                                                            (refl Nat (mul q x)))
                                                                          (refl
                                                                            Nat
                                                                            (mul a (mul q x))))))))
                                                                (refl
                                                                  Nat
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul a (mul q x)))))))
                                                          (eqTrans
                                                            Nat
                                                            (add
                                                              (add (mul a v) (add g (mul r u)))
                                                              (add
                                                                (mul a (mul q u))
                                                                (mul a (mul q x))))
                                                            (add
                                                              (mul a v)
                                                              (add
                                                                (add g (mul r u))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a (mul q x)))))
                                                            (add
                                                              (mul a (mul q u))
                                                              (add
                                                                (mul a (mul q x))
                                                                (add
                                                                  (mul a v)
                                                                  (add g (mul r u)))))
                                                            (addAssoc
                                                              (mul a v)
                                                              (add g (mul r u))
                                                              (add
                                                                (mul a (mul q u))
                                                                (mul a (mul q x))))
                                                            (eqTrans
                                                              Nat
                                                              (add
                                                                (mul a v)
                                                                (add
                                                                  (add g (mul r u))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul a (mul q x)))))
                                                              (add
                                                                (mul a v)
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add g (mul r u)))))
                                                              (add
                                                                (mul a (mul q u))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add
                                                                    (mul a v)
                                                                    (add g (mul r u)))))
                                                              (addCongRight
                                                                (add
                                                                  (add g (mul r u))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul a (mul q x))))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add g (mul r u))))
                                                                (mul a v)
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    (add g (mul r u))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (mul a (mul q x))))
                                                                  (add
                                                                    g
                                                                    (add
                                                                      (mul r u)
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul a (mul q x)))))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add g (mul r u))))
                                                                  (addAssoc
                                                                    g
                                                                    (mul r u)
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (mul a (mul q x))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (add
                                                                      g
                                                                      (add
                                                                        (mul r u)
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul a (mul q x)))))
                                                                    (add
                                                                      g
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r u))))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u))))
                                                                    (addCongRight
                                                                      (add
                                                                        (mul r u)
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul a (mul q x))))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r u)))
                                                                      g
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (mul r u)
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul a (mul q x))))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            (mul r u)
                                                                            (mul a (mul q x))))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r u)))
                                                                        (eqTrans
                                                                          Nat
                                                                          (add
                                                                            (mul r u)
                                                                            (add
                                                                              (mul a (mul q u))
                                                                              (mul a (mul q x))))
                                                                          (add
                                                                            (add
                                                                              (mul r u)
                                                                              (mul a (mul q u)))
                                                                            (mul a (mul q x)))
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (add
                                                                              (mul r u)
                                                                              (mul a (mul q x))))
                                                                          (eqSymm
                                                                            Nat
                                                                            (add
                                                                              (add
                                                                                (mul r u)
                                                                                (mul
                                                                                  a
                                                                                  (mul q u)))
                                                                              (mul a (mul q x)))
                                                                            (add
                                                                              (mul r u)
                                                                              (add
                                                                                (mul
                                                                                  a
                                                                                  (mul q u))
                                                                                (mul
                                                                                  a
                                                                                  (mul q x))))
                                                                            (addAssoc
                                                                              (mul r u)
                                                                              (mul a (mul q u))
                                                                              (mul a (mul q x))))
                                                                          (eqTrans
                                                                            Nat
                                                                            (add
                                                                              (add
                                                                                (mul r u)
                                                                                (mul
                                                                                  a
                                                                                  (mul q u)))
                                                                              (mul a (mul q x)))
                                                                            (add
                                                                              (add
                                                                                (mul
                                                                                  a
                                                                                  (mul q u))
                                                                                (mul r u))
                                                                              (mul a (mul q x)))
                                                                            (add
                                                                              (mul a (mul q u))
                                                                              (add
                                                                                (mul r u)
                                                                                (mul
                                                                                  a
                                                                                  (mul q x))))
                                                                            (addCongLeft
                                                                              (add
                                                                                (mul r u)
                                                                                (mul
                                                                                  a
                                                                                  (mul q u)))
                                                                              (add
                                                                                (mul
                                                                                  a
                                                                                  (mul q u))
                                                                                (mul r u))
                                                                              (mul a (mul q x))
                                                                              (addComm
                                                                                (mul r u)
                                                                                (mul
                                                                                  a
                                                                                  (mul q u))))
                                                                            (addAssoc
                                                                              (mul a (mul q u))
                                                                              (mul r u)
                                                                              (mul a (mul q x)))))
                                                                        (addCongRight
                                                                          (add
                                                                            (mul r u)
                                                                            (mul a (mul q x)))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r u))
                                                                          (mul a (mul q u))
                                                                          (addComm
                                                                            (mul r u)
                                                                            (mul a (mul q x))))))
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        g
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r u))))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          g
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r u))))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add g (mul r u))))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          g
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r u))))
                                                                        (add
                                                                          (add
                                                                            g
                                                                            (mul a (mul q u)))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r u)))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            g
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r u))))
                                                                        (eqSymm
                                                                          Nat
                                                                          (add
                                                                            (add
                                                                              g
                                                                              (mul a (mul q u)))
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r u)))
                                                                          (add
                                                                            g
                                                                            (add
                                                                              (mul a (mul q u))
                                                                              (add
                                                                                (mul
                                                                                  a
                                                                                  (mul q x))
                                                                                (mul r u))))
                                                                          (addAssoc
                                                                            g
                                                                            (mul a (mul q u))
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r u))))
                                                                        (eqTrans
                                                                          Nat
                                                                          (add
                                                                            (add
                                                                              g
                                                                              (mul a (mul q u)))
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r u)))
                                                                          (add
                                                                            (add
                                                                              (mul a (mul q u))
                                                                              g)
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r u)))
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (add
                                                                              g
                                                                              (add
                                                                                (mul
                                                                                  a
                                                                                  (mul q x))
                                                                                (mul r u))))
                                                                          (addCongLeft
                                                                            (add
                                                                              g
                                                                              (mul a (mul q u)))
                                                                            (add
                                                                              (mul a (mul q u))
                                                                              g)
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r u))
                                                                            (addComm
                                                                              g
                                                                              (mul a (mul q u))))
                                                                          (addAssoc
                                                                            (mul a (mul q u))
                                                                            g
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r u)))))
                                                                      (addCongRight
                                                                        (add
                                                                          g
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r u)))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add g (mul r u)))
                                                                        (mul a (mul q u))
                                                                        (eqTrans
                                                                          Nat
                                                                          (add
                                                                            g
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r u)))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (add g (mul r u)))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (add g (mul r u)))
                                                                          (eqTrans
                                                                            Nat
                                                                            (add
                                                                              g
                                                                              (add
                                                                                (mul
                                                                                  a
                                                                                  (mul q x))
                                                                                (mul r u)))
                                                                            (add
                                                                              (add
                                                                                g
                                                                                (mul
                                                                                  a
                                                                                  (mul q x)))
                                                                              (mul r u))
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (add g (mul r u)))
                                                                            (eqSymm
                                                                              Nat
                                                                              (add
                                                                                (add
                                                                                  g
                                                                                  (mul
                                                                                    a
                                                                                    (mul q x)))
                                                                                (mul r u))
                                                                              (add
                                                                                g
                                                                                (add
                                                                                  (mul
                                                                                    a
                                                                                    (mul q x))
                                                                                  (mul r u)))
                                                                              (addAssoc
                                                                                g
                                                                                (mul
                                                                                  a
                                                                                  (mul q x))
                                                                                (mul r u)))
                                                                            (eqTrans
                                                                              Nat
                                                                              (add
                                                                                (add
                                                                                  g
                                                                                  (mul
                                                                                    a
                                                                                    (mul q x)))
                                                                                (mul r u))
                                                                              (add
                                                                                (add
                                                                                  (mul
                                                                                    a
                                                                                    (mul q x))
                                                                                  g)
                                                                                (mul r u))
                                                                              (add
                                                                                (mul
                                                                                  a
                                                                                  (mul q x))
                                                                                (add
                                                                                  g
                                                                                  (mul r u)))
                                                                              (addCongLeft
                                                                                (add
                                                                                  g
                                                                                  (mul
                                                                                    a
                                                                                    (mul q x)))
                                                                                (add
                                                                                  (mul
                                                                                    a
                                                                                    (mul q x))
                                                                                  g)
                                                                                (mul r u)
                                                                                (addComm
                                                                                  g
                                                                                  (mul
                                                                                    a
                                                                                    (mul q x))))
                                                                              (addAssoc
                                                                                (mul
                                                                                  a
                                                                                  (mul q x))
                                                                                g
                                                                                (mul r u))))
                                                                          (addCongRight
                                                                            (add g (mul r u))
                                                                            (add g (mul r u))
                                                                            (mul a (mul q x))
                                                                            (refl
                                                                              Nat
                                                                              (add g (mul r u))))))))))
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  (mul a v)
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add g (mul r u)))))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (add
                                                                    (mul a v)
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add g (mul r u)))))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add
                                                                      (mul a v)
                                                                      (add g (mul r u)))))
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    (mul a v)
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u)))))
                                                                  (add
                                                                    (add
                                                                      (mul a v)
                                                                      (mul a (mul q u)))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add g (mul r u))))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a v)
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u)))))
                                                                  (eqSymm
                                                                    Nat
                                                                    (add
                                                                      (add
                                                                        (mul a v)
                                                                        (mul a (mul q u)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u))))
                                                                    (add
                                                                      (mul a v)
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add g (mul r u)))))
                                                                    (addAssoc
                                                                      (mul a v)
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u)))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (add
                                                                      (add
                                                                        (mul a v)
                                                                        (mul a (mul q u)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u))))
                                                                    (add
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul a v))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u))))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a v)
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add g (mul r u)))))
                                                                    (addCongLeft
                                                                      (add
                                                                        (mul a v)
                                                                        (mul a (mul q u)))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul a v))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u)))
                                                                      (addComm
                                                                        (mul a v)
                                                                        (mul a (mul q u))))
                                                                    (addAssoc
                                                                      (mul a (mul q u))
                                                                      (mul a v)
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u))))))
                                                                (addCongRight
                                                                  (add
                                                                    (mul a v)
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add g (mul r u))))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add
                                                                      (mul a v)
                                                                      (add g (mul r u))))
                                                                  (mul a (mul q u))
                                                                  (eqTrans
                                                                    Nat
                                                                    (add
                                                                      (mul a v)
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add g (mul r u))))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add
                                                                        (mul a v)
                                                                        (add g (mul r u))))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add
                                                                        (mul a v)
                                                                        (add g (mul r u))))
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (mul a v)
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add g (mul r u))))
                                                                      (add
                                                                        (add
                                                                          (mul a v)
                                                                          (mul a (mul q x)))
                                                                        (add g (mul r u)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a v)
                                                                          (add g (mul r u))))
                                                                      (eqSymm
                                                                        Nat
                                                                        (add
                                                                          (add
                                                                            (mul a v)
                                                                            (mul a (mul q x)))
                                                                          (add g (mul r u)))
                                                                        (add
                                                                          (mul a v)
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (add g (mul r u))))
                                                                        (addAssoc
                                                                          (mul a v)
                                                                          (mul a (mul q x))
                                                                          (add g (mul r u))))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (add
                                                                            (mul a v)
                                                                            (mul a (mul q x)))
                                                                          (add g (mul r u)))
                                                                        (add
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul a v))
                                                                          (add g (mul r u)))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add
                                                                            (mul a v)
                                                                            (add g (mul r u))))
                                                                        (addCongLeft
                                                                          (add
                                                                            (mul a v)
                                                                            (mul a (mul q x)))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul a v))
                                                                          (add g (mul r u))
                                                                          (addComm
                                                                            (mul a v)
                                                                            (mul a (mul q x))))
                                                                        (addAssoc
                                                                          (mul a (mul q x))
                                                                          (mul a v)
                                                                          (add g (mul r u)))))
                                                                    (addCongRight
                                                                      (add
                                                                        (mul a v)
                                                                        (add g (mul r u)))
                                                                      (add
                                                                        (mul a v)
                                                                        (add g (mul r u)))
                                                                      (mul a (mul q x))
                                                                      (refl
                                                                        Nat
                                                                        (add
                                                                          (mul a v)
                                                                          (add g (mul r u))))))))))))))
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
                                                      (eqTrans
                                                        Nat
                                                        (add
                                                          (add (mul r x) (mul a y))
                                                          (add
                                                            (mul (mul a q) u)
                                                            (mul (mul a q) x)))
                                                        (add
                                                          (mul a (mul q u))
                                                          (add
                                                            (mul a (mul q x))
                                                            (add (mul a y) (mul r x))))
                                                        (add
                                                          (mul a (add y (mul q u)))
                                                          (mul (add (mul a q) r) x))
                                                        (eqTrans
                                                          Nat
                                                          (add
                                                            (add (mul r x) (mul a y))
                                                            (add
                                                              (mul (mul a q) u)
                                                              (mul (mul a q) x)))
                                                          (add
                                                            (add (mul a y) (mul r x))
                                                            (add
                                                              (mul (mul a q) u)
                                                              (mul (mul a q) x)))
                                                          (add
                                                            (mul a (mul q u))
                                                            (add
                                                              (mul a (mul q x))
                                                              (add (mul a y) (mul r x))))
                                                          (addCongLeft
                                                            (add (mul r x) (mul a y))
                                                            (add (mul a y) (mul r x))
                                                            (add
                                                              (mul (mul a q) u)
                                                              (mul (mul a q) x))
                                                            (eqTrans
                                                              Nat
                                                              (add (mul r x) (mul a y))
                                                              (add (mul r x) (mul a y))
                                                              (add (mul a y) (mul r x))
                                                              (addCongLeft
                                                                (mul r x)
                                                                (mul r x)
                                                                (mul a y)
                                                                (eqTrans
                                                                  Nat
                                                                  (mul r x)
                                                                  (mul r x)
                                                                  (mul r x)
                                                                  (mulCongLeft
                                                                    r
                                                                    r
                                                                    x
                                                                    (refl Nat r))
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul r x)
                                                                    (mul r x)
                                                                    (mul r x)
                                                                    (mulCongRight
                                                                      x
                                                                      x
                                                                      r
                                                                      (refl Nat x))
                                                                    (refl Nat (mul r x)))))
                                                              (eqTrans
                                                                Nat
                                                                (add (mul r x) (mul a y))
                                                                (add (mul r x) (mul a y))
                                                                (add (mul a y) (mul r x))
                                                                (addCongRight
                                                                  (mul a y)
                                                                  (mul a y)
                                                                  (mul r x)
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul a y)
                                                                    (mul a y)
                                                                    (mul a y)
                                                                    (mulCongLeft
                                                                      a
                                                                      a
                                                                      y
                                                                      (refl Nat a))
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
                                                                (addComm (mul r x) (mul a y)))))
                                                          (eqTrans
                                                            Nat
                                                            (add
                                                              (add (mul a y) (mul r x))
                                                              (add
                                                                (mul (mul a q) u)
                                                                (mul (mul a q) x)))
                                                            (add
                                                              (add (mul a y) (mul r x))
                                                              (add
                                                                (mul a (mul q u))
                                                                (mul a (mul q x))))
                                                            (add
                                                              (mul a (mul q u))
                                                              (add
                                                                (mul a (mul q x))
                                                                (add (mul a y) (mul r x))))
                                                            (addCongRight
                                                              (add
                                                                (mul (mul a q) u)
                                                                (mul (mul a q) x))
                                                              (add
                                                                (mul a (mul q u))
                                                                (mul a (mul q x)))
                                                              (add (mul a y) (mul r x))
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  (mul (mul a q) u)
                                                                  (mul (mul a q) x))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul (mul a q) x))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a (mul q x)))
                                                                (addCongLeft
                                                                  (mul (mul a q) u)
                                                                  (mul a (mul q u))
                                                                  (mul (mul a q) x)
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul (mul a q) u)
                                                                    (mul (mul a q) u)
                                                                    (mul a (mul q u))
                                                                    (mulCongLeft
                                                                      (mul a q)
                                                                      (mul a q)
                                                                      u
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul a q)
                                                                        (mul a q)
                                                                        (mul a q)
                                                                        (mulCongLeft
                                                                          a
                                                                          a
                                                                          q
                                                                          (refl Nat a))
                                                                        (eqTrans
                                                                          Nat
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mulCongRight
                                                                            q
                                                                            q
                                                                            a
                                                                            (refl Nat q))
                                                                          (refl Nat (mul a q)))))
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul (mul a q) u)
                                                                      (mul (mul a q) u)
                                                                      (mul a (mul q u))
                                                                      (mulCongRight
                                                                        u
                                                                        u
                                                                        (mul a q)
                                                                        (refl Nat u))
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul (mul a q) u)
                                                                        (mul a (mul q u))
                                                                        (mul a (mul q u))
                                                                        (mulAssoc a q u)
                                                                        (eqTrans
                                                                          Nat
                                                                          (mul a (mul q u))
                                                                          (mul a (mul q u))
                                                                          (mul a (mul q u))
                                                                          (mulCongRight
                                                                            (mul q u)
                                                                            (mul q u)
                                                                            a
                                                                            (refl Nat (mul q u)))
                                                                          (refl
                                                                            Nat
                                                                            (mul a (mul q u))))))))
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul (mul a q) x))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul a (mul q x)))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul a (mul q x)))
                                                                  (addCongRight
                                                                    (mul (mul a q) x)
                                                                    (mul a (mul q x))
                                                                    (mul a (mul q u))
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul (mul a q) x)
                                                                      (mul (mul a q) x)
                                                                      (mul a (mul q x))
                                                                      (mulCongLeft
                                                                        (mul a q)
                                                                        (mul a q)
                                                                        x
                                                                        (eqTrans
                                                                          Nat
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mulCongLeft
                                                                            a
                                                                            a
                                                                            q
                                                                            (refl Nat a))
                                                                          (eqTrans
                                                                            Nat
                                                                            (mul a q)
                                                                            (mul a q)
                                                                            (mul a q)
                                                                            (mulCongRight
                                                                              q
                                                                              q
                                                                              a
                                                                              (refl Nat q))
                                                                            (refl Nat (mul a q)))))
                                                                      (eqTrans
                                                                        Nat
                                                                        (mul (mul a q) x)
                                                                        (mul (mul a q) x)
                                                                        (mul a (mul q x))
                                                                        (mulCongRight
                                                                          x
                                                                          x
                                                                          (mul a q)
                                                                          (refl Nat x))
                                                                        (eqTrans
                                                                          Nat
                                                                          (mul (mul a q) x)
                                                                          (mul a (mul q x))
                                                                          (mul a (mul q x))
                                                                          (mulAssoc a q x)
                                                                          (eqTrans
                                                                            Nat
                                                                            (mul a (mul q x))
                                                                            (mul a (mul q x))
                                                                            (mul a (mul q x))
                                                                            (mulCongRight
                                                                              (mul q x)
                                                                              (mul q x)
                                                                              a
                                                                              (refl
                                                                                Nat
                                                                                (mul q x)))
                                                                            (refl
                                                                              Nat
                                                                              (mul a (mul q x))))))))
                                                                  (refl
                                                                    Nat
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (mul a (mul q x)))))))
                                                            (eqTrans
                                                              Nat
                                                              (add
                                                                (add (mul a y) (mul r x))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a (mul q x))))
                                                              (add
                                                                (mul a y)
                                                                (add
                                                                  (mul r x)
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul a (mul q x)))))
                                                              (add
                                                                (mul a (mul q u))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a y) (mul r x))))
                                                              (addAssoc
                                                                (mul a y)
                                                                (mul r x)
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a (mul q x))))
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  (mul a y)
                                                                  (add
                                                                    (mul r x)
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (mul a (mul q x)))))
                                                                (add
                                                                  (mul a y)
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (mul r x))))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add (mul a y) (mul r x))))
                                                                (addCongRight
                                                                  (add
                                                                    (mul r x)
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (mul a (mul q x))))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (mul r x)))
                                                                  (mul a y)
                                                                  (eqTrans
                                                                    Nat
                                                                    (add
                                                                      (mul r x)
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul a (mul q x))))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul r x)
                                                                        (mul a (mul q x))))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul r x)))
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (mul r x)
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul a (mul q x))))
                                                                      (add
                                                                        (add
                                                                          (mul r x)
                                                                          (mul a (mul q u)))
                                                                        (mul a (mul q x)))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul r x)
                                                                          (mul a (mul q x))))
                                                                      (eqSymm
                                                                        Nat
                                                                        (add
                                                                          (add
                                                                            (mul r x)
                                                                            (mul a (mul q u)))
                                                                          (mul a (mul q x)))
                                                                        (add
                                                                          (mul r x)
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul a (mul q x))))
                                                                        (addAssoc
                                                                          (mul r x)
                                                                          (mul a (mul q u))
                                                                          (mul a (mul q x))))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (add
                                                                            (mul r x)
                                                                            (mul a (mul q u)))
                                                                          (mul a (mul q x)))
                                                                        (add
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul r x))
                                                                          (mul a (mul q x)))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            (mul r x)
                                                                            (mul a (mul q x))))
                                                                        (addCongLeft
                                                                          (add
                                                                            (mul r x)
                                                                            (mul a (mul q u)))
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul r x))
                                                                          (mul a (mul q x))
                                                                          (addComm
                                                                            (mul r x)
                                                                            (mul a (mul q u))))
                                                                        (addAssoc
                                                                          (mul a (mul q u))
                                                                          (mul r x)
                                                                          (mul a (mul q x)))))
                                                                    (addCongRight
                                                                      (add
                                                                        (mul r x)
                                                                        (mul a (mul q x)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul r x))
                                                                      (mul a (mul q u))
                                                                      (addComm
                                                                        (mul r x)
                                                                        (mul a (mul q x))))))
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    (mul a y)
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul r x))))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a y)
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul r x))))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add (mul a y) (mul r x))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (add
                                                                      (mul a y)
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x))))
                                                                    (add
                                                                      (add
                                                                        (mul a y)
                                                                        (mul a (mul q u)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul r x)))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a y)
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x))))
                                                                    (eqSymm
                                                                      Nat
                                                                      (add
                                                                        (add
                                                                          (mul a y)
                                                                          (mul a (mul q u)))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x)))
                                                                      (add
                                                                        (mul a y)
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r x))))
                                                                      (addAssoc
                                                                        (mul a y)
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x))))
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (add
                                                                          (mul a y)
                                                                          (mul a (mul q u)))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x)))
                                                                      (add
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul a y))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x)))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (add
                                                                          (mul a y)
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r x))))
                                                                      (addCongLeft
                                                                        (add
                                                                          (mul a y)
                                                                          (mul a (mul q u)))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul a y))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x))
                                                                        (addComm
                                                                          (mul a y)
                                                                          (mul a (mul q u))))
                                                                      (addAssoc
                                                                        (mul a (mul q u))
                                                                        (mul a y)
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x)))))
                                                                  (addCongRight
                                                                    (add
                                                                      (mul a y)
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul r x)))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add (mul a y) (mul r x)))
                                                                    (mul a (mul q u))
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (mul a y)
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a y)
                                                                          (mul r x)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a y)
                                                                          (mul r x)))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (mul a y)
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r x)))
                                                                        (add
                                                                          (add
                                                                            (mul a y)
                                                                            (mul a (mul q x)))
                                                                          (mul r x))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add
                                                                            (mul a y)
                                                                            (mul r x)))
                                                                        (eqSymm
                                                                          Nat
                                                                          (add
                                                                            (add
                                                                              (mul a y)
                                                                              (mul a (mul q x)))
                                                                            (mul r x))
                                                                          (add
                                                                            (mul a y)
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r x)))
                                                                          (addAssoc
                                                                            (mul a y)
                                                                            (mul a (mul q x))
                                                                            (mul r x)))
                                                                        (eqTrans
                                                                          Nat
                                                                          (add
                                                                            (add
                                                                              (mul a y)
                                                                              (mul a (mul q x)))
                                                                            (mul r x))
                                                                          (add
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul a y))
                                                                            (mul r x))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (add
                                                                              (mul a y)
                                                                              (mul r x)))
                                                                          (addCongLeft
                                                                            (add
                                                                              (mul a y)
                                                                              (mul a (mul q x)))
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul a y))
                                                                            (mul r x)
                                                                            (addComm
                                                                              (mul a y)
                                                                              (mul a (mul q x))))
                                                                          (addAssoc
                                                                            (mul a (mul q x))
                                                                            (mul a y)
                                                                            (mul r x))))
                                                                      (addCongRight
                                                                        (add
                                                                          (mul a y)
                                                                          (mul r x))
                                                                        (add
                                                                          (mul a y)
                                                                          (mul r x))
                                                                        (mul a (mul q x))
                                                                        (refl
                                                                          Nat
                                                                          (add
                                                                            (mul a y)
                                                                            (mul r x)))))))))))
                                                        (eqSymm
                                                          Nat
                                                          (add
                                                            (mul a (add y (mul q u)))
                                                            (mul (add (mul a q) r) x))
                                                          (add
                                                            (mul a (mul q u))
                                                            (add
                                                              (mul a (mul q x))
                                                              (add (mul a y) (mul r x))))
                                                          (eqTrans
                                                            Nat
                                                            (add
                                                              (mul a (add y (mul q u)))
                                                              (mul (add (mul a q) r) x))
                                                            (add
                                                              (add (mul a (mul q u)) (mul a y))
                                                              (mul (add (mul a q) r) x))
                                                            (add
                                                              (mul a (mul q u))
                                                              (add
                                                                (mul a (mul q x))
                                                                (add (mul a y) (mul r x))))
                                                            (addCongLeft
                                                              (mul a (add y (mul q u)))
                                                              (add (mul a (mul q u)) (mul a y))
                                                              (mul (add (mul a q) r) x)
                                                              (eqTrans
                                                                Nat
                                                                (mul a (add y (mul q u)))
                                                                (mul a (add y (mul q u)))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a y))
                                                                (mulCongLeft
                                                                  a
                                                                  a
                                                                  (add y (mul q u))
                                                                  (refl Nat a))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul a (add y (mul q u)))
                                                                  (mul a (add (mul q u) y))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul a y))
                                                                  (mulCongRight
                                                                    (add y (mul q u))
                                                                    (add (mul q u) y)
                                                                    a
                                                                    (eqTrans
                                                                      Nat
                                                                      (add y (mul q u))
                                                                      (add y (mul q u))
                                                                      (add (mul q u) y)
                                                                      (addCongLeft
                                                                        y
                                                                        y
                                                                        (mul q u)
                                                                        (refl Nat y))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add y (mul q u))
                                                                        (add y (mul q u))
                                                                        (add (mul q u) y)
                                                                        (addCongRight
                                                                          (mul q u)
                                                                          (mul q u)
                                                                          y
                                                                          (eqTrans
                                                                            Nat
                                                                            (mul q u)
                                                                            (mul q u)
                                                                            (mul q u)
                                                                            (mulCongLeft
                                                                              q
                                                                              q
                                                                              u
                                                                              (refl Nat q))
                                                                            (eqTrans
                                                                              Nat
                                                                              (mul q u)
                                                                              (mul q u)
                                                                              (mul q u)
                                                                              (mulCongRight
                                                                                u
                                                                                u
                                                                                q
                                                                                (refl Nat u))
                                                                              (refl
                                                                                Nat
                                                                                (mul q u)))))
                                                                        (addComm y (mul q u)))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul a (add (mul q u) y))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (mul a y))
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (mul a y))
                                                                    (mulAddRight a (mul q u) y)
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul a y))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul a y))
                                                                      (add
                                                                        (mul a (mul q u))
                                                                        (mul a y))
                                                                      (addCongLeft
                                                                        (mul a (mul q u))
                                                                        (mul a (mul q u))
                                                                        (mul a y)
                                                                        (refl
                                                                          Nat
                                                                          (mul a (mul q u))))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul a y))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul a y))
                                                                        (add
                                                                          (mul a (mul q u))
                                                                          (mul a y))
                                                                        (addCongRight
                                                                          (mul a y)
                                                                          (mul a y)
                                                                          (mul a (mul q u))
                                                                          (refl Nat (mul a y)))
                                                                        (refl
                                                                          Nat
                                                                          (add
                                                                            (mul a (mul q u))
                                                                            (mul a y)))))))))
                                                            (eqTrans
                                                              Nat
                                                              (add
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a y))
                                                                (mul (add (mul a q) r) x))
                                                              (add
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a y))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (mul r x)))
                                                              (add
                                                                (mul a (mul q u))
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (add (mul a y) (mul r x))))
                                                              (addCongRight
                                                                (mul (add (mul a q) r) x)
                                                                (add
                                                                  (mul a (mul q x))
                                                                  (mul r x))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (mul a y))
                                                                (eqTrans
                                                                  Nat
                                                                  (mul (add (mul a q) r) x)
                                                                  (mul (add (mul a q) r) x)
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (mul r x))
                                                                  (mulCongLeft
                                                                    (add (mul a q) r)
                                                                    (add (mul a q) r)
                                                                    x
                                                                    (eqTrans
                                                                      Nat
                                                                      (add (mul a q) r)
                                                                      (add (mul a q) r)
                                                                      (add (mul a q) r)
                                                                      (addCongLeft
                                                                        (mul a q)
                                                                        (mul a q)
                                                                        r
                                                                        (eqTrans
                                                                          Nat
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mul a q)
                                                                          (mulCongLeft
                                                                            a
                                                                            a
                                                                            q
                                                                            (refl Nat a))
                                                                          (eqTrans
                                                                            Nat
                                                                            (mul a q)
                                                                            (mul a q)
                                                                            (mul a q)
                                                                            (mulCongRight
                                                                              q
                                                                              q
                                                                              a
                                                                              (refl Nat q))
                                                                            (refl Nat (mul a q)))))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add (mul a q) r)
                                                                        (add (mul a q) r)
                                                                        (add (mul a q) r)
                                                                        (addCongRight
                                                                          r
                                                                          r
                                                                          (mul a q)
                                                                          (refl Nat r))
                                                                        (refl
                                                                          Nat
                                                                          (add (mul a q) r)))))
                                                                  (eqTrans
                                                                    Nat
                                                                    (mul (add (mul a q) r) x)
                                                                    (mul (add (mul a q) r) x)
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (mul r x))
                                                                    (mulCongRight
                                                                      x
                                                                      x
                                                                      (add (mul a q) r)
                                                                      (refl Nat x))
                                                                    (eqTrans
                                                                      Nat
                                                                      (mul (add (mul a q) r) x)
                                                                      (add
                                                                        (mul (mul a q) x)
                                                                        (mul r x))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul r x))
                                                                      (mulAddLeft (mul a q) r x)
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (mul (mul a q) x)
                                                                          (mul r x))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x))
                                                                        (addCongLeft
                                                                          (mul (mul a q) x)
                                                                          (mul a (mul q x))
                                                                          (mul r x)
                                                                          (eqTrans
                                                                            Nat
                                                                            (mul (mul a q) x)
                                                                            (mul a (mul q x))
                                                                            (mul a (mul q x))
                                                                            (mulAssoc a q x)
                                                                            (eqTrans
                                                                              Nat
                                                                              (mul a (mul q x))
                                                                              (mul a (mul q x))
                                                                              (mul a (mul q x))
                                                                              (mulCongRight
                                                                                (mul q x)
                                                                                (mul q x)
                                                                                a
                                                                                (refl
                                                                                  Nat
                                                                                  (mul q x)))
                                                                              (refl
                                                                                Nat
                                                                                (mul
                                                                                  a
                                                                                  (mul q x))))))
                                                                        (eqTrans
                                                                          Nat
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r x))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r x))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r x))
                                                                          (addCongRight
                                                                            (mul r x)
                                                                            (mul r x)
                                                                            (mul a (mul q x))
                                                                            (refl Nat (mul r x)))
                                                                          (refl
                                                                            Nat
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r x)))))))))
                                                              (eqTrans
                                                                Nat
                                                                (add
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (mul a y))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (mul r x)))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (add
                                                                    (mul a y)
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (mul r x))))
                                                                (add
                                                                  (mul a (mul q u))
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (add (mul a y) (mul r x))))
                                                                (addAssoc
                                                                  (mul a (mul q u))
                                                                  (mul a y)
                                                                  (add
                                                                    (mul a (mul q x))
                                                                    (mul r x)))
                                                                (eqTrans
                                                                  Nat
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a y)
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul r x))))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add (mul a y) (mul r x))))
                                                                  (add
                                                                    (mul a (mul q u))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add (mul a y) (mul r x))))
                                                                  (addCongRight
                                                                    (add
                                                                      (mul a y)
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (mul r x)))
                                                                    (add
                                                                      (mul a (mul q x))
                                                                      (add (mul a y) (mul r x)))
                                                                    (mul a (mul q u))
                                                                    (eqTrans
                                                                      Nat
                                                                      (add
                                                                        (mul a y)
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (mul r x)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a y)
                                                                          (mul r x)))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a y)
                                                                          (mul r x)))
                                                                      (eqTrans
                                                                        Nat
                                                                        (add
                                                                          (mul a y)
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (mul r x)))
                                                                        (add
                                                                          (add
                                                                            (mul a y)
                                                                            (mul a (mul q x)))
                                                                          (mul r x))
                                                                        (add
                                                                          (mul a (mul q x))
                                                                          (add
                                                                            (mul a y)
                                                                            (mul r x)))
                                                                        (eqSymm
                                                                          Nat
                                                                          (add
                                                                            (add
                                                                              (mul a y)
                                                                              (mul a (mul q x)))
                                                                            (mul r x))
                                                                          (add
                                                                            (mul a y)
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul r x)))
                                                                          (addAssoc
                                                                            (mul a y)
                                                                            (mul a (mul q x))
                                                                            (mul r x)))
                                                                        (eqTrans
                                                                          Nat
                                                                          (add
                                                                            (add
                                                                              (mul a y)
                                                                              (mul a (mul q x)))
                                                                            (mul r x))
                                                                          (add
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul a y))
                                                                            (mul r x))
                                                                          (add
                                                                            (mul a (mul q x))
                                                                            (add
                                                                              (mul a y)
                                                                              (mul r x)))
                                                                          (addCongLeft
                                                                            (add
                                                                              (mul a y)
                                                                              (mul a (mul q x)))
                                                                            (add
                                                                              (mul a (mul q x))
                                                                              (mul a y))
                                                                            (mul r x)
                                                                            (addComm
                                                                              (mul a y)
                                                                              (mul a (mul q x))))
                                                                          (addAssoc
                                                                            (mul a (mul q x))
                                                                            (mul a y)
                                                                            (mul r x))))
                                                                      (addCongRight
                                                                        (add
                                                                          (mul a y)
                                                                          (mul r x))
                                                                        (add
                                                                          (mul a y)
                                                                          (mul r x))
                                                                        (mul a (mul q x))
                                                                        (refl
                                                                          Nat
                                                                          (add
                                                                            (mul a y)
                                                                            (mul r x))))))
                                                                  (refl
                                                                    Nat
                                                                    (add
                                                                      (mul a (mul q u))
                                                                      (add
                                                                        (mul a (mul q x))
                                                                        (add
                                                                          (mul a y)
                                                                          (mul r x)))))))))))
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

