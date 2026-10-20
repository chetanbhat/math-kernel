; Equality and arithmetic foundations for the fundamental theorem of arithmetic.
; Every theorem below has an explicit proof body. There are no axioms.
; The files in arithmetic/ are concatenated in numeric order before checking.

; Equality elimination gives symmetry, transitivity, congruence, and transport.
(def eqSymm
  (pi (A : (Type 0)) (pi (x : A) (pi (y : A)
    (pi (e : (Eq A x y)) (Eq A y x)))))
  (lam (A : (Type 0)) (lam (x : A) (lam (y : A)
    (lam (e : (Eq A x y))
      (eqRec A x
        (lam (z : A) (lam (q : (Eq A x z)) (Eq A z x)))
        (refl A x) y e))))))

(def eqTrans
  (pi (A : (Type 0)) (pi (x : A) (pi (y : A) (pi (z : A)
    (pi (xy : (Eq A x y)) (pi (yz : (Eq A y z)) (Eq A x z)))))))
  (lam (A : (Type 0)) (lam (x : A) (lam (y : A) (lam (z : A)
    (lam (xy : (Eq A x y)) (lam (yz : (Eq A y z))
      (eqRec A y
        (lam (w : A) (lam (q : (Eq A y w)) (Eq A x w)))
        xy z yz))))))))

(def congr
  (pi (A : (Type 0)) (pi (B : (Type 0))
    (pi (f : (pi (x : A) B)) (pi (x : A) (pi (y : A)
      (pi (e : (Eq A x y)) (Eq B (f x) (f y))))))))
  (lam (A : (Type 0)) (lam (B : (Type 0))
    (lam (f : (pi (x : A) B)) (lam (x : A) (lam (y : A)
      (lam (e : (Eq A x y))
        (eqRec A x
          (lam (z : A) (lam (q : (Eq A x z)) (Eq B (f x) (f z))))
          (refl B (f x)) y e))))))))

(def transport
  (pi (P : (pi (n : Nat) Prop)) (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat a b)) (pi (h : (P a)) (P b))))))
  (lam (P : (pi (n : Nat) Prop)) (lam (a : Nat) (lam (b : Nat)
    (lam (e : (Eq Nat a b)) (lam (h : (P a))
      (eqRec Nat a (lam (n : Nat) (lam (q : (Eq Nat a n)) (P n)))
        h b e)))))))

; A proposition with a closed proof, and the usual logical connectives.
; Transport for families carrying computational witnesses in Type 0.
(def transportData
  (pi (P : (pi (n : Nat) (Type 0))) (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat a b)) (pi (h : (P a)) (P b))))))
  (lam (P : (pi (n : Nat) (Type 0))) (lam (a : Nat) (lam (b : Nat)
    (lam (e : (Eq Nat a b)) (lam (h : (P a))
      (eqRec Nat a (lam (n : Nat) (lam (q : (Eq Nat a n)) (P n)))
        h b e)))))))

; Equality transports values in any dependent family over any type.
(def eqTransportData
  (pi (A : (Type 0))
    (pi (P : (pi (x : A) (Type 0)))
      (pi (x : A) (pi (y : A)
        (pi (e : (Eq A x y)) (pi (value : (P x)) (P y)))))))
  (lam (A : (Type 0))
    (lam (P : (pi (x : A) (Type 0)))
      (lam (x : A) (lam (y : A)
        (lam (e : (Eq A x y)) (lam (value : (P x))
          (eqRec A x
            (lam (target : A) (lam (_ : (Eq A x target)) (P target)))
            value y e))))))))

; A dependent function preserves equality after transporting its result.
(def eqDependentCongruence
  (pi (A : (Type 0))
    (pi (P : (pi (x : A) (Type 0)))
      (pi (f : (pi (x : A) (P x)))
        (pi (x : A) (pi (y : A) (pi (e : (Eq A x y))
          (Eq (P y)
            (eqTransportData A P x y e (f x))
            (f y))))))))
  (lam (A : (Type 0))
    (lam (P : (pi (x : A) (Type 0)))
      (lam (f : (pi (x : A) (P x)))
        (lam (x : A) (lam (y : A) (lam (e : (Eq A x y))
          (eqRec A x
            (lam (target : A) (lam (path : (Eq A x target))
              (Eq (P target)
                (eqTransportData A P x target path (f x))
                (f target))))
            (refl (P x) (f x)) y e))))))))

; A proposition with a closed proof, and the usual logical connectives.
(def True Prop (Eq Nat zero zero))
(def true True (refl Nat zero))
(def And (pi (P : Prop) (pi (Q : Prop) Prop))
  (lam (P : Prop) (lam (Q : Prop) (Sigma (h : P) Q))))
(def Or (pi (P : Prop) (pi (Q : Prop) Prop))
  (lam (P : Prop) (lam (Q : Prop) (Sum P Q))))
(def Not (pi (P : Prop) Prop)
  (lam (P : Prop) (pi (h : P) Empty)))

; Addition recurses on its second input, matching examples/nat.mk.
(def add (pi (a : Nat) (pi (b : Nat) Nat))
  (lam (a : Nat) (lam (b : Nat)
    (natRec (lam (_ : Nat) Nat) a
      (lam (p : Nat) (lam (r : Nat) (succ r))) b))))
(def mul (pi (a : Nat) (pi (b : Nat) Nat))
  (lam (a : Nat) (lam (b : Nat)
    (natRec (lam (_ : Nat) Nat) zero
      (lam (p : Nat) (lam (r : Nat) (add r a))) b))))
(def pred (pi (n : Nat) Nat)
  (lam (n : Nat)
    (natRec (lam (_ : Nat) Nat) zero
      (lam (p : Nat) (lam (r : Nat) p)) n)))
(def succCong
  (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat a b)) (Eq Nat (succ a) (succ b)))))
  (lam (a : Nat) (lam (b : Nat) (lam (e : (Eq Nat a b))
    (congr Nat Nat (lam (n : Nat) (succ n)) a b e)))))
(def succInjective
  (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat (succ a) (succ b))) (Eq Nat a b))))
  (lam (a : Nat) (lam (b : Nat)
    (lam (e : (Eq Nat (succ a) (succ b)))
      (congr Nat Nat pred (succ a) (succ b) e)))))

; A dependent family separates zero from every successor.
(def zeroFamily (pi (n : Nat) Prop)
  (lam (n : Nat)
    (natRec (lam (_ : Nat) Prop) True
      (lam (p : Nat) (lam (r : Prop) Empty)) n)))
(def zeroNotSucc
  (pi (n : Nat) (Not (Eq Nat zero (succ n))))
  (lam (n : Nat) (lam (e : (Eq Nat zero (succ n)))
    (transport zeroFamily zero (succ n) e true))))
(def succNotZero
  (pi (n : Nat) (Not (Eq Nat (succ n) zero)))
  (lam (n : Nat) (lam (e : (Eq Nat (succ n) zero))
    (zeroNotSucc n (eqSymm Nat (succ n) zero e)))))

(check (refl Nat (mul 6 7)) (Eq Nat (mul 6 7) 42))
