; Natural numbers: addition by recursion, with proofs by computation.
; The punchline of this file: (add one one) reduces to two by iota steps
; (delta-unfold add, beta twice, then natRec on succ/zero), so `refl` —
; which only proves `X = X` — proves `1 + 1 = 2`, because the checker's
; definitional equality computes the left side down to the right side.

(def one Nat (succ zero))
(def two Nat (succ (succ zero)))

; Addition recursing on the second argument. Read the natRec call: the motive
; (lam (_ : Nat) Nat) says "at every number I compute another Nat" (a plain
; recursion, not an induction — the motive ignores its argument); m is the
; base value (adding m to zero gives m); the step (lam (p : Nat) (lam (r :
; Nat) (succ r))) says "adding m to (succ p) is one more than adding m to p",
; ignoring p and successor-ing the recursive result r; n is the target.
(def add (pi (m : Nat) (pi (n : Nat) Nat))
  (lam (m : Nat)
    (lam (n : Nat)
      (natRec (lam (_ : Nat) Nat)
              m
              (lam (p : Nat) (lam (r : Nat) (succ r)))
              n))))

; Multiplication recurses on its second argument and accumulates addition.
(def mul (pi (m : Nat) (pi (n : Nat) Nat))
  (lam (m : Nat)
    (lam (n : Nat)
      (natRec (lam (_ : Nat) Nat)
        zero
        (lam (p : Nat) (lam (r : Nat) (app (app add m) r)))
        n))))

; Divisibility carries a quotient and its multiplication certificate.
(def Divides (pi (d : Nat) (pi (n : Nat) (Type 0)))
  (lam (d : Nat) (lam (n : Nat)
    (Sigma (q : Nat) (Eq Nat (app (app mul d) q) n)))))

; Exponentiation recurses on the exponent using multiplication.
(def pow (pi (a : Nat) (pi (n : Nat) Nat))
  (lam (a : Nat)
    (lam (n : Nat)
      (natRec (lam (_ : Nat) Nat)
        one
        (lam (p : Nat) (lam (r : Nat) (app (app mul a) r)))
        n))))

; Equality congruence and successor congruence are ordinary EqRec proofs.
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
(def succCong
  (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat a b)) (Eq Nat (succ a) (succ b)))))
  (lam (a : Nat) (lam (b : Nat) (lam (e : (Eq Nat a b))
    (congr Nat Nat (lam (n : Nat) (succ n)) a b e)))))
(def eqSymm
  (pi (A : (Type 0)) (pi (x : A) (pi (y : A)
    (pi (e : (Eq A x y)) (Eq A y x)))))
  (lam (A : (Type 0)) (lam (x : A) (lam (y : A) (lam (e : (Eq A x y))
    (eqRec A x (lam (z : A) (lam (q : (Eq A x z)) (Eq A z x)))
      (refl A x) y e))))))

; Local induction substitutes the motive at zero and successor. Its step
; introduces both the predecessor and induction hypothesis explicitly.
(def addZeroLeft
  (Prop.Forall (n : Nat) (Eq Nat (app (app add zero) n) n))
  (intro
    (induction n
      (refl Nat zero)
      (intro
        (intro
          (apply succCong (app (app add zero) n) n ih))))))

; A non-computational theorem exercises nested induction, dependent branch
; checking, explicit theorem application, and equality transitivity together.
(def addSuccLeft
  (pi (a : Nat) (pi (b : Nat)
    (Eq Nat (app (app add (succ a)) b)
      (succ (app (app add a) b)))))
  (intro
    (induction
      rfl
      (intro
        (intro
          (apply succCong
            (app (app add (succ a)) b)
            (succ (app (app add a) b))
            ih))))))
(def addCongRight
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (e : (Eq Nat b c)) (Eq Nat (app (app add a) b) (app (app add a) c))))))
  (intro (intro (intro (intro
    (apply congr Nat Nat (lam (x : Nat) (app (app add a) x)) b c e))))))
(def addCongLeft
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (e : (Eq Nat b c)) (Eq Nat (app (app add b) a) (app (app add c) a))))))
  (intro (intro (intro (intro
    (apply congr Nat Nat (lam (x : Nat) (app (app add x) a)) b c e))))))
(def pred (pi (n : Nat) Nat)
  (lam (n : Nat)
    (natRec (lam (_ : Nat) Nat) zero
      (lam (p : Nat) (lam (r : Nat) p)) n)))
(def sub (pi (a : Nat) (pi (b : Nat) Nat))
  (lam (a : Nat) (lam (b : Nat)
    (natRec (lam (_ : Nat) Nat) a
      (lam (_ : Nat) (lam (r : Nat) (pred r))) b))))
(def succInjective
  (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat (succ a) (succ b))) (Eq Nat a b))))
  (intro (intro (intro (apply congr Nat Nat pred (succ a) (succ b) e)))))
(def addCancelLeft
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (e : (Eq Nat (app (app add a) b) (app (app add a) c))) (Eq Nat b c)))))
  (intro (intro (intro (intro
    (induction a (generalize b c e)
      (intro (intro (intro
        (calc
          (step (app (app add zero) b) (eqSymm Nat (app (app add zero) b) b (addZeroLeft b)))
          (step (app (app add zero) c) e)
          (done (apply addZeroLeft c))))))
      (intro (intro (intro (intro (intro
        (have (stepEq : (Eq Nat (succ (app (app add a) b)) (succ (app (app add a) c))))
            (trans (app (app add (succ a)) b)
              (eqSymm Nat (app (app add (succ a)) b) (succ (app (app add a) b)) (addSuccLeft a b))
              (trans (app (app add (succ a)) c)
                e
                (apply addSuccLeft a c)))
          (apply ih b c (succInjective (app (app add a) b) (app (app add a) c) stepEq))))))))))))))
(check (app (app (app (app addCancelLeft 2) 3) 3) (refl Nat 5)) (Eq Nat 3 3))
(def transport
  (pi (P : (pi (n : Nat) Prop)) (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat a b)) (pi (h : (P a)) (P b))))))
  (lam (P : (pi (n : Nat) Prop)) (lam (a : Nat) (lam (b : Nat)
    (lam (e : (Eq Nat a b)) (lam (h : (P a))
      (eqRec Nat a (lam (n : Nat) (lam (q : (Eq Nat a n)) (P n))) h b e)))))))
(def zeroFamily (pi (n : Nat) Prop)
  (lam (n : Nat)
    (natRec (lam (_ : Nat) Prop) (Eq Nat zero zero)
      (lam (p : Nat) (lam (r : Prop) Empty)) n)))
(def zeroNotSucc
  (pi (n : Nat) (pi (e : (Eq Nat zero (succ n))) Empty))
  (intro (intro
    (transport zeroFamily zero (succ n) e (refl Nat zero)))))
(def succNotZero
  (pi (n : Nat) (pi (e : (Eq Nat (succ n) zero)) Empty))
  (intro (intro (apply zeroNotSucc n (eqSymm Nat (succ n) zero e)))))
(def mulZeroLeft
  (pi (n : Nat) (Eq Nat (app (app mul zero) n) zero))
  (induction
    rfl
    (intro
      (intro
        (trans (app (app mul zero) n)
          (apply addZeroLeft (app (app mul zero) n))
          ih)))))
(def mulOneLeft
  (pi (n : Nat) (Eq Nat (app (app mul one) n) n))
  (induction
    rfl
    (intro
      (intro
        (trans (succ (app (app mul one) n))
          (have (h : (Eq Nat
                      (app (app add zero) (app (app mul one) n))
                      (app (app mul one) n)))
            (apply addZeroLeft (app (app mul one) n))
            (trans
              (succ (app (app add zero) (app (app mul one) n)))
              (apply addSuccLeft zero (app (app mul one) n))
              (apply succCong
                (app (app add zero) (app (app mul one) n))
                (app (app mul one) n)
                h)))
          (apply succCong (app (app mul one) n) n ih))))))
(check (app mulZeroLeft 6) (Eq Nat (app (app mul zero) 6) zero))
(check (app mulOneLeft 6) (Eq Nat (app (app mul one) 6) 6))
(check rfl (Eq Nat (app (app mul 2) 3) 6))
(def mulSuccRight
  (pi (a : Nat) (pi (b : Nat)
    (Eq Nat (app (app mul a) (succ b))
      (app (app add a) (app (app mul a) b)))))
  (intro (intro rfl)))
(check (app (app mulSuccRight 2) 3)
  (Eq Nat (app (app mul 2) (succ 3))
    (app (app add 2) (app (app mul 2) 3))))
(def mulOneRight
  (pi (n : Nat)
    (Eq Nat (app (app mul n) one) n))
  (intro rfl))
(check (app mulOneRight 6)
  (Eq Nat (app (app mul 6) one) 6))
(def addComm
  (pi (m : Nat) (pi (n : Nat)
    (Eq Nat (app (app add m) n) (app (app add n) m))))
  (intro
    (induction
      (trans m rfl (symm (apply addZeroLeft m)))
      (intro
        (intro
          (trans (succ (app (app add n) m))
            (apply succCong (app (app add m) n) (app (app add n) m) ih)
            (symm (apply addSuccLeft n m))))))))
(check (app (app addComm 2) 3)
  (Eq Nat (app (app add 2) 3) (app (app add 3) 2)))
(def addCommTransportBySimp
  (pi (P : (pi (n : Nat) Prop))
    (pi (a : Nat) (pi (b : Nat)
      (pi (h : (app P (app (app add b) a))) (app P (app (app add a) b))))))
  (intro (intro (intro (intro
    (simp
      ((Eq Nat (app (app add a) b) (app (app add b) a))
        (app (app addComm a) b))))))))
(def addAssoc
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (Eq Nat (app (app add (app (app add a) b)) c)
      (app (app add a) (app (app add b) c))))))
  (intro
    (intro
      (intro
        (induction c
          rfl
          (intro
            (intro
              (apply succCong
                (app (app add (app (app add a) b)) c)
                (app (app add a) (app (app add b) c))
                ih))))))))
(check (app (app (app addAssoc 1) 2) 3)
  (Eq Nat (app (app add (app (app add 1) 2)) 3)
    (app (app add 1) (app (app add 2) 3))))
(def transportData
  (pi (P : (pi (n : Nat) (Type 0))) (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat a b)) (pi (h : (P a)) (P b))))))
  (lam (P : (pi (n : Nat) (Type 0))) (lam (a : Nat) (lam (b : Nat)
    (lam (e : (Eq Nat a b)) (lam (h : (P a))
      (eqRec Nat a (lam (n : Nat) (lam (q : (Eq Nat a n)) (P n))) h b e)))))))
(def addEqZeroRight
  (pi (b : Nat) (pi (a : Nat) (pi (e : (Eq Nat (app (app add a) b) zero)) (Eq Nat b zero))))
  (lam (b : Nat)
    (natRec
      (lam (k : Nat) (pi (a : Nat) (pi (e : (Eq Nat (app (app add a) k) zero)) (Eq Nat k zero))))
      (lam (a : Nat) (lam (e : (Eq Nat (app (app add a) zero) zero)) (refl Nat zero)))
      (lam (p : Nat)
        (lam (ih : (pi (a : Nat) (pi (e : (Eq Nat (app (app add a) p) zero)) (Eq Nat p zero))))
          (lam (a : Nat)
            (lam (e : (Eq Nat (app (app add a) (succ p)) zero))
              (emptyRec (Eq Nat (succ p) zero) (succNotZero (app (app add a) p) e))))))
      b)))
(def addEqZeroLeft
  (pi (a : Nat) (pi (b : Nat) (pi (e : (Eq Nat (app (app add a) b) zero)) (Eq Nat a zero))))
  (intro (intro (intro
    (have (h : (Eq Nat (app (app add b) a) zero))
      (trans (app (app add a) b) (apply addComm b a) e)
      (apply addEqZeroRight a b h))))))
(def addZeroRight
  (pi (a : Nat) (Eq Nat (app (app add a) zero) a))
  (intro
    (trans (app (app add zero) a)
      (apply addComm a zero)
      (apply addZeroLeft a))))
(def addExchange
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (Eq Nat (app (app add a) (app (app add b) c))
      (app (app add b) (app (app add a) c))))))
  (intro
    (intro
      (intro
        (trans
          (app (app add (app (app add a) b)) c)
          (symm (apply addAssoc a b c))
          (have (h : (Eq Nat (app (app add a) b) (app (app add b) a)))
            (apply addComm a b)
            (trans
              (app (app add (app (app add b) a)) c)
              (apply congr Nat Nat
                (lam (x : Nat) (app (app add x) c))
                (app (app add a) b)
                (app (app add b) a)
                h)
              (apply addAssoc b a c))))))))
(def mulDistribRight
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (Eq Nat (app (app mul a) (app (app add b) c))
      (app (app add (app (app mul a) b) (app (app mul a) c)))))))
  (intro
    (intro
      (induction
        rfl
        (intro
          (intro
            (trans
              (app (app add a)
                (app (app add (app (app mul a) b)) (app (app mul a) c)))
              (apply congr Nat Nat
                (lam (x : Nat) (app (app add a) x))
                (app (app mul a) (app (app add b) c))
                (app (app add (app (app mul a) b) (app (app mul a) c)))
                ih)
              (apply addExchange a (app (app mul a) b) (app (app mul a) c)))))))))
(check (app (app (app mulDistribRight 2) 3) 4)
  (Eq Nat (app (app mul 2) (app (app add 3) 4))
    (app (app add (app (app mul 2) 3) (app (app mul 2) 4)))))
(def mulSuccLeft
  (pi (a : Nat) (pi (b : Nat)
    (Eq Nat (app (app mul (succ a)) b)
      (app (app add (app (app mul a) b)) b))))
  (intro
    (induction
      rfl
      (intro
        (intro
          (trans
            (app (app add (succ a)) (app (app mul (succ a)) b))
            rfl
            (trans
            (app (app add (succ a)) (app (app add (app (app mul a) b)) b))
            (apply congr Nat Nat
              (lam (x : Nat) (app (app add (succ a)) x))
              (app (app mul (succ a)) b)
              (app (app add (app (app mul a) b)) b)
              ih)
            (trans
              (succ (app (app add a) (app (app add (app (app mul a) b)) b)))
              (apply addSuccLeft a (app (app add (app (app mul a) b)) b))
              (have (h : (Eq Nat
                  (app (app add a) (app (app add (app (app mul a) b)) b))
                  (app (app add (app (app add a) (app (app mul a) b)) b))))
                (symm (apply addAssoc a (app (app mul a) b) b))
                (apply succCong
                  (app (app add a) (app (app add (app (app mul a) b)) b))
                  (app (app add (app (app add a) (app (app mul a) b)) b))
                  h))))))))))
(def mulComm
  (pi (a : Nat) (pi (b : Nat)
    (Eq Nat (app (app mul a) b) (app (app mul b) a))))
  (intro
    (induction
      (symm (apply mulZeroLeft a))
      (intro
        (intro
          (trans
            (app (app add a) (app (app mul b) a))
            (apply congr Nat Nat
              (lam (x : Nat) (app (app add a) x))
              (app (app mul a) b)
              (app (app mul b) a)
              ih)
            (trans
              (app (app add (app (app mul b) a)) a)
              (apply addComm a (app (app mul b) a))
              (symm (apply mulSuccLeft b a)))))))))
(check (app (app mulComm 2) 3)
  (Eq Nat (app (app mul 2) 3) (app (app mul 3) 2)))
(def mulDistribLeft
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (Eq Nat (app (app mul (app (app add a) b)) c)
      (app (app add (app (app mul a) c)) (app (app mul b) c))))))
  (intro
    (intro
      (intro
        (have (h1 : (Eq Nat (app (app mul c) a) (app (app mul a) c)))
          (apply mulComm c a)
          (have (h2 : (Eq Nat (app (app mul c) b) (app (app mul b) c)))
            (apply mulComm c b)
            (trans
              (app (app mul c) (app (app add a) b))
              (apply mulComm (app (app add a) b) c)
              (trans
                (app (app add (app (app mul c) a)) (app (app mul c) b))
                (apply mulDistribRight c a b)
                (trans
                  (app (app add (app (app mul a) c)) (app (app mul c) b))
                  (apply congr Nat Nat
                    (lam (x : Nat) (app (app add x) (app (app mul c) b)))
                    (app (app mul c) a)
                    (app (app mul a) c)
                    h1)
                  (apply congr Nat Nat
                    (lam (x : Nat) (app (app add (app (app mul a) c)) x))
                    (app (app mul c) b)
                    (app (app mul b) c)
                    h2))))))))))
(check (app (app (app mulDistribLeft 2) 3) 4)
  (Eq Nat (app (app mul (app (app add 2) 3)) 4)
    (app (app add (app (app mul 2) 4)) (app (app mul 3) 4))))
(def mulAssoc
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (Eq Nat (app (app mul (app (app mul a) b)) c)
      (app (app mul a) (app (app mul b) c))))))
  (intro
    (intro
      (induction
        rfl
        (intro
          (intro
            (trans
              (app (app add (app (app mul a) b))
                (app (app mul a) (app (app mul b) c)))
              (apply congr Nat Nat
                (lam (x : Nat) (app (app add (app (app mul a) b)) x))
                (app (app mul (app (app mul a) b)) c)
                (app (app mul a) (app (app mul b) c))
                ih)
              (symm (apply mulDistribRight a b (app (app mul b) c))))))))))
(check (app (app (app mulAssoc 2) 3) 4)
  (Eq Nat (app (app mul (app (app mul 2) 3)) 4)
    (app (app mul 2) (app (app mul 3) 4))))
(def mulExchange
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (Eq Nat (app (app mul a) (app (app mul b) c))
      (app (app mul b) (app (app mul a) c))))))
  (intro
    (intro
      (intro
        (trans
          (app (app mul (app (app mul a) b)) c)
          (symm (apply mulAssoc a b c))
          (have (h : (Eq Nat (app (app mul a) b) (app (app mul b) a)))
            (apply mulComm a b)
            (trans
              (app (app mul (app (app mul b) a)) c)
              (apply congr Nat Nat
                (lam (x : Nat) (app (app mul x) c))
                (app (app mul a) b)
                (app (app mul b) a)
                h)
              (apply mulAssoc b a c))))))))
(check (app (app (app mulExchange 2) 3) 4)
  (Eq Nat (app (app mul 2) (app (app mul 3) 4))
    (app (app mul 3) (app (app mul 2) 4))))
(def powAdd
  (pi (a : Nat) (pi (m : Nat) (pi (n : Nat)
    (Eq Nat (app (app pow a) (app (app add m) n))
      (app (app mul (app (app pow a) m)) (app (app pow a) n))))))
  (intro
    (intro
      (induction
        rfl
        (intro
          (intro
            (have (h : (Eq Nat
                (app (app mul a) (app (app pow a) (app (app add m) n)))
                (app (app mul a)
                  (app (app mul (app (app pow a) m)) (app (app pow a) n)))))
              (apply congr Nat Nat
                (lam (x : Nat) (app (app mul a) x))
                (app (app pow a) (app (app add m) n))
                (app (app mul (app (app pow a) m)) (app (app pow a) n))
                ih)
              (trans
                (app (app mul a)
                  (app (app mul (app (app pow a) m)) (app (app pow a) n)))
                h
                (trans
                  (app (app mul (app (app mul a) (app (app pow a) m)))
                    (app (app pow a) n))
                  (symm (apply mulAssoc a (app (app pow a) m) (app (app pow a) n)))
                  (have (hc : (Eq Nat
                      (app (app mul a) (app (app pow a) m))
                      (app (app mul (app (app pow a) m)) a)))
                    (apply mulComm a (app (app pow a) m))
                    (trans
                      (app (app mul (app (app mul (app (app pow a) m)) a))
                        (app (app pow a) n))
                      (congr Nat Nat
                        (lam (x : Nat)
                          (app (app mul x) (app (app pow a) n)))
                        (app (app mul a) (app (app pow a) m))
                        (app (app mul (app (app pow a) m)) a)
                        hc)
                      (apply mulAssoc (app (app pow a) m) a (app (app pow a) n)))))))))))))
(check (app (app (app powAdd 2) 3) 4)
  (Eq Nat (app (app pow 2) (app (app add 3) 4))
    (app (app mul (app (app pow 2) 3)) (app (app pow 2) 4))))
(def powMul
  (pi (a : Nat) (pi (m : Nat) (pi (n : Nat)
    (Eq Nat (app (app pow (app (app pow a) m)) n)
      (app (app pow a) (app (app mul m) n))))))
  (intro
    (intro
      (induction
        rfl
        (intro
          (intro
            (have (hpow : (Eq Nat
                (app (app mul (app (app pow a) m))
                  (app (app pow a) (app (app mul m) n)))
                (app (app pow a) (app (app add m) (app (app mul m) n)))))
              (symm (apply powAdd a m (app (app mul m) n)))
              (have (hmul : (Eq Nat
                  (app (app add m) (app (app mul m) n))
                  (app (app mul m) (succ n))))
                (symm (apply mulSuccRight m n))
                (trans
                  (app (app mul (app (app pow a) m))
                    (app (app pow a) (app (app mul m) n)))
                  (apply congr Nat Nat
                    (lam (x : Nat) (app (app mul (app (app pow a) m)) x))
                    (app (app pow (app (app pow a) m)) n)
                    (app (app pow a) (app (app mul m) n))
                    ih)
                  (trans
                    (app (app pow a) (app (app add m) (app (app mul m) n)))
                    hpow
                    (apply congr Nat Nat
                      (lam (x : Nat) (app (app pow a) x))
                      (app (app add m) (app (app mul m) n))
                      (app (app mul m) (succ n))
                      hmul)))))))))))
(check (app (app (app powMul 2) 3) 4)
  (Eq Nat (app (app pow (app (app pow 2) 3)) 4)
    (app (app pow 2) (app (app mul 3) 4))))
(def powProduct
  (pi (a : Nat) (pi (b : Nat) (pi (n : Nat)
    (Eq Nat (app (app pow (app (app mul a) b)) n)
      (app (app mul (app (app pow a) n)) (app (app pow b) n))))))
  (intro
    (intro
      (induction
        rfl
        (intro
          (intro
            (have (h : (Eq Nat
                (app (app mul (app (app mul a) b))
                  (app (app pow (app (app mul a) b)) n))
                (app (app mul (app (app mul a) b))
                  (app (app mul (app (app pow a) n)) (app (app pow b) n)))))
              (apply congr Nat Nat
                (lam (x : Nat) (app (app mul (app (app mul a) b)) x))
                (app (app pow (app (app mul a) b)) n)
                (app (app mul (app (app pow a) n)) (app (app pow b) n))
                ih)
              (trans
                (app (app mul (app (app mul a) b))
                  (app (app mul (app (app pow a) n)) (app (app pow b) n)))
                h
                (trans
                  (app (app mul a)
                    (app (app mul b)
                      (app (app mul (app (app pow a) n)) (app (app pow b) n))))
                  (apply mulAssoc a b
                    (app (app mul (app (app pow a) n)) (app (app pow b) n)))
                  (have (hexchange : (Eq Nat
                      (app (app mul b)
                        (app (app mul (app (app pow a) n)) (app (app pow b) n)))
                      (app (app mul (app (app pow a) n))
                        (app (app mul b) (app (app pow b) n)))))
                    (apply mulExchange b (app (app pow a) n) (app (app pow b) n))
                    (trans
                      (app (app mul a)
                        (app (app mul (app (app pow a) n))
                          (app (app mul b) (app (app pow b) n))))
                      (apply congr Nat Nat
                        (lam (x : Nat) (app (app mul a) x))
                        (app (app mul b)
                          (app (app mul (app (app pow a) n)) (app (app pow b) n)))
                        (app (app mul (app (app pow a) n))
                          (app (app mul b) (app (app pow b) n)))
                        hexchange)
                      (symm (apply mulAssoc
                        a (app (app pow a) n)
                        (app (app mul b) (app (app pow b) n)))))))))))))))
(check (app (app (app powProduct 2) 3) 4)
  (Eq Nat (app (app pow (app (app mul 2) 3)) 4)
    (app (app mul (app (app pow 2) 4)) (app (app pow 3) 4))))
(def powOne
  (pi (n : Nat) (Eq Nat (app (app pow one) n) one))
  (induction
    rfl
    (intro
      (intro
        (trans
          (app (app pow one) n)
          (apply mulOneLeft (app (app pow one) n))
          ih)))))
(check (app powOne 8) (Eq Nat (app (app pow one) 8) one))
(def powZeroSucc
  (pi (n : Nat) (Eq Nat (app (app pow zero) (succ n)) zero))
  (intro (apply mulZeroLeft (app (app pow zero) n))))
(check (app powZeroSucc 8)
  (Eq Nat (app (app pow zero) (succ 8)) zero))

; A first-order natural order encoded with existing existential and equality
; types: a <= b means that a has an additive witness taking it to b.
(def Le (pi (a : Nat) (pi (b : Nat) (Type 0)))
  (lam (a : Nat)
    (lam (b : Nat)
      (Prop.Exists (k : Nat) (Eq Nat (app (app add a) k) b)))))
(def leAddRightCancel
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Le (app (app add a) c)) (app (app add b) c)))
      (app (app Le a) b)))))
  (intro (intro (intro (intro
    (obtain (k : Nat)
      (hk : (Eq Nat (app (app add (app (app add a) c)) k) (app (app add b) c))) h
      (have (hcommon : (Eq Nat (app (app add c) (app (app add a) k)) (app (app add c) b)))
          (calc
            (step (app (app add (app (app add a) k)) c)
              (symm (apply addComm (app (app add a) k) c)))
            (step (app (app add a) (app (app add k) c)) (apply addAssoc a k c))
            (step (app (app add a) (app (app add c) k))
              (apply congr Nat Nat (lam (z : Nat) (app (app add a) z))
                (app (app add k) c) (app (app add c) k) (app (app addComm k) c)))
            (step (app (app add (app (app add a) c)) k)
              (symm (apply addAssoc a c k)))
            (step (app (app add b) c) hk)
            (done (apply addComm b c)))
        (change (Prop.Exists (k : Nat) (Eq Nat (app (app add a) k) b))
          (exists k (apply addCancelLeft c (app (app add a) k) b hcommon))))))))))
(def leAddLeftCancel
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Le (app (app add c) a)) (app (app add c) b)))
      (app (app Le a) b)))))
  (intro (intro (intro (intro
    (obtain (k : Nat)
      (hk : (Eq Nat (app (app add (app (app add c) a)) k) (app (app add c) b))) h
      (have (hcommon : (Eq Nat (app (app add c) (app (app add a) k)) (app (app add c) b)))
        (calc
          (step (app (app add (app (app add c) a)) k)
            (symm (apply addAssoc c a k)))
          (done hk))
        (change (Prop.Exists (k : Nat) (Eq Nat (app (app add a) k) b))
          (exists k (apply addCancelLeft c (app (app add a) k) b hcommon))))))))))
(def leRefl
  (pi (n : Nat) (app (app Le n) n))
  (intro
    (change (Prop.Exists (k : Nat) (Eq Nat (app (app add n) k) n))
      (exists zero rfl))))
(def leOfEq
  (pi (a : Nat) (pi (b : Nat) (pi (h : (Eq Nat a b)) (app (app Le a) b))))
  (intro (intro (intro (rw ((Eq Nat a b) h) (apply leRefl b))))))
(check (intro (intro (intro omega)))
  (pi (a : Nat) (pi (b : Nat) (pi (h : (Eq Nat a b))
    (app (app Le a) b)))))
(def leAddRight
  (pi (a : Nat) (pi (b : Nat)
    (app (app Le a) (app (app add a) b))))
  (intro
    (intro
      (change (Prop.Exists (k : Nat) (Eq Nat (app (app add a) k) (app (app add a) b)))
        (exists b rfl)))))
(def leAddComm
  (pi (a : Nat) (pi (b : Nat)
    (app (app Le a) (app (app add b) a))))
  (intro
    (intro
      (change (Prop.Exists (k : Nat) (Eq Nat (app (app add a) k) (app (app add b) a)))
        (exists b (apply addComm a b))))))
(def leTrans
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (hab : (app (app Le a) b))
      (pi (hbc : (app (app Le b) c)) (app (app Le a) c))))))
  (intro
    (intro
      (intro
        (intro
          (intro
            (obtain (x : Nat) (hx : (Eq Nat (app (app add a) x) b)) hab
              (obtain (y : Nat) (hy : (Eq Nat (app (app add b) y) c)) hbc
                (change (Prop.Exists (k : Nat) (Eq Nat (app (app add a) k) c))
                  (exists (app (app add x) y)
                  (calc
                    (step (app (app add (app (app add a) x)) y)
                      (symm (apply addAssoc a x y)))
                    (step (app (app add b) y)
                      (apply congr Nat Nat
                        (lam (z : Nat) (app (app add z) y))
                        (app (app add a) x) b hx))
                    (done hy))))))))))))
(def zeroLe (pi (n : Nat) (app (app Le zero) n))
  (intro (pair (Sigma (k : Nat) (Eq Nat (app (app add zero) k) n))
    n (app addZeroLeft n))))
(check (app leRefl 7) (app (app Le 7) 7))
(check (app (app leAddRight 4) 3)
  (app (app Le 4) (app (app add 4) 3)))
(check (app (app leAddComm 2) 3)
  (app (app Le 2) (app (app add 3) 2)))
(check (app (app (app (app (app leTrans 2) 3) 5)
        (app (app leAddRight 2) 1))
        (app (app leAddRight 3) 2))
  (app (app Le 2) 5))
(check
  (calc (via leTrans)
    (step 3 (app (app leAddRight 1) 2))
    (done (app (app leAddRight 3) 3)))
  (app (app Le 1) 6))
(check (norm_num) (Eq Nat (app (app add 23) 19) 42))
(check (norm_num) (Eq Nat (app (app mul 6) 7) 42))
(check (norm_num) (Eq Nat (app (app pow 2) 5) 32))
(check (norm_num) (Eq Nat (app (app sub 11) 4) 7))
(check (norm_num) (Eq Nat (app (app sub 4) 9) 0))
(check (norm_num) (app (app Le 23) 42))
(check (norm_num) (app (app Le (app (app sub 4) 9)) 0))
(check (norm_num) (app (app Divides 3) 12))
(check (norm_num) (app (app Divides 7) (app (app mul 3) 7)))
(check (norm_num) (app (app Divides 0) 0))
(check (norm_num)
  (app (app Le (app (app add 2) 3)) (app (app mul 4) 2)))
(check (norm_num)
  (Prop.And (Eq Nat 1 1) (Prop.Not (Eq Nat 2 3))))
(check (norm_num)
  (Prop.Or (Eq Nat 1 2)
    (Prop.And (Eq Nat 2 2) (Prop.Not (Eq Nat 2 3)))))
(check (norm_num) (Prop.Imp (Eq Nat 1 2) (Eq Nat 3 3)))
(check (norm_num) (Prop.Iff (Eq Nat 1 1) (Eq Nat 2 2)))
(check (norm_num) (Prop.Exists (n : Nat) (Eq Nat n 3)))
(check (norm_num) (Prop.Exists (n : Nat) (Eq Nat n 300)))
(check (norm_num) (Prop.Exists (n : Nat) (Eq Nat n (app (app add 2) 3))))
(check (intro (intro omega))
  (pi (n : Nat) (pi (hn : (app (app Le n) 4)) (app (app Le n) 9))))
(check (intro omega) (pi (a : Nat) (app (app Le a) a)))
(check (intro omega) (pi (a : Nat) (app (app Le zero) a)))
(check (intro (intro omega))
  (pi (a : Nat) (pi (k : Nat)
    (app (app Le a) (app (app add a) k)))))
(check (intro (intro omega))
  (pi (a : Nat) (pi (b : Nat)
    (app (app Le a) (app (app add b) a)))))
(check (intro (intro omega))
  (pi (n : Nat) (pi (hn : (app (app Le 4) n)) (app (app Le 2) n))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Le (app (app add a) c)) (app (app add b) c)))
      (app (app Le a) b))))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Le (app (app add c) a)) (app (app add c) b)))
      (app (app Le a) b))))))
(check (intro (intro (intro omega)))
  (pi (n : Nat)
    (pi (h1 : (app (app Le n) 4))
      (pi (h2 : (app (app Le 4) 6)) (app (app Le n) 6)))))
(check (intro (intro (intro omega)))
  (pi (n : Nat)
    (pi (h1 : (app (app Le n) 4))
      (pi (h2 : (app (app Le 7) 9)) (app (app Le n) 12)))))
(def leAntisymm
  (pi (a : Nat) (pi (b : Nat)
    (pi (ab : (app (app Le a) b))
      (pi (ba : (app (app Le b) a)) (Eq Nat a b)))))
  (intro (intro (intro (intro
    (obtain (x : Nat) (hx : (Eq Nat (app (app add a) x) b)) ab
      (obtain (y : Nat) (hy : (Eq Nat (app (app add b) y) a)) ba
        (have (hs : (Eq Nat (app (app add a) (app (app add x) y)) a))
          (trans (app (app add (app (app add a) x)) y)
            (symm (apply addAssoc a x y))
            (trans (app (app add b) y)
              (apply congr Nat Nat (lam (z : Nat) (app (app add z) y))
                (app (app add a) x) b hx)
              hy))
          (have (hxy : (Eq Nat (app (app add x) y) zero))
            (apply addCancelLeft a (app (app add x) y) zero hs)
            (have (hx0 : (Eq Nat x zero))
              (apply addEqZeroLeft x y hxy)
              (trans (app (app add a) zero)
                (symm (apply addZeroRight a))
                (trans (app (app add a) x)
                  (symm (apply addCongRight a x zero hx0))
                  hx))))))))))))
(check (app (app (app (app leAntisymm 3) 3)
        (app leRefl 3))
        (app leRefl 3))
  (Eq Nat 3 3))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat)
    (pi (hab : (app (app Le a) b))
      (pi (hba : (app (app Le b) a)) (Eq Nat a b))))))
(check omega (Eq Nat 3 3))
(def leZeroEq
  (pi (a : Nat) (pi (h : (app (app Le a) zero)) (Eq Nat a zero)))
  (intro (intro
    (obtain (k : Nat) (hk : (Eq Nat (app (app add a) k) zero)) h
      (apply addEqZeroLeft a k hk)))))
(check (app leZeroEq 0 (app (app leRefl 0))) (Eq Nat 0 0))
(def addPositiveNe
  (pi (a : Nat) (pi (k : Nat)
    (pi (e : (Eq Nat (app (app add a) (succ k)) a)) Empty)))
  (intro (intro (intro
    (induction a (generalize k e)
      (intro (intro
        (absurd (apply succNotZero (app (app add zero) k) e))))
      (intro (intro (intro (intro
        (have (ep : (Eq Nat (succ (app (app add a) (succ k))) (succ a)))
                    (trans (app (app add (succ a)) (succ k))
            (symm (apply addSuccLeft a (succ k)))
            e)
          (apply ih k (succInjective (app (app add a) (succ k)) a ep))))))))))))
(def leAddLeftMono
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (hab : (app (app Le a) b))
      (app (app Le (app (app add a) c)) (app (app add b) c))))))
  (intro
    (intro
      (intro
        (intro
          (obtain (x : Nat) (hx : (Eq Nat (app (app add a) x) b)) hab
            (change (Prop.Exists (k : Nat)
                (Eq Nat (app (app add (app (app add a) c)) k)
                  (app (app add b) c)))
              (have (hcx : (Eq Nat (app (app add c) x) (app (app add x) c)))
                (apply addComm c x)
                (exists x
                  (calc
                    (step (app (app add a) (app (app add c) x))
                      (apply addAssoc a c x))
                    (step (app (app add a) (app (app add x) c))
                      (apply congr Nat Nat
                        (lam (z : Nat) (app (app add a) z))
                        (app (app add c) x)
                        (app (app add x) c)
                        hcx))
                    (step (app (app add (app (app add a) x)) c)
                      (symm (apply addAssoc a x c)))
                    (done (apply congr Nat Nat
                      (lam (z : Nat) (app (app add z) c))
                      (app (app add a) x) b hx))))))))))))
(check (app (app (app (app leAddLeftMono 2) 3) 4)
        (app (app leAddRight 2) 1))
  (app (app Le (app (app add 2) 4)) (app (app add 3) 4)))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Le b) c))
      (app (app Le (app (app add b) a)) (app (app add c) a)))))))
(def leAddRightMono
  (pi (a : Nat) (pi (c : Nat) (pi (d : Nat)
    (pi (h : (app (app Le c) d))
      (app (app Le (app (app add a) c)) (app (app add a) d))))))
  (intro (intro (intro (intro
    (obtain (k : Nat) (hk : (Eq Nat (app (app add c) k) d)) h
      (change (Prop.Exists (j : Nat)
          (Eq Nat (app (app add (app (app add a) c)) j) (app (app add a) d)))
        (exists k
          (calc
            (step (app (app add a) (app (app add c) k)) (apply addAssoc a c k))
            (done (apply congr Nat Nat (lam (z : Nat) (app (app add a) z))
              (app (app add c) k) d hk)))))))))))
(def leAddMono
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat)
    (pi (hab : (app (app Le a) b)) (pi (hcd : (app (app Le c) d))
      (app (app Le (app (app add a) c)) (app (app add b) d))))))))
  (intro (intro (intro (intro (intro (intro
    (app (app (app (app (app leTrans
      (app (app add a) c)) (app (app add b) c)) (app (app add b) d))
      (app (app (app (app leAddLeftMono a) b) c) hab))
      (app (app (app (app leAddRightMono b) c) d) hcd)))))))))
(check (intro (intro (intro (intro (intro (intro omega))))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat)
    (pi (hab : (app (app Le a) b)) (pi (hcd : (app (app Le c) d))
      (app (app Le (app (app add a) c)) (app (app add b) d)))))))))
(def leMulRightMono
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (hab : (app (app Le a) b))
      (app (app Le (app (app mul a) c)) (app (app mul b) c))))))
  (intro
    (intro
      (intro
        (intro
          (obtain (x : Nat) (hx : (Eq Nat (app (app add a) x) b)) hab
            (change (Prop.Exists (k : Nat)
                (Eq Nat (app (app add (app (app mul a) c)) k)
                  (app (app mul b) c)))
              (exists (app (app mul x) c)
                (calc
                  (step (app (app mul (app (app add a) x)) c)
                    (symm (apply mulDistribLeft a x c)))
                  (step (app (app mul b) c)
                    (apply congr Nat Nat
                      (lam (z : Nat) (app (app mul z) c))
                      (app (app add a) x) b hx))
                  (done rfl))))))))))
(check (app (app (app (app leMulRightMono 2) 3) 4)
        (app (app leAddRight 2) 1))
  (app (app Le (app (app mul 2) 4)) (app (app mul 3) 4)))
(def leMulLeftMono
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (hab : (app (app Le a) b))
      (app (app Le (app (app mul c) a)) (app (app mul c) b))))))
  (intro
    (intro
      (intro
        (intro
          (obtain (x : Nat) (hx : (Eq Nat (app (app add a) x) b)) hab
            (change (Prop.Exists (k : Nat)
                (Eq Nat (app (app add (app (app mul c) a)) k)
                  (app (app mul c) b)))
              (exists (app (app mul c) x)
                (calc
                  (step (app (app mul c) (app (app add a) x))
                    (symm (apply mulDistribRight c a x)))
                  (step (app (app mul c) b)
                    (apply congr Nat Nat
                      (lam (z : Nat) (app (app mul c) z))
                      (app (app add a) x) b hx))
                  (done rfl))))))))))
(check (app (app (app (app leMulLeftMono 2) 3) 4)
        (app (app leAddRight 2) 1))
  (app (app Le (app (app mul 4) 2)) (app (app mul 4) 3)))
(def leMulMono
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat)
    (pi (hab : (app (app Le a) b)) (pi (hcd : (app (app Le c) d))
      (app (app Le (app (app mul a) c)) (app (app mul b) d))))))))
  (intro (intro (intro (intro (intro (intro
    (app (app (app (app (app leTrans
      (app (app mul a) c)) (app (app mul b) c)) (app (app mul b) d))
      (app (app (app (app leMulRightMono a) b) c) hab))
      (app (app (app (app leMulLeftMono c) d) b) hcd)))))))))
(check (intro (intro (intro (intro (intro (intro omega))))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat)
    (pi (hab : (app (app Le a) b)) (pi (hcd : (app (app Le c) d))
      (app (app Le (app (app mul a) c)) (app (app mul b) d)))))))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (Eq Nat a b))
    (app (app Le (app (app add a) c)) (app (app add b) c)))))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (Eq Nat a b))
    (app (app Le (app (app mul a) c)) (app (app mul b) c)))))))
(check (intro (intro (intro (intro (intro omega)))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat) (pi (h : (Eq Nat a b))
    (app (app Le
      (app (app add (app (app mul a) c)) d))
      (app (app add (app (app mul b) c)) d))))))))
(check (intro (intro (intro (intro (intro omega)))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat)
    (pi (h : (app (app Le (app (app add (app (app add a) c)) d))
      (app (app add (app (app add b) c)) d)))
      (app (app Le a) b)))))))
(check (intro (intro (intro omega)))
  (pi (a : Nat) (pi (b : Nat)
    (pi (hab : (app (app Le a) b))
      (app (app Le (app (app add a) 2)) (app (app add b) 5))))))
(check (intro (intro (intro omega)))
  (pi (a : Nat) (pi (b : Nat)
    (pi (hab : (app (app Le a) b))
      (app (app Le (app (app mul a) 2)) (app (app mul b) 5))))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Le b) c))
      (app (app Le (app (app mul b) a)) (app (app mul c) a)))))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Le b) c))
      (app (app Le (app (app mul a) b)) (app (app mul a) c)))))))
(def Lt (pi (a : Nat) (pi (b : Nat) (Type 0)))
  (lam (a : Nat) (lam (b : Nat) (app (app Le (succ a)) b))))
(check (norm_num) (app (app Lt 23) 42))
(check (norm_num)
  (app (app Lt (app (app mul 2) 3)) (app (app pow 2) 4)))
(check (intro omega)
  (pi (a : Nat) (app (app Lt a) (succ a))))
(check (intro (intro omega))
  (pi (n : Nat) (pi (h : (app (app Lt n) 4)) (app (app Lt n) 9))))
(check (intro (intro (intro omega)))
  (pi (n : Nat)
    (pi (h1 : (app (app Lt n) 4))
      (pi (h2 : (app (app Le 4) 6)) (app (app Lt n) 6)))))
(def ltIrrefl
  (pi (a : Nat) (pi (h : (app (app Lt a) a)) Empty))
  (intro (intro
    (obtain (k : Nat) (hk : (Eq Nat (app (app add (succ a)) k) a)) h
      (have (hne : (Eq Nat (app (app add a) (succ k)) a))
        (trans (app (app add (succ a)) k)
          (symm (apply addSuccLeft a k))
          hk)
        (absurd (apply addPositiveNe a k hne)))))))
(def namedNatCaseBinder
  (pi (n : Nat) (pi (h : (Eq Nat n n)) (Eq Nat n n)))
  (intro (intro
    (cases n (generalize h) (as pred)
      (intro (refl Nat zero))
      (intro (intro (refl Nat (succ pred))))))))
(check (app (app namedNatCaseBinder 4) (refl Nat 4)) (Eq Nat 4 4))
(def leLtOrEq
  (pi (a : Nat) (pi (b : Nat) (pi (h : (app (app Le a) b))
    (Prop.Or (app (app Lt a) b) (Eq Nat a b)))))
  (intro (intro (intro
    (obtain (k : Nat) (hk : (Eq Nat (app (app add a) k) b)) h
      (cases k (generalize hk) (as pred)
        (intro (right
          (trans (app (app add a) zero)
            (symm (apply addZeroRight a))
            hk)))
        (intro (intro
          (left
            (change (Prop.Exists (j : Nat) (Eq Nat (app (app add (succ a)) j) b))
              (exists pred
                (trans (app (app add a) (succ pred))
                  (apply addSuccLeft a pred)
                  hk))))))))))))
(def ltSucc
  (pi (a : Nat) (app (app Lt a) (succ a)))
  (intro (apply leRefl (succ a))))
(def lePredLeft
  (pi (a : Nat) (pi (b : Nat)
    (pi (hab : (app (app Le (succ a)) b)) (app (app Le a) b))))
  (intro
    (intro
      (intro
        (obtain (x : Nat) (hx : (Eq Nat (app (app add (succ a)) x) b)) hab
          (change (Prop.Exists (k : Nat) (Eq Nat (app (app add a) k) b))
            (exists (succ x)
              (calc
                (step (app (app add (succ a)) x)
                  (symm (apply addSuccLeft a x)))
                (done hx)))))))))
(def leSucc
  (pi (a : Nat) (pi (b : Nat)
    (pi (hab : (app (app Le a) b))
      (app (app Le (succ a)) (succ b)))))
  (intro
    (intro
      (intro
        (obtain (x : Nat) (hx : (Eq Nat (app (app add a) x) b)) hab
          (change (Prop.Exists (k : Nat)
              (Eq Nat (app (app add (succ a)) k) (succ b)))
            (exists x
              (calc
                (step (succ (app (app add a) x))
                  (apply addSuccLeft a x))
                (done (apply succCong (app (app add a) x) b hx))))))))))
; `omega` lifts visible order hypotheses through the successor constructor.
(check (intro (intro (intro omega)))
  (pi (a : Nat) (pi (b : Nat)
    (pi (h : (app (app Le a) b))
      (app (app Le (succ a)) (succ b))))))
(check (intro (intro (intro omega)))
  (pi (a : Nat) (pi (b : Nat)
    (pi (h : (app (app Le a) b))
      (app (app Le (succ (succ a))) (succ (succ b)))))))
; The witness-defined natural order is total. Induction on a reduces the
; successor/successor branch to the induction hypothesis, then leSucc lifts
; either ordering. The concrete checks exercise both disjuncts.
(def leTotal
  (pi (a : Nat) (pi (b : Nat)
    (Prop.Or (app (app Le a) b) (app (app Le b) a))))
    (induction
      (intro (left
        (change (Prop.Exists (k : Nat) (Eq Nat (app (app add zero) k) b))
          (exists b (addZeroLeft b)))))
      (intro
        (intro
          (cases
            (right (change (Prop.Exists (k : Nat) (Eq Nat (app (app add zero) k) (succ a)))
              (exists (succ a) (apply addZeroLeft (succ a)))))
            (intro
              (have (h : (Prop.Or (app (app Le a) b) (app (app Le b) a))) (app ih b)
                (cases h
                  (intro (left (have (hab : (app (app Le a) b)) assumption (apply leSucc a b hab))))
                  (intro (right (have (hba : (app (app Le b) a)) assumption (apply leSucc b a hba))))))))))))
(check (app (app leTotal 2) 5)
  (Prop.Or (app (app Le 2) 5) (app (app Le 5) 2)))
(check (app (app leTotal 5) 2)
  (Prop.Or (app (app Le 5) 2) (app (app Le 2) 5)))
(def ltTrans
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (hab : (app (app Lt a) b))
      (pi (hbc : (app (app Lt b) c)) (app (app Lt a) c))))))
  (intro
    (intro
      (intro
        (intro
          (intro
                  (have (hbc' : (app (app Le b) c))
                    (apply lePredLeft b c hbc)
                    (apply leTrans (succ a) b c hab hbc'))))))))
(check
  (calc (via ltTrans)
    (step 3 (app ltSucc 2))
    (done (app ltSucc 3)))
  (app (app Lt 2) 4))
(def orElimMixed
  (pi (P : (Type 0)) (pi (Q : Prop) (pi (R : (Type 0))
    (pi (f : (pi (p : P) R)) (pi (g : (pi (q : Q) R))
      (pi (h : (Prop.Or P Q)) R))))))
  (intro (intro (intro (intro (intro
    (cases
      (intro (have (hp : P) assumption (app f hp)))
      (intro (have (hq : Q) assumption (app g hq))))))))))
(def ltTrichotomy
  (pi (a : Nat) (pi (b : Nat)
    (Prop.Or (app (app Lt a) b)
      (Prop.Or (Eq Nat a b) (app (app Lt b) a)))))
  (intro (intro
    (have (hOrder : (Prop.Or (app (app Le a) b) (app (app Le b) a)))
      (app (app leTotal a) b)
      (cases hOrder
        (intro
          (have (hab : (app (app Le a) b)) assumption
            (apply orElimMixed
              (app (app Lt a) b)
              (Eq Nat a b)
              (Prop.Or (app (app Lt a) b) (Prop.Or (Eq Nat a b) (app (app Lt b) a)))
              (lam (h : (app (app Lt a) b))
                (inl (Prop.Or (app (app Lt a) b) (Prop.Or (Eq Nat a b) (app (app Lt b) a))) h))
              (lam (e : (Eq Nat a b))
                (inr (Prop.Or (app (app Lt a) b) (Prop.Or (Eq Nat a b) (app (app Lt b) a)))
                  (inl (Prop.Or (Eq Nat a b) (app (app Lt b) a)) e)))
              (app (app (app leLtOrEq a) b) hab))))
        (intro
          (have (hba : (app (app Le b) a)) assumption
            (right
              (apply orElimMixed
                (app (app Lt b) a)
                (Eq Nat b a)
                (Prop.Or (Eq Nat a b) (app (app Lt b) a))
                (lam (h : (app (app Lt b) a))
                  (inr (Prop.Or (Eq Nat a b) (app (app Lt b) a)) h))
                (lam (e : (Eq Nat b a))
                  (inl (Prop.Or (Eq Nat a b) (app (app Lt b) a)) (eqSymm Nat b a e)))
                (app (app (app leLtOrEq b) a) hba))))))))))
(check (app (app ltTrichotomy 2) 3)
  (Prop.Or (app (app Lt 2) 3)
    (Prop.Or (Eq Nat 2 3) (app (app Lt 3) 2))))
(def ltAsymm
  (pi (a : Nat) (pi (b : Nat)
    (pi (hab : (app (app Lt a) b))
      (pi (hba : (app (app Lt b) a)) Empty))))
  (intro (intro (intro (intro
    (have (hba' : (app (app Le b) a))
      (apply lePredLeft b a hba)
      (have (hcycle : (app (app Lt a) a))
        (apply leTrans (succ a) b a hab hba')
        (absurd (apply ltIrrefl a hcycle)))))))))
(def ltLeFalse
  (pi (a : Nat) (pi (b : Nat)
    (pi (hab : (app (app Lt a) b))
      (pi (hba : (app (app Le b) a)) Empty))))
  (intro (intro (intro (intro
    (have (hcycle : (app (app Lt a) a))
      (apply leTrans (succ a) b a hab hba)
      (absurd (apply ltIrrefl a hcycle))))))))
(def leLtFalse
  (pi (a : Nat) (pi (b : Nat)
    (pi (hab : (app (app Le a) b))
      (pi (hba : (app (app Lt b) a)) Empty))))
  (intro (intro (intro (intro
    (have (hstep : (app (app Le (succ a)) (succ b)))
      (apply leSucc a b hab)
      (have (hcycle : (app (app Lt a) a))
        (apply leTrans (succ a) (succ b) a hstep hba)
        (absurd (apply ltIrrefl a hcycle)))))))))
(def ltNe
  (pi (a : Nat) (pi (b : Nat)
    (pi (hab : (app (app Lt a) b))
      (pi (e : (Eq Nat a b)) Empty))))
  (intro (intro (intro (intro
    (absurd (apply ltIrrefl b
      (transportData (lam (n : Nat) (app (app Lt n) b)) a b e hab))))))))
(def leOrGt
  (pi (a : Nat) (pi (b : Nat) (Sum (app (app Le a) b) (app (app Lt b) a))))
  (intro (intro
    (have (hOrder : (Prop.Or (app (app Le a) b) (app (app Le b) a)))
      (app (app leTotal a) b)
      (cases hOrder
        (intro (left assumption))
        (intro
          (have (hba : (app (app Le b) a)) assumption
            (apply orElimMixed
              (app (app Lt b) a)
              (Eq Nat b a)
              (Sum (app (app Le a) b) (app (app Lt b) a))
              (lam (h : (app (app Lt b) a))
                (inr (Sum (app (app Le a) b) (app (app Lt b) a)) h))
              (lam (e : (Eq Nat b a))
                (inl (Sum (app (app Le a) b) (app (app Lt b) a))
                  (transportData (lam (n : Nat) (app (app Le a) n))
                    a b (eqSymm Nat b a e) (app leRefl a))))
              (app (app (app leLtOrEq b) a) hba)))))))))
(check (app (app leOrGt 2) 3)
  (Sum (app (app Le 2) 3) (app (app Lt 3) 2)))
(def eqDec
  (pi (a : Nat) (pi (b : Nat) (Sum (Eq Nat a b) (pi (_proof : (Eq Nat a b)) Empty))))
  (lam (a : Nat)
    (natRec
      (lam (v : Nat) (pi (b : Nat) (Sum (Eq Nat v b) (pi (_proof : (Eq Nat v b)) Empty))))
      (lam (b : Nat)
        (natRec
          (lam (w : Nat) (Sum (Eq Nat zero w) (pi (_proof : (Eq Nat zero w)) Empty)))
          (inl
            (Sum (Eq Nat zero zero) (pi (_proof : (Eq Nat zero zero)) Empty))
            (refl Nat zero))
          (lam (q : Nat)
            (lam (unused : (Sum (Eq Nat zero q) (pi (_proof : (Eq Nat zero q)) Empty)))
              (inr
                (Sum (Eq Nat zero (succ q)) (pi (_proof : (Eq Nat zero (succ q))) Empty))
                (zeroNotSucc q))))
          b))
      (lam (p : Nat)
        (lam (ih : (pi (b : Nat) (Sum (Eq Nat p b) (pi (_proof : (Eq Nat p b)) Empty))))
          (lam (b : Nat)
            (natRec
              (lam (w : Nat)
                (Sum (Eq Nat (succ p) w) (pi (_proof : (Eq Nat (succ p) w)) Empty)))
              (inr
                (Sum (Eq Nat (succ p) zero) (pi (_proof : (Eq Nat (succ p) zero)) Empty))
                (succNotZero p))
              (lam (q : Nat)
                (lam
                  (unused : (Sum (Eq Nat (succ p) q) (pi (_proof : (Eq Nat (succ p) q)) Empty)))
                  (sumRec
                    (lam (_case : (Sum (Eq Nat p q) (pi (_proof : (Eq Nat p q)) Empty)))
                      (Sum
                        (Eq Nat (succ p) (succ q))
                        (pi (_proof : (Eq Nat (succ p) (succ q))) Empty)))
                    (lam (pq : (Eq Nat p q))
                      (inl
                        (Sum
                          (Eq Nat (succ p) (succ q))
                          (pi (_proof : (Eq Nat (succ p) (succ q))) Empty))
                        (succCong p q pq)))
                    (lam (pq : (pi (_proof : (Eq Nat p q)) Empty))
                      (inr
                        (Sum
                          (Eq Nat (succ p) (succ q))
                          (pi (_proof : (Eq Nat (succ p) (succ q))) Empty))
                        (lam (e : (Eq Nat (succ p) (succ q))) (pq (succInjective p q e)))))
                    (ih q))))
              b))))
      a)))

(check (app (app eqDec 0) 0)
  (Sum (Eq Nat 0 0) (pi (_proof : (Eq Nat 0 0)) Empty)))
(check (app (app eqDec 0) 1)
  (Sum (Eq Nat 0 1) (pi (_proof : (Eq Nat 0 1)) Empty)))
(check (app (app eqDec 3) 5)
  (Sum (Eq Nat 3 5) (pi (_proof : (Eq Nat 3 5)) Empty)))
(check (norm_num) (Prop.Not (Eq Nat 2 5)))
(check (norm_num) (pi (h : (Eq Nat (app (app sub 9) 4) 3)) Empty))
(check (refl Nat
  (sumRec
    (lam (_case : (Sum (Eq Nat 2 2) (pi (_proof : (Eq Nat 2 2)) Empty))) Nat)
    (lam (heq : (Eq Nat 2 2)) 1)
    (lam (hne : (pi (_proof : (Eq Nat 2 2)) Empty)) 0)
    (app (app eqDec 2) 2)))
  (Eq Nat 1 1))
(check (refl Nat
  (sumRec
    (lam (_case : (Sum (Eq Nat 2 3) (pi (_proof : (Eq Nat 2 3)) Empty))) Nat)
    (lam (heq : (Eq Nat 2 3)) 1)
    (lam (hne : (pi (_proof : (Eq Nat 2 3)) Empty)) 0)
    (app (app eqDec 2) 3)))
  (Eq Nat 0 0))
(check
  (by_cases (Eq Nat 2 3) (app (app eqDec 2) 3)
    (intro (left assumption))
    (intro (right assumption)))
  (Prop.Or (Eq Nat 2 3) (Prop.Not (Eq Nat 2 3))))
(check
  (intro (by_cases (Eq Nat n 0) (app (app eqDec n) 0)
    (intro (left assumption))
    (intro (right assumption))))
  (pi (n : Nat) (Prop.Or (Eq Nat n 0) (Prop.Not (Eq Nat n 0)))))
(check
  (by_contra h (app (app eqDec 2) 2) (app h (refl Nat 2)))
  (Eq Nat 2 2))
(def leSuccCases
  (pi (a : Nat) (pi (b : Nat)
    (pi (h : (app (app Le a) (succ b)))
      (Sum (app (app Le a) b) (Eq Nat a (succ b))))))
  (intro (intro (intro
    (obtain (k : Nat) (hk : (Eq Nat (app (app add a) k) (succ b))) h
      (cases k (generalize hk) (as pred)
        (intro (right
          (trans (app (app add a) zero)
            (symm (apply addZeroRight a))
            hk)))
        (intro (intro
          (left
            (change (Prop.Exists (j : Nat) (Eq Nat (app (app add a) j) b))
              (exists pred
                (succInjective (app (app add a) pred) b hk))))))))))))
(check (app (app (app leSuccCases 2) 3) (app (app leAddRight 2) 2))
  (Sum (app (app Le 2) 3) (Eq Nat 2 4)))
(def lePred
  (pi (a : Nat) (pi (b : Nat)
    (pi (h : (app (app Le (succ a)) (succ b))) (app (app Le a) b))))
  (intro (intro (intro
    (obtain (k : Nat) (hk : (Eq Nat (app (app add (succ a)) k) (succ b))) h
      (change (Prop.Exists (j : Nat) (Eq Nat (app (app add a) j) b))
        (have (heq : (Eq Nat (succ (app (app add a) k)) (succ b)))
          (trans (app (app add (succ a)) k)
            (symm (apply addSuccLeft a k))
            hk)
          (exists k (succInjective (app (app add a) k) b heq)))))))))
; `omega` cancels matching successor layers with checked `lePred` applications.
(check (intro (intro (intro omega)))
  (pi (a : Nat) (pi (b : Nat)
    (pi (h : (app (app Le (succ a)) (succ b)))
      (app (app Le a) b)))))
(check (intro (intro (intro omega)))
  (pi (a : Nat) (pi (b : Nat)
    (pi (h : (app (app Le (succ (succ a))) (succ (succ b))))
      (app (app Le a) b)))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Le (succ (app (app add a) c)))
      (succ (app (app add b) c)))) (app (app Le a) b))))))
(def notSuccLeZero
  (pi (a : Nat) (pi (h : (app (app Le (succ a)) zero)) Empty))
  (intro (intro
    (have (heq : (Eq Nat (succ a) zero))
      (apply leZeroEq (succ a) h)
      (absurd (apply succNotZero a heq))))))
; Strong induction is derived from natRec and the order lemmas above. At each
; successor, split k <= succ p into k <= p or k = succ p. The first case uses
; the induction hypothesis; the second invokes the strong step.
(def strongInduction
  (pi (P : (pi (n : Nat) (Type 0)))
    (pi (step : (pi (n : Nat) (pi (smaller : (pi (j : Nat) (pi (hj : (Lt j n)) (P j)))) (P n))))
      (pi (n : Nat) (P n))))
  (lam (P : (pi (n : Nat) (Type 0)))
    (lam
      (step : (pi (n : Nat) (pi (smaller : (pi (j : Nat) (pi (hj : (Lt j n)) (P j)))) (P n))))
      (lam (n : Nat)
        ((natRec (lam (v : Nat) (pi (k : Nat) (pi (hk : (Le k v)) (P k)))) (lam (k : Nat) (lam (hk : (Le k zero)) (transportData P zero k (eqSymm Nat k zero (leZeroEq k hk)) (step zero (lam (j : Nat) (lam (hj : (Lt j zero)) (emptyRec (P j) (notSuccLeZero j hj)))))))) (lam (p : Nat) (lam (ih : (pi (k : Nat) (pi (hk : (Le k p)) (P k)))) (lam (k : Nat) (lam (hk : (Le k (succ p))) (sumRec (lam (_case : (Sum (Le k p) (Eq Nat k (succ p)))) (P k)) (lam (kp : (Le k p)) (ih k kp)) (lam (ks : (Eq Nat k (succ p))) (transportData P (succ p) k (eqSymm Nat k (succ p) ks) (step (succ p) (lam (j : Nat) (lam (hj : (Lt j (succ p))) (ih j (lePred j p hj))))))) (leSuccCases k p hk)))))) n)
          n
          (leRefl n))))))

(check strongInduction
  (pi (P : (pi (n : Nat) (Type 0)))
    (pi (step : (pi (n : Nat)
      (pi (smaller : (pi (j : Nat) (pi (hj : (app (app Lt j) n)) (app P j))))
        (app P n))))
      (pi (n : Nat) (app P n)))))
(def strongInductionProp
  (pi (P : (pi (n : Nat) Prop))
    (pi (step : (pi (n : Nat) (pi (smaller : (pi (j : Nat) (pi (hj : (Lt j n)) (P j)))) (P n))))
      (pi (n : Nat) (P n))))
  (lam (P : (pi (n : Nat) Prop))
    (lam
      (step : (pi (n : Nat) (pi (smaller : (pi (j : Nat) (pi (hj : (Lt j n)) (P j)))) (P n))))
      (lam (n : Nat)
        ((natRec (lam (v : Nat) (pi (k : Nat) (pi (hk : (Le k v)) (P k)))) (lam (k : Nat) (lam (hk : (Le k zero)) (transport P zero k (eqSymm Nat k zero (leZeroEq k hk)) (step zero (lam (j : Nat) (lam (hj : (Lt j zero)) (emptyRec (P j) (notSuccLeZero j hj)))))))) (lam (p : Nat) (lam (ih : (pi (k : Nat) (pi (hk : (Le k p)) (P k)))) (lam (k : Nat) (lam (hk : (Le k (succ p))) (sumRec (lam (_case : (Sum (Le k p) (Eq Nat k (succ p)))) (P k)) (lam (kp : (Le k p)) (ih k kp)) (lam (ks : (Eq Nat k (succ p))) (transport P (succ p) k (eqSymm Nat k (succ p) ks) (step (succ p) (lam (j : Nat) (lam (hj : (Lt j (succ p))) (ih j (lePred j p hj))))))) (leSuccCases k p hk)))))) n)
          n
          (leRefl n))))))
(check
  (strong_induction (intro (intro (apply leRefl n))))
  (pi (n : Nat) (app (app Le n) n)))
(check
  (strong_induction (intro (intro rfl)))
  (pi (n : Nat) (Eq Nat n n)))
(check
  (intro (strong_induction (intro (intro (refl Nat x)))))
  (pi (x : Nat) (pi (n : Nat) (Eq Nat x x))))
(def leLtTrans
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (hab : (app (app Le a) b))
      (pi (hbc : (app (app Lt b) c)) (app (app Lt a) c))))))
  (intro
    (intro
      (intro
        (intro
          (intro
                  (have (hstep : (app (app Le (succ a)) (succ b)))
                    (apply leSucc a b hab)
                    (apply leTrans (succ a) (succ b) c hstep hbc))))))))
(def ltLeTrans
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (hab : (app (app Lt a) b))
      (pi (hbc : (app (app Le b) c)) (app (app Lt a) c))))))
  (intro
    (intro
      (intro
        (intro
          (intro
            (apply leTrans (succ a) b c hab hbc)))))))
(check (app ltSucc 4) (app (app Lt 4) 5))
(check (app (app (app (app (app ltTrans 1) 3) 6)
        (app (app leAddRight 2) 1))
        (app (app leAddRight 4) 2))
  (app (app Lt 1) 6))
(check (app (app (app (app (app leLtTrans 1) 3) 6)
        (app (app leAddRight 1) 2))
        (app (app leAddRight 4) 2))
  (app (app Lt 1) 6))
(check (app (app (app (app (app ltLeTrans 1) 3) 6)
        (app (app leAddRight 2) 1))
        (app (app leAddRight 3) 3))
  (app (app Lt 1) 6))
(def ltAddRightMono
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (hab : (app (app Lt a) b))
      (app (app Lt (app (app add a) c)) (app (app add b) c))))))
  (intro
    (intro
      (intro
        (intro
          (obtain (x : Nat)
            (hx : (Eq Nat (app (app add (succ a)) x) b)) hab
            (change (Prop.Exists (k : Nat)
                (Eq Nat (app (app add (succ (app (app add a) c))) k)
                  (app (app add b) c)))
              (have (hshift : (Eq Nat (succ (app (app add a) c))
                  (app (app add (succ a)) c)))
                (symm (apply addSuccLeft a c))
                (have (hcx : (Eq Nat (app (app add c) x) (app (app add x) c)))
                  (apply addComm c x)
                  (exists x
                    (calc
                      (step (app (app add (app (app add (succ a)) c)) x)
                        (apply congr Nat Nat
                          (lam (z : Nat) (app (app add z) x))
                          (succ (app (app add a) c))
                          (app (app add (succ a)) c)
                          hshift))
                      (step (app (app add (succ a)) (app (app add c) x))
                        (apply addAssoc (succ a) c x))
                      (step (app (app add (succ a)) (app (app add x) c))
                        (apply congr Nat Nat
                          (lam (z : Nat) (app (app add (succ a)) z))
                          (app (app add c) x)
                          (app (app add x) c)
                          hcx))
                      (step (app (app add (app (app add (succ a)) x)) c)
                        (symm (apply addAssoc (succ a) x c)))
                      (done (apply congr Nat Nat
                        (lam (z : Nat) (app (app add z) c))
                        (app (app add (succ a)) x) b hx)))))))))))))
(check (app (app (app (app ltAddRightMono 1) 3) 4)
        (app (app leAddRight 2) 1))
  (app (app Lt (app (app add 1) 4)) (app (app add 3) 4)))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Lt a) b))
      (app (app Lt (app (app add a) c)) (app (app add b) c)))))))
(def ltAddLeftMono
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (hab : (app (app Lt a) b))
      (app (app Lt (app (app add c) a)) (app (app add c) b))))))
  (intro
    (intro
      (intro
        (intro
          (rw
            ((Eq Nat (app (app add c) a) (app (app add a) c)) (apply addComm c a))
            ((Eq Nat (app (app add c) b) (app (app add b) c)) (apply addComm c b))
            (apply ltAddRightMono a b c hab)))))))
(check (app (app (app (app ltAddLeftMono 1) 3) 4)
        (app (app leAddRight 2) 1))
  (app (app Lt (app (app add 4) 1)) (app (app add 4) 3)))
(def ltAddRightCancel
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Lt (app (app add a) c)) (app (app add b) c)))
      (app (app Lt a) b)))))
  (intro (intro (intro (intro
    (change (app (app Le (succ a)) b)
      (apply leAddRightCancel (succ a) b c
        (transportData (lam (x : Nat) (app (app Le x) (app (app add b) c)))
          (succ (app (app add a) c)) (app (app add (succ a)) c)
          (eqSymm Nat (app (app add (succ a)) c) (succ (app (app add a) c))
            (addSuccLeft a c)) h))))))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Lt (app (app add a) c)) (app (app add b) c)))
      (app (app Lt a) b))))))
(def ltAddLeftCancel
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Lt (app (app add c) a)) (app (app add c) b)))
      (app (app Lt a) b)))))
  (intro (intro (intro (intro
    (apply ltAddRightCancel a b c
      (transportData (lam (y : Nat) (app (app Lt (app (app add a) c)) y))
        (app (app add c) b) (app (app add b) c) (addComm c b)
        (transportData (lam (x : Nat) (app (app Lt x) (app (app add c) b)))
          (app (app add c) a) (app (app add a) c) (addComm c a) h))))))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Lt (app (app add c) a)) (app (app add c) b)))
      (app (app Lt a) b))))))
(check (intro (intro (intro (intro omega))))
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (h : (app (app Lt a) b))
      (app (app Lt (app (app add c) a)) (app (app add c) b)))))))

(check (app addZeroLeft 5) (Eq Nat (app (app add zero) 5) 5))

; Substitution of the induction index respects a shadowing inner binder.
(check
  (induction rfl (intro (intro rfl)))
  (pi (n : Nat)
    (Eq (pi (n : Nat) Nat)
      (lam (n : Nat) n) (lam (n : Nat) n))))

; Cases supplies separate zero/successor proofs and hides NatRec's IH argument.
(check
  (cases
    rfl
    (intro rfl))
  (Prop.Forall (n : Nat) (Eq Nat n n)))

; Nested intro checks binder lifting when induction and cases use an outer n.
(def diagonalByInduction
  (pi (n : Nat) (pi (m : Nat) (Eq Nat n n)))
  (intro
    (induction
      (refl Nat n)
      (lam (k : Nat)
        (lam (ih : (Eq Nat n n)) (refl Nat n))))))
(def diagonalByCases
  (pi (n : Nat) (pi (m : Nat) (Eq Nat n n)))
  (intro
    (cases
      (refl Nat n)
      (intro (refl Nat n)))))
(check (app (app diagonalByInduction 3) 2) (Eq Nat 3 3))
(check (app (app diagonalByCases 3) 2) (Eq Nat 3 3))

; Sanity: application is well-typed before we prove anything about it.
(check (app (app add one) one) Nat)

; 1 + 1 is definitionally 2, so reflexivity is the proof. If you change two
; to (succ (succ (succ zero))), this fails with the inferred and expected
; types shown in the error — try it.
(check rfl
       (Eq Nat (app (app add one) one) two))

; Numerals work as literals too: 1 means (succ zero), elaborated identically.
(check rfl
       (Eq Nat (app (app add 1) 1) 2))

; Concrete left identity *by computation*: (add zero two) reduces through
; two successor cases and a zero case, so again refl suffices. General left
; identity (add zero n = n) needs induction because n is the recursive
; target. Right identity (add n zero = n) computes directly to the base n.
(check (refl Nat (app (app add zero) two))
       (Eq Nat (app (app add zero) two) two))

; Equality symmetry is proof sugar over EqRec; the kernel checks the
; generated dependent motive and the supplied equality proof.
(def symmetricByIntro
  (pi (n : Nat) (pi (m : Nat)
    (pi (h : (Eq Nat n m)) (Eq Nat m n))))
  (intro (intro (intro (symm h)))))
(check (app (app (app symmetricByIntro 3) 3) (refl Nat 3))
       (Eq Nat 3 3))

; Transitivity uses a dependent EqRec motive that retains the right proof
; while eliminating the left equality.
(def transSurface
  (pi (x : Nat) (pi (y : Nat) (pi (z : Nat)
    (pi (xy : (Eq Nat x y)) (pi (yz : (Eq Nat y z)) (Eq Nat x z))))))
  (intro (intro (intro (intro (intro (trans y xy yz)))))))
(def transByCalcAndHave
  (pi (x : Nat) (pi (y : Nat) (pi (z : Nat)
    (pi (xy : (Eq Nat x y)) (pi (yz : (Eq Nat y z)) (Eq Nat x z))))))
  (intro (intro (intro (intro (intro
    (have (h : (Eq Nat x z))
      (calc (step y xy) (step z yz) (done rfl))
      h)))))))
(check (app (app (app (app (app transSurface 4) 4) 4)
              (refl Nat 4)) (refl Nat 4))
       (Eq Nat 4 4))
(check (app (app (app (app (app transByCalcAndHave 4) 4) 4)
              (refl Nat 4)) (refl Nat 4))
       (Eq Nat 4 4))

; Calc notation is elaborator sugar for nested transitivity. Every segment
; receives its own equality goal before the core checker checks the result.
(check (calc (step 4 rfl) (done rfl)) (Eq Nat 4 4))
(check (calc (step 4 rfl) (step 4 rfl) (done rfl)) (Eq Nat 4 4))
(check (have (h : (Eq Nat 4 4)) rfl h) (Eq Nat 4 4))

; Rewrite transports a proof of y = rhs back to x = rhs using h : x = y.
(def rewriteLeft
  (pi (f : (pi (n : Nat) Nat))
    (pi (x : Nat) (pi (y : Nat)
      (pi (h : (Eq Nat x y)) (Eq Nat (app f x) (app f y))))))
  (intro (intro (intro (intro (rewrite (Eq Nat x y) h rfl))))))

(def rewriteRight
  (pi (f : (pi (n : Nat) Nat))
    (pi (x : Nat) (pi (y : Nat)
      (pi (h : (Eq Nat x y)) (Eq Nat (app f y) (app f x))))))
  (intro (intro (intro (intro (rewrite-rhs (Eq Nat x y) h rfl))))))

; The rewrite stays capture-safe inside a nested lambda body as well.
(def rewriteUnderLambda
  (pi (f : (pi (n : Nat) Nat))
    (pi (x : Nat) (pi (y : Nat)
      (pi (h : (Eq Nat x y))
        (Eq (pi (z : Nat) Nat)
          (lam (z : Nat) (app f x))
          (lam (z : Nat) (app f y)))))))
  (intro (intro (intro (intro (rewrite (Eq Nat x y) h rfl))))))
