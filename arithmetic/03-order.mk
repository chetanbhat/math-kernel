; Order and natural-number case analysis. Generated proof terms; no axioms.

; Cancel a common left summand.
(def addCancelLeft
  (pi (a : Nat)
    (pi (b : Nat) (pi (c : Nat) (pi (e : (Eq Nat (add a b) (add a c))) (Eq Nat b c)))))
  (lam (a : Nat)
    (natRec
      (lam (k : Nat)
        (pi (b : Nat) (pi (c : Nat) (pi (e : (Eq Nat (add k b) (add k c))) (Eq Nat b c)))))
      (lam (b : Nat)
        (lam (c : Nat)
          (lam (e : (Eq Nat (add zero b) (add zero c)))
            (eqTrans
              Nat
              b
              (add zero b)
              c
              (eqSymm Nat (add zero b) b (addZeroLeft b))
              (eqTrans Nat (add zero b) (add zero c) c e (addZeroLeft c))))))
      (lam (p : Nat)
        (lam
          (ih
            :
            (pi (b : Nat) (pi (c : Nat) (pi (e : (Eq Nat (add p b) (add p c))) (Eq Nat b c)))))
          (lam (b : Nat)
            (lam (c : Nat)
              (lam (e : (Eq Nat (add (succ p) b) (add (succ p) c)))
                (ih
                  b
                  c
                  (succInjective
                    (add p b)
                    (add p c)
                    (eqTrans
                      Nat
                      (succ (add p b))
                      (add (succ p) b)
                      (succ (add p c))
                      (eqSymm Nat (add (succ p) b) (succ (add p b)) (addSuccLeft p b))
                      (eqTrans
                        Nat
                        (add (succ p) b)
                        (add (succ p) c)
                        (succ (add p c))
                        e
                        (addSuccLeft p c))))))))))
      a)))

; Cancel a common right summand.
(def addCancelRight
  (pi (a : Nat)
    (pi (b : Nat) (pi (c : Nat) (pi (e : (Eq Nat (add a c) (add b c))) (Eq Nat a b)))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (e : (Eq Nat (add a c) (add b c)))
          (addCancelLeft
            c
            a
            b
            (eqTrans
              Nat
              (add c a)
              (add a c)
              (add c b)
              (addComm c a)
              (eqTrans Nat (add a c) (add b c) (add c b) e (addComm b c)))))))))

; Every natural number is zero or a successor, with evidence.
(def natCases
  (pi (a : Nat) (Sum (Eq Nat a zero) (Sigma (w : Nat) (Eq Nat a (succ w)))))
  (lam (a : Nat)
    (natRec
      (lam (k : Nat) (Sum (Eq Nat k zero) (Sigma (w : Nat) (Eq Nat k (succ w)))))
      (inl (Sum (Eq Nat zero zero) (Sigma (w : Nat) (Eq Nat zero (succ w)))) (refl Nat zero))
      (lam (p : Nat)
        (lam (ih : (Sum (Eq Nat p zero) (Sigma (w : Nat) (Eq Nat p (succ w)))))
          (inr
            (Sum (Eq Nat (succ p) zero) (Sigma (j : Nat) (Eq Nat (succ p) (succ j))))
            (pair (Sigma (j : Nat) (Eq Nat (succ p) (succ j))) p (refl Nat (succ p))))))
      a)))

; a <= b means there is a natural difference k with a + k = b.
(def Le
  (pi (a : Nat) (pi (b : Nat) (Type 0)))
  (lam (a : Nat) (lam (b : Nat) (Sigma (k : Nat) (Eq Nat (add a k) b)))))
(def Lt (pi (a : Nat) (pi (b : Nat) (Type 0))) (lam (a : Nat) (lam (b : Nat) (Le (succ a) b))))

; a <= a.
(def leRefl (pi (a : Nat) (Le a a)) (lam (a : Nat) (pair (Le a a) zero (refl Nat a))))

; Every natural number is at most its successor.
(def leSelfSucc
  (pi (a : Nat) (Le a (succ a)))
  (lam (a : Nat)
    (pair (Le a (succ a)) (succ zero)
      (eqTrans Nat
        (add a (succ zero))
        (succ (add a zero))
        (succ a)
        (addSuccRight a zero)
        (succCong (add a zero) a (addZeroRight a)))))
)

; 0 <= b.
(def zeroLe (pi (b : Nat) (Le zero b)) (lam (b : Nat) (pair (Le zero b) b (addZeroLeft b))))

; Successor preserves order.
(def leSucc
  (pi (a : Nat) (pi (b : Nat) (pi (h : (Le a b)) (Le (succ a) (succ b)))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (h : (Le a b))
        (pair
          (Le (succ a) (succ b))
          (fst h)
          (eqTrans
            Nat
            (add (succ a) (fst h))
            (succ (add a (fst h)))
            (succ b)
            (addSuccLeft a (fst h))
            (succCong (add a (fst h)) b (snd h))))))))

; Cancel successor in an order comparison.
(def lePred
  (pi (a : Nat) (pi (b : Nat) (pi (h : (Le (succ a) (succ b))) (Le a b))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (h : (Le (succ a) (succ b)))
        (pair
          (Le a b)
          (fst h)
          (succInjective
            (add a (fst h))
            b
            (eqTrans
              Nat
              (succ (add a (fst h)))
              (add (succ a) (fst h))
              (succ b)
              (eqSymm Nat (add (succ a) (fst h)) (succ (add a (fst h))) (addSuccLeft a (fst h)))
              (snd h))))))))

; Order is transitive; add the two differences.
(def leTrans
  (pi (a : Nat)
    (pi (b : Nat) (pi (c : Nat) (pi (ab : (Le a b)) (pi (bc : (Le b c)) (Le a c))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (c : Nat)
        (lam (ab : (Le a b))
          (lam (bc : (Le b c))
            (pair
              (Le a c)
              (add (fst ab) (fst bc))
              (eqTrans
                Nat
                (add a (add (fst ab) (fst bc)))
                (add (add a (fst ab)) (fst bc))
                c
                (eqSymm
                  Nat
                  (add (add a (fst ab)) (fst bc))
                  (add a (add (fst ab) (fst bc)))
                  (addAssoc a (fst ab) (fst bc)))
                (eqTrans
                  Nat
                  (add (add a (fst ab)) (fst bc))
                  (add b (fst bc))
                  c
                  (addCongLeft (add a (fst ab)) b (fst bc) (snd ab))
                  (snd bc))))))))))

; No successor is <= zero.
(def notSuccLeZero
  (pi (a : Nat) (pi (h : (Le (succ a) zero)) Empty))
  (lam (a : Nat)
    (lam (h : (Le (succ a) zero))
      (succNotZero
        (add a (fst h))
        (eqTrans
          Nat
          (succ (add a (fst h)))
          (add (succ a) (fst h))
          zero
          (eqSymm Nat (add (succ a) (fst h)) (succ (add a (fst h))) (addSuccLeft a (fst h)))
          (snd h))))))

; A sum equal to zero has right summand zero.
(def addEqZeroRight
  (pi (b : Nat) (pi (a : Nat) (pi (e : (Eq Nat (add a b) zero)) (Eq Nat b zero))))
  (lam (b : Nat)
    (natRec
      (lam (k : Nat) (pi (a : Nat) (pi (e : (Eq Nat (add a k) zero)) (Eq Nat k zero))))
      (lam (a : Nat) (lam (e : (Eq Nat (add a zero) zero)) (refl Nat zero)))
      (lam (p : Nat)
        (lam (ih : (pi (a : Nat) (pi (e : (Eq Nat (add a p) zero)) (Eq Nat p zero))))
          (lam (a : Nat)
            (lam (e : (Eq Nat (add a (succ p)) zero))
              (emptyRec (Eq Nat (succ p) zero) (succNotZero (add a p) e))))))
      b)))

; A sum equal to zero has left summand zero.
(def addEqZeroLeft
  (pi (a : Nat) (pi (b : Nat) (pi (e : (Eq Nat (add a b) zero)) (Eq Nat a zero))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (e : (Eq Nat (add a b) zero))
        (addEqZeroRight a b (eqTrans Nat (add b a) (add a b) zero (addComm b a) e))))))

; Only zero is <= zero.
(def leZeroEq
  (pi (a : Nat) (pi (h : (Le a zero)) (Eq Nat a zero)))
  (lam (a : Nat) (lam (h : (Le a zero)) (addEqZeroLeft a (fst h) (snd h)))))

; Adding a positive number never returns the original number.
(def addPositiveNe
  (pi (a : Nat) (pi (k : Nat) (pi (e : (Eq Nat (add a (succ k)) a)) Empty)))
  (lam (a : Nat)
    (natRec
      (lam (v : Nat) (pi (k : Nat) (pi (e : (Eq Nat (add v (succ k)) v)) Empty)))
      (lam (k : Nat)
        (lam (e : (Eq Nat (add zero (succ k)) zero))
          (succNotZero
            k
            (eqTrans
              Nat
              (succ k)
              (add zero (succ k))
              zero
              (eqSymm Nat (add zero (succ k)) (succ k) (addZeroLeft (succ k)))
              e))))
      (lam (p : Nat)
        (lam (ih : (pi (k : Nat) (pi (e : (Eq Nat (add p (succ k)) p)) Empty)))
          (lam (k : Nat)
            (lam (e : (Eq Nat (add (succ p) (succ k)) (succ p)))
              (ih
                k
                (succInjective
                  (add p (succ k))
                  p
                  (eqTrans
                    Nat
                    (succ (add p (succ k)))
                    (add (succ p) (succ k))
                    (succ p)
                    (eqSymm
                      Nat
                      (add (succ p) (succ k))
                      (succ (add p (succ k)))
                      (addSuccLeft p (succ k)))
                    e)))))))
      a)))

; Strict order is irreflexive.
(def ltIrrefl
  (pi (a : Nat) (pi (h : (Lt a a)) Empty))
  (lam (a : Nat)
    (lam (h : (Lt a a))
      (addPositiveNe
        a
        (fst h)
        (eqTrans
          Nat
          (add a (succ (fst h)))
          (add (succ a) (fst h))
          a
          (eqSymm Nat (add (succ a) (fst h)) (add a (succ (fst h))) (addSuccLeft a (fst h)))
          (snd h))))))

; Mutual order implies equality.
(def leAntisymm
  (pi (a : Nat) (pi (b : Nat) (pi (ab : (Le a b)) (pi (ba : (Le b a)) (Eq Nat a b)))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (ab : (Le a b))
        (lam (ba : (Le b a))
          (eqTrans
            Nat
            a
            (add a (fst ab))
            b
            (eqSymm
              Nat
              (add a (fst ab))
              a
              (addCongRight
                (fst ab)
                zero
                a
                (addEqZeroLeft
                  (fst ab)
                  (fst ba)
                  (addCancelLeft
                    a
                    (add (fst ab) (fst ba))
                    zero
                    (eqTrans
                      Nat
                      (add a (add (fst ab) (fst ba)))
                      (add (add a (fst ab)) (fst ba))
                      a
                      (eqSymm
                        Nat
                        (add (add a (fst ab)) (fst ba))
                        (add a (add (fst ab) (fst ba)))
                        (addAssoc a (fst ab) (fst ba)))
                      (eqTrans
                        Nat
                        (add (add a (fst ab)) (fst ba))
                        (add b (fst ba))
                        a
                        (addCongLeft (add a (fst ab)) b (fst ba) (snd ab))
                        (snd ba)))))))
            (snd ab)))))))

