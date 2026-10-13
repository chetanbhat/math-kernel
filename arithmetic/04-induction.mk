; Strong induction and decidable comparisons, derived from natRec.

; a <= b+1 implies a <= b or a = b+1, by inspecting the difference.
(def leSuccCases
  (pi (a : Nat) (pi (b : Nat) (pi (h : (Le a (succ b))) (Or (Le a b) (Eq Nat a (succ b))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (h : (Le a (succ b)))
        (sumRec
          (lam (_case : (Or (Eq Nat (fst h) zero) (Sigma (w : Nat) (Eq Nat (fst h) (succ w)))))
            (Or (Le a b) (Eq Nat a (succ b))))
          (lam (d0 : (Eq Nat (fst h) zero))
            (inr
              (Or (Le a b) (Eq Nat a (succ b)))
              (eqTrans
                Nat
                a
                (add a (fst h))
                (succ b)
                (eqSymm Nat (add a (fst h)) a (addCongRight (fst h) zero a d0))
                (snd h))))
          (lam (ds : (Sigma (w : Nat) (Eq Nat (fst h) (succ w))))
            (inl
              (Or (Le a b) (Eq Nat a (succ b)))
              (pair
                (Le a b)
                (fst ds)
                (succInjective
                  (add a (fst ds))
                  b
                  (eqTrans
                    Nat
                    (succ (add a (fst ds)))
                    (add a (fst h))
                    (succ b)
                    (eqSymm
                      Nat
                      (add a (fst h))
                      (succ (add a (fst ds)))
                      (addCongRight (fst h) (succ (fst ds)) a (snd ds)))
                    (snd h))))))
          (natCases (fst h)))))))

; Strong induction: assume P at every smaller number, then establish P at n.
(def strongInduction
  (pi (P : (pi (n : Nat) Prop))
    (pi (step : (pi (n : Nat) (pi (smaller : (pi (j : Nat) (pi (hj : (Lt j n)) (P j)))) (P n))))
      (pi (n : Nat) (P n))))
  (lam (P : (pi (n : Nat) Prop))
    (lam
      (step : (pi (n : Nat) (pi (smaller : (pi (j : Nat) (pi (hj : (Lt j n)) (P j)))) (P n))))
      (lam (n : Nat)
        ((natRec (lam (v : Nat) (pi (k : Nat) (pi (hk : (Le k v)) (P k)))) (lam (k : Nat) (lam (hk : (Le k zero)) (transport P zero k (eqSymm Nat k zero (leZeroEq k hk)) (step zero (lam (j : Nat) (lam (hj : (Lt j zero)) (emptyRec (P j) (notSuccLeZero j hj)))))))) (lam (p : Nat) (lam (ih : (pi (k : Nat) (pi (hk : (Le k p)) (P k)))) (lam (k : Nat) (lam (hk : (Le k (succ p))) (sumRec (lam (_case : (Or (Le k p) (Eq Nat k (succ p)))) (P k)) (lam (kp : (Le k p)) (ih k kp)) (lam (ks : (Eq Nat k (succ p))) (transport P (succ p) k (eqSymm Nat k (succ p) ks) (step (succ p) (lam (j : Nat) (lam (hj : (Lt j (succ p))) (ih j (lePred j p hj))))))) (leSuccCases k p hk)))))) n)
          n
          (leRefl n))))))

; Decidable total order: a <= b or b < a.
(def leOrGt
  (pi (a : Nat) (pi (b : Nat) (Or (Le a b) (Lt b a))))
  (lam (a : Nat)
    (natRec
      (lam (v : Nat) (pi (b : Nat) (Or (Le v b) (Lt b v))))
      (lam (b : Nat) (inl (Or (Le zero b) (Lt b zero)) (zeroLe b)))
      (lam (p : Nat)
        (lam (ih : (pi (b : Nat) (Or (Le p b) (Lt b p))))
          (lam (b : Nat)
            (natRec
              (lam (w : Nat) (Or (Le (succ p) w) (Lt w (succ p))))
              (inr (Or (Le (succ p) zero) (Lt zero (succ p))) (leSucc zero p (zeroLe p)))
              (lam (q : Nat)
                (lam (unused : (Or (Le (succ p) q) (Lt q (succ p))))
                  (sumRec
                    (lam (_case : (Or (Le p q) (Lt q p)))
                      (Or (Le (succ p) (succ q)) (Lt (succ q) (succ p))))
                    (lam (pq : (Le p q))
                      (inl (Or (Le (succ p) (succ q)) (Lt (succ q) (succ p))) (leSucc p q pq)))
                    (lam (qp : (Lt q p))
                      (inr
                        (Or (Le (succ p) (succ q)) (Lt (succ q) (succ p)))
                        (leSucc (succ q) p qp)))
                    (ih q))))
              b))))
      a)))

; Every two natural numbers are provably equal or provably unequal.
(def eqDec
  (pi (a : Nat) (pi (b : Nat) (Or (Eq Nat a b) (Not (Eq Nat a b)))))
  (lam (a : Nat)
    (natRec
      (lam (v : Nat) (pi (b : Nat) (Or (Eq Nat v b) (Not (Eq Nat v b)))))
      (lam (b : Nat)
        (natRec
          (lam (w : Nat) (Or (Eq Nat zero w) (Not (Eq Nat zero w))))
          (inl (Or (Eq Nat zero zero) (Not (Eq Nat zero zero))) (refl Nat zero))
          (lam (q : Nat)
            (lam (unused : (Or (Eq Nat zero q) (Not (Eq Nat zero q))))
              (inr (Or (Eq Nat zero (succ q)) (Not (Eq Nat zero (succ q)))) (zeroNotSucc q))))
          b))
      (lam (p : Nat)
        (lam (ih : (pi (b : Nat) (Or (Eq Nat p b) (Not (Eq Nat p b)))))
          (lam (b : Nat)
            (natRec
              (lam (w : Nat) (Or (Eq Nat (succ p) w) (Not (Eq Nat (succ p) w))))
              (inr (Or (Eq Nat (succ p) zero) (Not (Eq Nat (succ p) zero))) (succNotZero p))
              (lam (q : Nat)
                (lam (unused : (Or (Eq Nat (succ p) q) (Not (Eq Nat (succ p) q))))
                  (sumRec
                    (lam (_case : (Or (Eq Nat p q) (Not (Eq Nat p q))))
                      (Or (Eq Nat (succ p) (succ q)) (Not (Eq Nat (succ p) (succ q)))))
                    (lam (pq : (Eq Nat p q))
                      (inl
                        (Or (Eq Nat (succ p) (succ q)) (Not (Eq Nat (succ p) (succ q))))
                        (succCong p q pq)))
                    (lam (pq : (Not (Eq Nat p q)))
                      (inr
                        (Or (Eq Nat (succ p) (succ q)) (Not (Eq Nat (succ p) (succ q))))
                        (lam (e : (Eq Nat (succ p) (succ q))) (pq (succInjective p q e)))))
                    (ih q))))
              b))))
      a)))

