; Strong induction and decidable comparisons, derived from natRec.

; a <= b+1 implies a <= b or a = b+1, by inspecting the difference.
(def leSuccCases
  (pi (a : Nat) (pi (b : Nat) (pi (h : (Le a (succ b))) (Sum (Le a b) (Eq Nat a (succ b))))))
  (lam (a : Nat)
    (lam (b : Nat)
      (lam (h : (Le a (succ b)))
        (sumRec
          (lam (_case : (Sum (Eq Nat (fst h) zero) (Sigma (w : Nat) (Eq Nat (fst h) (succ w)))))
            (Sum (Le a b) (Eq Nat a (succ b))))
          (lam (d0 : (Eq Nat (fst h) zero))
            (inr
              (Sum (Le a b) (Eq Nat a (succ b)))
              (eqTrans
                Nat
                a
                (add a (fst h))
                (succ b)
                (eqSymm Nat (add a (fst h)) a (addCongRight (fst h) zero a d0))
                (snd h))))
          (lam (ds : (Sigma (w : Nat) (Eq Nat (fst h) (succ w))))
            (inl
              (Sum (Le a b) (Eq Nat a (succ b)))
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

; Decidable total order: a <= b or b < a.
(def leOrGt
  (pi (a : Nat) (pi (b : Nat) (Sum (Le a b) (Lt b a))))
  (lam (a : Nat)
    (natRec
      (lam (v : Nat) (pi (b : Nat) (Sum (Le v b) (Lt b v))))
      (lam (b : Nat) (inl (Sum (Le zero b) (Lt b zero)) (zeroLe b)))
      (lam (p : Nat)
        (lam (ih : (pi (b : Nat) (Sum (Le p b) (Lt b p))))
          (lam (b : Nat)
            (natRec
              (lam (w : Nat) (Sum (Le (succ p) w) (Lt w (succ p))))
              (inr (Sum (Le (succ p) zero) (Lt zero (succ p))) (leSucc zero p (zeroLe p)))
              (lam (q : Nat)
                (lam (unused : (Sum (Le (succ p) q) (Lt q (succ p))))
                  (sumRec
                    (lam (_case : (Sum (Le p q) (Lt q p)))
                      (Sum (Le (succ p) (succ q)) (Lt (succ q) (succ p))))
                    (lam (pq : (Le p q))
                      (inl (Sum (Le (succ p) (succ q)) (Lt (succ q) (succ p))) (leSucc p q pq)))
                    (lam (qp : (Lt q p))
                      (inr
                        (Sum (Le (succ p) (succ q)) (Lt (succ q) (succ p)))
                        (leSucc (succ q) p qp)))
                    (ih q))))
              b))))
      a)))

; Every two natural numbers are provably equal or provably unequal.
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


; A strict step cannot point back below a non-strict bound.
(def leLtFalse
  (pi (a : Nat) (pi (b : Nat)
    (pi (ab : (Le a b)) (pi (ba : (Lt b a)) Empty))))
  (lam (a : Nat) (lam (b : Nat)
    (lam (ab : (Le a b)) (lam (ba : (Lt b a))
      (ltIrrefl a
        (leTrans (succ a) (succ b) a (leSucc a b ab) ba))))))
)
