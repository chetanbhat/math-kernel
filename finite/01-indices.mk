; Finite indices represented as a number together with proof that it is below n.
; This is ordinary kernel language: no new trusted type or axiom is introduced.
(def Fin (pi (n : Nat) (Type 0))
  (lam (n : Nat) (Sigma (i : Nat) (Lt i n))))

(def finValue (pi (n : Nat) (pi (i : (Fin n)) Nat))
  (lam (n : Nat) (lam (i : (Fin n)) (fst i))))

(def finBelow (pi (n : Nat) (pi (i : (Fin n)) (Lt (finValue n i) n)))
  (lam (n : Nat) (lam (i : (Fin n)) (snd i))))

(def finIntro
  (pi (n : Nat) (pi (i : Nat) (pi (bound : (Lt i n)) (Fin n))))
  (lam (n : Nat) (lam (i : Nat) (lam (bound : (Lt i n))
    (pair (Fin n) i bound)))))

(def FinFunction
  (pi (n : Nat) (pi (A : (Type 0)) (Type 0)))
  (lam (n : Nat) (lam (A : (Type 0)) (pi (i : (Fin n)) A))))

(def finZero (Fin (succ zero))
  (finIntro (succ zero) zero
    (pair (Le (succ zero) (succ zero)) zero (refl Nat (succ zero)))))

; There is no index below zero: its strict bound would give a successor <= 0.
(def finZeroEmpty (pi (i : (Fin zero)) Empty)
  (lam (i : (Fin zero))
    (notSuccLeZero (finValue zero i) (finBelow zero i))))

; Any index below n+1 is either below n or is exactly the final index n.
(def finSuccSplit
  (pi (n : Nat)
    (pi (i : (Fin (succ n)))
      (Sum
        (Sigma (j : (Fin n))
          (Eq Nat (finValue n j) (finValue (succ n) i)))
        (Eq Nat (finValue (succ n) i) n))))
  (lam (n : Nat)
    (lam (i : (Fin (succ n)))
      (sumRec
        (lam (_case : (Sum (Lt (finValue (succ n) i) n)
                        (Eq Nat (succ (finValue (succ n) i)) (succ n))))
          (Sum
            (Sigma (j : (Fin n))
              (Eq Nat (finValue n j) (finValue (succ n) i)))
            (Eq Nat (finValue (succ n) i) n)))
        (lam (below : (Lt (finValue (succ n) i) n))
          (inl
            (Sum
              (Sigma (j : (Fin n))
                (Eq Nat (finValue n j) (finValue (succ n) i)))
              (Eq Nat (finValue (succ n) i) n))
            (pair
              (Sigma (j : (Fin n))
                (Eq Nat (finValue n j) (finValue (succ n) i)))
              (finIntro n (finValue (succ n) i) below)
              (refl Nat (finValue (succ n) i)))))
        (lam (last : (Eq Nat (succ (finValue (succ n) i)) (succ n)))
          (inr
            (Sum
              (Sigma (j : (Fin n))
                (Eq Nat (finValue n j) (finValue (succ n) i)))
              (Eq Nat (finValue (succ n) i) n))
            (succInjective (finValue (succ n) i) n last)))
        (leSuccCases (succ (finValue (succ n) i)) n
          (finBelow (succ n) i))))))

; Extend a property over all indices below n by checking its value at n.
(def finSuccAll
  (pi (n : Nat)
    (pi (P : (pi (k : Nat) Prop))
      (pi (old : (pi (i : (Fin n)) (P (finValue n i))))
        (pi (last : (P n))
          (pi (i : (Fin (succ n))) (P (finValue (succ n) i)))))))
  (lam (n : Nat)
    (lam (P : (pi (k : Nat) Prop))
      (lam (old : (pi (i : (Fin n)) (P (finValue n i))))
        (lam (last : (P n))
          (lam (i : (Fin (succ n)))
            (sumRec
              (lam (_case :
                (Sum
                  (Sigma (j : (Fin n))
                    (Eq Nat (finValue n j) (finValue (succ n) i)))
                  (Eq Nat (finValue (succ n) i) n)))
                (P (finValue (succ n) i)))
              (lam (prior :
                (Sigma (j : (Fin n))
                  (Eq Nat (finValue n j) (finValue (succ n) i))))
                (transport P (finValue n (fst prior))
                  (finValue (succ n) i) (snd prior) (old (fst prior))))
              (lam (atLast : (Eq Nat (finValue (succ n) i) n))
                (transport P n (finValue (succ n) i)
                  (eqSymm Nat (finValue (succ n) i) n atLast) last))
              (finSuccSplit n i))))))))
