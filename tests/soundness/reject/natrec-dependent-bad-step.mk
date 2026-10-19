; The step returns equality at n instead of succ n.
(check (natRec (lam (n : Nat) (Eq Nat n n))
  (refl Nat zero)
  (lam (n : Nat) (lam (ih : (Eq Nat n n)) (refl Nat n)))
  2)
  (Eq Nat 2 2))
