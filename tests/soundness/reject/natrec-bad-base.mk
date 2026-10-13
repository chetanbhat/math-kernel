(check (natRec (lam (_ : Nat) Nat) star (lam (n : Nat) (lam (ih : Nat) ih)) zero) Nat)
