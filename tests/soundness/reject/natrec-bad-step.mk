(check (natRec (lam (_ : Nat) Nat) zero (lam (n : Nat) (lam (ih : Unit) zero)) zero) Nat)
