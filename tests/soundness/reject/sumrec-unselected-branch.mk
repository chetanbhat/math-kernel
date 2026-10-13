(check (sumRec (lam (_ : (Sum Nat Unit)) Nat) (lam (n : Nat) n) (lam (u : Unit) star) (inl (Sum Nat Unit) zero)) Nat)
