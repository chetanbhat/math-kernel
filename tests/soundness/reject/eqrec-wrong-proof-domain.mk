(check (eqRec Nat zero (lam (x : Nat) (lam (e : (Eq Nat x x)) Nat)) zero zero (refl Nat zero)) Nat)
