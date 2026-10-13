(check (eqRec Nat zero (lam (x : Nat) (lam (e : (Eq Nat zero x)) Nat)) zero (succ zero) (refl Nat zero)) Nat)
