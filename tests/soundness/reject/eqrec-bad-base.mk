(check (eqRec Nat zero (lam (x : Nat) (lam (e : (Eq Nat zero x)) Nat)) star zero (refl Nat zero)) Nat)
