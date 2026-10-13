(check (lam (x : Nat) (eqRec Nat x (lam (x : Nat) (lam (e : (Eq Nat x x)) Nat)) zero x (refl Nat x))) (pi (x : Nat) Nat))
