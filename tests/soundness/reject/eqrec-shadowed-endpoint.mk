check((x: Nat) => eqRec(Nat, x, (x: Nat) => (e: Eq(Nat, x, x)) => Nat, zero, x, refl(Nat, x))): (x: Nat) => Nat;
