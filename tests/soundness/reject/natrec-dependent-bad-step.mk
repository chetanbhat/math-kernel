// The step returns equality at n instead of succ n.
check(natRec((n: Nat) => Eq(Nat, n, n), refl(Nat, zero), (n: Nat) => (ih: Eq(Nat, n, n)) => refl(Nat, n), 2)): Eq(Nat, 2, 2);
