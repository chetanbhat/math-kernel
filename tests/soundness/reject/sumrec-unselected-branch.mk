check(sumRec((_: Sum(Nat, Unit)) => Nat, (n: Nat) => n, (u: Unit) => star, inl(Sum(Nat, Unit), zero))): Nat;
