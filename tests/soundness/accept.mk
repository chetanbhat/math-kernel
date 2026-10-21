// Universe rules: Pi stays impredicative; projected witnesses do not.
check(+2): Nat;
check(Sort(+0)): Sort(+1);
// A semicolon begins a comment even immediately after an atom.
check(zero): Nat;
check(pi((A: Type(7)) => Empty)): Prop;
check(Sigma((A: Type(7)) => Eq(Nat, zero, zero))): Type(8);
check(Sigma((A: Prop) => Eq(Nat, zero, zero))): Type(0);
check(Sigma((n: Nat) => Eq(Nat, n, n))): Type(0);
check(Sigma((h: Eq(Nat, zero, zero)) => Eq(Nat, zero, zero))): Prop;
check(Sigma((h: Empty) => Type(3))): Type(4);
check(Sum(Empty, Empty)): Prop;
check(Sum(Empty, Nat)): Type(0);

// Valid claims may still reduce through let, beta, projections, and recursors.
check(zero): let A: Type(0) = Nat; A;
check(zero): ((x: Nat) => Nat, zero);
check(zero): fst(pair(Sigma((A: Type(0)) => Nat), Nat, zero));
check(zero): natRec((_: Nat) => Type(0), Nat, (n: Nat) => (A: Type(0)) => A, zero);

// A dependent pair exposes a type and a value of that type.
def package: Sigma((A: Type(0)) => A) = pair(Sigma((A: Type(0)) => A), Nat, 2);
check(fst(package)): Type(0);
check(snd(package)): Nat;
check(refl(Nat, snd(package))): Eq(Nat, snd(package), 2);

// Global definition unfolding in application domains and expected types.
def NatAlias: Type(0) = Nat;
def idNatAlias: (n: NatAlias) => NatAlias = (n: NatAlias) => n;
check(idNatAlias(zero)): NatAlias;

// Open substitution: a beta/let step must not capture the outer variable.
check((A: Type(0)) => (x: A) => ((y: A) => (z: Unit) => y, x)): (A: Type(0)) => (x: A) => (z: Unit) => A;
check((A: Type(0)) => (x: A) => let y: A = x; (z: Unit) => y): (A: Type(0)) => (x: A) => (z: Unit) => A;
check((A: Type(0)) => (x: A) => refl(pi((_: Unit) => A), ((y: A) => (_: Unit) => y, x))): (A: Type(0)) => (x: A) => Eq(pi((_: Unit) => A), (_: Unit) => x, (_: Unit) => x);

// Dependent induction and elimination under an open context.
check((A: Type(0)) => (x: A) => natRec((_: Nat) => A, x, (n: Nat) => (ih: A) => ih, 2)): (A: Type(0)) => (x: A) => A;
check((A: Type(0)) => (x: A) => eqRec(A, x, (y: A) => (e: Eq(A, x, y)) => Eq(A, y, x), refl(A, x), x, refl(A, x))): (A: Type(0)) => (x: A) => Eq(A, x, x);
check((A: Type(0)) => (x: A) => sumRec((_: Sum(A, Unit)) => A, (a: A) => a, (_: Unit) => x, inr(Sum(A, Unit), star))): (A: Type(0)) => (x: A) => A;
check(refl(Nat, sumRec((_: Sum(Nat, Unit)) => Nat, (n: Nat) => n, (_: Unit) => 2, inr(Sum(Nat, Unit), star)))): Eq(Nat, 2, 2);
check(refl(Nat, unitRec((_: Unit) => Nat, 2, star))): Eq(Nat, 2, 2);
check(refl(Nat, eqRec(Nat, zero, (x: Nat) => (e: Eq(Nat, zero, x)) => Nat, 2, zero, refl(Nat, zero)))): Eq(Nat, 2, 2);
check((h: Empty) => emptyRec(Type(0), h)): (h: Empty) => Type(0);

// Sum conversion must not introduce a binder around either summand.
check(let A: Type(0) = Unit; let B: Type(0) = Nat; inr(Sum(Nat, B), zero)): Sum(Nat, Nat);

// Large elimination from a Prop sum into data is well-typed here (Prop is
// proof-relevant): either empty proof computes to its own branch.
check((s: Sum(Empty, Empty)) => sumRec((_: Sum(Empty, Empty)) => Nat, (e: Empty) => zero, (e: Empty) => 1, s)): (s: Sum(Empty, Empty)) => Nat;

// A natRec step need only have the right type; ignoring the hypothesis is fine.
check((n: Nat) => natRec((_: Nat) => Nat, zero, (n: Nat) => (ih: Nat) => n, zero)): (n: Nat) => Nat;

// The motive mentions its index, and the step must produce reflexivity at
// succ n. This exercises both binder lifts in the dependent NatRec step type.
check(natRec((n: Nat) => Eq(Nat, n, n), refl(Nat, zero), (n: Nat) => (ih: Eq(Nat, n, n)) => refl(Nat, succ(n)), 2)): Eq(Nat, 2, 2);

// Equality conversion must respect alpha-renaming in both Pi types and lambdas.
check(refl(pi((x: Nat) => Nat), (x: Nat) => x)): Eq(pi((y: Nat) => Nat), (y: Nat) => y, (y: Nat) => y);
