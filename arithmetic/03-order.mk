// Order and natural-number case analysis. Generated proof terms; no axioms.

// Cancel a common left summand.
def addCancelLeft: (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, add(a, b), add(a, c))) => Eq(Nat, b, c) = (a: Nat) => natRec((k: Nat) => pi((b: Nat) => (c: Nat) => (e: Eq(Nat, add(k, b), add(k, c))) => Eq(Nat, b, c)), (b: Nat) => (c: Nat) => (e: Eq(Nat, add(zero, b), add(zero, c))) => eqTrans(Nat, b, add(zero, b), c, eqSymm(Nat, add(zero, b), b, addZeroLeft(b)), eqTrans(Nat, add(zero, b), add(zero, c), c, e, addZeroLeft(c))), (p: Nat) => (ih: (b: Nat) => (c: Nat) => (e: Eq(Nat, add(p, b), add(p, c))) => Eq(Nat, b, c)) => (b: Nat) => (c: Nat) => (e: Eq(Nat, add(succ(p), b), add(succ(p), c))) => ih(b, c, succInjective(add(p, b), add(p, c), eqTrans(Nat, succ(add(p, b)), add(succ(p), b), succ(add(p, c)), eqSymm(Nat, add(succ(p), b), succ(add(p, b)), addSuccLeft(p, b)), eqTrans(Nat, add(succ(p), b), add(succ(p), c), succ(add(p, c)), e, addSuccLeft(p, c))))), a);

// Cancel a common right summand.
def addCancelRight: (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, add(a, c), add(b, c))) => Eq(Nat, a, b) = (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, add(a, c), add(b, c))) => addCancelLeft(c, a, b, eqTrans(Nat, add(c, a), add(a, c), add(c, b), addComm(c, a), eqTrans(Nat, add(a, c), add(b, c), add(c, b), e, addComm(b, c))));

// Every natural number is zero or a successor, with evidence.
def natCases: (a: Nat) => Sum(Eq(Nat, a, zero), Sigma((w: Nat) => Eq(Nat, a, succ(w)))) = (a: Nat) => natRec((k: Nat) => Sum(Eq(Nat, k, zero), Sigma((w: Nat) => Eq(Nat, k, succ(w)))), inl(Sum(Eq(Nat, zero, zero), Sigma((w: Nat) => Eq(Nat, zero, succ(w)))), refl(Nat, zero)), (p: Nat) => (ih: Sum(Eq(Nat, p, zero), Sigma((w: Nat) => Eq(Nat, p, succ(w))))) => inr(Sum(Eq(Nat, succ(p), zero), Sigma((j: Nat) => Eq(Nat, succ(p), succ(j)))), pair(Sigma((j: Nat) => Eq(Nat, succ(p), succ(j))), p, refl(Nat, succ(p)))), a);

// a <= b means there is a natural difference k with a + k = b.
def Le: (a: Nat) => (b: Nat) => Type(0) = (a: Nat) => (b: Nat) => Sigma((k: Nat) => Eq(Nat, add(a, k), b));
def Lt: (a: Nat) => (b: Nat) => Type(0) = (a: Nat) => (b: Nat) => Le(succ(a), b);

// a <= a.
def leRefl: (a: Nat) => Le(a, a) = (a: Nat) => pair(Le(a, a), zero, refl(Nat, a));

// Every natural number is at most its successor.
def leSelfSucc: (a: Nat) => Le(a, succ(a)) = (a: Nat) => pair(Le(a, succ(a)), succ(zero), eqTrans(Nat, add(a, succ(zero)), succ(add(a, zero)), succ(a), addSuccRight(a, zero), succCong(add(a, zero), a, addZeroRight(a))));

// 0 <= b.
def zeroLe: (b: Nat) => Le(zero, b) = (b: Nat) => pair(Le(zero, b), b, addZeroLeft(b));

// Successor preserves order.
def leSucc: (a: Nat) => (b: Nat) => (h: Le(a, b)) => Le(succ(a), succ(b)) = (a: Nat) => (b: Nat) => (h: Le(a, b)) => pair(Le(succ(a), succ(b)), fst(h), eqTrans(Nat, add(succ(a), fst(h)), succ(add(a, fst(h))), succ(b), addSuccLeft(a, fst(h)), succCong(add(a, fst(h)), b, snd(h))));

// Cancel successor in an order comparison.
def lePred: (a: Nat) => (b: Nat) => (h: Le(succ(a), succ(b))) => Le(a, b) = (a: Nat) => (b: Nat) => (h: Le(succ(a), succ(b))) => pair(Le(a, b), fst(h), succInjective(add(a, fst(h)), b, eqTrans(Nat, succ(add(a, fst(h))), add(succ(a), fst(h)), succ(b), eqSymm(Nat, add(succ(a), fst(h)), succ(add(a, fst(h))), addSuccLeft(a, fst(h))), snd(h))));

// Order is transitive; add the two differences.
def leTrans: (a: Nat) => (b: Nat) => (c: Nat) => (ab: Le(a, b)) => (bc: Le(b, c)) => Le(a, c) = (a: Nat) => (b: Nat) => (c: Nat) => (ab: Le(a, b)) => (bc: Le(b, c)) => pair(Le(a, c), add(fst(ab), fst(bc)), eqTrans(Nat, add(a, add(fst(ab), fst(bc))), add(add(a, fst(ab)), fst(bc)), c, eqSymm(Nat, add(add(a, fst(ab)), fst(bc)), add(a, add(fst(ab), fst(bc))), addAssoc(a, fst(ab), fst(bc))), eqTrans(Nat, add(add(a, fst(ab)), fst(bc)), add(b, fst(bc)), c, addCongLeft(add(a, fst(ab)), b, fst(bc), snd(ab)), snd(bc))));

// No successor is <= zero.
def notSuccLeZero: (a: Nat) => (h: Le(succ(a), zero)) => Empty = (a: Nat) => (h: Le(succ(a), zero)) => succNotZero(add(a, fst(h)), eqTrans(Nat, succ(add(a, fst(h))), add(succ(a), fst(h)), zero, eqSymm(Nat, add(succ(a), fst(h)), succ(add(a, fst(h))), addSuccLeft(a, fst(h))), snd(h)));

// A sum equal to zero has right summand zero.
def addEqZeroRight: (b: Nat) => (a: Nat) => (e: Eq(Nat, add(a, b), zero)) => Eq(Nat, b, zero) = (b: Nat) => natRec((k: Nat) => pi((a: Nat) => (e: Eq(Nat, add(a, k), zero)) => Eq(Nat, k, zero)), (a: Nat) => (e: Eq(Nat, add(a, zero), zero)) => refl(Nat, zero), (p: Nat) => (ih: (a: Nat) => (e: Eq(Nat, add(a, p), zero)) => Eq(Nat, p, zero)) => (a: Nat) => (e: Eq(Nat, add(a, succ(p)), zero)) => emptyRec(Eq(Nat, succ(p), zero), succNotZero(add(a, p), e)), b);

// A sum equal to zero has left summand zero.
def addEqZeroLeft: (a: Nat) => (b: Nat) => (e: Eq(Nat, add(a, b), zero)) => Eq(Nat, a, zero) = (a: Nat) => (b: Nat) => (e: Eq(Nat, add(a, b), zero)) => addEqZeroRight(a, b, eqTrans(Nat, add(b, a), add(a, b), zero, addComm(b, a), e));

// Only zero is <= zero.
def leZeroEq: (a: Nat) => (h: Le(a, zero)) => Eq(Nat, a, zero) = (a: Nat) => (h: Le(a, zero)) => addEqZeroLeft(a, fst(h), snd(h));

// Adding a positive number never returns the original number.
def addPositiveNe: (a: Nat) => (k: Nat) => (e: Eq(Nat, add(a, succ(k)), a)) => Empty = (a: Nat) => natRec((v: Nat) => pi((k: Nat) => (e: Eq(Nat, add(v, succ(k)), v)) => Empty), (k: Nat) => (e: Eq(Nat, add(zero, succ(k)), zero)) => succNotZero(k, eqTrans(Nat, succ(k), add(zero, succ(k)), zero, eqSymm(Nat, add(zero, succ(k)), succ(k), addZeroLeft(succ(k))), e)), (p: Nat) => (ih: (k: Nat) => (e: Eq(Nat, add(p, succ(k)), p)) => Empty) => (k: Nat) => (e: Eq(Nat, add(succ(p), succ(k)), succ(p))) => ih(k, succInjective(add(p, succ(k)), p, eqTrans(Nat, succ(add(p, succ(k))), add(succ(p), succ(k)), succ(p), eqSymm(Nat, add(succ(p), succ(k)), succ(add(p, succ(k))), addSuccLeft(p, succ(k))), e))), a);

// Strict order is irreflexive.
def ltIrrefl: (a: Nat) => (h: Lt(a, a)) => Empty = (a: Nat) => (h: Lt(a, a)) => addPositiveNe(a, fst(h), eqTrans(Nat, add(a, succ(fst(h))), add(succ(a), fst(h)), a, eqSymm(Nat, add(succ(a), fst(h)), add(a, succ(fst(h))), addSuccLeft(a, fst(h))), snd(h)));

// Mutual order implies equality.
def leAntisymm: (a: Nat) => (b: Nat) => (ab: Le(a, b)) => (ba: Le(b, a)) => Eq(Nat, a, b) = (a: Nat) => (b: Nat) => (ab: Le(a, b)) => (ba: Le(b, a)) => eqTrans(Nat, a, add(a, fst(ab)), b, eqSymm(Nat, add(a, fst(ab)), a, addCongRight(fst(ab), zero, a, addEqZeroLeft(fst(ab), fst(ba), addCancelLeft(a, add(fst(ab), fst(ba)), zero, eqTrans(Nat, add(a, add(fst(ab), fst(ba))), add(add(a, fst(ab)), fst(ba)), a, eqSymm(Nat, add(add(a, fst(ab)), fst(ba)), add(a, add(fst(ab), fst(ba))), addAssoc(a, fst(ab), fst(ba))), eqTrans(Nat, add(add(a, fst(ab)), fst(ba)), add(b, fst(ba)), a, addCongLeft(add(a, fst(ab)), b, fst(ba), snd(ab)), snd(ba))))))), snd(ab));

