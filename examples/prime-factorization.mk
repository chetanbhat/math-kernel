// Generated standalone example. Rebuild with python3 scripts/generate_arithmetic.py
// Sources: arithmetic/*.mk. Proofs are checked by the unchanged term language.

// ===== 01-foundations.mk =====
// Equality and arithmetic foundations for the fundamental theorem of arithmetic.
// Every theorem below has an explicit proof body. There are no axioms.
// The files in arithmetic/ are concatenated in numeric order before checking.

// Equality elimination gives symmetry, transitivity, congruence, and transport.
def eqSymm: (A: Type(0)) => (x: A) => (y: A) => (e: Eq(A, x, y)) => Eq(A, y, x) = (A: Type(0)) => (x: A) => (y: A) => (e: Eq(A, x, y)) => eqRec(A, x, (z: A) => (q: Eq(A, x, z)) => Eq(A, z, x), refl(A, x), y, e);

def eqTrans: (A: Type(0)) => (x: A) => (y: A) => (z: A) => (xy: Eq(A, x, y)) => (yz: Eq(A, y, z)) => Eq(A, x, z) = (A: Type(0)) => (x: A) => (y: A) => (z: A) => (xy: Eq(A, x, y)) => (yz: Eq(A, y, z)) => eqRec(A, y, (w: A) => (q: Eq(A, y, w)) => Eq(A, x, w), xy, z, yz);

def congr: (A: Type(0)) => (B: Type(0)) => (f: (x: A) => B) => (x: A) => (y: A) => (e: Eq(A, x, y)) => Eq(B, f(x), f(y)) = (A: Type(0)) => (B: Type(0)) => (f: (x: A) => B) => (x: A) => (y: A) => (e: Eq(A, x, y)) => eqRec(A, x, (z: A) => (q: Eq(A, x, z)) => Eq(B, f(x), f(z)), refl(B, f(x)), y, e);

// Congruence when the function's input is itself a proposition.
def propCongr: (P: Prop) => (Q: Prop) => (f: (x: P) => Q) => (x: P) => (y: P) => (e: Eq(P, x, y)) => Eq(Q, f(x), f(y)) = (P: Prop) => (Q: Prop) => (f: (x: P) => Q) => (x: P) => (y: P) => (e: Eq(P, x, y)) => eqRec(P, x, (z: P) => (_: Eq(P, x, z)) => Eq(Q, f(x), f(z)), refl(Q, f(x)), y, e);

def propEqSymm: (P: Prop) => (x: P) => (y: P) => (e: Eq(P, x, y)) => Eq(P, y, x) = (P: Prop) => (x: P) => (y: P) => (e: Eq(P, x, y)) => eqRec(P, x, (z: P) => (_: Eq(P, x, z)) => Eq(P, z, x), refl(P, x), y, e);

def propEqTrans: (P: Prop) => (x: P) => (y: P) => (z: P) => (xy: Eq(P, x, y)) => (yz: Eq(P, y, z)) => Eq(P, x, z) = (P: Prop) => (x: P) => (y: P) => (z: P) => (xy: Eq(P, x, y)) => (yz: Eq(P, y, z)) => eqRec(P, y, (target: P) => (_: Eq(P, y, target)) => Eq(P, x, target), xy, z, yz);

def transport: (P: (n: Nat) => Prop) => (a: Nat) => (b: Nat) => (e: Eq(Nat, a, b)) => (h: P(a)) => P(b) = (P: (n: Nat) => Prop) => (a: Nat) => (b: Nat) => (e: Eq(Nat, a, b)) => (h: P(a)) => eqRec(Nat, a, (n: Nat) => (q: Eq(Nat, a, n)) => P(n), h, b, e);

// Equality codes distinguish zero/successor mismatches and recurse on successors.
// A proposition with a closed proof, and the usual logical connectives.
// Transport for families carrying computational witnesses in Type 0.
def transportData: (P: (n: Nat) => Type(0)) => (a: Nat) => (b: Nat) => (e: Eq(Nat, a, b)) => (h: P(a)) => P(b) = (P: (n: Nat) => Type(0)) => (a: Nat) => (b: Nat) => (e: Eq(Nat, a, b)) => (h: P(a)) => eqRec(Nat, a, (n: Nat) => (q: Eq(Nat, a, n)) => P(n), h, b, e);

// Equality transports values in any dependent family over any type.
def eqTransportData: (A: Type(0)) => (P: (x: A) => Type(0)) => (x: A) => (y: A) => (e: Eq(A, x, y)) => (value: P(x)) => P(y) = (A: Type(0)) => (P: (x: A) => Type(0)) => (x: A) => (y: A) => (e: Eq(A, x, y)) => (value: P(x)) => eqRec(A, x, (target: A) => (_: Eq(A, x, target)) => P(target), value, y, e);

// A dependent function preserves equality after transporting its result.
def eqDependentCongruence: (A: Type(0)) => (P: (x: A) => Type(0)) => (f: (x: A) => P(x)) => (x: A) => (y: A) => (e: Eq(A, x, y)) => Eq(P(y), eqTransportData(A, P, x, y, e, f(x)), f(y)) = (A: Type(0)) => (P: (x: A) => Type(0)) => (f: (x: A) => P(x)) => (x: A) => (y: A) => (e: Eq(A, x, y)) => eqRec(A, x, (target: A) => (path: Eq(A, x, target)) => Eq(P(target), eqTransportData(A, P, x, target, path, f(x)), f(target)), refl(P(x), f(x)), y, e);

// A proposition with a closed proof, and the usual logical connectives.
def True: Prop = Eq(Nat, zero, zero);
def true: True = refl(Nat, zero);
def And: (P: Prop) => (Q: Prop) => Prop = (P: Prop) => (Q: Prop) => Sigma((h: P) => Q);
def Or: (P: Prop) => (Q: Prop) => Prop = (P: Prop) => (Q: Prop) => Sum(P, Q);
def Not: (P: Prop) => Prop = (P: Prop) => pi((h: P) => Empty);

// Addition recurses on its second input, matching examples/nat.mk.
def add: (a: Nat) => (b: Nat) => Nat = (a: Nat) => (b: Nat) => natRec((_: Nat) => Nat, a, (p: Nat) => (r: Nat) => succ(r), b);
def mul: (a: Nat) => (b: Nat) => Nat = (a: Nat) => (b: Nat) => natRec((_: Nat) => Nat, zero, (p: Nat) => (r: Nat) => add(r, a), b);
def pred: (n: Nat) => Nat = (n: Nat) => natRec((_: Nat) => Nat, zero, (p: Nat) => (r: Nat) => p, n);
def succCong: (a: Nat) => (b: Nat) => (e: Eq(Nat, a, b)) => Eq(Nat, succ(a), succ(b)) = (a: Nat) => (b: Nat) => (e: Eq(Nat, a, b)) => congr(Nat, Nat, (n: Nat) => succ(n), a, b, e);
def succInjective: (a: Nat) => (b: Nat) => (e: Eq(Nat, succ(a), succ(b))) => Eq(Nat, a, b) = (a: Nat) => (b: Nat) => (e: Eq(Nat, succ(a), succ(b))) => congr(Nat, Nat, pred, succ(a), succ(b), e);

def NatEqualityCode: (left: Nat) => (right: Nat) => Type(0) = (left: Nat) => natRec((_: Nat) => pi((right: Nat) => Type(0)), (right: Nat) => natRec((_: Nat) => Type(0), Unit, (_: Nat) => (_: Type(0)) => Sigma((_: Unit) => Empty), right), (previous: Nat) => (smaller: (right: Nat) => Type(0)) => (right: Nat) => natRec((_: Nat) => Type(0), Sigma((_: Unit) => Empty), (index: Nat) => (_: Type(0)) => smaller(index), right), left);

def unitEqualsStar: (value: Unit) => Eq(Unit, value, star) = (value: Unit) => unitRec((_: Unit) => Eq(Unit, _, star), refl(Unit, star), value);

def unitValuesEqual: (left: Unit) => (right: Unit) => Eq(Unit, left, right) = (left: Unit) => (right: Unit) => eqTrans(Unit, left, star, right, unitEqualsStar(left), eqSymm(Unit, right, star, unitEqualsStar(right)));

// Each equality-code type has at most one inhabitant.
def natEqualityCodeUnique: (left: Nat) => (right: Nat) => (first: NatEqualityCode(left, right)) => (second: NatEqualityCode(left, right)) => Eq(NatEqualityCode(left, right), first, second) = (left: Nat) => natRec((n: Nat) => pi((right: Nat) => (first: NatEqualityCode(n, right)) => (second: NatEqualityCode(n, right)) => Eq(NatEqualityCode(n, right), first, second)), (right: Nat) => natRec((m: Nat) => pi((first: NatEqualityCode(zero, m)) => (second: NatEqualityCode(zero, m)) => Eq(NatEqualityCode(zero, m), first, second)), (first: Unit) => (second: Unit) => unitValuesEqual(first, second), (m: Nat) => (_: (first: NatEqualityCode(zero, m)) => (second: NatEqualityCode(zero, m)) => Eq(NatEqualityCode(zero, m), first, second)) => (first: Sigma((_: Unit) => Empty)) => emptyRec(pi((second: NatEqualityCode(zero, succ(m))) => Eq(NatEqualityCode(zero, succ(m)), first, second)), snd(first)), right), (n: Nat) => (smaller: (right: Nat) => (first: NatEqualityCode(n, right)) => (second: NatEqualityCode(n, right)) => Eq(NatEqualityCode(n, right), first, second)) => (right: Nat) => natRec((m: Nat) => pi((first: NatEqualityCode(succ(n), m)) => (second: NatEqualityCode(succ(n), m)) => Eq(NatEqualityCode(succ(n), m), first, second)), (first: Sigma((_: Unit) => Empty)) => emptyRec(pi((second: NatEqualityCode(succ(n), zero)) => Eq(NatEqualityCode(succ(n), zero), first, second)), snd(first)), (m: Nat) => (_: (first: NatEqualityCode(succ(n), m)) => (second: NatEqualityCode(succ(n), m)) => Eq(NatEqualityCode(succ(n), m), first, second)) => (first: NatEqualityCode(n, m)) => (second: NatEqualityCode(n, m)) => smaller(m, first, second), right), left);

def natEqualityCodeRefl: (value: Nat) => NatEqualityCode(value, value) = (value: Nat) => natRec((n: Nat) => NatEqualityCode(n, n), star, (n: Nat) => (previous: NatEqualityCode(n, n)) => previous, value);

// Encode equality by eliminating its path into the recursively defined code.
def natEqualityEncode: (left: Nat) => (right: Nat) => (path: Eq(Nat, left, right)) => NatEqualityCode(left, right) = (left: Nat) => (right: Nat) => (path: Eq(Nat, left, right)) => eqRec(Nat, left, (target: Nat) => (_: Eq(Nat, left, target)) => NatEqualityCode(left, target), natEqualityCodeRefl(left), right, path);

// Decode a code recursively to a natural-number equality.
def natEqualityDecode: (left: Nat) => (right: Nat) => (code: NatEqualityCode(left, right)) => Eq(Nat, left, right) = (left: Nat) => natRec((n: Nat) => pi((right: Nat) => (code: NatEqualityCode(n, right)) => Eq(Nat, n, right)), (right: Nat) => natRec((m: Nat) => pi((code: NatEqualityCode(zero, m)) => Eq(Nat, zero, m)), (code: Unit) => unitRec((_: Unit) => Eq(Nat, zero, zero), refl(Nat, zero), code), (m: Nat) => (_: (code: NatEqualityCode(zero, m)) => Eq(Nat, zero, m)) => (code: Sigma((_: Unit) => Empty)) => emptyRec(Eq(Nat, zero, succ(m)), snd(code)), right), (n: Nat) => (smaller: (right: Nat) => (code: NatEqualityCode(n, right)) => Eq(Nat, n, right)) => (right: Nat) => natRec((m: Nat) => pi((code: NatEqualityCode(succ(n), m)) => Eq(Nat, succ(n), m)), (code: Sigma((_: Unit) => Empty)) => emptyRec(Eq(Nat, succ(n), zero), snd(code)), (m: Nat) => (_: (code: NatEqualityCode(succ(n), m)) => Eq(Nat, succ(n), m)) => (code: NatEqualityCode(n, m)) => succCong(n, m, smaller(m, code)), right), left);

def natEqualityDecodeCodeRefl: (value: Nat) => Eq(Eq(Nat, value, value), natEqualityDecode(value, value, natEqualityCodeRefl(value)), refl(Nat, value)) = (value: Nat) => natRec((n: Nat) => Eq(Eq(Nat, n, n), natEqualityDecode(n, n, natEqualityCodeRefl(n)), refl(Nat, n)), refl(Eq(Nat, zero, zero), refl(Nat, zero)), (n: Nat) => (previous: Eq(Eq(Nat, n, n), natEqualityDecode(n, n, natEqualityCodeRefl(n)), refl(Nat, n))) => propCongr(Eq(Nat, n, n), Eq(Nat, succ(n), succ(n)), (path: Eq(Nat, n, n)) => succCong(n, n, path), natEqualityDecode(n, n, natEqualityCodeRefl(n)), refl(Nat, n), previous), value);

def natEqualityDecodeEncode: (left: Nat) => (right: Nat) => (path: Eq(Nat, left, right)) => Eq(Eq(Nat, left, right), natEqualityDecode(left, right, natEqualityEncode(left, right, path)), path) = (left: Nat) => (right: Nat) => (path: Eq(Nat, left, right)) => eqRec(Nat, left, (target: Nat) => (step: Eq(Nat, left, target)) => Eq(Eq(Nat, left, target), natEqualityDecode(left, target, natEqualityEncode(left, target, step)), step), natEqualityDecodeCodeRefl(left), right, path);

// Natural-number equality proofs are unique, derived by encoding and decoding.
def natEqualityProofsUnique: (left: Nat) => (right: Nat) => (first: Eq(Nat, left, right)) => (second: Eq(Nat, left, right)) => Eq(Eq(Nat, left, right), first, second) = (left: Nat) => (right: Nat) => (first: Eq(Nat, left, right)) => (second: Eq(Nat, left, right)) => propEqTrans(Eq(Nat, left, right), first, natEqualityDecode(left, right, natEqualityEncode(left, right, first)), second, propEqSymm(Eq(Nat, left, right), natEqualityDecode(left, right, natEqualityEncode(left, right, first)), first, natEqualityDecodeEncode(left, right, first)), propEqTrans(Eq(Nat, left, right), natEqualityDecode(left, right, natEqualityEncode(left, right, first)), natEqualityDecode(left, right, natEqualityEncode(left, right, second)), second, eqRec(NatEqualityCode(left, right), natEqualityEncode(left, right, first), (code: NatEqualityCode(left, right)) => (_: Eq(NatEqualityCode(left, right), natEqualityEncode(left, right, first), code)) => Eq(Eq(Nat, left, right), natEqualityDecode(left, right, natEqualityEncode(left, right, first)), natEqualityDecode(left, right, code)), refl(Eq(Nat, left, right), natEqualityDecode(left, right, natEqualityEncode(left, right, first))), natEqualityEncode(left, right, second), natEqualityCodeUnique(left, right, natEqualityEncode(left, right, first), natEqualityEncode(left, right, second))), natEqualityDecodeEncode(left, right, second)));

// A dependent family separates zero from every successor.
def zeroFamily: (n: Nat) => Prop = (n: Nat) => natRec((_: Nat) => Prop, True, (p: Nat) => (r: Prop) => Empty, n);
def zeroNotSucc: (n: Nat) => Not(Eq(Nat, zero, succ(n))) = (n: Nat) => (e: Eq(Nat, zero, succ(n))) => transport(zeroFamily, zero, succ(n), e, true);
def succNotZero: (n: Nat) => Not(Eq(Nat, succ(n), zero)) = (n: Nat) => (e: Eq(Nat, succ(n), zero)) => zeroNotSucc(n, eqSymm(Nat, succ(n), zero, e));

check(refl(Nat, mul(6, 7))): Eq(Nat, mul(6, 7), 42);

// ===== 02-semiring.mk =====
// Generated by scripts/generate_arithmetic.py; checked proof terms, no axioms.
// Algebraic laws for addition and multiplication, proved by induction.

// a + 0 = a by computation.
def addZeroRight: (a: Nat) => Eq(Nat, add(a, zero), a) = (a: Nat) => refl(Nat, a);

// 0 + b = b by induction on b.
def addZeroLeft: (b: Nat) => Eq(Nat, add(zero, b), b) = (b: Nat) => natRec((k: Nat) => Eq(Nat, add(zero, k), k), refl(Nat, zero), (p: Nat) => (ih: Eq(Nat, add(zero, p), p)) => succCong(add(zero, p), p, ih), b);

// (a + 1) + b = (a + b) + 1.
def addSuccLeft: (a: Nat) => (b: Nat) => Eq(Nat, add(succ(a), b), succ(add(a, b))) = (a: Nat) => (b: Nat) => natRec((k: Nat) => Eq(Nat, add(succ(a), k), succ(add(a, k))), refl(Nat, succ(a)), (p: Nat) => (ih: Eq(Nat, add(succ(a), p), succ(add(a, p)))) => succCong(add(succ(a), p), succ(add(a, p)), ih), b);

// (a + b) + c = a + (b + c).
def addAssoc: (a: Nat) => (b: Nat) => (c: Nat) => Eq(Nat, add(add(a, b), c), add(a, add(b, c))) = (a: Nat) => (b: Nat) => (c: Nat) => natRec((k: Nat) => Eq(Nat, add(add(a, b), k), add(a, add(b, k))), refl(Nat, add(a, b)), (p: Nat) => (ih: Eq(Nat, add(add(a, b), p), add(a, add(b, p)))) => succCong(add(add(a, b), p), add(a, add(b, p)), ih), c);

// a + b = b + a.
def addComm: (a: Nat) => (b: Nat) => Eq(Nat, add(a, b), add(b, a)) = (a: Nat) => (b: Nat) => natRec((k: Nat) => Eq(Nat, add(a, k), add(k, a)), eqSymm(Nat, add(zero, a), a, addZeroLeft(a)), (p: Nat) => (ih: Eq(Nat, add(a, p), add(p, a))) => eqTrans(Nat, succ(add(a, p)), succ(add(p, a)), add(succ(p), a), succCong(add(a, p), add(p, a), ih), eqSymm(Nat, add(succ(p), a), succ(add(p, a)), addSuccLeft(p, a))), b);

// A successor in the right addend also increments the sum.
def addSuccRight: (a: Nat) => (b: Nat) => Eq(Nat, add(a, succ(b)), succ(add(a, b))) = (a: Nat) => (b: Nat) => eqTrans(Nat, add(a, succ(b)), succ(add(b, a)), succ(add(a, b)), eqTrans(Nat, add(a, succ(b)), add(succ(b), a), succ(add(b, a)), addComm(a, succ(b)), addSuccLeft(b, a)), succCong(add(b, a), add(a, b), addComm(b, a)));

// Equality can be added to on the right.
def addCongLeft: (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, a, b)) => Eq(Nat, add(a, c), add(b, c)) = (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, a, b)) => congr(Nat, Nat, (v: Nat) => add(v, c), a, b, e);

// Equality can be added to on the left.
def addCongRight: (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, a, b)) => Eq(Nat, add(c, a), add(c, b)) = (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, a, b)) => congr(Nat, Nat, (v: Nat) => add(c, v), a, b, e);

// (a + b) + c = (a + c) + b.
def addSwap: (a: Nat) => (b: Nat) => (c: Nat) => Eq(Nat, add(add(a, b), c), add(add(a, c), b)) = (a: Nat) => (b: Nat) => (c: Nat) => eqTrans(Nat, add(add(a, b), c), add(a, add(b, c)), add(add(a, c), b), addAssoc(a, b, c), eqTrans(Nat, add(a, add(b, c)), add(a, add(c, b)), add(add(a, c), b), addCongRight(add(b, c), add(c, b), a, addComm(b, c)), eqSymm(Nat, add(add(a, c), b), add(a, add(c, b)), addAssoc(a, c, b))));

// a * 0 = 0 by computation.
def mulZeroRight: (a: Nat) => Eq(Nat, mul(a, zero), zero) = (a: Nat) => refl(Nat, zero);

// 0 * b = 0 by induction.
def mulZeroLeft: (b: Nat) => Eq(Nat, mul(zero, b), zero) = (b: Nat) => natRec((k: Nat) => Eq(Nat, mul(zero, k), zero), refl(Nat, zero), (p: Nat) => (ih: Eq(Nat, mul(zero, p), zero)) => ih, b);

// a * 1 = a.
def mulOneRight: (a: Nat) => Eq(Nat, mul(a, 1), a) = (a: Nat) => addZeroLeft(a);

// 1 * b = b.
def mulOneLeft: (b: Nat) => Eq(Nat, mul(1, b), b) = (b: Nat) => natRec((k: Nat) => Eq(Nat, mul(1, k), k), refl(Nat, zero), (p: Nat) => (ih: Eq(Nat, mul(1, p), p)) => succCong(mul(1, p), p, ih), b);

// (a + 1) * b = a*b + b.
def mulSuccLeft: (a: Nat) => (b: Nat) => Eq(Nat, mul(succ(a), b), add(mul(a, b), b)) = (a: Nat) => (b: Nat) => natRec((k: Nat) => Eq(Nat, mul(succ(a), k), add(mul(a, k), k)), refl(Nat, zero), (p: Nat) => (ih: Eq(Nat, mul(succ(a), p), add(mul(a, p), p))) => eqTrans(Nat, add(mul(succ(a), p), succ(a)), add(add(mul(a, p), p), succ(a)), add(add(mul(a, p), a), succ(p)), addCongLeft(mul(succ(a), p), add(mul(a, p), p), succ(a), ih), succCong(add(add(mul(a, p), p), a), add(add(mul(a, p), a), p), addSwap(mul(a, p), p, a))), b);

// a * b = b * a.
def mulComm: (a: Nat) => (b: Nat) => Eq(Nat, mul(a, b), mul(b, a)) = (a: Nat) => (b: Nat) => natRec((k: Nat) => Eq(Nat, mul(a, k), mul(k, a)), eqSymm(Nat, mul(zero, a), zero, mulZeroLeft(a)), (p: Nat) => (ih: Eq(Nat, mul(a, p), mul(p, a))) => eqTrans(Nat, add(mul(a, p), a), add(mul(p, a), a), mul(succ(p), a), addCongLeft(mul(a, p), mul(p, a), a, ih), eqSymm(Nat, mul(succ(p), a), add(mul(p, a), a), mulSuccLeft(p, a))), b);

// Multiply an equality on the right.
def mulCongLeft: (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, a, b)) => Eq(Nat, mul(a, c), mul(b, c)) = (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, a, b)) => congr(Nat, Nat, (v: Nat) => mul(v, c), a, b, e);

// Multiply an equality on the left.
def mulCongRight: (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, a, b)) => Eq(Nat, mul(c, a), mul(c, b)) = (a: Nat) => (b: Nat) => (c: Nat) => (e: Eq(Nat, a, b)) => congr(Nat, Nat, (v: Nat) => mul(c, v), a, b, e);

// a * (b + c) = a*b + a*c.
def mulAddRight: (a: Nat) => (b: Nat) => (c: Nat) => Eq(Nat, mul(a, add(b, c)), add(mul(a, b), mul(a, c))) = (a: Nat) => (b: Nat) => (c: Nat) => natRec((k: Nat) => Eq(Nat, mul(a, add(b, k)), add(mul(a, b), mul(a, k))), refl(Nat, mul(a, b)), (p: Nat) => (ih: Eq(Nat, mul(a, add(b, p)), add(mul(a, b), mul(a, p)))) => eqTrans(Nat, add(mul(a, add(b, p)), a), add(add(mul(a, b), mul(a, p)), a), add(mul(a, b), add(mul(a, p), a)), addCongLeft(mul(a, add(b, p)), add(mul(a, b), mul(a, p)), a, ih), addAssoc(mul(a, b), mul(a, p), a)), c);

// (a + b) * c = a*c + b*c.
def mulAddLeft: (a: Nat) => (b: Nat) => (c: Nat) => Eq(Nat, mul(add(a, b), c), add(mul(a, c), mul(b, c))) = (a: Nat) => (b: Nat) => (c: Nat) => eqTrans(Nat, mul(add(a, b), c), mul(c, add(a, b)), add(mul(a, c), mul(b, c)), mulComm(add(a, b), c), eqTrans(Nat, mul(c, add(a, b)), add(mul(c, a), mul(c, b)), add(mul(a, c), mul(b, c)), mulAddRight(c, a, b), eqTrans(Nat, add(mul(c, a), mul(c, b)), add(mul(a, c), mul(c, b)), add(mul(a, c), mul(b, c)), addCongLeft(mul(c, a), mul(a, c), mul(c, b), mulComm(c, a)), addCongRight(mul(c, b), mul(b, c), mul(a, c), mulComm(c, b)))));

// (a * b) * c = a * (b * c).
def mulAssoc: (a: Nat) => (b: Nat) => (c: Nat) => Eq(Nat, mul(mul(a, b), c), mul(a, mul(b, c))) = (a: Nat) => (b: Nat) => (c: Nat) => natRec((k: Nat) => Eq(Nat, mul(mul(a, b), k), mul(a, mul(b, k))), refl(Nat, zero), (p: Nat) => (ih: Eq(Nat, mul(mul(a, b), p), mul(a, mul(b, p)))) => eqTrans(Nat, mul(mul(a, b), succ(p)), add(mul(a, mul(b, p)), mul(a, b)), mul(a, add(mul(b, p), b)), addCongLeft(mul(mul(a, b), p), mul(a, mul(b, p)), mul(a, b), ih), eqSymm(Nat, mul(a, add(mul(b, p), b)), add(mul(a, mul(b, p)), mul(a, b)), mulAddRight(a, mul(b, p), b))), c);


// ===== 03-order.mk =====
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


// ===== 04-induction.mk =====
// Strong induction and decidable comparisons, derived from natRec.

// a <= b+1 implies a <= b or a = b+1, by inspecting the difference.
def leSuccCases: (a: Nat) => (b: Nat) => (h: Le(a, succ(b))) => Sum(Le(a, b), Eq(Nat, a, succ(b))) = (a: Nat) => (b: Nat) => (h: Le(a, succ(b))) => sumRec((_case: Sum(Eq(Nat, fst(h), zero), Sigma((w: Nat) => Eq(Nat, fst(h), succ(w))))) => Sum(Le(a, b), Eq(Nat, a, succ(b))), (d0: Eq(Nat, fst(h), zero)) => inr(Sum(Le(a, b), Eq(Nat, a, succ(b))), eqTrans(Nat, a, add(a, fst(h)), succ(b), eqSymm(Nat, add(a, fst(h)), a, addCongRight(fst(h), zero, a, d0)), snd(h))), (ds: Sigma((w: Nat) => Eq(Nat, fst(h), succ(w)))) => inl(Sum(Le(a, b), Eq(Nat, a, succ(b))), pair(Le(a, b), fst(ds), succInjective(add(a, fst(ds)), b, eqTrans(Nat, succ(add(a, fst(ds))), add(a, fst(h)), succ(b), eqSymm(Nat, add(a, fst(h)), succ(add(a, fst(ds))), addCongRight(fst(h), succ(fst(ds)), a, snd(ds))), snd(h))))), natCases(fst(h)));

// Strong induction: assume P at every smaller number, then establish P at n.
def strongInduction: (P: (n: Nat) => Type(0)) => (step: (n: Nat) => (smaller: (j: Nat) => (hj: Lt(j, n)) => P(j)) => P(n)) => (n: Nat) => P(n) = (P: (n: Nat) => Type(0)) => (step: (n: Nat) => (smaller: (j: Nat) => (hj: Lt(j, n)) => P(j)) => P(n)) => (n: Nat) => (natRec((v: Nat) => pi((k: Nat) => (hk: Le(k, v)) => P(k)), (k: Nat) => (hk: Le(k, zero)) => transportData(P, zero, k, eqSymm(Nat, k, zero, leZeroEq(k, hk)), step(zero, (j: Nat) => (hj: Lt(j, zero)) => emptyRec(P(j), notSuccLeZero(j, hj)))), (p: Nat) => (ih: (k: Nat) => (hk: Le(k, p)) => P(k)) => (k: Nat) => (hk: Le(k, succ(p))) => sumRec((_case: Sum(Le(k, p), Eq(Nat, k, succ(p)))) => P(k), (kp: Le(k, p)) => ih(k, kp), (ks: Eq(Nat, k, succ(p))) => transportData(P, succ(p), k, eqSymm(Nat, k, succ(p), ks), step(succ(p), (j: Nat) => (hj: Lt(j, succ(p))) => ih(j, lePred(j, p, hj)))), leSuccCases(k, p, hk)), n), n, leRefl(n));

// Decidable total order: a <= b or b < a.
def leOrGt: (a: Nat) => (b: Nat) => Sum(Le(a, b), Lt(b, a)) = (a: Nat) => natRec((v: Nat) => pi((b: Nat) => Sum(Le(v, b), Lt(b, v))), (b: Nat) => inl(Sum(Le(zero, b), Lt(b, zero)), zeroLe(b)), (p: Nat) => (ih: (b: Nat) => Sum(Le(p, b), Lt(b, p))) => (b: Nat) => natRec((w: Nat) => Sum(Le(succ(p), w), Lt(w, succ(p))), inr(Sum(Le(succ(p), zero), Lt(zero, succ(p))), leSucc(zero, p, zeroLe(p))), (q: Nat) => (unused: Sum(Le(succ(p), q), Lt(q, succ(p)))) => sumRec((_case: Sum(Le(p, q), Lt(q, p))) => Sum(Le(succ(p), succ(q)), Lt(succ(q), succ(p))), (pq: Le(p, q)) => inl(Sum(Le(succ(p), succ(q)), Lt(succ(q), succ(p))), leSucc(p, q, pq)), (qp: Lt(q, p)) => inr(Sum(Le(succ(p), succ(q)), Lt(succ(q), succ(p))), leSucc(succ(q), p, qp)), ih(q)), b), a);

// Every two natural numbers are provably equal or provably unequal.
def eqDec: (a: Nat) => (b: Nat) => Sum(Eq(Nat, a, b), pi((_proof: Eq(Nat, a, b)) => Empty)) = (a: Nat) => natRec((v: Nat) => pi((b: Nat) => Sum(Eq(Nat, v, b), pi((_proof: Eq(Nat, v, b)) => Empty))), (b: Nat) => natRec((w: Nat) => Sum(Eq(Nat, zero, w), pi((_proof: Eq(Nat, zero, w)) => Empty)), inl(Sum(Eq(Nat, zero, zero), pi((_proof: Eq(Nat, zero, zero)) => Empty)), refl(Nat, zero)), (q: Nat) => (unused: Sum(Eq(Nat, zero, q), pi((_proof: Eq(Nat, zero, q)) => Empty))) => inr(Sum(Eq(Nat, zero, succ(q)), pi((_proof: Eq(Nat, zero, succ(q))) => Empty)), zeroNotSucc(q)), b), (p: Nat) => (ih: (b: Nat) => Sum(Eq(Nat, p, b), pi((_proof: Eq(Nat, p, b)) => Empty))) => (b: Nat) => natRec((w: Nat) => Sum(Eq(Nat, succ(p), w), pi((_proof: Eq(Nat, succ(p), w)) => Empty)), inr(Sum(Eq(Nat, succ(p), zero), pi((_proof: Eq(Nat, succ(p), zero)) => Empty)), succNotZero(p)), (q: Nat) => (unused: Sum(Eq(Nat, succ(p), q), pi((_proof: Eq(Nat, succ(p), q)) => Empty))) => sumRec((_case: Sum(Eq(Nat, p, q), pi((_proof: Eq(Nat, p, q)) => Empty))) => Sum(Eq(Nat, succ(p), succ(q)), pi((_proof: Eq(Nat, succ(p), succ(q))) => Empty)), (pq: Eq(Nat, p, q)) => inl(Sum(Eq(Nat, succ(p), succ(q)), pi((_proof: Eq(Nat, succ(p), succ(q))) => Empty)), succCong(p, q, pq)), (pq: (_proof: Eq(Nat, p, q)) => Empty) => inr(Sum(Eq(Nat, succ(p), succ(q)), pi((_proof: Eq(Nat, succ(p), succ(q))) => Empty)), (e: Eq(Nat, succ(p), succ(q))) => pq(succInjective(p, q, e))), ih(q)), b), a);

// A strict step cannot point back below a non-strict bound.
def leLtFalse: (a: Nat) => (b: Nat) => (ab: Le(a, b)) => (ba: Lt(b, a)) => Empty = (a: Nat) => (b: Nat) => (ab: Le(a, b)) => (ba: Lt(b, a)) => ltIrrefl(a, leTrans(succ(a), succ(b), a, leSucc(a, b, ab), ba));


// ===== 05-ring-checks.mk =====
// Exercises the Rust/C# bounded ring certificate elaborator.
def ringExample0: (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => Eq(Nat, add(a, succ(b)), succ(add(b, a))) = intro(intro(intro(intro(ring))));

// Exercises the Rust/C# bounded ring certificate elaborator.
def ringExample1: (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => Eq(Nat, mul(add(a, b), add(c, d)), add(add(mul(a, c), mul(a, d)), add(mul(b, c), mul(b, d)))) = intro(intro(intro(intro(ring))));

// Exercises the Rust/C# bounded ring certificate elaborator.
def ringExample2: (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => Eq(Nat, mul(2, a), add(a, a)) = intro(intro(intro(intro(ring))));


// ===== 06-order-algebra.mk =====
// Order under addition and multiplication. No axioms.

// a <= a+b.
def leAddRight: (a: Nat) => (b: Nat) => Le(a, add(a, b)) = (a: Nat) => (b: Nat) => pair(Le(a, add(a, b)), b, refl(Nat, add(a, b)));

// b <= a+b.
def leAddLeft: (a: Nat) => (b: Nat) => Le(b, add(a, b)) = (a: Nat) => (b: Nat) => pair(Le(b, add(a, b)), a, addComm(b, a));

// Strict order implies non-strict order, using the checked ring tactic
// for the additive witness rearrangement.
def ltToLe: (a: Nat) => (b: Nat) => (h: Lt(a, b)) => Le(a, b) = intro(intro(intro(change(Prop.Exists((k: Nat) => Eq(Nat, add(a, k), b)), exists(succ(fst(h)), trans(add(succ(a), fst(h)), ring, snd(h)))))));

// a < a+1.
def ltSuccSelf: (a: Nat) => Lt(a, succ(a)) = (a: Nat) => leRefl(succ(a));

// Compose a strict and a non-strict comparison.
def ltLeTrans: (a: Nat) => (b: Nat) => (c: Nat) => (ab: Lt(a, b)) => (bc: Le(b, c)) => Lt(a, c) = (a: Nat) => (b: Nat) => (c: Nat) => (ab: Lt(a, b)) => (bc: Le(b, c)) => leTrans(succ(a), b, c, ab, bc);

// Compose a non-strict and a strict comparison.
def leLtTrans: (a: Nat) => (b: Nat) => (c: Nat) => (ab: Le(a, b)) => (bc: Lt(b, c)) => Lt(a, c) = (a: Nat) => (b: Nat) => (c: Nat) => (ab: Le(a, b)) => (bc: Lt(b, c)) => leTrans(succ(a), succ(b), c, leSucc(a, b, ab), bc);

// a<b and b<=a are incompatible.
def notLtLe: (a: Nat) => (b: Nat) => (ab: Lt(a, b)) => (ba: Le(b, a)) => Empty = (a: Nat) => (b: Nat) => (ab: Lt(a, b)) => (ba: Le(b, a)) => ltIrrefl(a, ltLeTrans(a, b, a, ab, ba));

// Adding c preserves order.
def addLeMono: (a: Nat) => (b: Nat) => (c: Nat) => (h: Le(a, b)) => Le(add(c, a), add(c, b)) = (a: Nat) => (b: Nat) => (c: Nat) => (h: Le(a, b)) => pair(Le(add(c, a), add(c, b)), fst(h), eqTrans(Nat, add(add(c, a), fst(h)), add(c, add(a, fst(h))), add(c, b), addAssoc(c, a, fst(h)), addCongRight(add(a, fst(h)), b, c, snd(h))));

// Cancel a common addend in an order comparison.
def addLeCancel: (a: Nat) => (b: Nat) => (c: Nat) => (h: Le(add(c, a), add(c, b))) => Le(a, b) = (a: Nat) => (b: Nat) => (c: Nat) => (h: Le(add(c, a), add(c, b))) => pair(Le(a, b), fst(h), addCancelLeft(c, add(a, fst(h)), b, eqTrans(Nat, add(c, add(a, fst(h))), add(add(c, a), fst(h)), add(c, b), eqSymm(Nat, add(add(c, a), fst(h)), add(c, add(a, fst(h))), addAssoc(c, a, fst(h))), snd(h))));

// Adding a positive number strictly increases a number.
def ltAddPositive: (a: Nat) => (b: Nat) => (positive: Le(1, b)) => Lt(a, add(a, b)) = intro(intro(intro(change(Prop.Exists((k: Nat) => Eq(Nat, add(succ(a), k), add(a, b))), exists(fst(positive), trans(add(a, add(1, fst(positive))), ring, addCongRight(add(1, fst(positive)), b, a, snd(positive))))))));

// Multiplication preserves non-strict order.
def mulLeMono: (a: Nat) => (b: Nat) => (c: Nat) => (h: Le(a, b)) => Le(mul(c, a), mul(c, b)) = (a: Nat) => (b: Nat) => (c: Nat) => (h: Le(a, b)) => pair(Le(mul(c, a), mul(c, b)), mul(c, fst(h)), eqTrans(Nat, add(mul(c, a), mul(c, fst(h))), mul(c, add(a, fst(h))), mul(c, b), eqSymm(Nat, mul(c, add(a, fst(h))), add(mul(c, a), mul(c, fst(h))), mulAddRight(c, a, fst(h))), mulCongRight(add(a, fst(h)), b, c, snd(h))));

// A positive multiplier gives a<=a*b, with ring normalizing
// the witness equality before the checked congruence step.
def leMulPositive: (a: Nat) => (b: Nat) => (positive: Le(1, b)) => Le(a, mul(a, b)) = intro(intro(intro(change(Prop.Exists((k: Nat) => Eq(Nat, add(a, k), mul(a, b))), exists(mul(a, fst(positive)), trans(mul(a, add(1, fst(positive))), ring, mulCongRight(add(1, fst(positive)), b, a, snd(positive))))))));

// A positive multiplier preserves strict order. Ring checks both
// polynomial rearrangements; congruence transports the supplied witnesses.
def mulLtMono: (a: Nat) => (b: Nat) => (c: Nat) => (positive: Le(1, c)) => (ab: Lt(a, b)) => Lt(mul(c, a), mul(c, b)) = intro(intro(intro(intro(intro(change(Prop.Exists((k: Nat) => Eq(Nat, add(succ(mul(c, a)), k), mul(c, b))), exists(add(fst(positive), mul(c, fst(ab))), trans(add(mul(c, a), add(add(1, fst(positive)), mul(c, fst(ab)))), ring, trans(add(mul(c, a), add(c, mul(c, fst(ab)))), congr(Nat, Nat, (v: Nat) => add(mul(c, a), add(v, mul(c, fst(ab)))), add(1, fst(positive)), c, snd(positive)), trans(mul(c, add(succ(a), fst(ab))), ring, mulCongRight(add(succ(a), fst(ab)), b, c, snd(ab))))))))))));

// Cancel a positive multiplier in a non-strict order comparison.
def mulLeCancel: (a: Nat) => (b: Nat) => (c: Nat) => (positive: Le(1, c)) => (h: Le(mul(c, a), mul(c, b))) => Le(a, b) = (a: Nat) => (b: Nat) => (c: Nat) => (positive: Le(1, c)) => (h: Le(mul(c, a), mul(c, b))) => sumRec((_case: Sum(Le(a, b), Lt(b, a))) => Le(a, b), (ab: Le(a, b)) => ab, (ba: Lt(b, a)) => emptyRec(Le(a, b), notLtLe(mul(c, b), mul(c, a), mulLtMono(b, a, c, positive, ba), h)), leOrGt(a, b));

// Cancel a positive multiplier in an equality.
def mulCancel: (a: Nat) => (b: Nat) => (c: Nat) => (positive: Le(1, c)) => (e: Eq(Nat, mul(c, a), mul(c, b))) => Eq(Nat, a, b) = (a: Nat) => (b: Nat) => (c: Nat) => (positive: Le(1, c)) => (e: Eq(Nat, mul(c, a), mul(c, b))) => leAntisymm(a, b, mulLeCancel(a, b, c, positive, transportData((v: Nat) => Le(mul(c, a), v), mul(c, a), mul(c, b), e, leRefl(mul(c, a)))), mulLeCancel(b, a, c, positive, transportData((v: Nat) => Le(mul(c, b), v), mul(c, b), mul(c, a), eqSymm(Nat, mul(c, a), mul(c, b), e), leRefl(mul(c, b)))));


// ===== 07-division.mk =====
// Division with a bounded remainder and divisibility witnesses. No axioms.

def Divides: (d: Nat) => (n: Nat) => Type(0) = (d: Nat) => (n: Nat) => Sigma((q: Nat) => Eq(Nat, mul(d, q), n));
def DivMod: (d: Nat) => (n: Nat) => Type(0) = (d: Nat) => (n: Nat) => Sigma((q: Nat) => Sigma((r: Nat) => Sigma((_proof: Eq(Nat, add(mul(d, q), r), n)) => Lt(r, d))));

// The successor step's polynomial rearrangement is checked by the shared ring tactic.
def divisionSuccessorArithmetic: (d: Nat) => (q: Nat) => (r: Nat) => Eq(Nat, add(mul(d, succ(q)), r), add(d, add(mul(d, q), r))) = intro(intro(intro(ring())));

// For d>0, construct q,r with n=d*q+r and 0<=r<d.
def division: (d: Nat) => (positive: Le(1, d)) => (n: Nat) => DivMod(d, n) = (d: Nat) => (positive: Le(1, d)) => (n: Nat) => strongInduction((v: Nat) => DivMod(d, v), (n: Nat) => (rec: (k: Nat) => (smaller: Lt(k, n)) => DivMod(d, k)) => sumRec((_case: Sum(Le(d, n), Lt(n, d))) => DivMod(d, n), (dn: Le(d, n)) => let k: Nat = fst(dn); let previous: DivMod(d, k) = rec(k, transportData((v: Nat) => Lt(k, v), add(k, d), n, eqTrans(Nat, add(k, d), add(d, k), n, addComm(k, d), snd(dn)), ltAddPositive(k, d, positive))); pair(DivMod(d, n), succ(fst(previous)), pair(Sigma((r: Nat) => Sigma((_proof: Eq(Nat, add(mul(d, succ(fst(previous))), r), n)) => Lt(r, d))), fst(snd(previous)), pair(Sigma((_proof: Eq(Nat, add(mul(d, succ(fst(previous))), fst(snd(previous))), n)) => Lt(fst(snd(previous)), d)), eqTrans(Nat, add(mul(d, succ(fst(previous))), fst(snd(previous))), add(d, add(mul(d, fst(previous)), fst(snd(previous)))), n, divisionSuccessorArithmetic(d, fst(previous), fst(snd(previous))), eqTrans(Nat, add(d, add(mul(d, fst(previous)), fst(snd(previous)))), add(d, k), n, addCongRight(add(mul(d, fst(previous)), fst(snd(previous))), k, d, fst(snd(snd(previous)))), snd(dn))), snd(snd(snd(previous)))))), (nd: Lt(n, d)) => pair(DivMod(d, n), zero, pair(Sigma((r: Nat) => Sigma((_proof: Eq(Nat, add(mul(d, zero), r), n)) => Lt(r, d))), n, pair(Sigma((_proof: Eq(Nat, add(mul(d, zero), n), n)) => Lt(n, d)), addZeroLeft(n), nd))), leOrGt(d, n)), n);

// Every number divides itself.
def dividesRefl: (a: Nat) => Divides(a, a) = (a: Nat) => pair(Divides(a, a), 1, mulOneRight(a));

// One divides every number.
def oneDivides: (a: Nat) => Divides(1, a) = (a: Nat) => pair(Divides(1, a), a, mulOneLeft(a));

// Every number divides zero.
def dividesZero: (a: Nat) => Divides(a, zero) = (a: Nat) => pair(Divides(a, zero), zero, refl(Nat, zero));

// Divisibility is transitive; multiply the witnesses.
def dividesTrans: (a: Nat) => (b: Nat) => (c: Nat) => (ab: Divides(a, b)) => (bc: Divides(b, c)) => Divides(a, c) = (a: Nat) => (b: Nat) => (c: Nat) => (ab: Divides(a, b)) => (bc: Divides(b, c)) => pair(Divides(a, c), mul(fst(ab), fst(bc)), eqTrans(Nat, mul(a, mul(fst(ab), fst(bc))), mul(mul(a, fst(ab)), fst(bc)), c, eqSymm(Nat, mul(mul(a, fst(ab)), fst(bc)), mul(a, mul(fst(ab), fst(bc))), mulAssoc(a, fst(ab), fst(bc))), eqTrans(Nat, mul(mul(a, fst(ab)), fst(bc)), mul(b, fst(bc)), c, mulCongLeft(mul(a, fst(ab)), b, fst(bc), snd(ab)), snd(bc))));

// A common divisor divides the sum.
def dividesAdd: (d: Nat) => (a: Nat) => (b: Nat) => (da: Divides(d, a)) => (db: Divides(d, b)) => Divides(d, add(a, b)) = (d: Nat) => (a: Nat) => (b: Nat) => (da: Divides(d, a)) => (db: Divides(d, b)) => pair(Divides(d, add(a, b)), add(fst(da), fst(db)), eqTrans(Nat, mul(d, add(fst(da), fst(db))), add(mul(d, fst(da)), mul(d, fst(db))), add(a, b), mulAddRight(d, fst(da), fst(db)), eqTrans(Nat, add(mul(d, fst(da)), mul(d, fst(db))), add(a, mul(d, fst(db))), add(a, b), addCongLeft(mul(d, fst(da)), a, mul(d, fst(db)), snd(da)), addCongRight(mul(d, fst(db)), b, a, snd(db)))));

// A divisor of a also divides a*b.
def dividesMul: (d: Nat) => (a: Nat) => (b: Nat) => (da: Divides(d, a)) => Divides(d, mul(a, b)) = (d: Nat) => (a: Nat) => (b: Nat) => (da: Divides(d, a)) => pair(Divides(d, mul(a, b)), mul(fst(da), b), eqTrans(Nat, mul(d, mul(fst(da), b)), mul(mul(d, fst(da)), b), mul(a, b), eqSymm(Nat, mul(mul(d, fst(da)), b), mul(d, mul(fst(da), b)), mulAssoc(d, fst(da), b)), mulCongLeft(mul(d, fst(da)), a, b, snd(da))));

// If positive d divides a and a+b, then d divides b; subtract
// the quotient witnesses and normalize their product equality with ring.
def dividesDifference: (d: Nat) => (positive: Le(1, d)) => (a: Nat) => (b: Nat) => (da: Divides(d, a)) => (ds: Divides(d, add(a, b))) => Divides(d, b) = intro(intro(intro(intro(intro(intro(have(xy: Le(fst(da), fst(ds)), mulLeCancel(fst(da), fst(ds), d, positive, transportData((v: Nat) => Le(mul(d, fst(da)), v), add(a, b), mul(d, fst(ds)), eqSymm(Nat, mul(d, fst(ds)), add(a, b), snd(ds)), transportData((v: Nat) => Le(v, add(a, b)), a, mul(d, fst(da)), eqSymm(Nat, mul(d, fst(da)), a, snd(da)), leAddRight(a, b)))), change(Prop.Exists((q: Nat) => Eq(Nat, mul(d, q), b)), exists(fst(xy), have(e: Eq(Nat, add(a, mul(d, fst(xy))), add(a, b)), trans(add(mul(d, fst(da)), mul(d, fst(xy))), addCongLeft(a, mul(d, fst(da)), mul(d, fst(xy)), eqSymm(Nat, mul(d, fst(da)), a, snd(da))), trans(mul(d, add(fst(da), fst(xy))), ring, trans(mul(d, fst(ds)), mulCongRight(add(fst(da), fst(xy)), fst(ds), d, snd(xy)), snd(ds)))), apply(addCancelLeft, a, mul(d, fst(xy)), b, e)))))))))));

// A positive natural cannot be zero.
def positiveNeZero: (n: Nat) => (positive: Le(1, n)) => (_proof: Eq(Nat, n, zero)) => Empty = (n: Nat) => (positive: Le(1, n)) => (e: Eq(Nat, n, zero)) => notSuccLeZero(zero, transportData((v: Nat) => Le(1, v), n, zero, e, positive));

// A nonzero natural has a predecessor, hence is positive.
def nonzeroPositive: (n: Nat) => (nonzero: (_proof: Eq(Nat, n, zero)) => Empty) => Le(1, n) = (n: Nat) => (nonzero: (_proof: Eq(Nat, n, zero)) => Empty) => sumRec((_case: Sum(Eq(Nat, n, zero), Sigma((w: Nat) => Eq(Nat, n, succ(w))))) => Le(1, n), (n0: Eq(Nat, n, zero)) => emptyRec(Le(1, n), nonzero(n0)), (ns: Sigma((w: Nat) => Eq(Nat, n, succ(w)))) => transportData((v: Nat) => Le(1, v), succ(fst(ns)), n, eqSymm(Nat, n, succ(fst(ns)), snd(ns)), leSucc(zero, fst(ns), zeroLe(fst(ns)))), natCases(n));

// A quotient witnessing division of a positive number is positive.
def dividesQuotientPositive: (d: Nat) => (n: Nat) => (positive: Le(1, n)) => (dn: Divides(d, n)) => Le(1, fst(dn)) = (d: Nat) => (n: Nat) => (positive: Le(1, n)) => (dn: Divides(d, n)) => nonzeroPositive(fst(dn), (q0: Eq(Nat, fst(dn), zero)) => positiveNeZero(n, positive, eqTrans(Nat, n, mul(d, fst(dn)), zero, eqSymm(Nat, mul(d, fst(dn)), n, snd(dn)), mulCongRight(fst(dn), zero, d, q0))));

// A divisor of a positive number is positive.
def divisorPositive: (d: Nat) => (n: Nat) => (positive: Le(1, n)) => (dn: Divides(d, n)) => Le(1, d) = (d: Nat) => (n: Nat) => (positive: Le(1, n)) => (dn: Divides(d, n)) => nonzeroPositive(d, (d0: Eq(Nat, d, zero)) => positiveNeZero(n, positive, eqTrans(Nat, n, mul(d, fst(dn)), zero, eqSymm(Nat, mul(d, fst(dn)), n, snd(dn)), eqTrans(Nat, mul(d, fst(dn)), mul(zero, fst(dn)), zero, mulCongLeft(d, zero, fst(dn), d0), mulZeroLeft(fst(dn))))));

// Every divisor of a positive n is <=n.
def divisorBound: (d: Nat) => (n: Nat) => (positive: Le(1, n)) => (dn: Divides(d, n)) => Le(d, n) = (d: Nat) => (n: Nat) => (positive: Le(1, n)) => (dn: Divides(d, n)) => transportData((v: Nat) => Le(d, v), mul(d, fst(dn)), n, snd(dn), leMulPositive(d, fst(dn), dividesQuotientPositive(d, n, positive, dn)));


// ===== 08-gcd.mk =====
// Euclidean algorithm with a natural-coefficient Bezout certificate.
// No integers, general inductive declarations, or extra axioms are needed.

// g + a*u + b*v = a*x + b*y is a signed Bezout identity encoded
// using four natural coefficients: g = a*(x-u) + b*(y-v).
def Bezout: (a: Nat) => (b: Nat) => (g: Nat) => Type(0) = (a: Nat) => (b: Nat) => (g: Nat) => Sigma((u: Nat) => Sigma((v: Nat) => Sigma((x: Nat) => Sigma((y: Nat) => Eq(Nat, add(g, add(mul(a, u), mul(b, v))), add(mul(a, x), mul(b, y)))))));
def GcdCertificate: (a: Nat) => (b: Nat) => Type(0) = (a: Nat) => (b: Nat) => Sigma((g: Nat) => Sigma((_proof_: Divides(g, a)) => Sigma((_proof: Divides(g, b)) => Bezout(a, b, g))));

// Polynomial rearrangement for the left side of the Euclidean Bezout step.
def gcdBezoutLeftArithmetic: (a: Nat) => (q: Nat) => (r: Nat) => (g: Nat) => (u: Nat) => (v: Nat) => (x: Nat) => Eq(Nat, add(g, add(mul(a, add(v, mul(q, x))), mul(add(mul(a, q), r), u))), add(add(g, add(mul(r, u), mul(a, v))), add(mul(mul(a, q), u), mul(mul(a, q), x)))) = intro(intro(intro(intro(intro(intro(intro(ring())))))));

// Polynomial rearrangement for the right side of the Euclidean Bezout step.
def gcdBezoutRightArithmetic: (a: Nat) => (q: Nat) => (r: Nat) => (u: Nat) => (x: Nat) => (y: Nat) => Eq(Nat, add(add(mul(r, x), mul(a, y)), add(mul(mul(a, q), u), mul(mul(a, q), x))), add(mul(a, add(y, mul(q, u))), mul(add(mul(a, q), r), x))) = intro(intro(intro(intro(intro(intro(ring()))))));

// gcd(0,b)=b with an explicit Bezout certificate.
def gcdZero: (b: Nat) => GcdCertificate(zero, b) = (b: Nat) => pair(GcdCertificate(zero, b), b, pair(Sigma((_proof_: Divides(b, zero)) => Sigma((_proof: Divides(b, b)) => Bezout(zero, b, b))), dividesZero(b), pair(Sigma((_proof: Divides(b, b)) => Bezout(zero, b, b)), dividesRefl(b), pair(Bezout(zero, b, b), zero, pair(Sigma((cv: Nat) => Sigma((cx: Nat) => Sigma((cy: Nat) => Eq(Nat, add(b, add(mul(zero, zero), mul(b, cv))), add(mul(zero, cx), mul(b, cy)))))), zero, pair(Sigma((cx: Nat) => Sigma((cy: Nat) => Eq(Nat, add(b, add(mul(zero, zero), mul(b, zero))), add(mul(zero, cx), mul(b, cy))))), zero, pair(Sigma((cy: Nat) => Eq(Nat, add(b, add(mul(zero, zero), mul(b, zero))), add(mul(zero, zero), mul(b, cy)))), 1, eqTrans(Nat, add(b, add(mul(zero, zero), mul(b, zero))), b, add(mul(zero, zero), mul(b, 1)), eqTrans(Nat, add(b, add(mul(zero, zero), mul(b, zero))), add(b, add(mul(zero, zero), mul(b, zero))), b, addCongLeft(b, b, add(mul(zero, zero), mul(b, zero)), refl(Nat, b)), eqTrans(Nat, add(b, add(mul(zero, zero), mul(b, zero))), add(b, zero), b, addCongRight(add(mul(zero, zero), mul(b, zero)), zero, b, eqTrans(Nat, add(mul(zero, zero), mul(b, zero)), add(zero, mul(b, zero)), zero, addCongLeft(mul(zero, zero), zero, mul(b, zero), eqTrans(Nat, mul(zero, zero), mul(zero, zero), zero, mulCongLeft(zero, zero, zero, refl(Nat, zero)), eqTrans(Nat, mul(zero, zero), mul(zero, zero), zero, mulCongRight(zero, zero, zero, refl(Nat, zero)), mulZeroLeft(zero)))), eqTrans(Nat, add(zero, mul(b, zero)), add(zero, zero), zero, addCongRight(mul(b, zero), zero, zero, eqTrans(Nat, mul(b, zero), mul(b, zero), zero, mulCongLeft(b, b, zero, refl(Nat, b)), eqTrans(Nat, mul(b, zero), mul(b, zero), zero, mulCongRight(zero, zero, b, refl(Nat, zero)), refl(Nat, zero)))), addZeroLeft(zero)))), refl(Nat, b))), eqSymm(Nat, add(mul(zero, zero), mul(b, 1)), b, eqTrans(Nat, add(mul(zero, zero), mul(b, 1)), add(zero, mul(b, 1)), b, addCongLeft(mul(zero, zero), zero, mul(b, 1), eqTrans(Nat, mul(zero, zero), mul(zero, zero), zero, mulCongLeft(zero, zero, zero, refl(Nat, zero)), eqTrans(Nat, mul(zero, zero), mul(zero, zero), zero, mulCongRight(zero, zero, zero, refl(Nat, zero)), mulZeroLeft(zero)))), eqTrans(Nat, add(zero, mul(b, 1)), add(zero, b), b, addCongRight(mul(b, 1), b, zero, eqTrans(Nat, mul(b, 1), mul(b, 1), b, mulCongLeft(b, b, 1, refl(Nat, b)), eqTrans(Nat, mul(b, 1), mul(b, 1), b, mulCongRight(1, 1, b, refl(Nat, 1)), mulOneRight(b)))), addZeroLeft(b))))))))))));

// Euclidean step: recurse on the smaller remainder and transform the Bezout identity.
def gcdPositiveStep: (a: Nat) => (positive: Le(1, a)) => (rec: (k: Nat) => (smaller: Lt(k, a)) => (b: Nat) => GcdCertificate(k, b)) => (b: Nat) => GcdCertificate(a, b) = (a: Nat) => (positive: Le(1, a)) => (rec: (k: Nat) => (smaller: Lt(k, a)) => (b: Nat) => GcdCertificate(k, b)) => (b: Nat) => let dm: DivMod(a, b) = division(a, positive, b); let q: Nat = fst(dm); let r: Nat = fst(snd(dm)); let old: GcdCertificate(r, a) = rec(r, snd(snd(snd(dm))), a); let g: Nat = fst(old); let be: Bezout(r, a, g) = snd(snd(snd(old))); let u: Nat = fst(be); let v: Nat = fst(snd(be)); let x: Nat = fst(snd(snd(be))); let y: Nat = fst(snd(snd(snd(be)))); let old_e: Eq(Nat, add(g, add(mul(r, u), mul(a, v))), add(mul(r, x), mul(a, y))) = snd(snd(snd(snd(be)))); pair(GcdCertificate(a, b), g, pair(Sigma((_proof_: Divides(g, a)) => Sigma((_proof: Divides(g, b)) => Bezout(a, b, g))), fst(snd(snd(old))), pair(Sigma((_proof: Divides(g, b)) => Bezout(a, b, g)), transportData((w: Nat) => Divides(g, w), add(mul(a, q), r), b, fst(snd(snd(dm))), dividesAdd(g, mul(a, q), r, dividesMul(g, a, q, fst(snd(snd(old)))), fst(snd(old)))), pair(Bezout(a, b, g), add(v, mul(q, x)), pair(Sigma((cv: Nat) => Sigma((cx: Nat) => Sigma((cy: Nat) => Eq(Nat, add(g, add(mul(a, add(v, mul(q, x))), mul(b, cv))), add(mul(a, cx), mul(b, cy)))))), u, pair(Sigma((cx: Nat) => Sigma((cy: Nat) => Eq(Nat, add(g, add(mul(a, add(v, mul(q, x))), mul(b, u))), add(mul(a, cx), mul(b, cy))))), add(y, mul(q, u)), pair(Sigma((cy: Nat) => Eq(Nat, add(g, add(mul(a, add(v, mul(q, x))), mul(b, u))), add(mul(a, add(y, mul(q, u))), mul(b, cy)))), x, eqTrans(Nat, add(g, add(mul(a, add(v, mul(q, x))), mul(b, u))), add(g, add(mul(a, add(v, mul(q, x))), mul(add(mul(a, q), r), u))), add(mul(a, add(y, mul(q, u))), mul(b, x)), congr(Nat, Nat, (w: Nat) => add(g, add(mul(a, add(v, mul(q, x))), mul(w, u))), b, add(mul(a, q), r), eqSymm(Nat, add(mul(a, q), r), b, fst(snd(snd(dm))))), eqTrans(Nat, add(g, add(mul(a, add(v, mul(q, x))), mul(add(mul(a, q), r), u))), add(add(g, add(mul(r, u), mul(a, v))), add(mul(mul(a, q), u), mul(mul(a, q), x))), add(mul(a, add(y, mul(q, u))), mul(b, x)), gcdBezoutLeftArithmetic(a, q, r, g, u, v, x), eqTrans(Nat, add(add(g, add(mul(r, u), mul(a, v))), add(mul(mul(a, q), u), mul(mul(a, q), x))), add(add(mul(r, x), mul(a, y)), add(mul(mul(a, q), u), mul(mul(a, q), x))), add(mul(a, add(y, mul(q, u))), mul(b, x)), addCongLeft(add(g, add(mul(r, u), mul(a, v))), add(mul(r, x), mul(a, y)), add(mul(mul(a, q), u), mul(mul(a, q), x)), old_e), eqTrans(Nat, add(add(mul(r, x), mul(a, y)), add(mul(mul(a, q), u), mul(mul(a, q), x))), add(mul(a, add(y, mul(q, u))), mul(add(mul(a, q), r), x)), add(mul(a, add(y, mul(q, u))), mul(b, x)), gcdBezoutRightArithmetic(a, q, r, u, x, y), congr(Nat, Nat, (w: Nat) => add(mul(a, add(y, mul(q, u))), mul(w, x)), add(mul(a, q), r), b, fst(snd(snd(dm)))))))))))))));

// Every pair of naturals has a common divisor with a Bezout certificate.
def gcdWitness: (a: Nat) => (b: Nat) => GcdCertificate(a, b) = (a: Nat) => strongInduction((w: Nat) => pi((b: Nat) => GcdCertificate(w, b)), (a: Nat) => (rec: (k: Nat) => (smaller: Lt(k, a)) => (b: Nat) => GcdCertificate(k, b)) => sumRec((_case: Sum(Eq(Nat, a, zero), Sigma((w: Nat) => Eq(Nat, a, succ(w))))) => pi((b: Nat) => GcdCertificate(a, b)), (a0: Eq(Nat, a, zero)) => transportData((w: Nat) => pi((b: Nat) => GcdCertificate(w, b)), zero, a, eqSymm(Nat, a, zero, a0), (b: Nat) => gcdZero(b)), (as: Sigma((w: Nat) => Eq(Nat, a, succ(w)))) => (b: Nat) => gcdPositiveStep(a, transportData((w: Nat) => Le(1, w), succ(fst(as)), a, eqSymm(Nat, a, succ(fst(as)), snd(as)), leSucc(zero, fst(as), zeroLe(fst(as)))), rec, b), natCases(a)), a);


// ===== 09-primes.mk =====
// Standard primality and Euclid's lemma, proved using Bezout. No axioms.

def Prime: (p: Nat) => Type(0) = (p: Nat) => Sigma((_proof: Lt(1, p)) => pi((d: Nat) => (dp: Divides(d, p)) => Sum(Eq(Nat, d, 1), Eq(Nat, d, p))));

// Distribute the multiplier across the left Bezout expression.
def euclidBezoutProductLeft: (p: Nat) => (a: Nat) => (b: Nat) => (u: Nat) => (v: Nat) => Eq(Nat, add(b, add(mul(p, mul(u, b)), mul(mul(a, b), v))), mul(add(1, add(mul(p, u), mul(a, v))), b)) = intro(intro(intro(intro(intro(ring())))));

// Distribute the multiplier across the right Bezout expression.
def euclidBezoutProductRight: (p: Nat) => (a: Nat) => (b: Nat) => (x: Nat) => (y: Nat) => Eq(Nat, mul(add(mul(p, x), mul(a, y)), b), add(mul(p, mul(x, b)), mul(mul(a, b), y))) = intro(intro(intro(intro(intro(ring())))));

// Every prime is positive.
def primePositive: (p: Nat) => (hp: Prime(p)) => Le(1, p) = (p: Nat) => (hp: Prime(p)) => ltToLe(1, p, fst(hp));

// One is not prime.
def primeNotOne: (p: Nat) => (hp: Prime(p)) => (_proof: Eq(Nat, p, 1)) => Empty = (p: Nat) => (hp: Prime(p)) => (e: Eq(Nat, p, 1)) => ltIrrefl(1, transportData((v: Nat) => Lt(1, v), p, 1, e, fst(hp)));

// Euclid: a prime dividing a*b divides a or b, for all natural a,b.
def euclidLemma: (p: Nat) => (a: Nat) => (b: Nat) => (hp: Prime(p)) => (pab: Divides(p, mul(a, b))) => Sum(Divides(p, a), Divides(p, b)) = (p: Nat) => (a: Nat) => (b: Nat) => (hp: Prime(p)) => (pab: Divides(p, mul(a, b))) => let gc: GcdCertificate(p, a) = gcdWitness(p, a); let g: Nat = fst(gc); let be: Bezout(p, a, g) = snd(snd(snd(gc))); let u: Nat = fst(be); let v: Nat = fst(snd(be)); let x: Nat = fst(snd(snd(be))); let y: Nat = fst(snd(snd(snd(be)))); let be_eq: Eq(Nat, add(g, add(mul(p, u), mul(a, v))), add(mul(p, x), mul(a, y))) = snd(snd(snd(snd(be)))); sumRec((_case: Sum(Eq(Nat, g, 1), Eq(Nat, g, p))) => Sum(Divides(p, a), Divides(p, b)), (g1: Eq(Nat, g, 1)) => inr(Sum(Divides(p, a), Divides(p, b)), dividesDifference(p, primePositive(p, hp), add(mul(p, mul(u, b)), mul(mul(a, b), v)), b, dividesAdd(p, mul(p, mul(u, b)), mul(mul(a, b), v), dividesMul(p, p, mul(u, b), dividesRefl(p)), dividesMul(p, mul(a, b), v, pab)), transportData((w: Nat) => Divides(p, w), add(mul(p, mul(x, b)), mul(mul(a, b), y)), add(add(mul(p, mul(u, b)), mul(mul(a, b), v)), b), eqTrans(Nat, add(mul(p, mul(x, b)), mul(mul(a, b), y)), add(b, add(mul(p, mul(u, b)), mul(mul(a, b), v))), add(add(mul(p, mul(u, b)), mul(mul(a, b), v)), b), eqSymm(Nat, add(b, add(mul(p, mul(u, b)), mul(mul(a, b), v))), add(mul(p, mul(x, b)), mul(mul(a, b), y)), eqTrans(Nat, add(b, add(mul(p, mul(u, b)), mul(mul(a, b), v))), mul(add(1, add(mul(p, u), mul(a, v))), b), add(mul(p, mul(x, b)), mul(mul(a, b), y)), euclidBezoutProductLeft(p, a, b, u, v), eqTrans(Nat, mul(add(1, add(mul(p, u), mul(a, v))), b), mul(add(g, add(mul(p, u), mul(a, v))), b), add(mul(p, mul(x, b)), mul(mul(a, b), y)), congr(Nat, Nat, (w: Nat) => mul(add(w, add(mul(p, u), mul(a, v))), b), 1, g, eqSymm(Nat, g, 1, g1)), eqTrans(Nat, mul(add(g, add(mul(p, u), mul(a, v))), b), mul(add(mul(p, x), mul(a, y)), b), add(mul(p, mul(x, b)), mul(mul(a, b), y)), mulCongLeft(add(g, add(mul(p, u), mul(a, v))), add(mul(p, x), mul(a, y)), b, be_eq), euclidBezoutProductRight(p, a, b, x, y))))), addComm(b, add(mul(p, mul(u, b)), mul(mul(a, b), v)))), dividesAdd(p, mul(p, mul(x, b)), mul(mul(a, b), y), dividesMul(p, p, mul(x, b), dividesRefl(p)), dividesMul(p, mul(a, b), y, pab))))), (gp: Eq(Nat, g, p)) => inl(Sum(Divides(p, a), Divides(p, b)), transportData((w: Nat) => Divides(w, a), g, p, gp, fst(snd(snd(gc))))), (snd(hp), g, fst(snd(gc))));

// A prime dividing another prime is equal to it.
def primeDividesPrime: (p: Nat) => (q: Nat) => (hp: Prime(p)) => (hq: Prime(q)) => (pq: Divides(p, q)) => Eq(Nat, p, q) = (p: Nat) => (q: Nat) => (hp: Prime(p)) => (hq: Prime(q)) => (pq: Divides(p, q)) => sumRec((_case: Sum(Eq(Nat, p, 1), Eq(Nat, p, q))) => Eq(Nat, p, q), (p1: Eq(Nat, p, 1)) => emptyRec(Eq(Nat, p, q), primeNotOne(p, hp, p1)), (peqq: Eq(Nat, p, q)) => peqq, (snd(hq), p, pq));


// ===== 10-primality-decision.mk =====
// Constructive primality decision and proper-factor witnesses. No axioms.

// Successor addition is commutative by a checked semiring normalization.
def successorAddArithmetic: (a: Nat) => (r: Nat) => Eq(Nat, add(succ(a), r), add(a, succ(r))) = intro(intro(ring()));

// A non-strict comparison of unequal naturals is strict.
def leNeLt: (a: Nat) => (b: Nat) => (h: Le(a, b)) => (ne: (_proof: Eq(Nat, a, b)) => Empty) => Lt(a, b) = (a: Nat) => (b: Nat) => (h: Le(a, b)) => (ne: (_proof: Eq(Nat, a, b)) => Empty) => sumRec((_case: Sum(Eq(Nat, fst(h), zero), Sigma((w: Nat) => Eq(Nat, fst(h), succ(w))))) => Lt(a, b), (d0: Eq(Nat, fst(h), zero)) => emptyRec(Lt(a, b), ne(eqTrans(Nat, a, add(a, fst(h)), b, eqSymm(Nat, add(a, fst(h)), a, addCongRight(fst(h), zero, a, d0)), snd(h)))), (ds: Sigma((w: Nat) => Eq(Nat, fst(h), succ(w)))) => pair(Lt(a, b), fst(ds), eqTrans(Nat, add(succ(a), fst(ds)), add(a, fst(h)), b, eqTrans(Nat, add(succ(a), fst(ds)), add(a, succ(fst(ds))), add(a, fst(h)), successorAddArithmetic(a, fst(ds)), addCongRight(succ(fst(ds)), fst(h), a, eqSymm(Nat, fst(h), succ(fst(ds)), snd(ds)))), snd(h))), natCases(fst(h)));

// Decide divisibility by a positive divisor, with evidence in both branches.
def positiveDividesDec: (d: Nat) => (positive: Le(1, d)) => (n: Nat) => Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty)) = (d: Nat) => (positive: Le(1, d)) => (n: Nat) => let dm: DivMod(d, n) = division(d, positive, n); let q: Nat = fst(dm); let r: Nat = fst(snd(dm)); sumRec((_case: Sum(Eq(Nat, r, zero), pi((_proof: Eq(Nat, r, zero)) => Empty))) => Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty)), (r0: Eq(Nat, r, zero)) => inl(Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty)), pair(Divides(d, n), q, eqTrans(Nat, mul(d, q), add(mul(d, q), r), n, eqSymm(Nat, add(mul(d, q), r), mul(d, q), addCongRight(r, zero, mul(d, q), r0)), fst(snd(snd(dm)))))), (r_nonzero: (_proof: Eq(Nat, r, zero)) => Empty) => inr(Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty)), (dn: Divides(d, n)) => notLtLe(r, d, snd(snd(snd(dm))), divisorBound(d, r, nonzeroPositive(r, r_nonzero), dividesDifference(d, positive, mul(d, q), r, dividesMul(d, d, q, dividesRefl(d)), transportData((w: Nat) => Divides(d, w), n, add(mul(d, q), r), eqSymm(Nat, add(mul(d, q), r), n, fst(snd(snd(dm)))), dn))))), eqDec(r, zero));

// Zero divides exactly zero.
def zeroDividesDec: (n: Nat) => Sum(Divides(zero, n), pi((_proof: Divides(zero, n)) => Empty)) = (n: Nat) => sumRec((_case: Sum(Eq(Nat, n, zero), pi((_proof: Eq(Nat, n, zero)) => Empty))) => Sum(Divides(zero, n), pi((_proof: Divides(zero, n)) => Empty)), (n0: Eq(Nat, n, zero)) => inl(Sum(Divides(zero, n), pi((_proof: Divides(zero, n)) => Empty)), pair(Divides(zero, n), zero, eqTrans(Nat, zero, n, n, eqSymm(Nat, n, zero, n0), refl(Nat, n)))), (ne: (_proof: Eq(Nat, n, zero)) => Empty) => inr(Sum(Divides(zero, n), pi((_proof: Divides(zero, n)) => Empty)), (zn: Divides(zero, n)) => ne(eqTrans(Nat, n, mul(zero, fst(zn)), zero, eqSymm(Nat, mul(zero, fst(zn)), n, snd(zn)), mulZeroLeft(fst(zn))))), eqDec(n, zero));

// Decide divisibility for every divisor, including zero.
def dividesDec: (d: Nat) => (n: Nat) => Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty)) = (d: Nat) => (n: Nat) => natRec((w: Nat) => Sum(Divides(w, n), pi((_proof: Divides(w, n)) => Empty)), zeroDividesDec(n), (p: Nat) => (unused: Sum(Divides(p, n), pi((_proof: Divides(p, n)) => Empty))) => positiveDividesDec(succ(p), leSucc(zero, p, zeroLe(p)), n), d);

// Combine finitely many witnessed alternatives into a bounded universal or a counterexample.
def boundedAlternatives: (P: (i: Nat) => Prop) => (Q: (i: Nat) => Type(0)) => (decide: (i: Nat) => Sum(P(i), Q(i))) => (n: Nat) => Sum(pi((i: Nat) => (bound: Le(i, n)) => P(i)), Sigma((w: Nat) => Q(w))) = (P: (i: Nat) => Prop) => (Q: (i: Nat) => Type(0)) => (decide: (i: Nat) => Sum(P(i), Q(i))) => (n: Nat) => natRec((v: Nat) => Sum(pi((i: Nat) => (bound: Le(i, v)) => P(i)), Sigma((w: Nat) => Q(w))), sumRec((_case: Sum(P(zero), Q(zero))) => Sum(pi((i: Nat) => (bound: Le(i, zero)) => P(i)), Sigma((w: Nat) => Q(w))), (p0: P(zero)) => inl(Sum(pi((i: Nat) => (bound: Le(i, zero)) => P(i)), Sigma((w: Nat) => Q(w))), (i: Nat) => (bound: Le(i, zero)) => transport(P, zero, i, eqSymm(Nat, i, zero, leZeroEq(i, bound)), p0)), (q0: Q(zero)) => inr(Sum(pi((i: Nat) => (bound: Le(i, zero)) => P(i)), Sigma((w: Nat) => Q(w))), pair(Sigma((w: Nat) => Q(w)), zero, q0)), decide(zero)), (p: Nat) => (ih: Sum(pi((i: Nat) => (bound: Le(i, p)) => P(i)), Sigma((w: Nat) => Q(w)))) => sumRec((_case: Sum(pi((i: Nat) => (bound: Le(i, p)) => P(i)), Sigma((w: Nat) => Q(w)))) => Sum(pi((i: Nat) => (bound: Le(i, succ(p))) => P(i)), Sigma((w: Nat) => Q(w))), (previous: (i: Nat) => (bound: Le(i, p)) => P(i)) => sumRec((_case: Sum(P(succ(p)), Q(succ(p)))) => Sum(pi((i: Nat) => (bound: Le(i, succ(p))) => P(i)), Sigma((w: Nat) => Q(w))), (ps: P(succ(p))) => inl(Sum(pi((i: Nat) => (bound: Le(i, succ(p))) => P(i)), Sigma((w: Nat) => Q(w))), (i: Nat) => (bound: Le(i, succ(p))) => sumRec((_case: Sum(Le(i, p), Eq(Nat, i, succ(p)))) => P(i), (ip: Le(i, p)) => previous(i, ip), (is: Eq(Nat, i, succ(p))) => transport(P, succ(p), i, eqSymm(Nat, i, succ(p), is), ps), leSuccCases(i, p, bound))), (qs: Q(succ(p))) => inr(Sum(pi((i: Nat) => (bound: Le(i, succ(p))) => P(i)), Sigma((w: Nat) => Q(w))), pair(Sigma((w: Nat) => Q(w)), succ(p), qs)), decide(succ(p))), (witness: Sigma((w: Nat) => Q(w))) => inr(Sum(pi((i: Nat) => (bound: Le(i, succ(p))) => P(i)), Sigma((w: Nat) => Q(w))), witness), ih), n);


// ===== 11-prime-divisors.mk =====
// A witnessed prime/composite decision and the existence of prime divisors.

def DivisorOkay: (d: Nat) => (n: Nat) => Prop = (d: Nat) => (n: Nat) => pi((dn: Divides(d, n)) => Sum(Eq(Nat, d, 1), Eq(Nat, d, n)));
def BadDivisor: (d: Nat) => (n: Nat) => Type(0) = (d: Nat) => (n: Nat) => Sigma((_proof__: Divides(d, n)) => Sigma((_proof_: (_proof: Eq(Nat, d, 1)) => Empty) => pi((_proof: Eq(Nat, d, n)) => Empty)));
def Composite: (n: Nat) => Type(0) = (n: Nat) => Sigma((d: Nat) => Sigma((k: Nat) => Sigma((_proof_: Lt(1, d)) => Sigma((_proof: Lt(1, k)) => Eq(Nat, mul(d, k), n)))));

// A divisor is harmless (one or n), or an explicit proper divisor is found.
def checkDivisor: (d: Nat) => (n: Nat) => Sum(DivisorOkay(d, n), BadDivisor(d, n)) = (d: Nat) => (n: Nat) => sumRec((_case: Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty))) => Sum(DivisorOkay(d, n), BadDivisor(d, n)), (dn: Divides(d, n)) => sumRec((_case: Sum(Eq(Nat, d, 1), pi((_proof: Eq(Nat, d, 1)) => Empty))) => Sum(DivisorOkay(d, n), BadDivisor(d, n)), (d1: Eq(Nat, d, 1)) => inl(Sum(DivisorOkay(d, n), BadDivisor(d, n)), (unused: Divides(d, n)) => inl(Sum(Eq(Nat, d, 1), Eq(Nat, d, n)), d1)), (d1_ne: (_proof: Eq(Nat, d, 1)) => Empty) => sumRec((_case: Sum(Eq(Nat, d, n), pi((_proof: Eq(Nat, d, n)) => Empty))) => Sum(DivisorOkay(d, n), BadDivisor(d, n)), (dn_eq: Eq(Nat, d, n)) => inl(Sum(DivisorOkay(d, n), BadDivisor(d, n)), (unused: Divides(d, n)) => inr(Sum(Eq(Nat, d, 1), Eq(Nat, d, n)), dn_eq)), (dn_ne: (_proof: Eq(Nat, d, n)) => Empty) => inr(Sum(DivisorOkay(d, n), BadDivisor(d, n)), pair(BadDivisor(d, n), dn, pair(Sigma((_proof_: (_proof: Eq(Nat, d, 1)) => Empty) => pi((_proof: Eq(Nat, d, n)) => Empty)), d1_ne, dn_ne))), eqDec(d, n)), eqDec(d, 1)), (no_div: (_proof: Divides(d, n)) => Empty) => inl(Sum(DivisorOkay(d, n), BadDivisor(d, n)), (dn: Divides(d, n)) => emptyRec(Sum(Eq(Nat, d, 1), Eq(Nat, d, n)), no_div(dn))), dividesDec(d, n));

// A factor of a positive n is strictly smaller when its cofactor is not one.
def factorProperBound: (d: Nat) => (k: Nat) => (n: Nat) => (positive: Le(1, n)) => (e: Eq(Nat, mul(d, k), n)) => (k_ne_one: (_proof: Eq(Nat, k, 1)) => Empty) => Lt(d, n) = (d: Nat) => (k: Nat) => (n: Nat) => (positive: Le(1, n)) => (e: Eq(Nat, mul(d, k), n)) => (k_ne_one: (_proof: Eq(Nat, k, 1)) => Empty) => leNeLt(d, n, divisorBound(d, n, positive, pair(Divides(d, n), k, e)), (dn_eq: Eq(Nat, d, n)) => k_ne_one(mulCancel(k, 1, d, divisorPositive(d, n, positive, pair(Divides(d, n), k, e)), eqTrans(Nat, mul(d, k), n, mul(d, 1), e, eqTrans(Nat, n, d, mul(d, 1), eqSymm(Nat, d, n, dn_eq), eqSymm(Nat, mul(d, 1), d, mulOneRight(d)))))));

// Every n>1 is prime or has a product decomposition into two factors greater than one.
def primeOrComposite: (n: Nat) => (greater_one: Lt(1, n)) => Sum(Prime(n), Composite(n)) = (n: Nat) => (greater_one: Lt(1, n)) => sumRec((_case: Sum(pi((d: Nat) => (bound: Le(d, n)) => DivisorOkay(d, n)), Sigma((d: Nat) => BadDivisor(d, n)))) => Sum(Prime(n), Composite(n)), (all: (d: Nat) => (bound: Le(d, n)) => DivisorOkay(d, n)) => inl(Sum(Prime(n), Composite(n)), pair(Prime(n), greater_one, (d: Nat) => (dn: Divides(d, n)) => all(d, divisorBound(d, n, ltToLe(1, n, greater_one), dn), dn))), (witness: Sigma((d: Nat) => BadDivisor(d, n))) => let d: Nat = fst(witness); let bad: BadDivisor(d, n) = snd(witness); let k: Nat = fst(fst(bad)); inr(Sum(Prime(n), Composite(n)), pair(Composite(n), d, pair(Sigma((ck: Nat) => Sigma((_proof_: Lt(1, d)) => Sigma((_proof: Lt(1, ck)) => Eq(Nat, mul(d, ck), n)))), k, pair(Sigma((_proof_: Lt(1, d)) => Sigma((_proof: Lt(1, k)) => Eq(Nat, mul(d, k), n))), leNeLt(1, d, divisorPositive(d, n, ltToLe(1, n, greater_one), fst(bad)), (one_d: Eq(Nat, 1, d)) => (fst(snd(bad)), eqSymm(Nat, 1, d, one_d))), pair(Sigma((_proof: Lt(1, k)) => Eq(Nat, mul(d, k), n)), leNeLt(1, k, dividesQuotientPositive(d, n, ltToLe(1, n, greater_one), fst(bad)), (one_k: Eq(Nat, 1, k)) => ((k1: Eq(Nat, k, 1)) => (snd(snd(bad)), eqTrans(Nat, d, mul(d, 1), n, eqSymm(Nat, mul(d, 1), d, mulOneRight(d)), eqTrans(Nat, mul(d, 1), mul(d, k), n, mulCongRight(1, k, d, eqSymm(Nat, k, 1, k1)), snd(fst(bad))))), eqSymm(Nat, 1, k, one_k))), snd(fst(bad))))))), boundedAlternatives((d: Nat) => DivisorOkay(d, n), (d: Nat) => BadDivisor(d, n), (d: Nat) => checkDivisor(d, n), n));

// Every natural n>1 has a prime divisor, with no assumed prime-existence axiom.
def existsPrimeDivisor: (n: Nat) => (gt: Lt(1, n)) => Sigma((p: Nat) => Sigma((_proof: Prime(p)) => Divides(p, n))) = (n: Nat) => strongInduction((w: Nat) => pi((gt: Lt(1, w)) => Sigma((p: Nat) => Sigma((_proof: Prime(p)) => Divides(p, w)))), (n: Nat) => (rec: (j: Nat) => (smaller: Lt(j, n)) => (gt: Lt(1, j)) => Sigma((p: Nat) => Sigma((_proof: Prime(p)) => Divides(p, j)))) => (gt: Lt(1, n)) => sumRec((_case: Sum(Prime(n), Composite(n))) => Sigma((p: Nat) => Sigma((_proof: Prime(p)) => Divides(p, n))), (hn: Prime(n)) => pair(Sigma((p: Nat) => Sigma((_proof: Prime(p)) => Divides(p, n))), n, pair(Sigma((_proof: Prime(n)) => Divides(n, n)), hn, dividesRefl(n))), (cn: Composite(n)) => let d: Nat = fst(cn); let composite: Sigma((k: Nat) => Sigma((_proof_: Lt(1, d)) => Sigma((_proof: Lt(1, k)) => Eq(Nat, mul(d, k), n)))) = snd(cn); let k: Nat = fst(composite); let smaller_prime: Sigma((p: Nat) => Sigma((_proof: Prime(p)) => Divides(p, d))) = rec(d, factorProperBound(d, k, n, ltToLe(1, n, gt), snd(snd(snd(composite))), (k1: Eq(Nat, k, 1)) => ltIrrefl(1, transportData((w: Nat) => Lt(1, w), k, 1, k1, fst(snd(snd(composite)))))), fst(snd(composite))); pair(Sigma((p: Nat) => Sigma((_proof: Prime(p)) => Divides(p, n))), fst(smaller_prime), pair(Sigma((_proof: Prime(fst(smaller_prime))) => Divides(fst(smaller_prime), n)), fst(snd(smaller_prime)), dividesTrans(fst(smaller_prime), d, n, snd(snd(smaller_prime)), pair(Divides(d, n), k, snd(snd(snd(composite))))))), primeOrComposite(n, gt)), n);


// ===== 12-factorization-existence.mk =====
// Finite sequences are a length and a Nat->Nat function; no new datatype.
// Values outside the declared length do not contribute to a product.

def Sequence: Type(0) = pi((i: Nat) => Nat);
def Cons: (p: Nat) => (f: Sequence) => Sequence = (p: Nat) => (f: Sequence) => (i: Nat) => natRec((_: Nat) => Nat, p, (j: Nat) => (unused: Nat) => f(j), i);
def Prod: (len: Nat) => (f: Sequence) => Nat = (len: Nat) => (f: Sequence) => natRec((_: Nat) => Nat, 1, (i: Nat) => (r: Nat) => mul(r, f(i)), len);
def AllPrime: (len: Nat) => (f: Sequence) => Type(0) = (len: Nat) => (f: Sequence) => pi((i: Nat) => (bound: Lt(i, len)) => Prime(f(i)));
def Factorization: (n: Nat) => Type(0) = (n: Nat) => Sigma((len: Nat) => Sigma((f: Sequence) => Sigma((_proof: AllPrime(len, f)) => Eq(Nat, Prod(len, f), n))));

// The empty sequence has no non-prime entries.
def allPrimeEmpty: (f: Sequence) => AllPrime(zero, f) = (f: Sequence) => (i: Nat) => (bound: Lt(i, zero)) => emptyRec(Prime(f(i)), notSuccLeZero(i, bound));

// The empty product is the factorization of one.
def factorizationOne: Factorization(1) = pair(Factorization(1), zero, pair(Sigma((sf: Sequence) => Sigma((_proof: AllPrime(zero, sf)) => Eq(Nat, Prod(zero, sf), 1))), (i: Nat) => zero, pair(Sigma((_proof: AllPrime(zero, (i: Nat) => zero)) => Eq(Nat, Prod(zero, (i: Nat) => zero), 1)), allPrimeEmpty((i: Nat) => zero), refl(Nat, 1))));

// Prepending p multiplies a finite sequence product by p.
def prodCons: (len: Nat) => (p: Nat) => (f: Sequence) => Eq(Nat, Prod(succ(len), Cons(p, f)), mul(p, Prod(len, f))) = (len: Nat) => (p: Nat) => (f: Sequence) => natRec((v: Nat) => Eq(Nat, Prod(succ(v), Cons(p, f)), mul(p, Prod(v, f))), eqTrans(Nat, mul(1, p), p, mul(p, 1), mulOneLeft(p), eqSymm(Nat, mul(p, 1), p, mulOneRight(p))), (k: Nat) => (ih: Eq(Nat, Prod(succ(k), Cons(p, f)), mul(p, Prod(k, f)))) => eqTrans(Nat, mul(Prod(succ(k), Cons(p, f)), f(k)), mul(mul(p, Prod(k, f)), f(k)), mul(p, mul(Prod(k, f), f(k))), mulCongLeft(Prod(succ(k), Cons(p, f)), mul(p, Prod(k, f)), f(k), ih), mulAssoc(p, Prod(k, f), f(k))), len);

// Prepending a prime preserves primality of every in-range entry.
def allPrimeCons: (len: Nat) => (p: Nat) => (f: Sequence) => (hp: Prime(p)) => (all: AllPrime(len, f)) => AllPrime(succ(len), Cons(p, f)) = (len: Nat) => (p: Nat) => (f: Sequence) => (hp: Prime(p)) => (all: AllPrime(len, f)) => (i: Nat) => natRec((v: Nat) => pi((bound: Lt(v, succ(len))) => Prime((Cons(p, f), v))), (bound: Lt(zero, succ(len))) => hp, (j: Nat) => (ih: (bound: Lt(j, succ(len))) => Prime((Cons(p, f), j))) => (bound: Lt(succ(j), succ(len))) => all(j, lePred(succ(j), len, bound)), i);

// Extend a checked factorization of k to a checked factorization of p*k.
def factorizationCons: (p: Nat) => (k: Nat) => (n: Nat) => (hp: Prime(p)) => (fk: Factorization(k)) => (e: Eq(Nat, mul(p, k), n)) => Factorization(n) = (p: Nat) => (k: Nat) => (n: Nat) => (hp: Prime(p)) => (fk: Factorization(k)) => (e: Eq(Nat, mul(p, k), n)) => let L: Nat = fst(fk); let F: Sequence = fst(snd(fk)); pair(Factorization(n), succ(L), pair(Sigma((sf: Sequence) => Sigma((_proof: AllPrime(succ(L), sf)) => Eq(Nat, Prod(succ(L), sf), n))), Cons(p, F), pair(Sigma((_proof: AllPrime(succ(L), Cons(p, F))) => Eq(Nat, Prod(succ(L), Cons(p, F)), n)), allPrimeCons(L, p, F, hp, fst(snd(snd(fk)))), eqTrans(Nat, Prod(succ(L), Cons(p, F)), mul(p, Prod(L, F)), n, prodCons(L, p, F), eqTrans(Nat, mul(p, Prod(L, F)), mul(p, k), n, mulCongRight(Prod(L, F), k, p, snd(snd(snd(fk)))), e)))));

// Every positive natural admits a finite prime factorization; one has the empty product.
def factorizationExistsPositive: (n: Nat) => (positive: Le(1, n)) => Factorization(n) = (n: Nat) => strongInduction((v: Nat) => pi((positive: Le(1, v)) => Factorization(v)), (n: Nat) => (rec: (j: Nat) => (smaller: Lt(j, n)) => (positive: Le(1, j)) => Factorization(j)) => (positive: Le(1, n)) => sumRec((_case: Sum(Eq(Nat, n, 1), pi((_proof: Eq(Nat, n, 1)) => Empty))) => Factorization(n), (n1: Eq(Nat, n, 1)) => transportData((v: Nat) => Factorization(v), 1, n, eqSymm(Nat, n, 1, n1), factorizationOne), (ne_one: (_proof: Eq(Nat, n, 1)) => Empty) => let pd: Sigma((w: Nat) => Sigma((_proof: Prime(w)) => Divides(w, n))) = existsPrimeDivisor(n, leNeLt(1, n, positive, (one_n: Eq(Nat, 1, n)) => ne_one(eqSymm(Nat, 1, n, one_n)))); let p: Nat = fst(pd); let k: Nat = fst(snd(snd(pd))); factorizationCons(p, k, n, fst(snd(pd)), rec(k, factorProperBound(k, p, n, positive, eqTrans(Nat, mul(k, p), mul(p, k), n, mulComm(k, p), snd(snd(snd(pd)))), primeNotOne(p, fst(snd(pd)))), dividesQuotientPositive(p, n, positive, snd(snd(pd)))), snd(snd(snd(pd)))), eqDec(n, 1)), n);

// Existence half of the fundamental theorem of arithmetic, for every n>1.
def primeFactorizationExists: (n: Nat) => (greater_one: Lt(1, n)) => Factorization(n) = (n: Nat) => (greater_one: Lt(1, n)) => factorizationExistsPositive(n, ltToLe(1, n, greater_one));


// ===== 13-multiplicity.mk =====
// Prime multiplicities and products with a selected prime removed.

def ChooseEq: (a: Nat) => (b: Nat) => (x: Nat) => (y: Nat) => Nat = (a: Nat) => (b: Nat) => (x: Nat) => (y: Nat) => sumRec((_: Sum(Eq(Nat, a, b), pi((_proof: Eq(Nat, a, b)) => Empty))) => Nat, (h: Eq(Nat, a, b)) => x, (h: (_proof: Eq(Nat, a, b)) => Empty) => y, eqDec(a, b));
def Pow: (p: Nat) => (k: Nat) => Nat = (p: Nat) => (k: Nat) => natRec((_: Nat) => Nat, 1, (i: Nat) => (r: Nat) => mul(p, r), k);
def Count: (len: Nat) => (f: Sequence) => (p: Nat) => Nat = (len: Nat) => (f: Sequence) => (p: Nat) => natRec((_: Nat) => Nat, zero, (i: Nat) => (r: Nat) => add(r, ChooseEq(f(i), p, 1, zero)), len);
def Residual: (len: Nat) => (f: Sequence) => (p: Nat) => Nat = (len: Nat) => (f: Sequence) => (p: Nat) => natRec((_: Nat) => Nat, 1, (i: Nat) => (r: Nat) => mul(r, ChooseEq(f(i), p, 1, f(i))), len);

// Commute the selected prime factor through the residual product.
def multiplicityFactorSwapArithmetic: (p: Nat) => (power: Nat) => (residual: Nat) => Eq(Nat, mul(mul(power, residual), p), mul(mul(p, power), residual)) = intro(intro(intro(ring())));

// An equality witness certifies which branch ChooseEq takes.
def chooseEqual: (a: Nat) => (b: Nat) => (x: Nat) => (y: Nat) => (h: Eq(Nat, a, b)) => Eq(Nat, ChooseEq(a, b, x, y), x) = (a: Nat) => (b: Nat) => (x: Nat) => (y: Nat) => (h: Eq(Nat, a, b)) => sumRec((choice: Sum(Eq(Nat, a, b), pi((_proof: Eq(Nat, a, b)) => Empty))) => Eq(Nat, sumRec((_case: Sum(Eq(Nat, a, b), pi((_proof: Eq(Nat, a, b)) => Empty))) => Nat, (eq_proof: Eq(Nat, a, b)) => x, (ne_proof: (_proof: Eq(Nat, a, b)) => Empty) => y, choice), x), (e: Eq(Nat, a, b)) => refl(Nat, x), (ne: (_proof: Eq(Nat, a, b)) => Empty) => emptyRec(Eq(Nat, y, x), ne(h)), eqDec(a, b));

// An inequality witness certifies the other branch of ChooseEq.
def chooseUnequal: (a: Nat) => (b: Nat) => (x: Nat) => (y: Nat) => (h: (_proof: Eq(Nat, a, b)) => Empty) => Eq(Nat, ChooseEq(a, b, x, y), y) = (a: Nat) => (b: Nat) => (x: Nat) => (y: Nat) => (h: (_proof: Eq(Nat, a, b)) => Empty) => sumRec((choice: Sum(Eq(Nat, a, b), pi((_proof: Eq(Nat, a, b)) => Empty))) => Eq(Nat, sumRec((_case: Sum(Eq(Nat, a, b), pi((_proof: Eq(Nat, a, b)) => Empty))) => Nat, (eq_proof: Eq(Nat, a, b)) => x, (ne_proof: (_proof: Eq(Nat, a, b)) => Empty) => y, choice), y), (e: Eq(Nat, a, b)) => emptyRec(Eq(Nat, x, y), h(e)), (ne: (_proof: Eq(Nat, a, b)) => Empty) => refl(Nat, y), eqDec(a, b));

// Every finite product equals p^Count times the product with all copies of p removed.
def productMultiplicity: (len: Nat) => (f: Sequence) => (p: Nat) => Eq(Nat, Prod(len, f), mul(Pow(p, Count(len, f, p)), Residual(len, f, p))) = (len: Nat) => (f: Sequence) => (p: Nat) => natRec((v: Nat) => Eq(Nat, Prod(v, f), mul(Pow(p, Count(v, f, p)), Residual(v, f, p))), refl(Nat, 1), (i: Nat) => (ih: Eq(Nat, Prod(i, f), mul(Pow(p, Count(i, f, p)), Residual(i, f, p)))) => sumRec((_case: Sum(Eq(Nat, f(i), p), pi((_proof: Eq(Nat, f(i), p)) => Empty))) => Eq(Nat, Prod(succ(i), f), mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p))), (eq_fp: Eq(Nat, f(i), p)) => eqTrans(Nat, Prod(succ(i), f), mul(mul(Pow(p, Count(i, f, p)), Residual(i, f, p)), f(i)), mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), mulCongLeft(Prod(i, f), mul(Pow(p, Count(i, f, p)), Residual(i, f, p)), f(i), ih), eqTrans(Nat, mul(mul(Pow(p, Count(i, f, p)), Residual(i, f, p)), f(i)), mul(mul(Pow(p, Count(i, f, p)), Residual(i, f, p)), p), mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), mulCongRight(f(i), p, mul(Pow(p, Count(i, f, p)), Residual(i, f, p)), eq_fp), eqTrans(Nat, mul(mul(Pow(p, Count(i, f, p)), Residual(i, f, p)), p), mul(mul(p, Pow(p, Count(i, f, p))), Residual(i, f, p)), mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), multiplicityFactorSwapArithmetic(p, Pow(p, Count(i, f, p)), Residual(i, f, p)), eqTrans(Nat, mul(mul(p, Pow(p, Count(i, f, p))), Residual(i, f, p)), mul(Pow(p, add(Count(i, f, p), 1)), mul(Residual(i, f, p), 1)), mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), eqSymm(Nat, mul(Pow(p, add(Count(i, f, p), 1)), mul(Residual(i, f, p), 1)), mul(mul(p, Pow(p, Count(i, f, p))), Residual(i, f, p)), mulCongRight(mul(Residual(i, f, p), 1), Residual(i, f, p), mul(p, Pow(p, Count(i, f, p))), mulOneRight(Residual(i, f, p)))), eqSymm(Nat, mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), mul(Pow(p, add(Count(i, f, p), 1)), mul(Residual(i, f, p), 1)), eqTrans(Nat, mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), mul(Pow(p, add(Count(i, f, p), 1)), mul(Residual(i, f, p), ChooseEq(f(i), p, 1, f(i)))), mul(Pow(p, add(Count(i, f, p), 1)), mul(Residual(i, f, p), 1)), congr(Nat, Nat, (v: Nat) => mul(Pow(p, add(Count(i, f, p), v)), mul(Residual(i, f, p), ChooseEq(f(i), p, 1, f(i)))), ChooseEq(f(i), p, 1, zero), 1, chooseEqual(f(i), p, 1, zero, eq_fp)), congr(Nat, Nat, (v: Nat) => mul(Pow(p, add(Count(i, f, p), 1)), mul(Residual(i, f, p), v)), ChooseEq(f(i), p, 1, f(i)), 1, chooseEqual(f(i), p, 1, f(i), eq_fp)))))))), (ne_fp: (_proof: Eq(Nat, f(i), p)) => Empty) => eqTrans(Nat, Prod(succ(i), f), mul(mul(Pow(p, Count(i, f, p)), Residual(i, f, p)), f(i)), mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), mulCongLeft(Prod(i, f), mul(Pow(p, Count(i, f, p)), Residual(i, f, p)), f(i), ih), eqTrans(Nat, mul(mul(Pow(p, Count(i, f, p)), Residual(i, f, p)), f(i)), mul(Pow(p, add(Count(i, f, p), zero)), mul(Residual(i, f, p), f(i))), mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), mulAssoc(Pow(p, Count(i, f, p)), Residual(i, f, p), f(i)), eqSymm(Nat, mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), mul(Pow(p, add(Count(i, f, p), zero)), mul(Residual(i, f, p), f(i))), eqTrans(Nat, mul(Pow(p, Count(succ(i), f, p)), Residual(succ(i), f, p)), mul(Pow(p, add(Count(i, f, p), zero)), mul(Residual(i, f, p), ChooseEq(f(i), p, 1, f(i)))), mul(Pow(p, add(Count(i, f, p), zero)), mul(Residual(i, f, p), f(i))), congr(Nat, Nat, (v: Nat) => mul(Pow(p, add(Count(i, f, p), v)), mul(Residual(i, f, p), ChooseEq(f(i), p, 1, f(i)))), ChooseEq(f(i), p, 1, zero), zero, chooseUnequal(f(i), p, 1, zero, ne_fp)), congr(Nat, Nat, (v: Nat) => mul(Pow(p, add(Count(i, f, p), zero)), mul(Residual(i, f, p), v)), ChooseEq(f(i), p, 1, f(i)), f(i), chooseUnequal(f(i), p, 1, f(i), ne_fp)))))), eqDec(f(i), p)), len);

// A prime does not divide the empty product one.
def primeNotDividesOne: (p: Nat) => (hp: Prime(p)) => (_proof: Divides(p, 1)) => Empty = (p: Nat) => (hp: Prime(p)) => (p1: Divides(p, 1)) => notLtLe(1, p, fst(hp), divisorBound(p, 1, leRefl(1), p1));

// Distinct primes cannot divide one another.
def differentPrimesNotDivides: (p: Nat) => (q: Nat) => (hp: Prime(p)) => (hq: Prime(q)) => (ne: (_proof: Eq(Nat, q, p)) => Empty) => (_proof: Divides(p, q)) => Empty = (p: Nat) => (q: Nat) => (hp: Prime(p)) => (hq: Prime(q)) => (ne: (_proof: Eq(Nat, q, p)) => Empty) => (pq: Divides(p, q)) => ne(eqSymm(Nat, p, q, primeDividesPrime(p, q, hp, hq, pq)));


// ===== 14-uniqueness.mk =====
// Unique prime multiplicities, hence uniqueness up to reordering. No axioms.

// Removing p from one prime entry leaves either one or a different prime; p divides neither.
def residualFactorNotDivisible: (p: Nat) => (a: Nat) => (hp: Prime(p)) => (ha: Prime(a)) => (_proof: Divides(p, ChooseEq(a, p, 1, a))) => Empty = (p: Nat) => (a: Nat) => (hp: Prime(p)) => (ha: Prime(a)) => sumRec((_case: Sum(Eq(Nat, a, p), pi((_proof: Eq(Nat, a, p)) => Empty))) => pi((_proof: Divides(p, ChooseEq(a, p, 1, a))) => Empty), (ap: Eq(Nat, a, p)) => (div: Divides(p, ChooseEq(a, p, 1, a))) => primeNotDividesOne(p, hp, transportData((w: Nat) => Divides(p, w), ChooseEq(a, p, 1, a), 1, chooseEqual(a, p, 1, a, ap), div)), (ap_ne: (_proof: Eq(Nat, a, p)) => Empty) => (div: Divides(p, ChooseEq(a, p, 1, a))) => differentPrimesNotDivides(p, a, hp, ha, ap_ne, transportData((w: Nat) => Divides(p, w), ChooseEq(a, p, 1, a), a, chooseUnequal(a, p, 1, a, ap_ne), div)), eqDec(a, p));

// Every prefix of a prime sequence is a prime sequence.
def allPrimePrefix: (m: Nat) => (n: Nat) => (f: Sequence) => (bound: Le(m, n)) => (all: AllPrime(n, f)) => AllPrime(m, f) = (m: Nat) => (n: Nat) => (f: Sequence) => (bound: Le(m, n)) => (all: AllPrime(n, f)) => (i: Nat) => (im: Lt(i, m)) => all(i, ltLeTrans(i, m, n, im, bound));

// Euclid's lemma proves p never divides the product left after removing all copies of p.
def residualNotDivisible: (len: Nat) => (f: Sequence) => (p: Nat) => (hp: Prime(p)) => (all: AllPrime(len, f)) => (_proof: Divides(p, Residual(len, f, p))) => Empty = (len: Nat) => (f: Sequence) => (p: Nat) => (hp: Prime(p)) => natRec((v: Nat) => pi((all: AllPrime(v, f)) => (_proof: Divides(p, Residual(v, f, p))) => Empty), (all: AllPrime(zero, f)) => primeNotDividesOne(p, hp), (i: Nat) => (ih: (all: AllPrime(i, f)) => (_proof: Divides(p, Residual(i, f, p))) => Empty) => (all: AllPrime(succ(i), f)) => (div: Divides(p, mul(Residual(i, f, p), ChooseEq(f(i), p, 1, f(i))))) => sumRec((_case: Sum(Divides(p, Residual(i, f, p)), Divides(p, ChooseEq(f(i), p, 1, f(i))))) => Empty, (pR: Divides(p, Residual(i, f, p))) => ih(allPrimePrefix(i, succ(i), f, ltToLe(i, succ(i), ltSuccSelf(i)), all), pR), (pF: Divides(p, ChooseEq(f(i), p, 1, f(i)))) => residualFactorNotDivisible(p, f(i), hp, all(i, ltSuccSelf(i)), pF), euclidLemma(p, Residual(i, f, p), ChooseEq(f(i), p, 1, f(i)), hp, div)), len);

// If p^c*r=p^d*s and p divides neither residual, then c=d; induct and cancel p.
def primePowerCancel: (p: Nat) => (hp: Prime(p)) => (c: Nat) => (d: Nat) => (r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, c), r), mul(Pow(p, d), s))) => Eq(Nat, c, d) = (p: Nat) => (hp: Prime(p)) => (c: Nat) => natRec((v: Nat) => pi((d: Nat) => (r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, v), r), mul(Pow(p, d), s))) => Eq(Nat, v, d)), (d: Nat) => natRec((w: Nat) => pi((r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, zero), r), mul(Pow(p, w), s))) => Eq(Nat, zero, w)), (r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, zero), r), mul(Pow(p, zero), s))) => refl(Nat, zero), (j: Nat) => (ih: (r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, zero), r), mul(Pow(p, j), s))) => Eq(Nat, zero, j)) => (r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, zero), r), mul(Pow(p, succ(j)), s))) => emptyRec(Eq(Nat, zero, succ(j)), hr(transportData((w: Nat) => Divides(p, w), mul(Pow(p, succ(j)), s), r, eqTrans(Nat, mul(Pow(p, succ(j)), s), mul(1, r), r, eqSymm(Nat, mul(1, r), mul(Pow(p, succ(j)), s), e), mulOneLeft(r)), dividesMul(p, mul(p, Pow(p, j)), s, dividesMul(p, p, Pow(p, j), dividesRefl(p)))))), d), (ci: Nat) => (ih: (d: Nat) => (r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, ci), r), mul(Pow(p, d), s))) => Eq(Nat, ci, d)) => (d: Nat) => natRec((w: Nat) => pi((r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, succ(ci)), r), mul(Pow(p, w), s))) => Eq(Nat, succ(ci), w)), (r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, succ(ci)), r), mul(Pow(p, zero), s))) => emptyRec(Eq(Nat, succ(ci), zero), hs(transportData((w: Nat) => Divides(p, w), mul(Pow(p, succ(ci)), r), s, eqTrans(Nat, mul(Pow(p, succ(ci)), r), mul(1, s), s, e, mulOneLeft(s)), dividesMul(p, mul(p, Pow(p, ci)), r, dividesMul(p, p, Pow(p, ci), dividesRefl(p)))))), (j: Nat) => (unused: (r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, succ(ci)), r), mul(Pow(p, j), s))) => Eq(Nat, succ(ci), j)) => (r: Nat) => (s: Nat) => (hr: (_proof: Divides(p, r)) => Empty) => (hs: (_proof: Divides(p, s)) => Empty) => (e: Eq(Nat, mul(Pow(p, succ(ci)), r), mul(Pow(p, succ(j)), s))) => succCong(ci, j, ih(j, r, s, hr, hs, mulCancel(mul(Pow(p, ci), r), mul(Pow(p, j), s), p, primePositive(p, hp), eqTrans(Nat, mul(p, mul(Pow(p, ci), r)), mul(mul(p, Pow(p, ci)), r), mul(p, mul(Pow(p, j), s)), eqSymm(Nat, mul(mul(p, Pow(p, ci)), r), mul(p, mul(Pow(p, ci), r)), mulAssoc(p, Pow(p, ci), r)), eqTrans(Nat, mul(mul(p, Pow(p, ci)), r), mul(mul(p, Pow(p, j)), s), mul(p, mul(Pow(p, j), s)), e, mulAssoc(p, Pow(p, j), s)))))), d), c);

// Any two finite prime products with the same value contain every prime equally often.
def primeMultiplicityUnique: (L: Nat) => (F: Sequence) => (M: Nat) => (G: Sequence) => (allF: AllPrime(L, F)) => (allG: AllPrime(M, G)) => (e: Eq(Nat, Prod(L, F), Prod(M, G))) => (p: Nat) => (hp: Prime(p)) => Eq(Nat, Count(L, F, p), Count(M, G, p)) = (L: Nat) => (F: Sequence) => (M: Nat) => (G: Sequence) => (allF: AllPrime(L, F)) => (allG: AllPrime(M, G)) => (e: Eq(Nat, Prod(L, F), Prod(M, G))) => (p: Nat) => (hp: Prime(p)) => primePowerCancel(p, hp, Count(L, F, p), Count(M, G, p), Residual(L, F, p), Residual(M, G, p), residualNotDivisible(L, F, p, hp, allF), residualNotDivisible(M, G, p, hp, allG), eqTrans(Nat, mul(Pow(p, Count(L, F, p)), Residual(L, F, p)), Prod(L, F), mul(Pow(p, Count(M, G, p)), Residual(M, G, p)), eqSymm(Nat, Prod(L, F), mul(Pow(p, Count(L, F, p)), Residual(L, F, p)), productMultiplicity(L, F, p)), eqTrans(Nat, Prod(L, F), Prod(M, G), mul(Pow(p, Count(M, G, p)), Residual(M, G, p)), e, productMultiplicity(M, G, p))));


// ===== 15-fundamental-theorem.mk =====
// The complete fundamental theorem of arithmetic in this kernel.
// Existence supplies prime factors; uniqueness means equal multiplicities
// for every prime, allowing factor order to differ. No axioms.

def UniqueFactorization: (n: Nat) => Type(0) = (n: Nat) => Sigma((len: Nat) => Sigma((f: Sequence) => Sigma((_proof_: AllPrime(len, f)) => Sigma((_proof: Eq(Nat, Prod(len, f), n)) => pi((otherLen: Nat) => (other: Sequence) => (otherPrime: AllPrime(otherLen, other)) => (otherProduct: Eq(Nat, Prod(otherLen, other), n)) => (p: Nat) => (hp: Prime(p)) => Eq(Nat, Count(len, f, p), Count(otherLen, other, p)))))));

// Every natural greater than one has a prime factorization, and every other prime factorization has exactly the same multiplicities.
def fundamentalTheoremArithmetic: (n: Nat) => (greater_one: Lt(1, n)) => UniqueFactorization(n) = (n: Nat) => (greater_one: Lt(1, n)) => let factorization: Factorization(n) = primeFactorizationExists(n, greater_one); let L: Nat = fst(factorization); let F: Sequence = fst(snd(factorization)); pair(UniqueFactorization(n), L, pair(Sigma((sf: Sequence) => Sigma((_proof_: AllPrime(L, sf)) => Sigma((_proof: Eq(Nat, Prod(L, sf), n)) => pi((M: Nat) => (G: Sequence) => (allG: AllPrime(M, G)) => (prodG: Eq(Nat, Prod(M, G), n)) => (p: Nat) => (hp: Prime(p)) => Eq(Nat, Count(L, sf, p), Count(M, G, p)))))), F, pair(Sigma((_proof_: AllPrime(L, F)) => Sigma((_proof: Eq(Nat, Prod(L, F), n)) => pi((M: Nat) => (G: Sequence) => (allG: AllPrime(M, G)) => (prodG: Eq(Nat, Prod(M, G), n)) => (p: Nat) => (hp: Prime(p)) => Eq(Nat, Count(L, F, p), Count(M, G, p))))), fst(snd(snd(factorization))), pair(Sigma((_proof: Eq(Nat, Prod(L, F), n)) => pi((M: Nat) => (G: Sequence) => (allG: AllPrime(M, G)) => (prodG: Eq(Nat, Prod(M, G), n)) => (p: Nat) => (hp: Prime(p)) => Eq(Nat, Count(L, F, p), Count(M, G, p)))), snd(snd(snd(factorization))), (M: Nat) => (G: Sequence) => (allG: AllPrime(M, G)) => (prodG: Eq(Nat, Prod(M, G), n)) => (p: Nat) => (hp: Prime(p)) => primeMultiplicityUnique(L, F, M, G, fst(snd(snd(factorization))), allG, eqTrans(Nat, Prod(L, F), n, Prod(M, G), snd(snd(snd(factorization))), eqSymm(Nat, Prod(M, G), n, prodG)), p, hp)))));

// Specialize the universal theorem to 12.
def fundamentalTheoremFor12: UniqueFactorization(12) = fundamentalTheoremArithmetic(12, pair(Lt(1, 12), 10, refl(Nat, 12)));

// Specialize the universal theorem to 60.
def fundamentalTheoremFor60: UniqueFactorization(60) = fundamentalTheoremArithmetic(60, pair(Lt(1, 60), 58, refl(Nat, 60)));


// ===== 16-concrete-examples.mk =====
// Concrete prime factorizations, certified against the same universal definitions.

def DividesCheck: (d: Nat) => (n: Nat) => Nat = (d: Nat) => (n: Nat) => sumRec((_: Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty))) => Nat, (yes: Divides(d, n)) => 1, (no: (_proof: Divides(d, n)) => Empty) => zero, dividesDec(d, n));

// A computed zero from DividesCheck yields a full proof that d does not divide n.
def notDividesCheckSound: (d: Nat) => (n: Nat) => (h: Eq(Nat, DividesCheck(d, n), zero)) => (_proof: Divides(d, n)) => Empty = (d: Nat) => (n: Nat) => sumRec((choice: Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty))) => pi((h: Eq(Nat, sumRec((_case: Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty))) => Nat, (yes: Divides(d, n)) => 1, (no: (_proof: Divides(d, n)) => Empty) => zero, choice), zero)) => (_proof: Divides(d, n)) => Empty), (dn: Divides(d, n)) => (h: Eq(Nat, 1, zero)) => emptyRec(pi((_proof: Divides(d, n)) => Empty), succNotZero(zero, h)), (not_dn: (_proof: Divides(d, n)) => Empty) => (h: Eq(Nat, zero, zero)) => not_dn, dividesDec(d, n));

// A computed one from DividesCheck yields a full divisibility witness.
def dividesCheckSound: (d: Nat) => (n: Nat) => (h: Eq(Nat, DividesCheck(d, n), 1)) => Divides(d, n) = (d: Nat) => (n: Nat) => sumRec((choice: Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty))) => pi((h: Eq(Nat, sumRec((_case: Sum(Divides(d, n), pi((_proof: Divides(d, n)) => Empty))) => Nat, (yes: Divides(d, n)) => 1, (no: (_proof: Divides(d, n)) => Empty) => zero, choice), 1)) => Divides(d, n)), (dn: Divides(d, n)) => (h: Eq(Nat, 1, 1)) => dn, (not_dn: (_proof: Divides(d, n)) => Empty) => (h: Eq(Nat, zero, 1)) => emptyRec(Divides(d, n), zeroNotSucc(zero, h)), dividesDec(d, n));

// Primality of 2 proved by bounded divisor cases; proper divisors are rejected by checked division.
def primeTwo: Prime(2) = pair(Prime(2), pair(Lt(1, 2), 0, refl(Nat, 2)), (divisor: Nat) => (division_witness: Divides(divisor, 2)) => let bound2: Le(divisor, 2) = divisorBound(divisor, 2, pair(Le(1, 2), 1, refl(Nat, 2)), division_witness); sumRec((_case: Sum(Le(divisor, 1), Eq(Nat, divisor, 2))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 2)), (bound1: Le(divisor, 1)) => sumRec((_case: Sum(Le(divisor, 0), Eq(Nat, divisor, 1))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 2)), (bound0: Le(divisor, 0)) => emptyRec(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 2)), positiveNeZero(divisor, divisorPositive(divisor, 2, pair(Le(1, 2), 1, refl(Nat, 2)), division_witness), leZeroEq(divisor, bound0))), (divisor_eq: Eq(Nat, divisor, 1)) => inl(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 2)), divisor_eq), leSuccCases(divisor, 0, bound1)), (divisor_eq: Eq(Nat, divisor, 2)) => inr(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 2)), divisor_eq), leSuccCases(divisor, 1, bound2)));

// Primality of 3 proved by bounded divisor cases; proper divisors are rejected by checked division.
def primeThree: Prime(3) = pair(Prime(3), pair(Lt(1, 3), 1, refl(Nat, 3)), (divisor: Nat) => (division_witness: Divides(divisor, 3)) => let bound3: Le(divisor, 3) = divisorBound(divisor, 3, pair(Le(1, 3), 2, refl(Nat, 3)), division_witness); sumRec((_case: Sum(Le(divisor, 2), Eq(Nat, divisor, 3))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 3)), (bound2: Le(divisor, 2)) => sumRec((_case: Sum(Le(divisor, 1), Eq(Nat, divisor, 2))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 3)), (bound1: Le(divisor, 1)) => sumRec((_case: Sum(Le(divisor, 0), Eq(Nat, divisor, 1))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 3)), (bound0: Le(divisor, 0)) => emptyRec(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 3)), positiveNeZero(divisor, divisorPositive(divisor, 3, pair(Le(1, 3), 2, refl(Nat, 3)), division_witness), leZeroEq(divisor, bound0))), (divisor_eq: Eq(Nat, divisor, 1)) => inl(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 3)), divisor_eq), leSuccCases(divisor, 0, bound1)), (divisor_eq: Eq(Nat, divisor, 2)) => emptyRec(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 3)), (notDividesCheckSound(2, 3, refl(Nat, zero)), transportData((w: Nat) => Divides(w, 3), divisor, 2, divisor_eq, division_witness))), leSuccCases(divisor, 1, bound2)), (divisor_eq: Eq(Nat, divisor, 3)) => inr(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 3)), divisor_eq), leSuccCases(divisor, 2, bound3)));

// Primality of 5 proved by bounded divisor cases; proper divisors are rejected by checked division.
def primeFive: Prime(5) = pair(Prime(5), pair(Lt(1, 5), 3, refl(Nat, 5)), (divisor: Nat) => (division_witness: Divides(divisor, 5)) => let bound5: Le(divisor, 5) = divisorBound(divisor, 5, pair(Le(1, 5), 4, refl(Nat, 5)), division_witness); sumRec((_case: Sum(Le(divisor, 4), Eq(Nat, divisor, 5))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), (bound4: Le(divisor, 4)) => sumRec((_case: Sum(Le(divisor, 3), Eq(Nat, divisor, 4))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), (bound3: Le(divisor, 3)) => sumRec((_case: Sum(Le(divisor, 2), Eq(Nat, divisor, 3))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), (bound2: Le(divisor, 2)) => sumRec((_case: Sum(Le(divisor, 1), Eq(Nat, divisor, 2))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), (bound1: Le(divisor, 1)) => sumRec((_case: Sum(Le(divisor, 0), Eq(Nat, divisor, 1))) => Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), (bound0: Le(divisor, 0)) => emptyRec(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), positiveNeZero(divisor, divisorPositive(divisor, 5, pair(Le(1, 5), 4, refl(Nat, 5)), division_witness), leZeroEq(divisor, bound0))), (divisor_eq: Eq(Nat, divisor, 1)) => inl(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), divisor_eq), leSuccCases(divisor, 0, bound1)), (divisor_eq: Eq(Nat, divisor, 2)) => emptyRec(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), (notDividesCheckSound(2, 5, refl(Nat, zero)), transportData((w: Nat) => Divides(w, 5), divisor, 2, divisor_eq, division_witness))), leSuccCases(divisor, 1, bound2)), (divisor_eq: Eq(Nat, divisor, 3)) => emptyRec(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), (notDividesCheckSound(3, 5, refl(Nat, zero)), transportData((w: Nat) => Divides(w, 5), divisor, 3, divisor_eq, division_witness))), leSuccCases(divisor, 2, bound3)), (divisor_eq: Eq(Nat, divisor, 4)) => emptyRec(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), (notDividesCheckSound(4, 5, refl(Nat, zero)), transportData((w: Nat) => Divides(w, 5), divisor, 4, divisor_eq, division_witness))), leSuccCases(divisor, 3, bound4)), (divisor_eq: Eq(Nat, divisor, 5)) => inr(Sum(Eq(Nat, divisor, 1), Eq(Nat, divisor, 5)), divisor_eq), leSuccCases(divisor, 4, bound5)));

// 12 = 2 * 2 * 3.
def twelveFactors: Sequence = Cons(2, Cons(2, Cons(3, (i: Nat) => zero)));
// Every in-range entry is a prime, including repeated entries.
def twelveAllPrime: AllPrime(3, twelveFactors) = allPrimeCons(2, 2, Cons(2, Cons(3, (i: Nat) => zero)), primeTwo, allPrimeCons(1, 2, Cons(3, (i: Nat) => zero), primeTwo, allPrimeCons(0, 3, (i: Nat) => zero, primeThree, allPrimeEmpty((i: Nat) => zero))));

check(refl(Nat, Prod(3, twelveFactors))): Eq(Nat, Prod(3, twelveFactors), 12);
// 12 = 3 * 2 * 2.
def twelveReorderedFactors: Sequence = Cons(3, Cons(2, Cons(2, (i: Nat) => zero)));
// Every in-range entry is a prime, including repeated entries.
def twelveReorderedAllPrime: AllPrime(3, twelveReorderedFactors) = allPrimeCons(2, 3, Cons(2, Cons(2, (i: Nat) => zero)), primeThree, allPrimeCons(1, 2, Cons(2, (i: Nat) => zero), primeTwo, allPrimeCons(0, 2, (i: Nat) => zero, primeTwo, allPrimeEmpty((i: Nat) => zero))));

check(refl(Nat, Prod(3, twelveReorderedFactors))): Eq(Nat, Prod(3, twelveReorderedFactors), 12);
// 60 = 2 * 2 * 3 * 5.
def sixtyFactors: Sequence = Cons(2, Cons(2, Cons(3, Cons(5, (i: Nat) => zero))));
// Every in-range entry is a prime, including repeated entries.
def sixtyAllPrime: AllPrime(4, sixtyFactors) = allPrimeCons(3, 2, Cons(2, Cons(3, Cons(5, (i: Nat) => zero))), primeTwo, allPrimeCons(2, 2, Cons(3, Cons(5, (i: Nat) => zero)), primeTwo, allPrimeCons(1, 3, Cons(5, (i: Nat) => zero), primeThree, allPrimeCons(0, 5, (i: Nat) => zero, primeFive, allPrimeEmpty((i: Nat) => zero)))));

check(refl(Nat, Prod(4, sixtyFactors))): Eq(Nat, Prod(4, sixtyFactors), 60);
// Specialize uniqueness: reordering 2,2,3 does not change the multiplicity of 2.
def twelveSameMultiplicityOfTwo: Eq(Nat, Count(3, twelveFactors, 2), Count(3, twelveReorderedFactors, 2)) = primeMultiplicityUnique(3, twelveFactors, 3, twelveReorderedFactors, twelveAllPrime, twelveReorderedAllPrime, eqTrans(Nat, Prod(3, twelveFactors), 12, Prod(3, twelveReorderedFactors), refl(Nat, 12), refl(Nat, 12)), 2, primeTwo);

check(refl(Nat, Count(3, twelveFactors, 2))): Eq(Nat, Count(3, twelveFactors, 2), 2);
check(refl(Nat, Count(3, twelveFactors, 3))): Eq(Nat, Count(3, twelveFactors, 3), 1);
check(refl(Nat, Count(3, twelveFactors, 5))): Eq(Nat, Count(3, twelveFactors, 5), zero);

// Larger power identities exercise bounded Rust/C# ring normalization.
def ringPowerBinomialCube: (a: Nat) => (b: Nat) => Eq(Nat, Pow(add(a, b), 3), add(add(Pow(a, 3), mul(3, mul(Pow(a, 2), b))), add(mul(3, mul(a, Pow(b, 2))), Pow(b, 3)))) = intro(intro(ring));
def ringPowerProductCube: (a: Nat) => (b: Nat) => Eq(Nat, Pow(mul(a, b), 3), mul(Pow(a, 3), Pow(b, 3))) = intro(intro(ring));

