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
