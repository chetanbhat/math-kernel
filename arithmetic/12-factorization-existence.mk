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

