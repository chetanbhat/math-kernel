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

