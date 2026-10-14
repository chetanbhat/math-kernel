#import "reading.typ": checkpoint, intuition, recap

= Prime Factorization: A Complete Theorem

#intuition[
Consider factoring 12 into prime components:
- $12 = 2 * 6$ (extract prime factor 2; remainder quotient 6).
- $6 = 2 * 3$ (extract prime factor 2; remainder quotient 3).
- $3 = 3 * 1$ (extract prime factor 3; remainder quotient 1).
- At 1, the process terminates with the empty sequence (product 1).

The resulting prime factors are `[2, 2, 3]`.
*Existence* establishes that every natural number greater than 1 decomposes into
such a sequence of primes.
*Uniqueness* establishes that any two valid prime factorizations of the same number
contain identical prime factors with identical multiplicities.

The 163-declaration formalization in this chapter formalizes both properties
with full mechanical rigor.
]

#recap[
*Existence:* recursively factor out prime divisors until reaching 1.
*Uniqueness:* compare multiplicities of each prime on both sides.
Together, these establish the Fundamental Theorem of Arithmetic.
]

A proof assistant must be capable of verifying non-trivial mathematics without
ad-hoc extensions, heuristics, or unproven assumptions.

In this chapter, we test our kernel against a classical benchmark: the
*Fundamental Theorem of Arithmetic*, first formulated in Euclid's *Elements*:

*Every natural number greater than one can be written as a product of prime
numbers, and this prime factorization is unique up to the order of the factors.*

The complete proof lives in `examples/prime-factorization.mk`.
It contains 163 definitions and theorems.
It uses *zero axioms*. Every mathematical property—from algebraic laws of
semirings to Euclid's lemma—is verified from first principles.

== Making the Claim Tangible

Let's look at two familiar numbers:

```text
12 = 2 * 2 * 3
60 = 2 * 2 * 3 * 5
```

Writing down those equations is easy enough. But if you want to turn that intuition
into a certified theorem, you have three distinct obligations:

1. *Existence:* For any number $n > 1$, you must actually construct a list of
   factors whose product equals $n$.
2. *Primality:* You must provide mathematical evidence that every single number
   in that list is genuinely prime (for instance, $12 = 4 * 3$ is not a prime
   factorization because 4 is composite).
3. *Uniqueness:* You must prove that if *anyone else* ever produces a prime
   factorization of $n$, their list will contain the exact same primes with the
   exact same counts!

Order doesn't matter: `[2, 2, 3]` and `[3, 2, 2]` represent the same factorization.
Repetition matters: `[2, 3]` is an entirely different factorization (its product
is 6, not 12).

== Divisibility is a Quotient with Evidence

Before we can define what a prime is, we need to teach the kernel what it means
for one number to *divide* another.

In grade school, you say: "$d$ divides $n$ if there is an integer $q$ such that
$d * q = n$."
In our kernel, we express that statement using a dependent pair (`Sigma`):

```text
Divides d n = Sigma (q : Nat). Eq Nat (mul d q) n
```

In this formulation, establishing that 3 divides 12 requires constructive evidence
in the form of a pair:
- The first element is the quotient: `4`.
- The second element is evidence that `mul 3 4` equals `12`.

Because the pair stores the quotient $q$, `Divides d n` lives in `Type 0` as data
carrying a computational witness.

Now we can define what it means for a number $p$ to be *prime*:

```lisp
(def Prime (pi (p : Nat) (Type 0))
  (lam (p : Nat)
    (Sigma (positive : (Lt 1 p))
      (pi (d : Nat) (pi (dp : (Divides d p))
        (Sum (Eq Nat d 1) (Eq Nat d p)))))))
```

Let's read this signature:
1. $p$ must be strictly greater than 1 (`Lt 1 p`).
2. For every possible divisor $d$ and evidence `dp` that $d$ divides $p$,
   $d$ must equal 1 or $d$ must equal $p$.

Notice that this is a universal claim: it quantifies over all potential divisors
$d$, rather than testing a hardcoded list of numbers.

== Why All the Supporting Arithmetic?

If you open `examples/prime-factorization.mk`, you will notice that the file is
several thousand lines long. Why?

In informal mathematics, textbook proofs routinely leave algebraic manipulations,
cancellation laws, and intermediate steps to the reader as obvious.
In a proof kernel, however, every algebraic equality and lemma must be justified
explicitly from first principles: associativity, commutativity, cancellation,
and Euclid's lemma.

The arithmetic formalization builds this foundation in seven sequential stages:

#table(
  columns: (1fr, 1fr),
  [*Mathematical ingredient*], [*Why the next stage depends on it*],
  [Addition and multiplication laws], [Rearrange terms ($a * b = b * a$) without changing values.],
  [Order and strong induction], [Prove that recursing on a smaller number always terminates.],
  [Division with remainder], [Given $a$ and $b$, find quotient $q$ and remainder $r < b$.],
  [Bézout's identity (GCD)], [Express the greatest common divisor as a combination of inputs.],
  [Euclid's lemma], [Prove that if a prime $p$ divides $a * b$, it must divide $a$ or $b$.],
  [Prime decision procedure], [Given any $n > 1$, decide if $n$ is prime or find proper factors.],
  [Finite prime products], [Assemble the final existence and uniqueness theorems.],
)

Each stage builds directly upon the lemmas proved in the preceding stages.

== The Existence Argument: Making Progress

To prove that every number $n > 1$ has a prime factorization, we use
*strong induction* on $n$.

Standard induction lets you assume a property holds for $n - 1$.
Strong induction lets you assume the property holds for *all* numbers smaller
than $n$!

Here is the algorithm:
1. If $n = 1$, return the empty product (product is 1).
2. If $n > 1$, use our prime decision procedure. Either $n$ is prime, or it has
   a proper prime divisor $p$ with quotient $k$ ($n = p * k$).
3. Because $p > 1$, the quotient $k$ is strictly smaller than $n$ ($k < n$).
4. By strong induction, we already know how to factor $k$!
5. Factor $k$, prepend $p$ to the front of the list, and we are done!

Let's watch this unroll for 12:

```text
12 = 2 * 6       (peel off 2; factor the smaller number 6)
 6 = 2 * 3       (peel off 2; factor the smaller number 3)
 3 = 3 * 1       (peel off 3; factor the smaller number 1)
 1 = empty       (base case: empty product)
```

As the recursion unwinds, it prepends the primes: `3`, then `2`, then `2`,
producing `[2, 2, 3]`.

== The Uniqueness Argument: Counting Multiplicities

Now comes the hard part: how do we prove that prime factorizations are *unique*?

Suppose Alice and Bob factor the exact same number $n$.
Alice gets a list of primes, and Bob gets a list of primes:

```text
Alice's product:   p1 * p2 * ... * pk
Bob's product:     q1 * q2 * ... * qm
```

How do we prove their lists contain the exact same primes, even if they wrote
them in a different order?

Here is the strategy: pick any prime $p$ (say, 2).
Count how many times $p$ appears in Alice's list (call it $c$), and multiply all
the other primes together into a "residual product" $r$:

```text
Alice's number = p^c * r      (where p does NOT divide r)
Bob's number   = p^d * s      (where p does NOT divide s)
```

Because both factorizations equal $n$, we know:

```text
p^c * r = p^d * s
```

Now we compare the exponents $c$ and $d$:
- If $c > d$, dividing both sides by $p^d$ leaves $p^{c-d} * r = s$, implying
  that $p$ divides $s$. This contradicts the fact that $p$ does not divide $s$.
- If $d > c$, symmetric reasoning implies that $p$ divides $r$, which is likewise
  contradictory.
- Therefore, $c = d$.

The prime $p$ appears with identical multiplicity in both factorizations.
Because this holds for every prime $p$, the two factorizations are identical.

== Representing Lists Without a Built-in Datatype

Because our kernel does not include a built-in `List` inductive type, sequences
are encoded functionally:
*A finite sequence of length $L$ is represented as a function from index to value.*

```text
length = 3
f(0)   = 2
f(1)   = 2
f(2)   = 3
```

A sequence is simply a pair: an integer `len : Nat`, and a function
`f : Nat -> Nat`.
Any index beyond `len` is ignored.

A `Factorization n` is then a bundle containing:
- The length `len`.
- The index function `f`.
- Evidence that for every index $i < "len"$, $f(i)$ is prime (`AllPrime len f`).
- An equality proof that the product of all elements equals $n$ (`Prod len f = n`).

The final theorem statement in `examples/prime-factorization.mk` looks like this:

```text
fundamentalTheoremArithmetic :
  (n : Nat) -> (greater_one : Lt 1 n) -> UniqueFactorization n
```

It is a single, universal dependent function. For *any* natural number $n$,
provided with evidence that $n > 1$, it hands back a unique prime factorization.

== Verifying the Theorem

To verify the complete theorem, run:

```sh
cargo run -- examples/prime-factorization.mk
```

The terminal verifies all 163 declarations sequentially.
Near the end of the file, concrete certificates verify factorizations for 12
and 60:

```lisp
(check (refl Nat (Prod 3 twelveFactors))
       (Eq Nat (Prod 3 twelveFactors) 12))

(check (refl Nat (Count 3 twelveFactors 2))
       (Eq Nat (Count 3 twelveFactors 2) 2))
```

The first checks that the product of the factors is 12.
The second checks that the prime 2 appears with multiplicity 2.

=== Code Generation and Untrusted Proofs

The 163 proof terms were generated by `scripts/generate_arithmetic.py`, which
automates the repetitive assembly of algebraic rewrites.

Crucially, the generator script is completely outside the trusted computing base.
It introduces no axioms and no new inference rules. The kernel checks every term
and every typing premise from first principles regardless of how the term was
constructed.

To verify that the kernel rejects invalid arguments, the test suite includes
negative tests:
- `tests/fixtures/prime-four.mk` attempts to certify that 4 is prime; the kernel
  rejects the term because 4 has proper divisor 2.
- An invalid certificate claiming that the factors of 12 multiply to 13 is rejected
  by conversion mismatch.

#checkpoint[
If two factorizations both multiply to 12 and contain only prime numbers, why
do we still need Euclid's lemma to prove uniqueness?

*Answer:* Because without Euclid's lemma, we couldn't rule out the possibility
that some other combination of primes (like $p_1 * p_2$) could multiply to the
exact same product without containing any of the original factors. Euclid's
lemma guarantees that a prime dividing a product must divide one of the factors,
locking down the multiplicities.
]

Sources: See `arithmetic/README.md` for the roadmap;
`arithmetic/15-fundamental-theorem.mk` for the final proof assembly;
and `examples/prime-factorization.mk` for the complete standalone file.
