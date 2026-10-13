#import "reading.typ": checkpoint, intuition, recap

= Prime Factorization: A Complete Theorem

#intuition[
Let's factor the number 12 by hand at the kitchen table:
- $12 = 2 * 6$ (peel off prime factor 2; 6 is left over).
- $6 = 2 * 3$ (peel off prime factor 2; 3 is left over).
- $3 = 3 * 1$ (peel off prime factor 3; 1 is left over).
- At 1, we stop! The empty list has product 1.

Reading our primes off the page gives: `[2, 2, 3]`.
That is *existence*: as long as a number is greater than 1, you can find a prime
divisor, divide it out, and recurse on the smaller quotient. Because numbers
cannot decrease forever, this process is guaranteed to terminate.

Now comes *uniqueness*: could your friend Bob come along with a *different* list
of primes—say, `[5, 7]`—and also multiply them to get 12?
Of course not! If you count the 2s, there are two of them. If you count the 3s,
there is one. Any valid prime factorization of 12 must have exactly two 2s,
one 3, and zero of any other prime.

The entire 163-declaration proof in this chapter is simply teaching our tiny
kernel to carry out those two kitchen-table paragraphs with mathematical rigor!
]

#recap[
*Existence:* keep peeling off prime factors until you reach 1.
*Uniqueness:* count how many times each prime appears, and show the counts must
match on both sides.
That is the entire Fundamental Theorem of Arithmetic.
]

When programmers first see a tiny proof kernel like ours, a healthy dose of
skepticism is natural.

"Sure," they say, "it's cute that you can verify $1 + 1 = 2$ and prove that an
identity function works. But can this tiny machine handle *genuine mathematics*?
Could it check a deep, historical theorem from number theory—without using any
external libraries, without cheating, and without adding new axioms?"

In this chapter, we answer with an emphatic, resounding: *Yes!*

We are going to put our tiny kernel through its ultimate test: verifying the
*Fundamental Theorem of Arithmetic*, first proved in Euclid's *Elements* over
two thousand years ago:

*Every natural number greater than one can be written as a product of prime
numbers, and this prime factorization is unique up to the order of the factors.*

The complete proof lives in `examples/prime-factorization.mk`.
It contains 163 definitions and theorems.
It uses *zero axioms*. Every single property of arithmetic—from basic addition
laws to Euclid's lemma—is proved completely from scratch inside the kernel!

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

Look at that definition!
To prove that 3 divides 12, you don't just wave your hands. You construct a pair:
- The first element is the quotient: `4`.
- The second element is evidence that `mul 3 4` equals `12`!

Because the pair actually stores the quotient $q$, `Divides d n` lives in `Type 0`.
It is computational data, not just an abstract truth.

Now we can define what it means for a number $p$ to be *prime*:

```lisp
(def Prime (pi (p : Nat) (Type 0))
  (lam (p : Nat)
    (Sigma (positive : (Lt 1 p))
      (pi (d : Nat) (pi (dp : (Divides d p))
        (Sum (Eq Nat d 1) (Eq Nat d p)))))))
```

Let's read this signature together:
1. $p$ must be strictly greater than 1 (`Lt 1 p`).
2. For *every* possible divisor $d$, and for *any* proof `dp` that $d$ divides $p$,
   the divisor $d$ must equal 1 *or* $d$ must equal $p$!

Notice that this is a universal claim: it quantifies over all potential divisors
$d$. It is not a hardcoded list of numbers that we arbitrarily decided to call
prime.

== Why All the Supporting Arithmetic?

If you open `examples/prime-factorization.mk`, you will notice that the file is
several thousand lines long. Why?

In informal mathematics, a professor stands at a blackboard and says: "Now cancel
the nonzero factor from both sides, and by Euclid's lemma we are done."
The students nod, and the lecture continues.

Our kernel, however, has zero common sense! It doesn't know that multiplication
is associative. It doesn't know that if $a * b = a * c$ with $a > 0$, then $b = c$.
It doesn't know that a prime dividing a product must divide one of the factors.
Every single one of those foundational facts must be built from the ground up!

The library builds this intellectual pyramid in seven deliberate stages:

#table(
  columns: (1fr, 1fr),
  [*Mathematical ingredient*], [*Why the next stage depends on it*],
  [Addition and multiplication laws], [Rearrange terms ($a * b = b * a$) without changing values.],
  [Order and strong induction], [Prove that recursing on a smaller number always terminates.],
  [Division with remainder], [Given $a$ and $b$, find quotient $q$ and remainder $r < b$.],
  [Bézout's identity (GCD)], [Express the greatest common divisor as a combination of inputs.],
  [Euclid's lemma], [Prove that if a prime $p$ divides $a * b$, it must divide $a$ or $b$.],
  [Prime decision procedure], [Given any $n > 1$, decide if $n$ is prime or find proper factors.],
  [Finite prime products], [Assemble the final existence and uniqueness theorems!],
)

Notice how each row stands firmly on the shoulders of the row before it.
If any step feels tricky, the missing piece is always in the preceding row!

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
- If $c > d$, we can divide both sides by $p^d$, leaving $p^{c-d} * r = s$.
  This implies that $p$ divides $s$!
  *Contradiction!* We already proved that $p$ does not divide $s$!
- If $d > c$, the same contradiction shows that $p$ divides $r$!
- Therefore, $c$ must equal $d$!

The prime $p$ appears the exact same number of times in both factorizations!
And since this argument applies to *every possible prime*, Alice and Bob's
factorizations must have identical multiplicities everywhere!

== Representing Lists Without a List Datatype

Here is a fun engineering puzzle: our kernel does not have a built-in `List`
datatype! How can we represent a list of prime factors?

We use a classic functional programming trick:
*A list of length $L$ is just a function from indices to values!*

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

== Running the Theorem Yourself

Let's run the complete theorem! From your repository root:

```sh
cargo run -- examples/prime-factorization.mk
```

The terminal prints a continuous waterfall of 163 `ok` lines.
Near the end of the file, you will find concrete certificates for 12 and 60:

```lisp
(check (refl Nat (Prod 3 twelveFactors))
       (Eq Nat (Prod 3 twelveFactors) 12))

(check (refl Nat (Count 3 twelveFactors 2))
       (Eq Nat (Count 3 twelveFactors 2) 2))
```

The first checks that the product of our factors is 12.
The second checks that the prime 2 appears with multiplicity 2!

=== The Untrusted Script Generator

Where did all 163 proof terms come from?
They were generated by a Python script: `scripts/generate_arithmetic.py`.

The script handles the repetitive bookkeeping of algebraic rewrites (like
expanding associative laws).
Crucially, *the Python script is completely untrusted!*
It does not add any new inference rules. The kernel doesn't care whether a human
or a Python script wrote the proof; it checks every single term from scratch!

To prove that the kernel isn't just a rubber stamp, our test suite includes
deliberately invalid proofs:
- `tests/fixtures/prime-four.mk` tries to claim that 4 is prime. The kernel
  instantly catches the fraud and rejects it because $2 \mid 4$!
- Another test claims that the factors of 12 multiply to 13. The kernel rejects
  it on the spot!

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
