#import "reading.typ": checkpoint, intuition, recap

= Prime factorization: a complete theorem

#intuition[
Start with 12, by hand, and the whole chapter is just "do this for
every number, and prove it always works." Existence first:
`12 = 2 * 6`, then `6 = 2 * 3`, then `3 = 3 * 1`, and `1` needs no
factors. Reading the primes off gives `[2, 2, 3]`. The proof below
does exactly this for an unknown `n`: find one prime factor, recurse
on the smaller leftover, and stop at 1. Strong induction is the
promise that "recurse on something smaller" cannot loop forever.
Uniqueness then asks a separate question: could a *different* list,
say `[3, 2, 2]`, give the same 12? Count the 2s on both sides (two
and two), count the 3s (one and one), and so on for every prime;
Euclid's lemma is what lets counting settle it. The large library
exists only because the kernel must be taught each school-level fact
(cancel, divide, compare sizes) once, from scratch, before it can
follow these two paragraphs. Read the two paragraphs again after the
ingredient table; they are the theorem.
]

#recap[
Existence: keep peeling off one prime factor until 1 remains.
Uniqueness: every prime appears the same number of times on both
sides. Two sentences; the rest of the chapter proves them carefully.
]

We are ready for a theorem whose content you might recognize from school:
every natural number greater than one is a product of primes, and those
prime factors are unique apart from their order. This is the *fundamental
theorem of arithmetic*. Here we prove both parts in our own mini-kernel.

The result is in `examples/prime-factorization.mk`. Its proof uses the
same `natRec`, `eqRec`, functions, and pairs we have already studied.
There are no axiom declarations in the example, and no external proof
assistant is involved. The supporting library is much longer than the
final theorem because it builds the arithmetic facts we normally take
for granted.

== First, make the claim tangible

Consider twelve and sixty:

```text
12 = 2 * 2 * 3
60 = 2 * 2 * 3 * 5
```

These equations alone establish neither primality nor uniqueness.
Writing `12 = 4 * 3` also gives a correct product, but four is not
prime. And even after checking that two and three are prime, we still
need an argument that some entirely different prime factorization
cannot produce twelve.

The theorem therefore has three obligations: supply factors, prove each
factor is prime, and prove every other prime factorization has the same
factors with the same repetitions. Order is allowed to change:
`[2, 2, 3]` and `[3, 2, 2]` represent the same factorization. Repetition
matters: `[2, 3]` is a different one.

We work with natural numbers, so the statement concerns positive
integers greater than one. One has the empty product as a convenient
base case. Zero is excluded: no finite product of positive primes is
zero.

== Divisibility is a quotient with evidence

To say that `d` divides `n`, supply a number `q` such that `d*q = n`.
This is a dependent pair rather than a special trusted arithmetic test:

```text
Divides d n = Sigma (q : Nat). Eq Nat (mul d q) n
```

For `3` dividing `12`, the witness is `4`; multiplication checks the
required equation. In a general proof, the equality evidence may itself
come from induction or transport. The definition works uniformly for
concrete and symbolic numbers.

Because its quotient can be projected, `Divides d n` lives in `Type 0`.
The same applies to `Le`, primality certificates, and factorizations:
these types contain computational witnesses as well as equality proofs.

A prime is then defined in the usual way:

```lisp
(def Prime (pi (p : Nat) (Type 0))
  (lam (p : Nat)
    (Sigma (positive : (Lt 1 p))
      (pi (d : Nat) (pi (dp : (Divides d p))
        (Sum (Eq Nat d 1) (Eq Nat d p)))))))
```

Read the pair of requirements separately. The number must exceed one.
Then, for *any* divisor `d`, the result must establish `d = 1` or
`d = p`. This is a universal proposition, not a hardcoded list of
numbers that we choose to call prime.

== Why all the supporting arithmetic?

Read this table top to bottom as a teaching order, not a checklist.
Row 1 teaches rearrangement (`a + b = b + a` and friends) because
every later row needs to shuffle equations without changing their
value. Only then can row 2 compare sizes, row 3 divide, and so on.
Each row is usable the moment it is proved, and no row looks ahead.
If a later proof feels mysterious, the missing idea is almost always
one specific earlier row; the "What the next stage uses it for"
column tells you which one to revisit.

An informal proof can say "cancel the nonzero factor" and move on.
Our checker needs evidence that cancellation is valid. It cannot use
ordinary mathematical intuition as another inference rule.

The library builds its foundations in this order:

#table(
  columns: (1fr, 1fr),
  [*Ingredient*], [*What the next stage uses it for*],
  [Addition and multiplication laws], [Rearrange equalities without changing their value.],
  [Order and strong induction], [Recurse on a smaller number with evidence that it is smaller.],
  [Division with remainder], [Obtain a quotient and a remainder bounded by the divisor.],
  [Bézout certificates], [Relate a common divisor to combinations of the two inputs.],
  [Euclid's lemma], [A prime dividing a product must divide a factor.],
  [Prime/composite decision], [Produce either a primality proof or two proper factors.],
  [Finite prime products], [Assemble existence and compare multiplicities.],
)

These are general theorems about arbitrary naturals. Concrete
calculations at the end of the file exercise them, but do not replace
them.

== The existence argument: keep making progress

Use strong induction on `n`. Its hypothesis gives us factorizations for
all smaller positive numbers. There are two useful cases:

1. If `n = 1`, return the empty factor sequence.
2. If `n > 1`, find a prime divisor `p` with quotient `k`, so `n = p*k`.
   Prove `k` is positive and smaller than `n`. Use the induction
   hypothesis to factor `k`, then prepend `p`.

Why is the quotient smaller? A prime exceeds one, so multiplying a
positive number by that prime increases it. This fact is established
using the library's order and multiplication lemmas. It is the reason
the recursive proof makes progress.

For twelve, the shape is easy to see:

```text
12 = 2 * 6       factor the smaller number 6
 6 = 2 * 3       factor the smaller number 3
 3 = 3 * 1       factor the base number 1
 1 = empty product
```

Prepending the primes on the way back produces `[2, 2, 3]`. The
universal proof does not depend on knowing this particular sequence
in advance.

Finding a prime divisor is itself proved by strong induction. A bounded
search either proves `n` is prime or supplies a proper divisor and its
cofactor, both greater than one. In the second case, find a prime divisor
of the smaller divisor and use transitivity of divisibility. The search
is justified by a theorem that every divisor of a positive `n` is at
most `n`.

== The uniqueness argument: count each prime

Fix one prime `p`. Given a finite prime sequence, count how often `p`
appears and multiply all the remaining entries. We prove:

```text
original product = p^count * residual product
```

For twelve, the decomposition depends on which prime we select:

#table(
  columns: (auto, auto, auto, auto),
  [*Selected p*], [*Count*], [*Residual*], [*Decomposition*],
  [2], [2], [3], [`12 = 2^2 * 3`],
  [3], [1], [4], [`12 = 3^1 * 4`],
  [5], [0], [12], [`12 = 5^0 * 12`],
)

The residual contains no copies of `p`. More strongly, `p` does not
divide its product. Here is where Euclid's lemma matters: if `p`
divided the residual product, it would have to divide one of its prime
entries. A prime dividing another prime must equal it, contradicting
our removal of all copies of `p`.

Now suppose two factorizations produce the same number:

```text
p^c * r = p^d * s
p does not divide r or s
```

If both exponents are positive, cancel one factor of `p` and continue
by induction. If one exponent reaches zero before the other, the
remaining equation says that `p` divides the residual on that side.
That contradicts the residual property. So the exponents must have
been equal.

Apply this argument to *every prime*. Each occurs equally often in
both factorizations. That is our formal representation of uniqueness
up to reordering. We compare multiplicities rather than requiring the
functions storing the sequences to be identical.

== How a finite sequence fits the tiny language

The kernel has no user-declared list datatype. We represent a sequence
by a length and a function from indices to values:

```text
length = 3
f 0 = 2
f 1 = 2
f 2 = 3
```

Only indices below the length contribute to a product or a count.
Values outside that range are irrelevant. `AllPrime len f` requests
primality evidence for every in-range entry. `Factorization n` stores
a length, a function, that evidence, and an equation showing its product
is `n`.

`UniqueFactorization n` adds a further obligation: for any other prime
sequence producing `n`, and for every prime `p`, the counts agree. The
final theorem has this shape:

```text
fundamentalTheoremArithmetic :
  (n : Nat) -> (greater_one : Lt 1 n) -> UniqueFactorization n
```

It quantifies over all eligible naturals. There is no fixed upper bound
on `n` in the statement. The kernel validates one proof function, rather
than testing the claim separately at infinitely many inputs.

== Run the proof, then inspect the small examples

From the repository root:

```sh
cargo run -- examples/prime-factorization.mk
```

The standalone file checks 163 declarations. Near its end, the named
sequences and their primality evidence make concrete checks readable:

```lisp
(check (refl Nat (Prod 3 twelveFactors))
       (Eq Nat (Prod 3 twelveFactors) 12))
(check (refl Nat (Count 3 twelveFactors 2))
       (Eq Nat (Count 3 twelveFactors 2) 2))
```

The first checks the product. The second checks that two occurs twice.
Other declarations check primality of the actual factors, the
factorization of sixty, and the reordering of twelve's factors.
`fundamentalTheoremFor12` and `fundamentalTheoremFor60` specialize the
*general* theorem, including its uniqueness conclusion.

== What generates the long proof terms?

`scripts/generate_arithmetic.py` constructs explicit terms from small
named helpers. For algebraic identities it expands rearrangements into
uses of proved associativity, commutativity, distributivity, and
congruence. It writes the numbered modules in `arithmetic/` and combines
them into the standalone example.

The generator is untrusted. Its output must pass the kernel; it cannot
install a new rule. Rebuild it with `python3 scripts/generate_arithmetic.py`,
then run the checker. `--check` only verifies that generated files are
current; it does not verify a mathematical proof.

There is a deliberate failed certificate for four in
`tests/fixtures/prime-four.mk`. It follows the same finite-case proof
construction as the successful prime certificates, but the kernel
rejects it because two divides four. Both implementations also reject
a claimed product of thirteen for `[2, 2, 3]`.

#checkpoint[
Why do equal products and prime factors still need a uniqueness argument?

*Answer:* those facts establish that each proposed factorization works.
Euclid's lemma and cancellation establish that every such factorization
has the same number of copies of every prime.
]

Sources: `arithmetic/README.md` maps all the supporting proofs;
`arithmetic/15-fundamental-theorem.mk` assembles the final result;
`arithmetic/16-concrete-examples.mk` contains the concrete certificates;
`examples/prime-factorization.mk` is the complete runnable proof.
