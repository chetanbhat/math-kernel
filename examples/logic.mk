// Propositional logic in the minimal core: there are no built-in connectives,
// so each one is built from what the kernel provides. Implication `A -> B` is
// (x: A) => B; negation `~A` is (x: A) => Empty; conjunction is Sigma
// (a dependent pair); disjunction is Sum. Proving a proposition means writing
// a term whose type is that proposition — that is the entire game.

// Identity: from any proof of any proposition, that proposition.
// Note the two binders share nothing; the body (h: p) is Bound(0).
def idProp: (p: Prop) => (h: p) => p
  = (p: Prop) => (h: p) => h;

// The K combinator: given proofs of p and q, return the proof of p.
// Anonymous (check) rather than named (def) — nothing later needs its name.
check((p: Prop) => (q: Prop) => (h: p) => h): (p: Prop) => (q: Prop) => (h: p) => p;

// Explosion (ex falso): from a proof of Empty, a proof of anything.
// emptyRec(p, h) says "eliminate h : Empty into motive p". This is checked
// under two binders, so it also exercises de Bruijn lookup at depth.
check((p: Prop) => (h: Empty) => emptyRec(p, h)): (p: Prop) => (h: Empty) => p;

// Sigma uses the maximum component level because fst exposes its witness.
// A pair containing a proposition itself therefore lives in Type 0.
// A pair of proofs of fixed propositions can still live in Prop.
check(Sigma((a: Prop) => a)): Type(0);
check(Sum(Prop, Prop)): Type(0);

// First projection, stated for conjunctions of propositions.
def fstProp: (p: Sigma((a: Prop) => a)) => Prop
  = (p: Sigma((a: Prop) => a)) => fst(p);

// Disjunction introduction: refl(Nat, zero) proves Eq(Nat, zero, zero), and
// inl(S, ...) injects it into the sum. The annotation S is required because
// from the proof alone the checker cannot guess which sum you meant.
check(inl(Sum(Eq(Nat, zero, zero), Prop), refl(Nat, zero))):
  Sum(Eq(Nat, zero, zero), Prop);

// Symmetry of equality, the payoff for the dependent eliminator. Read the
// eqRec call argument by argument: A is the type; x is the fixed left
// endpoint; the motive (y: A) => (e: ...) => ... says "for any right
// endpoint y and any proof e of x = y, I will produce a proof of y = x";
// refl(A, x) handles the reflexive case (x = x becomes x = x, trivially);
// y and e are the actual endpoint and proof. The kernel verifies the motive
// has the J shape — Pi over the endpoint, Pi over the proof, into a Sort —
// and then lets the iota rule fire: had e been refl(..), the whole eqRec
// would compute to refl(A, x). This example caught a real substitution bug
// during development (see `subst` in src/kernel.rs).
def eqSymm: (A: Type(0)) => (x: A) => (y: A) => (e: Eq(A, x, y)) => Eq(A, y, x)
  = (A: Type(0))
    => (x: A)
    => (y: A)
    => (e: Eq(A, x, y))
    => eqRec(A, x,
             (y: A) => (e: Eq(A, x, y)) => Eq(A, y, x),
             refl(A, x),
             y, e);

// Case analysis computes: the target inl(Sum(Nat, Nat), 3) is a left
// injection, so sumRec picks the left branch (a: Nat) => a applied to 3,
// giving Nat. Replace inl with inr and the right branch fires instead.
check(sumRec((_: Sum(Nat, Nat)) => Nat,
             (a: Nat) => a,
             (b: Nat) => b,
             inl(Sum(Nat, Nat), 3))):
  Nat;

// Unit elimination computes on the single constructor star: the motive
// (_: Unit) => Nat applied to star is Nat, matching zero's type.
check(unitRec((_: Unit) => Nat, zero, star)): Nat;
