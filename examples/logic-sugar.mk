// Common proposition notation elaborates to the existing trusted core.

// Prop.True is Empty -> Empty; Prop.False is Empty.
check((e: Empty) => e): Prop.True;
check((f: Prop.False) => emptyRec(Nat, f)): Prop.Forall((f: Prop.False) => Nat);

// Forall and Exists elaborate to dependent Pi and Sigma.
check(intro(assumption)): (h: Nat) => Nat;
def NatAlias: Type(0) = Nat;
check(intro(assumption)): (n: NatAlias) => Nat;
def EmptyAlias: Prop = Empty;
check(intro(contradiction)): (impossible: EmptyAlias) => Nat;
check(have(n: Nat, 0, have(h: Eq(Nat, n, 0), rfl, assumption))): Eq(Nat, 0, 0);
def useZeroEquality: (h: Eq(Nat, 0, 0)) => Nat = (h: Eq(Nat, 0, 0)) => 0;
check(have(n: Nat, 0, have(h: Eq(Nat, n, 0), rfl, apply(useZeroEquality)))): Nat;
check(intro(intro(intro(assumption)))): (P: Prop) => (hp: P) => (n: Nat) => P;
check((n: Nat) => refl(Nat, n)): Prop.Forall((n: Nat) => Eq(Nat, n, n));
def reflexiveEquality: Prop.Forall((n: Nat) => Eq(Nat, n, n)) = (n: Nat) => refl(Nat, n);
// apply infers the parameter from the equality goal and emits a checked term.
check(apply(reflexiveEquality)): Eq(Nat, 4, 4);
def identityNat: (n: Nat) => Nat = (n: Nat) => n;
def identityNatAlias: (n: Nat) => Nat = identityNat;
def identityAliasEq: (n: Nat) => Eq(Nat, app(identityNatAlias, n), n) = (n: Nat) => refl(Nat, n);
check(apply(identityAliasEq)): Eq(Nat, app(identityNat, 3), 3);
def andDiagonal: (P: Prop) => (h: P) => Prop.And(P, P) = (P: Prop) => (h: P) => pair(Prop.And(P, P), h, h);
def equalityEvidenceZero: Eq(Nat, 0, 0) = refl(Nat, 0);
check(auto()): Nat;
def trueEvidence: Prop.True = (e: Empty) => e;
check(auto()): Prop.True;
check(auto()): Prop.Or(Prop.True, Prop.False);
check(auto()): Prop.And(Prop.True, Prop.True);
check(auto()): (h: Prop.True) => Prop.True;
check(auto()): Unit;
def autoUsesLocalFact: (n: Nat) => (h: Eq(Nat, n, n)) => Eq(Nat, n, n) = intro(intro(auto()));
check(apply(andDiagonal)): Prop.And(Eq(Nat, 0, 0), Eq(Nat, 0, 0));
check(intro(intro(apply(andDiagonal)))): (P: Prop) => (h: P) => Prop.And(P, P);
def recursorEquality: (n: Nat) => Eq(Nat, natRec((_: Nat) => Nat, zero, (p: Nat) => (r: Nat) => succ(r), n), natRec((_: Nat) => Nat, zero, (p: Nat) => (r: Nat) => succ(r), n)) = (n: Nat) => refl(Nat, natRec((_: Nat) => Nat, zero, (p: Nat) => (r: Nat) => succ(r), n));
check(apply(recursorEquality)): Eq(Nat, natRec((_: Nat) => Nat, zero, (p: Nat) => (r: Nat) => succ(r), 3), natRec((_: Nat) => Nat, zero, (p: Nat) => (r: Nat) => succ(r), 3));
def requiresReflexivity: (h: Eq(Nat, 4, 4)) => Eq(Nat, 5, 5) = (h: Eq(Nat, 4, 4)) => refl(Nat, 5);
check(apply(requiresReflexivity)): Eq(Nat, 5, 5);
def equalityUsesEvidence: (n: Nat) => (h: Eq(Nat, n, n)) => Eq(Nat, n, n) = (n: Nat) => (h: Eq(Nat, n, n)) => h;
check(intro(intro(apply(equalityUsesEvidence)))): (n: Nat) => (h: Eq(Nat, n, n)) => Eq(Nat, n, n);
def equalityEvidenceFour: Eq(Nat, 4, 4) = refl(Nat, 4);
check(apply(equalityUsesEvidence)): Eq(Nat, 4, 4);
def equalityBridge: (h: Eq(Nat, 1, 1)) => Eq(Nat, 0, 0) = (h: Eq(Nat, 1, 1)) => refl(Nat, 0);
def equalityEvidenceOne: Eq(Nat, 1, 1) = refl(Nat, 1);
def equalityUsesBridge: (h: Eq(Nat, 0, 0)) => Eq(Nat, 2, 2) = (h: Eq(Nat, 0, 0)) => refl(Nat, 2);
check(apply(equalityUsesBridge)): Eq(Nat, 2, 2);
check(intro(intro(intro(apply(main))))): (r: Eq(Nat, 1, 1)) => (bridge: (h: Eq(Nat, 1, 1)) => Eq(Nat, 0, 0)) => (main: (h: Eq(Nat, 0, 0)) => Eq(Nat, 2, 2)) => Eq(Nat, 2, 2);
check(exists(2, refl(Nat, 2))): Prop.Exists((n: Nat) => Eq(Nat, n, n));
check(constructor(2, rfl)): Sigma((n: Nat) => Eq(Nat, n, n));
check(constructor((e: Empty) => e, (e: Empty) => e)): Prop.And(Prop.True, Prop.True);

// And and Or elaborate to Sigma and Sum. The And codomain is shifted beneath
// its anonymous binder, including when it refers to surrounding variables.
check((P: Prop) => (hp: P) => pair(Prop.And(P, P), hp, hp)): Prop.Forall((P: Prop) => Prop.Forall((hp: P) => Prop.And(P, P)));
check(inl(Prop.Or(Prop.True, Prop.False), (e: Empty) => e)): Prop.Or(Prop.True, Prop.False);
check((e: Empty) => e): Prop.Not(Empty);

// Implication and equivalence use binder-shifted Pi types and a Sigma pair.
check((P: Prop) => pair(Prop.Iff(P, P), (hp: P) => hp, (hp: P) => hp)): Prop.Forall((P: Prop) => Prop.Iff(P, P));

// Disjunction elimination uses the dependent SumRec kernel rule.
check((P: Prop) => (Q: Prop) => (R: Prop) => (hP: Prop.Imp(P, R)) => (hQ: Prop.Imp(Q, R)) => (hOr: Prop.Or(P, Q)) => sumRec((s: Prop.Or(P, Q)) => R, hP, hQ, hOr)): Prop.Forall((P: Prop) => Prop.Forall((Q: Prop) => Prop.Forall((R: Prop) => Prop.Forall((hP: Prop.Imp(P, R)) => Prop.Forall((hQ: Prop.Imp(Q, R)) => Prop.Forall((hOr: Prop.Or(P, Q)) => R))))));

// The split proof form builds the existing dependent pair for Prop.And.
def andSplit: Prop.Forall((P: Prop) => Prop.Forall((hp: P) => Prop.And(P, P))) = intro(intro(split(hp, hp)));
check(app(app(andSplit, Prop.True), (e: Empty) => e)): Prop.And(Prop.True, Prop.True);
check(have(h: Eq(Nat, 4, 4), rfl, assumption)): Eq(Nat, 4, 4);
check(change(Sigma((ignored: Prop.True) => Prop.True), pair(Prop.And(Prop.True, Prop.True), (e: Empty) => e, (e: Empty) => e))): Prop.And(Prop.True, Prop.True);

// Dependent-pair elimination uses only the existing projections and Let.
def andLeftByObtain: (p: Prop) => (q: Prop) => (h: Prop.And(p, q)) => p = intro(intro(intro(obtain(h, (hp: p, hq: q) => assumption))));
def andLeftByExplicitApply: (p: Prop) => (q: Prop) => (h: Prop.And(p, q)) => p = intro(intro(intro(apply(andLeftByObtain, p, q, h))));
def andLeftByAutoApply: (p: Prop) => (q: Prop) => (h: Prop.And(p, q)) => p = intro(intro(intro(apply(andLeftByObtain))));
check(intro(intro(intro(intro(intro(intro(apply(h)))))))): (P: Prop) => (Q: Prop) => (R: Prop) => (h: Prop.Imp(P, Prop.Imp(Q, R))) => (hp: P) => (hq: Q) => R;
check(intro(intro(intro(apply(f))))): (n: Nat) => (f: (x: Nat) => (h: Eq(Nat, x, x)) => Eq(Nat, x, x)) => (hEq: Eq(Nat, n, n)) => Eq(Nat, n, n);
def existsRepackByObtain: (P: (n: Nat) => Prop) => (h: Prop.Exists((n: Nat) => app(P, n))) => Prop.Exists((n: Nat) => app(P, n)) = intro(intro(obtain(h, (w: Nat, hw: app(P, w)) => exists(w, assumption))));

// Equality rewriting can transport an arbitrary proposition, not only Eq goals.
def rewritePredicate: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => (hy: app(P, y)) => app(P, x) = intro(intro(intro(intro(intro(rewrite(Eq(Nat, x, y), h, hy))))));

// A rewrite chain lowers to nested checked EqRec transport steps.
def rewriteChain: (f: (n: Nat) => Nat) => (x: Nat) => (y: Nat) => (z: Nat) => (hxy: Eq(Nat, x, y)) => (hyz: Eq(Nat, y, z)) => Eq(Nat, app(f, x), app(f, z)) = intro(intro(intro(intro(intro(intro(rw((Eq(Nat, x, y), hxy), (Eq(Nat, y, z), hyz), rfl)))))));
check(app(app(app(app(app(app(rewriteChain, (n: Nat) => n), 1), 1), 1), refl(Nat, 1)), refl(Nat, 1))): Eq(Nat, 1, 1);
def rewriteChainRight: (f: (n: Nat) => Nat) => (x: Nat) => (y: Nat) => (z: Nat) => (hxy: Eq(Nat, x, y)) => (hyz: Eq(Nat, y, z)) => Eq(Nat, app(f, z), app(f, x)) = intro(intro(intro(intro(intro(intro(rwRhs((Eq(Nat, x, y), hxy), (Eq(Nat, y, z), hyz), rfl)))))));
check(app(app(app(app(app(app(rewriteChainRight, (n: Nat) => n), 1), 1), 1), refl(Nat, 1)), refl(Nat, 1))): Eq(Nat, 1, 1);

// Local equality facts can drive rewriting without repeating their Eq type.
def rewriteByLocalName: (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(Nat, x, y) = intro(intro(intro(rw(h, rfl))));
def rewriteRhsByLocalName: (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(Nat, x, x) = intro(intro(intro(rwRhs(h, h))));
check(app(app(app(rewriteByLocalName, 1), 1), refl(Nat, 1))): Eq(Nat, 1, 1);
check(app(app(app(rewriteRhsByLocalName, 1), 1), refl(Nat, 1))): Eq(Nat, 1, 1);
def simpRewriteChain: (x: Nat) => (y: Nat) => (z: Nat) => (hxy: Eq(Nat, x, y)) => (hyz: Eq(Nat, y, z)) => Eq(Nat, x, z) = intro(intro(intro(intro(intro(simp(hxy, hyz))))));
check(app(app(app(app(app(simpRewriteChain, 1), 1), 1), refl(Nat, 1)), refl(Nat, 1))): Eq(Nat, 1, 1);
check(simp()): Eq(Nat, succ(1), 2);
def simpRewriteByAssumption: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => (hy: app(P, y)) => app(P, x) = intro(intro(intro(intro(intro(simp(h))))));
def simpByAssumption: (P: Prop) => (h: P) => P = intro(intro(simp()));
def simpByContradiction: (h: Empty) => Nat = intro(simp());
def simpClosesByAuto: (P: Prop) => (h: P) => Prop.And(P, P) = intro(intro(simp()));
def simpUsesLocalRewrite: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (hxy: Eq(Nat, x, y)) => (hy: app(P, y)) => app(P, x) = intro(intro(intro(intro(intro(simp())))));
def simpRepeatsContextPasses: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (z: Nat) => (hxy: Eq(Nat, x, y)) => (hyz: Eq(Nat, y, z)) => (hz: app(P, z)) => app(P, x) = intro(intro(intro(intro(intro(intro(intro(simp())))))));
def simpReversesEqualityWhenNeeded: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (hxy: Eq(Nat, x, y)) => (hx: app(P, x)) => app(P, y) = intro(intro(intro(intro(intro(simp())))));
def simpCombinesExplicitAndLocalRewrites: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (z: Nat) => (hxy: Eq(Nat, x, y)) => (hyz: Eq(Nat, y, z)) => (hz: app(P, z)) => app(P, x) = intro(intro(intro(intro(intro(intro(intro(simp(hxy))))))));
def haveWithInferredType: (n: Nat) => Eq(Nat, n, n) = intro(have(h = refl(Nat, n), assumption));
def specializeLocalFunction: (P: Prop) => (Q: Prop) => (R: Prop) => (h: (p: P) => (q: Q) => R) => (hp: P) => (hq: Q) => R = intro(intro(intro(intro(intro(intro(specialize(h, hp, hq, h)))))));
def specializeDependentFunction: (P: Prop) => (Q: (p: P) => Prop) => (h: (p: P) => app(Q, p)) => (hp: P) => app(Q, hp) = intro(intro(intro(intro(specialize(h, hp, h)))));
def rwInHypothesis: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (hxy: Eq(Nat, x, y)) => (hy: app(P, y)) => app(P, x) = intro(intro(intro(intro(intro(rwIn(hy, hxy, assumption))))));
def rwInHypothesisReverse: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (hxy: Eq(Nat, x, y)) => (hx: app(P, x)) => app(P, y) = intro(intro(intro(intro(intro(rwIn(hx, hxy, assumption))))));
def simpInHypothesis: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (z: Nat) => (hxy: Eq(Nat, x, y)) => (hyz: Eq(Nat, y, z)) => (hx: app(P, x)) => app(P, z) = intro(intro(intro(intro(intro(intro(intro(simpIn(hx, assumption))))))));
def simpInHypothesisReverse: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (hxy: Eq(Nat, x, y)) => (hx: app(P, x)) => app(P, y) = intro(intro(intro(intro(intro(simpIn(hx, assumption))))));
def natNoZeroSucc: (n: Nat) => (h: Eq(Nat, zero, succ(n))) => Empty = intro(intro(eqRec(Nat, zero, (x: Nat) => (e: Eq(Nat, zero, x)) => natRec((_: Nat) => Prop, Prop.True, (k: Nat) => (ih: Prop) => Empty, x), (e: Empty) => e, succ(n), h)));
def natNoSuccZero: (n: Nat) => (h: Eq(Nat, succ(n), zero)) => Empty = intro(intro(eqRec(Nat, succ(n), (x: Nat) => (e: Eq(Nat, succ(n), x)) => natRec((_: Nat) => Prop, Empty, (k: Nat) => (ih: Prop) => Prop.True, x), (e: Empty) => e, zero, h)));
check(intro(intro(contradiction))): (n: Nat) => (h: Eq(Nat, zero, succ(n))) => Empty;
check(intro(intro(contradiction))): (n: Nat) => (h: Eq(Nat, succ(n), zero)) => Empty;

// Disjunction introductions elaborate to the existing Sum injections.
def orLeft: (P: Prop) => (Q: Prop) => (hp: P) => Prop.Or(P, Q) = intro(intro(intro(left(hp))));
def orRight: (P: Prop) => (Q: Prop) => (hq: Q) => Prop.Or(P, Q) = intro(intro(intro(right(hq))));
check(app(app(app(orLeft, Prop.True), Prop.False), (e: Empty) => e)): Prop.Or(Prop.True, Prop.False);
check(app(app(app(orRight, Prop.True), Prop.True), (e: Empty) => e)): Prop.Or(Prop.True, Prop.True);

// Sum cases elaborate to the dependent SumRec eliminator.
def orElimSurface: (P: Prop) => (Q: Prop) => (R: Prop) => (leftCase: (hp: P) => R) => (rightCase: (hq: Q) => R) => (h: Prop.Or(P, Q)) => R = intro(intro(intro(intro(intro(cases(leftCase, rightCase))))));

// Sum cases can recursively introduce each branch argument and apply a proof.
def orElimByCases: (P: Prop) => (Q: Prop) => (R: Prop) => (leftCase: (hp: P) => R) => (rightCase: (hq: Q) => R) => (h: Prop.Or(P, Q)) => R = intro(intro(intro(intro(intro(cases(intro(apply(leftCase, h)), intro(apply(rightCase, h))))))));
check(cases(intro(rfl), intro(rfl))): (s: Sum(Nat, Nat)) => Eq(Sum(Nat, Nat), s, s);
check(cases(intro(zero), intro(zero))): (h: Sum(pi((h: Nat) => Nat), Nat)) => Nat;
check(cases(refl(Unit, star))): Prop.Forall((u: Unit) => Eq(Unit, u, star));
def unitFactCases: (u: Unit) => Eq(Unit, u, star) = intro(cases(u, rfl));
def unitCasesGeneralizesDependentFact: (u: Unit) => (h: Eq(Unit, u, star)) => Eq(Eq(Unit, u, star), h, h) = intro(intro(cases(u, generalize(h), intro(rfl))));
def natFactCases: (n: Nat) => Eq(Nat, n, n) = intro(cases(n, rfl, intro(rfl)));
def succCong: (a: Nat) => (b: Nat) => (h: Eq(Nat, a, b)) => Eq(Nat, succ(a), succ(b)) = intro(intro(intro(rewrite(Eq(Nat, a, b), h, rfl))));
def natFactInduction: (n: Nat) => Eq(Nat, n, n) = intro(induction(n, rfl, intro(intro(apply(succCong, n, n, ih)))));
def natInductionGeneralizesDependentFact: (n: Nat) => (h: Eq(Nat, n, n)) => Eq(Eq(Nat, n, n), h, h) = intro(intro(induction(n, generalize(h), intro(rfl), intro(intro(intro(rfl))))));
def natInductionGeneralizesDependentFactChain: (n: Nat) => (h: Eq(Nat, n, n)) => (k: Eq(Eq(Nat, n, n), h, h)) => Eq(Eq(Eq(Nat, n, n), h, h), k, k) = intro(intro(intro(induction(n, generalize(h, k), intro(intro(rfl)), intro(intro(intro(intro(rfl))))))));
def nestedSigmaObtain: (p: Sigma((x: Nat) => Sigma((y: Nat) => Eq(Nat, x, y)))) => Eq(Nat, fst(p), fst(snd(p))) = intro(obtain(p, (x: Nat, y: Nat, h: Eq(Nat, x, y)) => h));
def tripleNestedSigmaObtain: (p: Sigma((x: Nat) => Sigma((y: Nat) => Sigma((z: Nat) => Eq(Nat, y, z))))) => Eq(Nat, fst(snd(p)), fst(snd(snd(p)))) = intro(obtain(p, (x: Nat, y: Nat, z: Nat, h: Eq(Nat, y, z)) => h));
def inductionGeneralizesObtainedSigmaFacts: (n: Nat) => (p: Sigma((m: Nat) => Eq(Nat, m, n))) => Eq(Eq(Nat, fst(p), n), snd(p), snd(p)) = intro(intro(obtain(p, (m: Nat, h: Eq(Nat, m, n)) => induction(n, generalize(p, m, h), intro(intro(intro(rfl))), intro(intro(intro(intro(intro(rfl)))))))));
def casesGeneralizesObtainedSigmaFacts: (n: Nat) => (p: Sigma((m: Nat) => Eq(Nat, m, n))) => Eq(Eq(Nat, fst(p), n), snd(p), snd(p)) = intro(intro(obtain(p, (m: Nat, h: Eq(Nat, m, n)) => cases(n, generalize(p, m, h), intro(intro(intro(rfl))), intro(intro(intro(intro(rfl))))))));
check(cases()): (e: Empty) => Nat;
def equalityCases: (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(Nat, x, y) = intro(intro(intro(cases(h, rfl))));
def equalityCasesProofDependent: (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(Eq(Nat, x, y), h, h) = intro(intro(intro(cases(h, rfl))));
def equalityCasesGeneralizesDependentFact: (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => (k: Eq(Nat, y, y)) => Eq(Eq(Nat, y, y), k, k) = intro(intro(intro(intro(casesEq(h, generalize(k), intro(rfl))))));
def equalityCasesGeneralizesProofDependentFact: (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => (k: Eq(Eq(Nat, x, y), h, h)) => Eq(Eq(Eq(Nat, x, y), h, h), k, k) = intro(intro(intro(intro(casesEq(h, generalize(k), intro(rfl))))));
def equalityCasesIntoNat: (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Nat = intro(intro(intro(cases(h, zero))));
def equalityCasesPi: (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => (n: Nat) => Nat = intro(intro(intro(casesEq(h, intro(zero)))));
def sumFactCases: (s: Sum(Nat, Nat)) => Nat = intro(cases(s, intro(zero), intro(zero)));
def sumFactCasesDependent: (s: Sum(Nat, Nat)) => Eq(Sum(Nat, Nat), s, s) = intro(cases(s, intro(rfl), intro(rfl)));
def namedIntroInSumCases: (s: Sum(Nat, Nat)) => Nat = intro(cases(s, intro(zero), intro(rightValue, rightValue)));
def sumCasesGeneralizesDependentFact: (s: Sum(Nat, Nat)) => (h: Eq(Sum(Nat, Nat), s, s)) => Eq(Eq(Sum(Nat, Nat), s, s), h, h) = intro(intro(cases(s, generalize(h), intro(intro(rfl)), intro(intro(rfl)))));
def sigmaFactEvidence: (p: Sigma((n: Nat) => Eq(Nat, n, n))) => Eq(Nat, fst(p), fst(p)) = intro(obtain(p, (x: Nat, h: Eq(Nat, x, x)) => h));
check(app(app(app(equalityCases, 1), 1), refl(Nat, 1))): Eq(Nat, 1, 1);
check(app(app(app(equalityCasesProofDependent, 1), 1), refl(Nat, 1))): Eq(Eq(Nat, 1, 1), refl(Nat, 1), refl(Nat, 1));
check(app(sumFactCases, inl(Sum(Nat, Nat), 2))): Nat;
check(app(sumFactCasesDependent, inr(Sum(Nat, Nat), 2))): Eq(Sum(Nat, Nat), inr(Sum(Nat, Nat), 2), inr(Sum(Nat, Nat), 2));

// Empty elimination is available as proof sugar for any expected proposition.
def falseElim: (P: Prop) => (e: Empty) => P = intro(intro(absurd(e)));
def emptyElimData: (A: Type(0)) => (e: Empty) => A = intro(intro(absurd(e)));

// Simplify the local predicate evidence through two equality hypotheses.
def simpAllRewritesLocalHypotheses: (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (hxy: Eq(Nat, x, y)) => (h: app(P, x)) => app(P, y) = intro(intro(intro(intro(intro(simpAll())))));
def simpAllUsesUpdatedHypothesis: (P: (n: Nat) => Prop) => (Q: Prop) => (x: Nat) => (y: Nat) => (hxy: Eq(Nat, x, y)) => (h: app(P, x)) => (next: (py: app(P, y)) => Q) => Q = intro(intro(intro(intro(intro(intro(intro(simpAll())))))));
