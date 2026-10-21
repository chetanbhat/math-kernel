namespace MiniKernel;

/// Dependency-free test runner (no test framework packages needed).
/// Mirrors the Rust unit tests so the two implementations check each other.
public static class SelfTest
{
    private static int _passed;
    private static int _failed;

    private static void Pass(string name)
    {
        _passed++;
        Console.WriteLine($"ok: {name}");
    }

    private static void Fail(string name, string detail)
    {
        _failed++;
        Console.WriteLine($"FAIL: {name}: {detail}");
    }

    private static void ExpectOk(string name, Action body)
    {
        try
        {
            body();
            Pass(name);
        }
        catch (Exception e)
        {
            Fail(name, $"expected success, got: {e.Message}");
        }
    }

    private static void ExpectFail(string name, Action body)
    {
        try
        {
            body();
            Fail(name, "expected failure, succeeded");
        }
        catch (KernelException)
        {
            Pass(name);
        }
        catch (Exception e)
        {
            Fail(name, $"wrong exception: {e.GetType().Name}: {e.Message}");
        }
    }

    private static void RequireKernelError(string expected, Action body)
    {
        try
        {
            body();
        }
        catch (KernelException e)
        {
            if (e.Message == expected)
            {
                return;
            }
            throw new KernelException($"expected error '{expected}', got '{e.Message}'");
        }
        throw new KernelException($"expected error '{expected}', but the operation succeeded");
    }

    private static Term LamIdNat() =>
        new Term.Lam("n", new Term.NatTy(), new Term.Bound(0));

    private static Term One() => new Term.Succ(new Term.Zero());

    private static string FindRepositoryFile(string relativePath)
    {
        foreach (DirectoryInfo start in new[]
        {
            new DirectoryInfo(Directory.GetCurrentDirectory()),
            new DirectoryInfo(AppContext.BaseDirectory)
        })
        {
            for (DirectoryInfo? current = start; current is not null; current = current.Parent)
            {
                string candidate = Path.Combine(current.FullName, relativePath);
                if (File.Exists(candidate)) return candidate;
            }
        }
        throw new KernelException($"could not find repository file `{relativePath}`");
    }

    /// Deep-term tests bring their own stack: the test runner thread is small.
    private static void RunBigStack(Action body)
    {
        Exception? err = null;
        var thread = new Thread(() =>
        {
            try
            {
                body();
            }
            catch (Exception e)
            {
                err = e;
            }
        }, 256 * 1024 * 1024);
        thread.Start();
        thread.Join();
        if (err is not null)
        {
            System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(err).Throw();
        }
    }

    /// A well-typed <paramref name="n"/>-deep identity: nested <c>lam</c>s
    /// over <c>Nat</c> returning <c>zero</c> against the matching nested
    /// arrow type.
    private static string NestedLams(int n)
    {
        var sb = new System.Text.StringBuilder("check(");
        for (int i = 0; i < n; i++)
        {
            sb.Append($"(x{i}: Nat) => ");
        }
        sb.Append("zero): ");
        for (int i = 0; i < n; i++)
        {
            sb.Append($"(x{i}: Nat) => ");
        }
        sb.Append("Nat;");
        return sb.ToString();
    }

    public static int Run()
    {
        var env = new Env();

        ExpectOk("ts_checks_basic_decls", () =>
        {
            Syntax.ElaborateSource("""
                def one: Nat = succ(zero);
                theorem two: Nat = succ(succ(zero));
                def idNat: (n: Nat) => Nat = (n: Nat) => n;
                def two2: Nat = let t: Nat = succ(zero); succ(t);
                axiom em: (p: Prop) => Prop.Or(p, Prop.Not(p));
                check(refl(Nat, succ(zero))): Eq(Nat, succ(zero), succ(zero));
                check((n: Nat) => n): (n: Nat) => Nat;
                check(Sigma((x: Nat) => Nat)): Type(0);
                """);
        });
        ExpectOk("ts_induction_object_matches_legacy_intro_pattern", () =>
            Syntax.ElaborateSource("""
                theorem reflAll: (n: Nat) => Eq(Nat, n, n)
                  = (n: Nat) => induction(n, {
                      zero: refl(Nat, zero),
                      succ: (k, ih) => refl(Nat, succ(k))
                    });
                """));
        ExpectOk("ts_symm_trans_work_with_bound_carriers", () =>
            Syntax.ElaborateSource("""
                def symmTest: (A: Type(0)) => (x: A) => (y: A) => (e: Eq(A, x, y)) => Eq(A, y, x)
                  = (A) => (x) => (y) => (e) => symm(e);
                def transTest: (A: Type(0)) => (x: A) => (y: A) => (z: A)
                    => (xy: Eq(A, x, y)) => (yz: Eq(A, y, z)) => Eq(A, x, z)
                  = (A) => (x) => (y) => (z) => (xy) => (yz) => trans(y, xy, yz);
                """));
        ExpectOk("ts_have_obtain_closers", () =>
            Syntax.ElaborateSource("""
                def useHave: (p: Prop) => (h: p) => p
                  = intro(p, intro(h, have(h2: p, h, h2)));
                def useHaveVal: Nat = have(w = succ(zero), succ(w));
                def useObtain: (S: Type(0)) => (s: S) => S
                  = (S) => (s) => obtain(pair(Sigma((x: S) => S), s, s), (w: S, e: S) => w);
                check(normNum()): Eq(Nat, zero, zero);
                check(auto): Eq(Nat, zero, zero);
                """));
        ExpectFail("ts_rejects_mixed_arrow_binders", () =>
            Syntax.ElaborateSource("def x: Nat = (a: Nat, b) => a;"));
        ExpectFail("ts_rejects_bad_object", () =>
            Syntax.ElaborateSource("def x: Nat = induction(zero, { foo: zero });"));
        ExpectOk("equivalent_spellings_agree_on_core", () =>
        {
            var (_, defLog) = Syntax.ElaborateSource(
                "def two: Nat = succ(succ(zero)); check(refl(Nat, succ(zero))): Eq(Nat, succ(zero), succ(zero));");
            var (_, theoremLog) = Syntax.ElaborateSource(
                "theorem two: Nat = succ(succ(zero)); check(refl(Nat, succ(succ(zero)))): Eq(Nat, succ(succ(zero)), succ(succ(zero)));");
            if (defLog.Count != theoremLog.Count || defLog[0] != theoremLog[0])
                throw new KernelException("port agreement failed");
        });

        ExpectOk("calc_proof_sugar_lowers_to_checked_transitivity", () =>
            Syntax.ElaborateSource("check(calc(step(4, rfl), done(rfl))): Eq(Nat, 4, 4);\n"));
        ExpectOk("exact_proof_form_elaborates_a_term_for_kernel_checking", () =>
            Syntax.ElaborateSource("check(exact(refl(Nat, 4))): Eq(Nat, 4, 4);\n"));
        ExpectFail("exact_proof_form_is_type_checked", () =>
            Syntax.ElaborateSource("check(exact(zero)): Eq(Nat, 0, 0);\n"));
        ExpectFail("exact_proof_form_requires_one_term", () =>
            Syntax.ElaborateSource("check(exact(zero, extra)): Nat;\n"));
        ExpectFail("calc_proof_sugar_requires_equality_goal", () =>
            Syntax.ElaborateSource("check(calc(step(4, rfl), done(rfl))): Nat;\n"));
        ExpectOk("have_proof_sugar_checks_local_fact", () =>
            Syntax.ElaborateSource("check(have(h: Eq(Nat, 4, 4), rfl, h)): Eq(Nat, 4, 4);\n"));
        ExpectOk("have_synthesizes_checked_term_type", () =>
            Syntax.ElaborateSource("check(have(h = refl(Nat, 4), assumption)): Eq(Nat, 4, 4);\n"));
        ExpectFail("have_rejects_ill_typed_inferred_term", () =>
            Syntax.ElaborateSource("check(have(h = app(zero, zero), assumption)): Nat;\n"));
        ExpectFail("specialize_requires_visible_local_function", () =>
            Syntax.ElaborateSource("check(specialize(missing, 0, assumption)): Nat;\n"));
        ExpectFail("specialize_kernel_checks_arguments", () =>
            Syntax.ElaborateSource("check(intro(specialize(h, zero, assumption))): (h: (p: Prop) => Prop) => Prop;\n"));
        ExpectOk("have_assumption_shorthand_uses_kernel_checked_bound", () =>
            Syntax.ElaborateSource("check(have(h: Eq(Nat, 4, 4), rfl, assumption)): Eq(Nat, 4, 4);\n"));
        ExpectOk("proof_search_conversion_reduces_local_have_values", () =>
            Syntax.ElaborateSource("check(have(n: Nat, 0, have(h: Eq(Nat, n, 0), rfl, assumption))): Eq(Nat, 0, 0);\n"));
        ExpectOk("apply_search_conversion_reduces_local_have_values", () =>
            Syntax.ElaborateSource("def useZeroEquality: (h: Eq(Nat, 0, 0)) => Nat = (h: Eq(Nat, 0, 0)) => 0;\ncheck(have(n: Nat, 0, have(h: Eq(Nat, n, 0), rfl, apply(useZeroEquality)))): Nat;\n"));
        ExpectOk("intro_assumption_shorthand_uses_kernel_checked_bound", () =>
            Syntax.ElaborateSource("check(intro(assumption)): (h: Nat) => Nat;\n"));
        ExpectOk("contradiction_sugar_uses_kernel_emptyrec", () =>
            Syntax.ElaborateSource("def EmptyAlias: Prop = Empty;\ncheck(intro(contradiction)): (h: EmptyAlias) => Nat;\n"));
        ExpectFail("contradiction_requires_local_empty_fact", () =>
            Syntax.ElaborateSource("check(contradiction): Nat;\n"));
        ExpectOk("contradiction_applies_checked_refutation_lemmas", () =>
            Syntax.ElaborateSource(File.ReadAllText(Path.Combine(FindExamplesDir()!, "logic-sugar.mk"))));
        ExpectFail("intro_assumption_shorthand_is_kernel_type_checked", () =>
            Syntax.ElaborateSource("check(intro(assumption)): (h: Nat) => Eq(Nat, h, h);\n"));
        ExpectOk("assumption_search_shifts_outer_facts", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(assumption)))): (P: Prop) => (hp: P) => (n: Nat) => P;\n"));
        ExpectOk("constructor_infers_dependent_sigma_goal", () =>
            Syntax.ElaborateSource("check(constructor(2, rfl)): Sigma((n: Nat) => Eq(Nat, n, n));\n"));
        ExpectOk("constructor_builds_conjunction", () =>
            Syntax.ElaborateSource("check(constructor((e: Empty) => e, (e: Empty) => e)): Prop.And(Prop.True, Prop.True);\n"));
        ExpectFail("constructor_requires_sigma_goal", () =>
            Syntax.ElaborateSource("check(constructor(2, rfl)): Eq(Nat, 2, 2);\n"));
        ExpectOk("apply_discharges_pi_premises_from_local_facts", () =>
            Syntax.ElaborateSource("""
check(intro(intro(intro(intro(intro(intro(apply(h)))))))): (P: Prop) => (Q: Prop) => (R: Prop) => (h: Prop.Imp(P, Prop.Imp(Q, R))) => (hp: P) => (hq: Q) => R;
"""));
        ExpectFail("apply_rejects_missing_local_premise", () =>
            Syntax.ElaborateSource("check(intro(intro(apply(h)))): (P: Prop) => (h: Prop.Imp(P, P)) => P;\n"));
        ExpectOk("apply_substitutes_dependent_premises", () =>
            Syntax.ElaborateSource("""
check(intro(intro(intro(apply(f))))): (n: Nat) => (f: (x: Nat) => (h: Eq(Nat, x, x)) => Eq(Nat, x, x)) => (hEq: Eq(Nat, n, n)) => Eq(Nat, n, n);
"""));
        ExpectFail("have_assumption_shorthand_is_kernel_type_checked", () =>
            Syntax.ElaborateSource("check(have(h: Nat, zero, assumption)): Eq(Nat, zero, zero);\n"));
        ExpectFail("have_rejects_shadowing_outer_names", () =>
            Syntax.ElaborateSource("check(intro(have(h: Eq(Nat, zero, zero), rfl, rfl))): (h: Nat) => Eq(Nat, h, h);\n"));
        ExpectOk("obtain_proof_sugar_eliminates_dependent_pairs", () =>
            Syntax.ElaborateSource(File.ReadAllText(Path.Combine(FindExamplesDir()!, "logic-sugar.mk"))));
        ExpectOk("obtain_eliminates_local_dependent_pair_fact", () =>
            Syntax.ElaborateSource("check(intro(obtain(p, (x: Nat, h: Eq(Nat, x, x)) => h))): (p: Sigma((n: Nat) => Eq(Nat, n, n))) => Eq(Nat, fst(p), fst(p));\n"));
        ExpectFail("obtain_rejects_non_pair_proofs", () =>
            Syntax.ElaborateSource("check(obtain(zero, (x: Nat, h: Nat) => h)): Nat;\n"));
        ExpectOk("change_proof_sugar_checks_convertible_goal", () =>
            Syntax.ElaborateSource("check(change(Sigma((ignored: Prop.True) => Prop.True), pair(Prop.And(Prop.True, Prop.True), (e: Empty) => e, (e: Empty) => e))): Prop.And(Prop.True, Prop.True);\n"));
        ExpectFail("change_rejects_proof_not_at_stated_goal", () =>
            Syntax.ElaborateSource("check(change(Eq(Nat, zero, zero), zero)): Nat;\n"));
        ExpectFail("change_requires_goal_convertibility", () =>
            Syntax.ElaborateSource("check(change(Nat, zero)): Eq(Nat, zero, zero);\n"));
        ExpectOk("apply_builds_checked_explicit_application", () =>
            Syntax.ElaborateSource("check(apply((x: Nat) => x, zero)): Nat;\n"));
        ExpectOk("apply_infers_arguments_from_equality_goal", () =>
            Syntax.ElaborateSource("def reflNat: (n: Nat) => Eq(Nat, n, n) = (n: Nat) => refl(Nat, n);\ncheck(apply(reflNat)): Eq(Nat, 4, 4);\n"));
        ExpectFail("apply_rejects_inconsistent_inferred_arguments", () =>
            Syntax.ElaborateSource("def reflNat: (n: Nat) => Eq(Nat, n, n) = (n: Nat) => refl(Nat, n);\ncheck(apply(reflNat)): Eq(Nat, 4, 5);\n"));
        ExpectOk("apply_discharges_inferred_premise_from_global_fact", () =>
            Syntax.ElaborateSource("def needsEvidence: (n: Nat) => (h: Eq(Nat, n, n)) => Eq(Nat, n, n) = (n: Nat) => (h: Eq(Nat, n, n)) => h;\ndef evidenceFour: Eq(Nat, 4, 4) = refl(Nat, 4);\ncheck(apply(needsEvidence)): Eq(Nat, 4, 4);\n"));
        ExpectFail("apply_result_must_match_goal", () =>
            Syntax.ElaborateSource("check(apply((x: Nat) => x, zero)): Eq(Nat, zero, zero);\n"));
        ExpectFail("apply_requires_an_argument", () =>
            Syntax.ElaborateSource("check(apply(zero)): Nat;\n"));
        ExpectOk("rewrite_proof_sugar_transports_left_endpoint", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(intro(rewrite(Eq(Nat, x, y), h, rfl)))))): (f: (n: Nat) => Nat) => (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(Nat, app(f, x), app(f, y));\n"));
        ExpectOk("rewrite_proof_sugar_transports_right_endpoint", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(intro(rewriteRhs(Eq(Nat, x, y), h, rfl)))))): (f: (n: Nat) => Nat) => (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(Nat, app(f, y), app(f, x));\n"));
        ExpectFail("rw_in_requires_visible_local_target", () =>
            Syntax.ElaborateSource("check(rwIn(missing, equality, assumption)): Nat;\n"));
        ExpectFail("rw_in_rejects_shadowed_type_names", () => Syntax.ElaborateSource(
            "check(intro(intro(intro(intro(intro(intro(rwIn(hp, he, assumption)))))))): (P: (n: Nat) => Prop) => (z: Nat) => (hp: app(P, z)) => (x: Nat) => (he: Eq(Nat, 0, 1)) => (z: Nat) => Nat;\n"));
        ExpectOk("rw_uses_local_equality_name", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(rw(h, rfl))))): (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(Nat, x, y);\n"));
        ExpectOk("rw_rhs_uses_local_equality_name", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(rwRhs(h, h))))): (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(Nat, x, x);\n"));
        ExpectFail("rw_rejects_shadowed_equality_name", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(intro(rw(h, rfl)))))): (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => (x: Nat) => Eq(Nat, x, y);\n"));
        ExpectOk("simp_uses_local_equality_chain", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(intro(intro(simp(hxy, hyz))))))): (x: Nat) => (y: Nat) => (z: Nat) => (hxy: Eq(Nat, x, y)) => (hyz: Eq(Nat, y, z)) => Eq(Nat, x, z);\n"));
        ExpectOk("simp_all_rewrites_local_hypotheses", () =>
            Syntax.ElaborateSource(File.ReadAllText(FindRepositoryFile(Path.Combine("examples", "logic-sugar.mk")))));
        ExpectOk("simp_all_closes_by_conversion", () =>
            Syntax.ElaborateSource("check(simpAll()): Eq(Nat, 1, 1);\n"));
        ExpectFail("simp_all_rejects_false_goal", () =>
            Syntax.ElaborateSource("check(simpAll()): Eq(Nat, 0, 1);\n"));
        ExpectOk("simp_closes_by_conversion", () =>
            Syntax.ElaborateSource("check(simp()): Eq(Nat, succ(1), 2);\n"));
        ExpectOk("simp_rewrite_closes_by_local_assumption", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(intro(intro(simp(h))))))): (P: (n: Nat) => Prop) => (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => (hy: app(P, y)) => app(P, x);\n"));
        ExpectOk("simp_uses_local_assumption_without_rewrites", () =>
            Syntax.ElaborateSource("check(intro(intro(simp()))): (P: Prop) => (h: P) => P;\n"));
        ExpectOk("simp_closes_by_contradiction", () =>
            Syntax.ElaborateSource("check(intro(simp())): (h: Empty) => Nat;\n"));
        ExpectOk("simp_falls_back_to_bounded_auto", () =>
            Syntax.ElaborateSource("check(intro(intro(simp()))): (P: Prop) => (h: P) => Prop.And(P, P);\n"));
        ExpectOk("ring_builds_checked_semiring_certificates", () =>
        {
            string arithmetic = File.ReadAllText(FindRepositoryFile(Path.Combine("examples", "prime-factorization.mk")));
            string theorem = """
def ringTacticExpansion: (a: Nat) => (b: Nat) => Eq(Nat, add(a, b), add(b, a)) = intro(intro(ring()));
def ringTacticDistribution: (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => Eq(Nat, mul(add(a, b), add(c, d)), add(add(mul(a, c), mul(a, d)), add(mul(b, c), mul(b, d)))) = intro(intro(intro(intro(ring()))));
def ringTacticNumeral: (a: Nat) => Eq(Nat, mul(2, a), add(a, a)) = intro(ring());
def ringTacticPower: (a: Nat) => Eq(Nat, Pow(a, 2), mul(a, a)) = intro(ring());
def ringTacticPower32: (a: Nat) => Eq(Nat, Pow(a, 32), mul(Pow(a, 16), Pow(a, 16))) = intro(ring());
def ringTacticPower64: (a: Nat) => Eq(Nat, Pow(a, 64), mul(Pow(a, 32), Pow(a, 32))) = intro(ring());
""";
            Syntax.ElaborateSource(arithmetic + "\n" + theorem);
        });
        ExpectFail("ring_rejects_false_polynomial_identity", () =>
            Syntax.ElaborateSource("check(ring()): Eq(Nat, add(1, 1), 3);\n"));
        ExpectFail("ring_keeps_large_powers_opaque", () =>
        {
            string arithmetic = File.ReadAllText(FindRepositoryFile(Path.Combine("examples", "prime-factorization.mk")));
            Syntax.ElaborateSource(arithmetic + "\ndef ringPowerBound: (a: Nat) => Eq(Nat, Pow(a, 65), mul(a, a)) = intro(ring());\n");
        });
        ExpectFail("simp_rejects_non_equality_goal", () =>
            Syntax.ElaborateSource("check(simp()): Nat;\n"));
        ExpectOk("unit_cases_uses_kernel_unitrec", () =>
            Syntax.ElaborateSource("check(cases(refl(Unit, star))): (u: Unit) => Eq(Unit, u, star);\n"));
        ExpectOk("unit_fact_cases_checks_dependent_goal", () =>
            Syntax.ElaborateSource("check(intro(cases(u, rfl))): (u: Unit) => Eq(Unit, u, star);\n"));
        ExpectFail("unit_cases_rejects_wrong_arity", () =>
            Syntax.ElaborateSource("check(cases(rfl, rfl)): (u: Unit) => Eq(Unit, u, star);\n"));
        ExpectOk("empty_cases_uses_kernel_emptyrec", () =>
            Syntax.ElaborateSource("check(cases()): (e: Empty) => Nat;\n"));
        ExpectFail("empty_cases_rejects_branches", () =>
            Syntax.ElaborateSource("check(cases(rfl)): (e: Empty) => Nat;\n"));
        ExpectOk("equality_cases_uses_kernel_eqrec", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(cases(h, rfl))))): (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(Nat, x, y);\n"));
        ExpectOk("equality_cases_eliminates_into_non_equality_goal", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(cases(h, zero))))): (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Nat;\n"));
        ExpectOk("casesEq_disambiguates_datatype_goal", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(casesEq(h, intro(zero)))))): (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => (n: Nat) => Nat;\n"));
        ExpectFail("equality_cases_rejects_unknown_fact", () =>
            Syntax.ElaborateSource("check(cases(missing, rfl)): Eq(Nat, zero, zero);\n"));
        ExpectOk("sum_fact_cases_uses_kernel_sumrec", () =>
            Syntax.ElaborateSource("check(intro(cases(s, intro(zero), intro(zero)))): (s: Sum(Nat, Nat)) => Nat;\n"));
        ExpectOk("sum_fact_cases_checks_dependent_goal", () =>
            Syntax.ElaborateSource("check(intro(cases(s, intro(rfl), intro(rfl)))): (s: Sum(Nat, Nat)) => Eq(Sum(Nat, Nat), s, s);\n"));
        ExpectOk("nat_fact_cases_checks_dependent_goal", () =>
            Syntax.ElaborateSource("check(intro(cases(n, rfl, intro(rfl)))): (n: Nat) => Eq(Nat, n, n);\n"));
        ExpectOk("nat_cases_names_successor_predecessor", () =>
            Syntax.ElaborateSource("check(intro(intro(cases(n, generalize(h), as(pred), intro(refl(Nat, zero)), intro(intro(refl(Nat, succ(pred)))))))): (n: Nat) => (h: Eq(Nat, n, n)) => Eq(Nat, n, n);\n"));
        ExpectFail("nat_cases_rejects_shadowed_successor_binder", () =>
            Syntax.ElaborateSource("check(intro(intro(cases(n, generalize(h), as(n), intro(refl(Nat, zero)), intro(intro(refl(Nat, succ(n)))))))): (n: Nat) => (h: Eq(Nat, n, n)) => Eq(Nat, n, n);\n"));
        ExpectFail("local_nat_induction_rejects_missing_ih", () =>
            Syntax.ElaborateSource("check(intro(induction(n, rfl, intro(intro(assumption))))): (n: Nat) => Eq(Nat, n, n);\n"));
        ExpectFail("rewrite_rejects_invalid_equality_proof", () =>
            Syntax.ElaborateSource("check(rewrite(Eq(Nat, zero, 1), rfl, rfl)): Eq(Nat, zero, zero);\n"));
        ExpectFail("rewrite_rejects_capture_under_binder", () =>
            Syntax.ElaborateSource("check(intro(intro(intro(rewrite(Eq(Nat, x, y), h, rfl))))): (x: Nat) => (y: Nat) => (h: Eq(Nat, x, y)) => Eq(pi((y: Nat) => Nat), (y: Nat) => x, (y: Nat) => x);\n"));
        ExpectFail("rewrite_requires_matching_occurrence_in_general_goal", () =>
            Syntax.ElaborateSource("check(rewrite(Eq(Nat, zero, zero), rfl, zero)): Nat;\n"));
        ExpectFail("rw_rejects_malformed_step", () =>
            Syntax.ElaborateSource("check(rw(nope, rfl)): Eq(Nat, zero, zero);\n"));
        ExpectFail("rw_rhs_rejects_malformed_step", () =>
            Syntax.ElaborateSource("check(rwRhs(nope, rfl)): Eq(Nat, zero, zero);\n"));

        ExpectOk("identity_types", () =>
        {
            Term ty = Typer.Infer(env, Ctx.Empty, LamIdNat(), Fuel.Fresh());
            Term expected = new Term.Pi("n", new Term.NatTy(), new Term.NatTy());
            if (!ty.Equals(expected))
            {
                throw new KernelException($"got {Typer.Pp(ty)}");
            }
        });

        ExpectOk("sigma_universe_and_dependent_pair_rules", () =>
        {
            Term piNatEmpty = new Term.Pi("n", new Term.NatTy(), new Term.Empty());
            Term sigmaNatEmpty = new Term.Sigma(new Term.NatTy(), new Term.Empty());
            if (!Typer.Infer(env, Ctx.Empty, piNatEmpty, Fuel.Fresh()).Equals(new Term.Sort(0)) ||
                !Typer.Infer(env, Ctx.Empty, sigmaNatEmpty, Fuel.Fresh()).Equals(new Term.Sort(1)))
                throw new KernelException("Pi/Sigma Prop universe rules diverged");

            Term sigmaEq = new Term.Sigma(new Term.NatTy(),
                new Term.Eq(new Term.NatTy(), new Term.Bound(0), new Term.Bound(0)));
            Term pair = new Term.Pair(sigmaEq, new Term.Zero(),
                new Term.Refl(new Term.NatTy(), new Term.Zero()));
            if (!Typer.Infer(env, Ctx.Empty, pair, Fuel.Fresh()).Equals(sigmaEq))
                throw new KernelException("dependent pair synthesized the wrong type");
            if (!Typer.Infer(env, Ctx.Empty, new Term.Fst(pair), Fuel.Fresh()).Equals(new Term.NatTy()))
                throw new KernelException("first projection has the wrong type");
            Term expectedSnd = new Term.Eq(new Term.NatTy(), new Term.Zero(), new Term.Zero());
            Term sndType = Typer.Infer(env, Ctx.Empty, new Term.Snd(pair), Fuel.Fresh());
            if (!Kernel.Defeq(env, Ctx.Empty, sndType, expectedSnd, Fuel.Fresh()))
                throw new KernelException("second projection lost dependent substitution");

            Term malformed = new Term.Pair(sigmaEq, new Term.Zero(), new Term.Star());
            try
            {
                Typer.Infer(env, Ctx.Empty, malformed, Fuel.Fresh());
                throw new KernelException("ill-typed dependent pair was accepted");
            }
            catch (KernelException e) when (e.Message != "ill-typed dependent pair was accepted") { }
        });

        ExpectOk("beta_defeq", () =>
        {
            var applied = new Term.App(LamIdNat(), One());
            if (!Kernel.Defeq(env, Ctx.Empty, applied, One(), Fuel.Fresh()))
            {
                throw new KernelException("not definitionally equal");
            }
        });

        ExpectOk("application_accepts_convertible_domain_and_result_types", () =>
        {
            Term convertibleNat = new Term.App(
                new Term.Lam("A", new Term.Sort(1), new Term.Bound(0)),
                new Term.NatTy());
            Term identity = new Term.Lam("n", convertibleNat, new Term.Bound(0));
            Term applied = new Term.App(identity, new Term.Zero());
            Term inferred = Typer.Infer(env, Ctx.Empty, applied, Fuel.Fresh());
            if (!Kernel.Defeq(env, Ctx.Empty, inferred, new Term.NatTy(), Fuel.Fresh()))
                throw new KernelException("application result type was not convertible to Nat");
            Typer.CheckClosed(env, applied, new Term.NatTy());
        });

        ExpectOk("global_definitions_unfold_during_application_checking", () =>
        {
            var declarations = new Env();
            Term alias = new Term.Const("NatAlias");
            declarations.PushDef("NatAlias", new Term.Sort(1), new Term.NatTy());
            declarations.PushDef("idNatAlias",
                new Term.Pi("n", alias, alias),
                new Term.Lam("n", alias, new Term.Bound(0)));
            Term application = new Term.App(new Term.Const("idNatAlias"), new Term.Zero());
            Typer.CheckClosed(declarations, application, alias);
        });

        ExpectOk("defeq_shared_fuel_model_fixtures", () =>
        {
            bool Compare(Term left, Term right, long budget) =>
                Kernel.Defeq(env, Ctx.Empty, left, right, new Fuel(budget));
            void MustExhaust(Term left, Term right, long budget)
            {
                try
                {
                    Compare(left, right, budget);
                }
                catch (KernelException)
                {
                    return;
                }
                throw new KernelException($"comparison unexpectedly fit in {budget} fuel");
            }

            // Exact syntax consumes no fuel, as it does in Rust and the Lean model.
            if (!Compare(new Term.Zero(), new Term.Zero(), 0))
                throw new KernelException("zero-fuel exact comparison failed");

            // Comparator debit and both WHNF runs share one budget.
            var applied = new Term.App(LamIdNat(), new Term.Zero());
            if (!Compare(applied, new Term.Zero(), 5))
                throw new KernelException("beta comparison failed at its modeled budget");
            MustExhaust(applied, new Term.Zero(), 4);

            // Alpha-renamed binders use the same recursive fuel behavior.
            var leftLam = new Term.Lam("x", new Term.NatTy(), new Term.Bound(0));
            var rightLam = new Term.Lam("y", new Term.NatTy(), new Term.Bound(0));
            if (!Compare(leftLam, rightLam, 4))
                throw new KernelException("alpha comparison failed at its modeled budget");
            MustExhaust(leftLam, rightLam, 2);

            // Mixed numerals and a value mismatch have the same exact thresholds.
            if (!Compare(One(), new Term.NatLit(1), 3))
                throw new KernelException("mixed numeral comparison failed");
            MustExhaust(One(), new Term.NatLit(1), 2);
            if (Compare(new Term.Zero(), new Term.NatLit(1), 3))
                throw new KernelException("different numerals compared equal");
            MustExhaust(new Term.Zero(), new Term.NatLit(1), 2);

            // A false first Sum field skips a second field that would exhaust
            // the shared budget if the evaluator visited it.
            var expensiveLeft = new Term.App(
                new Term.App(new Term.Zero(), new Term.Zero()), new Term.Zero());
            var expensiveRight = new Term.App(
                new Term.App(new Term.Zero(), new Term.Unit()), new Term.Zero());
            MustExhaust(expensiveLeft, expensiveRight, 3);
            var leftSum = new Term.Sum(new Term.NatTy(), expensiveLeft);
            var rightSum = new Term.Sum(new Term.Unit(), expensiveRight);
            if (Compare(leftSum, rightSum, 6))
                throw new KernelException("first-field mismatch was lost");

            // Successful fields consume one shared budget in left-to-right order.
            var pairLeft = new Term.Sum(new Term.NatLit(1), new Term.NatLit(1));
            var pairRight = new Term.Sum(One(), One());
            if (!Compare(pairLeft, pairRight, 9))
                throw new KernelException("ordered field comparisons did not share fuel");
            MustExhaust(pairLeft, pairRight, 8);

            // This is the dependent NatRec step-type comparison audited in
            // Lean, including the one- and two-binder motive lifts.
            var motive = new Term.Lam("n", new Term.NatTy(),
                new Term.Eq(new Term.NatTy(), new Term.Bound(0), new Term.Bound(0)));
            var eqN = new Term.Eq(new Term.NatTy(), new Term.Bound(0), new Term.Bound(0));
            var eqSuccN = new Term.Eq(new Term.NatTy(),
                new Term.Succ(new Term.Bound(1)), new Term.Succ(new Term.Bound(1)));
            var leftStepType = new Term.Pi("n", new Term.NatTy(),
                new Term.Pi("ih", eqN, eqSuccN));
            var rightStepType = new Term.Pi("n", new Term.NatTy(),
                new Term.Pi("ih",
                    new Term.App(Kernel.Shift(motive, 0, 1), new Term.Bound(0)),
                    new Term.App(Kernel.Shift(motive, 0, 2),
                        new Term.Succ(new Term.Bound(1)))));
            if (!Compare(leftStepType, rightStepType, 16))
                throw new KernelException("dependent NatRec step comparison exceeded modeled fuel");
            MustExhaust(leftStepType, rightStepType, 15);
        });

        ExpectOk("whnf_root_reduction_cases_match_the_model", () =>
        {
            Term Eval(Term term) => Kernel.Whnf(env, Ctx.Empty, term, Fuel.Fresh());
            Term Opaque(string name) => new Term.Const(name);
            void Equal(Term expected, Term actual)
            {
                if (!expected.Equals(actual))
                    throw new KernelException($"expected {Typer.Pp(expected)}, got {Typer.Pp(actual)}");
            }

            // Function-head normalization and post-beta continuation share
            // the budget: app, lambda head, then the resulting zero.
            Equal(new Term.Zero(), Kernel.Whnf(env, Ctx.Empty,
                new Term.App(LamIdNat(), new Term.Zero()), new Fuel(3)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, new Term.App(LamIdNat(), new Term.Zero()), new Fuel(2));
                throw new KernelException("insufficient shared reduction fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient shared reduction fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }

            // NatRec zero follows the modeled visits for the recursor, target,
            // and base; one fewer unit must fail closed.
            var natRecZero = new Term.NatRec(Opaque("m"), new Term.NatLit(9),
                Opaque("step"), new Term.Zero());
            Equal(new Term.NatLit(9), Kernel.Whnf(env, Ctx.Empty, natRecZero, new Fuel(3)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, natRecZero, new Fuel(2));
                throw new KernelException("insufficient NatRec fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient NatRec fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }

            Equal(new Term.Zero(), Eval(new Term.App(LamIdNat(), new Term.Zero())));
            var letZeta = new Term.Let("x", new Term.NatTy(), new Term.Zero(), new Term.Bound(0));
            Equal(new Term.Zero(), Kernel.Whnf(env, Ctx.Empty, letZeta, new Fuel(2)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, letZeta, new Fuel(1));
                throw new KernelException("insufficient let zeta fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient let zeta fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(new Term.Zero(), Eval(letZeta));
            var deltaEnv = new Env();
            deltaEnv.PushDef("whnf_delta_zero", new Term.NatTy(), new Term.Zero());
            var globalDelta = new Term.Const("whnf_delta_zero");
            Equal(new Term.Zero(), Kernel.Whnf(deltaEnv, Ctx.Empty, globalDelta, new Fuel(2)));
            try
            {
                Kernel.Whnf(deltaEnv, Ctx.Empty, globalDelta, new Fuel(1));
                throw new KernelException("insufficient global delta fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient global delta fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(One(), Eval(new Term.Let("x", new Term.NatTy(), One(), new Term.Bound(0))));
            var eqRecRefl = new Term.EqRec(new Term.NatTy(), new Term.Zero(), Opaque("m"),
                new Term.NatLit(7), new Term.Zero(), new Term.Refl(new Term.NatTy(), new Term.Zero()));
            Equal(new Term.NatLit(7), Kernel.Whnf(env, Ctx.Empty, eqRecRefl, new Fuel(3)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, eqRecRefl, new Fuel(2));
                throw new KernelException("insufficient EqRec reflexivity fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient EqRec reflexivity fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(new Term.NatLit(7), Eval(eqRecRefl));
            var eqRecNeutral = new Term.EqRec(new Term.NatTy(), new Term.Zero(), Opaque("m"),
                new Term.NatLit(7), new Term.Zero(), Opaque("h"));
            Equal(eqRecNeutral, Kernel.Whnf(env, Ctx.Empty, eqRecNeutral, new Fuel(2)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, eqRecNeutral, new Fuel(1));
                throw new KernelException("insufficient EqRec neutral-equation fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient EqRec neutral-equation fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(eqRecNeutral, Eval(eqRecNeutral));
            var pair = new Term.Pair(Opaque("S"), new Term.Zero(), new Term.Star());
            var fstPair = new Term.Fst(pair);
            Equal(new Term.Zero(), Kernel.Whnf(env, Ctx.Empty, fstPair, new Fuel(3)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, fstPair, new Fuel(2));
                throw new KernelException("insufficient fst pair fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient fst pair fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(new Term.Zero(), Eval(fstPair));
            var sndPair = new Term.Snd(pair);
            Equal(new Term.Star(), Kernel.Whnf(env, Ctx.Empty, sndPair, new Fuel(3)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, sndPair, new Fuel(2));
                throw new KernelException("insufficient snd pair fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient snd pair fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(new Term.Star(), Eval(sndPair));
            var fstNeutral = new Term.Fst(Opaque("p"));
            Equal(fstNeutral, Kernel.Whnf(env, Ctx.Empty, fstNeutral, new Fuel(2)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, fstNeutral, new Fuel(1));
                throw new KernelException("insufficient fst neutral-pair fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient fst neutral-pair fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            var sndNeutral = new Term.Snd(Opaque("p"));
            Equal(sndNeutral, Kernel.Whnf(env, Ctx.Empty, sndNeutral, new Fuel(2)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, sndNeutral, new Fuel(1));
                throw new KernelException("insufficient snd neutral-pair fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient snd neutral-pair fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(fstNeutral, Eval(fstNeutral));
            Equal(sndNeutral, Eval(sndNeutral));
            var sumLeft = new Term.SumRec(Opaque("m"), Opaque("left"), Opaque("right"),
                new Term.Inl(Opaque("Sum"), new Term.Zero()));
            var expectedSumLeft = new Term.App(Opaque("left"), new Term.Zero());
            Equal(expectedSumLeft, Kernel.Whnf(env, Ctx.Empty, sumLeft, new Fuel(4)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, sumLeft, new Fuel(3));
                throw new KernelException("insufficient SumRec left fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient SumRec left fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(expectedSumLeft, Eval(sumLeft));
            var sumRight = new Term.SumRec(Opaque("m"), Opaque("left"), Opaque("right"),
                new Term.Inr(Opaque("Sum"), new Term.Star()));
            var expectedSumRight = new Term.App(Opaque("right"), new Term.Star());
            Equal(expectedSumRight, Kernel.Whnf(env, Ctx.Empty, sumRight, new Fuel(4)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, sumRight, new Fuel(3));
                throw new KernelException("insufficient SumRec right fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient SumRec right fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(expectedSumRight, Eval(sumRight));
            var sumNeutral = new Term.SumRec(Opaque("m"), Opaque("left"), Opaque("right"), Opaque("sum"));
            Equal(sumNeutral, Kernel.Whnf(env, Ctx.Empty, sumNeutral, new Fuel(2)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, sumNeutral, new Fuel(1));
                throw new KernelException("insufficient SumRec neutral-target fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient SumRec neutral-target fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(sumNeutral, Eval(sumNeutral));
            var unitRecStar = new Term.UnitRec(Opaque("m"), new Term.NatLit(7), new Term.Star());
            Equal(new Term.NatLit(7), Kernel.Whnf(env, Ctx.Empty, unitRecStar, new Fuel(3)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, unitRecStar, new Fuel(2));
                throw new KernelException("insufficient UnitRec star fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient UnitRec star fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(new Term.NatLit(7), Eval(unitRecStar));

            Term motive = Opaque("m"), baseCase = new Term.NatLit(9), step = Opaque("step");
            Equal(baseCase, Eval(new Term.NatRec(motive, baseCase, step, new Term.Zero())));
            Equal(baseCase, Eval(new Term.NatRec(motive, baseCase, step, new Term.NatLit(0))));
            Term expectedSucc = new Term.App(new Term.App(step, new Term.Zero()),
                new Term.NatRec(motive, baseCase, step, new Term.Zero()));
            var natRecSucc = new Term.NatRec(motive, baseCase, step,
                new Term.Succ(new Term.Zero()));
            Equal(expectedSucc, Kernel.Whnf(env, Ctx.Empty, natRecSucc, new Fuel(5)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, natRecSucc, new Fuel(4));
                throw new KernelException("insufficient NatRec successor fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient NatRec successor fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(expectedSucc, Eval(natRecSucc));
            var unaryPredecessor = new Term.NatLit(1);
            Term expectedUnaryNonzero = new Term.App(new Term.App(step, unaryPredecessor),
                new Term.NatRec(motive, baseCase, step, unaryPredecessor));
            var natRecUnaryNonzero = new Term.NatRec(motive, baseCase, step,
                new Term.Succ(unaryPredecessor));
            Equal(expectedUnaryNonzero, Kernel.Whnf(env, Ctx.Empty, natRecUnaryNonzero, new Fuel(5)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, natRecUnaryNonzero, new Fuel(4));
                throw new KernelException("insufficient unary NatRec nonzero-predecessor fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient unary NatRec nonzero-predecessor fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(expectedUnaryNonzero, Eval(natRecUnaryNonzero));
            Term expectedLiteralSucc = new Term.App(new Term.App(step, new Term.NatLit(0)),
                new Term.NatRec(motive, baseCase, step, new Term.NatLit(0)));
            var natRecLiteralSucc = new Term.NatRec(motive, baseCase, step, new Term.NatLit(1));
            Equal(expectedLiteralSucc, Kernel.Whnf(env, Ctx.Empty, natRecLiteralSucc, new Fuel(5)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, natRecLiteralSucc, new Fuel(4));
                throw new KernelException("insufficient compact NatRec successor fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient compact NatRec successor fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(expectedLiteralSucc, Eval(natRecLiteralSucc));
            var natRecNeutral = new Term.NatRec(motive, baseCase, step, Opaque("n"));
            Equal(natRecNeutral, Kernel.Whnf(env, Ctx.Empty, natRecNeutral, new Fuel(2)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, natRecNeutral, new Fuel(1));
                throw new KernelException("insufficient NatRec neutral-target fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient NatRec neutral-target fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(natRecNeutral, Eval(natRecNeutral));
            var emptyRecNeutral = new Term.EmptyRec(Opaque("m"), Opaque("p"));
            Equal(emptyRecNeutral, Kernel.Whnf(env, Ctx.Empty, emptyRecNeutral, new Fuel(2)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, emptyRecNeutral, new Fuel(1));
                throw new KernelException("insufficient EmptyRec neutral-proof fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient EmptyRec neutral-proof fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(emptyRecNeutral, Eval(emptyRecNeutral));
            var unitRecNeutral = new Term.UnitRec(Opaque("m"), Opaque("p"), Opaque("u"));
            Equal(unitRecNeutral, Kernel.Whnf(env, Ctx.Empty, unitRecNeutral, new Fuel(2)));
            try
            {
                Kernel.Whnf(env, Ctx.Empty, unitRecNeutral, new Fuel(1));
                throw new KernelException("insufficient UnitRec neutral-target fuel was accepted");
            }
            catch (KernelException e) when (e.Message != "insufficient UnitRec neutral-target fuel was accepted")
            {
                if (e.Message != "reduction fuel exhausted") throw;
            }
            Equal(unitRecNeutral, Eval(unitRecNeutral));
        });

        ExpectFail("rejects_ill_typed_app", () =>
            Typer.Infer(env, Ctx.Empty, new Term.App(new Term.Zero(), new Term.Zero()), Fuel.Fresh()));

        ExpectFail("rejects_open_term_as_closed", () =>
            Typer.Infer(env, Ctx.Empty, new Term.Bound(0), Fuel.Fresh()));

        ExpectOk("environment_rejects_invalid_declarations_atomically", () =>
        {
            var declarations = new Env();
            void Rejected(Action insert)
            {
                bool rejected = false;
                try { insert(); }
                catch (KernelException) { rejected = true; }
                if (!rejected || declarations.Lookup("bad") is not null)
                    throw new KernelException("invalid declaration changed the environment");
            }
            foreach (Term ty in new Term[] { new Term.Zero(), new Term.Bound(0), new Term.Const("bad") })
                Rejected(() => declarations.PushAxiom("bad", ty));
            foreach (Term value in new Term[] { new Term.Zero(), new Term.Bound(0), new Term.Const("bad") })
                Rejected(() => declarations.PushDef("bad", new Term.Empty(), value));
            declarations.PushDef("bad", new Term.NatTy(), new Term.Zero());
            Typer.CheckClosed(declarations, new Term.Const("bad"), new Term.NatTy());
        });

        ExpectOk("environment_rejects_local_indices_even_when_they_alias_globals", () =>
        {
            var declarations = new Env();
            declarations.PushAxiom("T", new Term.Sort(1));
            void Reject(Action insert)
            {
                bool rejected = false;
                try { insert(); }
                catch (KernelException) { rejected = true; }
                if (!rejected)
                    throw new KernelException("open declaration aliased a global variable");
            }
            Reject(() => declarations.PushAxiom("bad_axiom", new Term.Bound(0)));
            if (declarations.Lookup("bad_axiom") is not null)
                throw new KernelException("rejected axiom changed the environment");
            Reject(() => declarations.PushDef("bad_def", new Term.Const("T"), new Term.Bound(0)));
            if (declarations.Lookup("bad_def") is not null)
                throw new KernelException("rejected definition changed the environment");
        });

        ExpectFail("check_validates_claim_before_conversion", () =>
            Typer.CheckClosed(env, new Term.Zero(),
                new Term.Let("unused", new Term.NatTy(), new Term.Star(), new Term.NatTy())));

        ExpectOk("extreme_bound_indices_are_errors", () =>
        {
            foreach (Ctx ctx in new[] { Ctx.Empty, Ctx.Empty.Extended(new Term.NatTy(), null) })
                foreach (int i in new[] { -1, int.MinValue, 1, int.MaxValue - 1, int.MaxValue })
                    RequireKernelError($"unbound variable ${i}", () =>
                        Typer.Infer(env, ctx, new Term.Bound(i), Fuel.Fresh()));
        });

        ExpectOk("exhausted_conversion_fails_closed", () =>
        {
            RequireKernelError("reduction fuel exhausted", () =>
                Kernel.Whnf(env, Ctx.Empty, new Term.Zero(), new Fuel(0)));
            RequireKernelError("definitional-equality fuel exhausted", () =>
                Kernel.Defeq(env, Ctx.Empty, new Term.NatTy(), new Term.Unit(), new Fuel(0)));
            RequireKernelError("reduction fuel exhausted", () =>
                Typer.Check(env, Ctx.Empty, new Term.Zero(), new Term.NatTy(), new Fuel(0)));
        });

        ExpectOk("succ_of_zero_is_nat_by_refl", () =>
            Typer.CheckClosed(env,
                new Term.Refl(new Term.NatTy(), One()),
                new Term.Eq(new Term.NatTy(), One(), One())));

        ExpectFail("wrong_equality_rejected", () =>
            Typer.CheckClosed(env,
                new Term.Refl(new Term.NatTy(), new Term.Zero()),
                new Term.Eq(new Term.NatTy(), new Term.Zero(), One())));

        ExpectOk("nested_binder_lookup", () =>
        {
            var inner = new Term.Pi("h", new Term.Bound(0), new Term.Bound(1));
            var ty = new Term.Pi("p", new Term.Sort(0), inner);
            Term sort = Typer.Infer(env, Ctx.Empty, ty, Fuel.Fresh());
            if (!sort.Equals(new Term.Sort(0)))
            {
                throw new KernelException($"got {Typer.Pp(sort)}");
            }
        });

        ExpectFail("rejects_bad_check", () =>
            Syntax.ElaborateSource("check(zero): (n: Nat) => Nat;\n"));

        ExpectFail("induction_requires_universal_expected_type", () =>
            Syntax.ElaborateSource("check(induction(zero, (n: Nat) => (ih: Nat) => ih)): Nat;\n"));
        ExpectFail("induction_step_is_checked_at_the_motive", () =>
            Syntax.ElaborateSource("check(induction(refl(Nat, zero), intro(intro(refl(Nat, n))))): (n: Nat) => Eq(Nat, n, n);\n"));
        ExpectFail("nat_cases_successor_is_checked_at_the_motive", () =>
            Syntax.ElaborateSource("check(cases(rfl, intro(refl(Nat, n)))): (n: Nat) => Eq(Nat, n, n);\n"));
        ExpectFail("sum_cases_branch_is_checked_at_the_motive", () =>
            Syntax.ElaborateSource("check(cases(intro(rfl), intro(rfl))): (s: Sum(Nat, Nat)) => Nat;\n"));

        ExpectFail("cases_requires_universal_expected_type", () =>
            Syntax.ElaborateSource("check(cases(zero, (n: Nat) => zero)): Nat;\n"));

        ExpectFail("rfl_requires_equality_expected_type", () =>
            Syntax.ElaborateSource("check(rfl): Nat;\n"));

        ExpectFail("intro_requires_universal_expected_type", () =>
            Syntax.ElaborateSource("check(intro(zero)): Nat;\n"));

        ExpectFail("symm_requires_equality_expected_type", () =>
            Syntax.ElaborateSource("check(symm(rfl)): Nat;\n"));

        ExpectFail("trans_requires_equality_expected_type", () =>
            Syntax.ElaborateSource("check(trans(zero, rfl, rfl)): Nat;\n"));

        ExpectFail("split_requires_and_expected_type", () =>
            Syntax.ElaborateSource("check(split(zero, zero)): Prop;\n"));

        ExpectFail("left_requires_or_expected_type", () =>
            Syntax.ElaborateSource("check(left(zero)): Prop;\n"));

        ExpectFail("absurd_requires_empty_proof", () =>
            Syntax.ElaborateSource("check(absurd(zero)): Nat;\n"));

        ExpectFail("exists_requires_exists_expected_type", () =>
            Syntax.ElaborateSource("check(exists(zero, zero)): Nat;\n"));

        ExpectFail("rejects_unknown_const", () =>
            Syntax.ElaborateSource("check(nosuchthing): Nat;\n"));

        ExpectOk("sum_conversion_preserves_local_scope", () =>
        {
            var ctx = Ctx.Empty
                .Extended(new Term.Sort(1), new Term.Unit())
                .Extended(new Term.Sort(1), new Term.NatTy());
            Term Sum(Term right) => new Term.Sum(new Term.NatTy(), right);
            if (!Kernel.Defeq(env, ctx, Sum(new Term.Bound(0)), Sum(new Term.NatTy()), Fuel.Fresh())
                || Kernel.Defeq(env, ctx, Sum(new Term.Bound(1)), Sum(new Term.NatTy()), Fuel.Fresh()))
            {
                throw new KernelException("Sum comparison changed the local scope");
            }
        });

        ExpectOk("nat_literals_work", () =>
            Syntax.ElaborateSource("check(2): Nat;\n"));

        ExpectOk("numerals_compare_by_value", () =>
        {
            if (Kernel.NatValue(new Term.NatLit(3)) != 3
                || Kernel.NatValue(new Term.Zero()) != 0
                || Kernel.NatValue(new Term.NatTy()) is not null
                || Kernel.NatValue(new Term.Bound(0)) is not null)
                throw new KernelException("bad NatValue");
            Term spine = new Term.Succ(new Term.Succ(new Term.Zero()));
            if (Kernel.NatValue(spine) != 2)
                throw new KernelException("bad NatValue for a Succ spine");
            Term mixed = new Term.Succ(new Term.NatLit(2));
            if (!Kernel.Defeq(env, Ctx.Empty, mixed, new Term.NatLit(3), Fuel.Fresh()))
                throw new KernelException("mixed numerals should be equal by value");
            if (Kernel.Defeq(env, Ctx.Empty, mixed, new Term.NatLit(4), Fuel.Fresh()))
                throw new KernelException("distinct numerals should be unequal");
            if (!Typer.Infer(env, Ctx.Empty, mixed, Fuel.Fresh()).Equals(new Term.NatTy()))
                throw new KernelException("closed numeral should check as Nat");
            if (!Typer.Infer(env, Ctx.Empty, new Term.NatLit(1_000_000), Fuel.Fresh()).Equals(new Term.NatTy()))
                throw new KernelException("compact literal should check as Nat");
        });

        ExpectOk("natrec_computes_over_compact_literals", () =>
        {
            Term motive = new Term.Lam("u", new Term.NatTy(), new Term.NatTy());
            Term step = new Term.Lam("n", new Term.NatTy(),
                new Term.Lam("ih", new Term.NatTy(), new Term.Succ(new Term.Bound(0))));
            Term target = new Term.NatRec(motive, new Term.Zero(), step, new Term.NatLit(2));
            Term two = new Term.Succ(new Term.Succ(new Term.Zero()));
            if (!Kernel.Defeq(env, Ctx.Empty, target, two, Fuel.Fresh()))
                throw new KernelException("natRec over NatLit(2) should reach (succ (succ zero))");
        });

        ExpectOk("false_claims_over_big_literals_report_mismatch", () =>
        {
            Term big = new Term.NatLit(1_000_000);
            RequireKernelError(
                "type mismatch: inferred (Eq Nat 1000000 1000000) but expected (Eq Nat 1000000 1000001)",
                () => Typer.CheckClosed(env,
                    new Term.Refl(new Term.NatTy(), big),
                    new Term.Eq(new Term.NatTy(), big, new Term.NatLit(1_000_001))));
        });

        ExpectOk("mismatch_errors_truncate_deep_types", () => RunBigStack(() =>
        {
            Term ty = new Term.NatTy();
            for (int i = 0; i < 600; i++)
                ty = new Term.Pi($"x{i}", new Term.NatTy(), ty);
            try
            {
                Typer.CheckClosed(env, new Term.Zero(), ty);
                throw new KernelException("expected a type mismatch");
            }
            catch (KernelException e)
            {
                if (!e.Message.StartsWith("type mismatch: inferred ", StringComparison.Ordinal)
                    || !e.Message.EndsWith("...", StringComparison.Ordinal)
                    || e.Message.Length > 2 * (Typer.PpLimit + 3) + 64)
                    throw new KernelException($"unbounded mismatch error ({e.Message.Length} chars)");
            }
        }));

        ExpectOk("pp_prints_ts_shaped_terms", () =>
        {
            static void RequirePp(Term term, string expected)
            {
                string actual = Typer.Pp(term);
                if (actual != expected)
                    throw new KernelException($"pp mismatch: got `{actual}`, want `{expected}`");
            }
            RequirePp(new Term.Lam("n", new Term.NatTy(), new Term.Bound(0)), "lam((n: Nat) => n)");
            RequirePp(new Term.Pi("n", new Term.NatTy(), new Term.NatTy()), "pi((n: Nat) => Nat)");
            RequirePp(new Term.App(new Term.App(new Term.Const("f"), new Term.Zero()), new Term.Zero()), "f(zero)(zero)");
            RequirePp(new Term.Let("x", new Term.NatTy(), new Term.Zero(), new Term.Bound(0)), "let x: Nat = zero; x");
            RequirePp(new Term.Sigma(new Term.NatTy(), new Term.Bound(0)), "Sigma((_: Nat) => _)");
            RequirePp(new Term.Bound(5), "$5");
        });

        ExpectOk("nat_literal_cap_boundary", () =>
        {
            Syntax.ElaborateSource("check(10000000): Nat;\n");
            Syntax.ElaborateSource("check(2000000): Nat;\n");
            RequireKernelError("declaration 1: nat literal too large", () =>
                Syntax.ElaborateSource("check(10000001): Nat;\n"));
        });

        ExpectOk("binder_nesting_cap_boundary", () => RunBigStack(() =>
        {
            Syntax.ElaborateSource(NestedLams(Syntax.MaxBinderDepth - 1));
            RequireKernelError("declaration 1: maximum nesting depth exceeded", () =>
                Syntax.ElaborateSource(NestedLams(Syntax.MaxBinderDepth + 1)));
        }));

        ExpectOk("syntax_nesting_cap_is_clean", () => RunBigStack(() =>
        {
            var sb = new System.Text.StringBuilder("check(");
            for (int i = 0; i < Syntax.MaxSyntaxDepth + 1000; i++)
                sb.Append("succ(");
            sb.Append("zero");
            sb.Append(')', Syntax.MaxSyntaxDepth + 1000);
            sb.Append("): Nat;");
            // Raw-syntax errors surface before per-declaration tagging.
            RequireKernelError("maximum nesting depth exceeded", () =>
                Syntax.ElaborateSource(sb.ToString()));
        }));

        ExpectOk("universe_successor_does_not_wrap", () =>
        {
            Term top = Typer.Infer(env, Ctx.Empty, new Term.Sort(ulong.MaxValue - 1), Fuel.Fresh());
            if (!top.Equals(new Term.Sort(ulong.MaxValue)))
            {
                throw new KernelException("incorrect representable universe successor");
            }
            RequireKernelError("universe level overflow", () =>
                Typer.Infer(env, Ctx.Empty, new Term.Sort(ulong.MaxValue), Fuel.Fresh()));
        });

        ExpectOk("duplicate_insertion_preserves_environment", () =>
        {
            foreach (bool firstAxiom in new[] { false, true })
            {
                foreach (bool secondAxiom in new[] { false, true })
                {
                    var declarations = new Env();
                    if (firstAxiom)
                    {
                        declarations.PushAxiom("P", new Term.Sort(0));
                    }
                    else
                    {
                        declarations.PushDef("P", new Term.Sort(0),
                            new Term.Eq(new Term.NatTy(), new Term.Zero(), new Term.Zero()));
                    }
                    RequireKernelError("duplicate declaration `P`", () =>
                    {
                        if (secondAxiom)
                        {
                            declarations.PushAxiom("P", new Term.Sort(1));
                        }
                        else
                        {
                            declarations.PushDef("P", new Term.Sort(1), new Term.NatTy());
                        }
                    });
                    bool preserved = declarations.Lookup("P") switch
                    {
                        Decl.Axiom(var ty) => firstAxiom && ty.Equals(new Term.Sort(0)),
                        Decl.Def(var ty, var value) => !firstAxiom && ty.Equals(new Term.Sort(0)) && value is Term.Eq,
                        _ => false,
                    };
                    if (!preserved)
                    {
                        throw new KernelException("duplicate insertion changed the existing declaration");
                    }
                }
            }
        });

        ExpectOk("rejects_global_redefinitions", () =>
        {
            var cases = new (string Source, int Tag, string Name)[]
            {
                ("def P: Prop = Eq(Nat, zero, zero);\ndef h: P = refl(Nat, zero);\n" +
                 "def P: Prop = Empty;\ncheck(h): Empty;\n", 3, "P"),
                ("axiom X: Prop;\naxiom X: Type(0);\n", 2, "X"),
                ("axiom X: Prop;\ndef X: Prop = Empty;\n", 2, "X"),
                ("def X: Prop = Empty;\naxiom X: Prop;\n", 2, "X"),
                ("def x: Nat = zero;\ndef x: Nat = x;\n", 2, "x"),
            };
            foreach (var (source, tag, name) in cases)
            {
                RequireKernelError($"declaration {tag}: duplicate declaration `{name}`", () =>
                    Syntax.ElaborateSource(source));
            }
            Syntax.ElaborateSource("def x: Nat = zero;\n" +
                "check((x: Unit) => x): (x: Unit) => Unit;\ncheck(x): Nat;\n");
        });

        ExpectOk("rejects_universe_overflow", () =>
        {
            foreach (string source in new[]
            {
                "check(Sort(18446744073709551615)): Prop;\n",
                "check(Type(18446744073709551615)): Type(0);\n",
                "check(Type(18446744073709551614)): Prop;\n",
            })
            {
                RequireKernelError("declaration 1: universe level overflow", () =>
                    Syntax.ElaborateSource(source));
            }
            Syntax.ElaborateSource("check(Sort(18446744073709551613)): Sort(18446744073709551614);\n");
        });

        ExpectOk("variable_arithmetic_fails_closed", () =>
        {
            foreach (var (index, cutoff, delta) in new[] {
                (int.MaxValue, 0, 1), (0, 0, -1), (1, 1, -1), (-1, 0, 1), (0, -1, 1) })
                RequireKernelError("variable index overflow", () =>
                    Kernel.Shift(new Term.Bound(index), cutoff, delta));
            var body = new Term.Lam("z", new Term.NatTy(), new Term.Bound(1));
            RequireKernelError("variable index overflow", () => Kernel.Shift(body, int.MaxValue, 1));
            RequireKernelError("variable index overflow", () => Kernel.SubstTop(new Term.Bound(int.MaxValue), body));
            if (!Kernel.Shift(new Term.Bound(0), 0, int.MaxValue).Equals(new Term.Bound(int.MaxValue)))
                throw new KernelException("maximum representable shifted index was rejected");
            if (!Kernel.Shift(new Term.Bound(0), 1, int.MaxValue).Equals(new Term.Bound(0)))
                throw new KernelException("maximum shift changed a protected local");
            if (!Kernel.Shift(new Term.Bound(0), 1, -1).Equals(new Term.Bound(0)))
                throw new KernelException("shift changed a protected local");
            var nestedOuter = new Term.Lam("x", new Term.NatTy(), new Term.Bound(2));
            if (!Kernel.Shift(nestedOuter, 0, -1).Equals(
                new Term.Lam("x", new Term.NatTy(), new Term.Bound(1))))
                throw new KernelException("negative shift changed the wrong outer index");
            RequireKernelError("variable index overflow", () => Kernel.Shift(
                new Term.Lam("x", new Term.NatTy(), new Term.Bound(1)), 0, -1));
            if (!Kernel.SubstTop(new Term.Zero(), new Term.Lam(
                "x", new Term.NatTy(), new Term.Bound(1))).Equals(
                    new Term.Lam("x", new Term.NatTy(), new Term.Zero())))
                throw new KernelException("substitution did not lift into a nested binder");
        });

        ExpectOk("concurrent_insertion_preserves_environment", () =>
        {
            var declarations = new Env();
            // Slow validation widens the old check/insert race. All workers
            // start together, with distinct definitions of the same name.
            Term ty = new Term.Sort(0);
            for (int i = 0; i < 180; i++)
                ty = new Term.Let("x", new Term.NatTy(), new Term.Zero(), ty);
            using var start = new Barrier(8);
            int accepted = 0;
            var errors = new System.Collections.Concurrent.ConcurrentQueue<Exception>();
            var threads = Enumerable.Range(0, 8).Select(i => new Thread(() =>
            {
                start.SignalAndWait();
                try
                {
                    Term value = i % 2 == 0 ? new Term.Empty()
                        : new Term.Eq(new Term.NatTy(), new Term.Zero(), new Term.Zero());
                    declarations.PushDef("P", ty, value);
                    Interlocked.Increment(ref accepted);
                }
                catch (KernelException e) when (e.Message == "duplicate declaration `P`") { }
                catch (Exception e) { errors.Enqueue(e); }
            })).ToArray();
            foreach (var thread in threads) thread.Start();
            foreach (var thread in threads) thread.Join();
            if (accepted != 1 || !errors.IsEmpty)
                throw new KernelException($"concurrent insertion accepted {accepted} definitions; {errors.Count} unexpected errors");
            var original = declarations.Lookup("P");
            RequireKernelError("duplicate declaration `P`", () => declarations.PushAxiom("P", new Term.NatTy()));
            if (!ReferenceEquals(original, declarations.Lookup("P")))
                throw new KernelException("concurrent insertion changed the winner");
        });

        string? examples = FindExamplesDir();
        if (examples is null)
        {
            Fail("examples", "could not locate examples/ directory from " + AppContext.BaseDirectory);
        }
        else
        {
            ExpectOk("logic_sugar_binder_shifts", () =>
            {
                var declaration = (RawDecl.Check)TsSyntax.ParseFile("check(Prop.And(P, P)): Prop;\n")[0];
                var scope = new List<string> { "P", "h" };
                Term actual = Syntax.ElabTerm(declaration.Term, scope);
                var expected = new Term.Sigma(new Term.Bound(1), new Term.Bound(2));
                if (!actual.Equals(expected) || !scope.SequenceEqual(new[] { "P", "h" }))
                    throw new KernelException($"And expanded with incorrect scope: {Typer.Pp(actual)}");

                var collision = (RawDecl.Check)TsSyntax.ParseFile(
                    "check(Prop.And(P, __mini_kernel_anon_0)): Prop;\n")[0];
                Term collisionTerm = Syntax.ElabTerm(collision.Term, new List<string> { "P" });
                var collisionExpected = new Term.Sigma(new Term.Bound(0),
                    new Term.Const("__mini_kernel_anon_0"));
                if (!collisionTerm.Equals(collisionExpected))
                    throw new KernelException("anonymous And binder captured a source name");

                var iff = (RawDecl.Check)TsSyntax.ParseFile("check(Prop.Iff(P, Q)): Prop;\n")[0];
                Term iffTerm = Syntax.ElabTerm(iff.Term, new List<string> { "P", "Q" });
                var iffExpected = new Term.Sigma(
                    new Term.Pi("_imp", new Term.Bound(1), new Term.Bound(1)),
                    new Term.Pi("_imp", new Term.Bound(1), new Term.Bound(3)));
                if (!iffTerm.Equals(iffExpected))
                    throw new KernelException($"Iff expanded with incorrect scope: {Typer.Pp(iffTerm)}");

                static Term Elaborate(string source, params string[] names)
                {
                    var declaration = (RawDecl.Check)TsSyntax.ParseFile($"check({source}): Prop;")[0];
                    return Syntax.ElabTerm(declaration.Term, names.ToList());
                }
                if (!Elaborate("Prop.True").Equals(new Term.Pi("_true", new Term.Empty(), new Term.Empty())) ||
                    !Elaborate("Prop.False").Equals(new Term.Empty()))
                    throw new KernelException("truth proposition aliases expanded incorrectly");
                if (!Elaborate("Prop.And(P, Q)", "P", "Q").Equals(
                    new Term.Sigma(new Term.Bound(1), new Term.Bound(1))))
                    throw new KernelException("And proposition alias expanded incorrectly");
                if (!Elaborate("Prop.Imp(P, Q)", "P", "Q").Equals(
                    new Term.Pi("_imp", new Term.Bound(1), new Term.Bound(1))))
                    throw new KernelException("Imp proposition alias expanded incorrectly");
                if (!Elaborate("Prop.Or(P, Q)", "P", "Q").Equals(
                    new Term.Sum(new Term.Bound(1), new Term.Bound(0))))
                    throw new KernelException("Or proposition alias expanded incorrectly");
                if (!Elaborate("Prop.Not(P)", "P").Equals(
                    new Term.Pi("_not", new Term.Bound(0), new Term.Empty())))
                    throw new KernelException("Not proposition alias expanded incorrectly");
                var quantifiedType = new Term.Eq(new Term.NatTy(), new Term.Bound(0), new Term.Bound(0));
                if (!Elaborate("Prop.Forall((x: Nat) => Eq(Nat, x, x))").Equals(
                    new Term.Pi("x", new Term.NatTy(), quantifiedType)) ||
                    !Elaborate("Prop.Exists((x: Nat) => Eq(Nat, x, x))").Equals(
                    new Term.Sigma(new Term.NatTy(), quantifiedType)))
                    throw new KernelException("quantifier proposition aliases expanded incorrectly");
            });

            ExpectOk("variable_operations_agree_with_name_resolution", () =>
            {
                static Term Named(string source, params string[] scope)
                {
                    var declaration = (RawDecl.Check)TsSyntax.ParseFile($"check({source}): Nat;")[0];
                    return Syntax.ElabTerm(declaration.Term, scope.ToList());
                }
                foreach (string template in File.ReadLines(Path.Combine(examples, "..", "tests", "substitution.txt"))
                    .Where(s => s.Length != 0 && !s.StartsWith("//")))
                {
                    foreach (string source in new[] { template,
                        $"(y: __x) => let w: __x = __x; app({template}, __a)" })
                    {
                        Term term = Named(source, "__a", "__b", "__x");
                        string[] originalScope = ["__a", "__b", "__x"];
                        for (int cutoff = 0; cutoff <= 2; cutoff++)
                        for (int amount = 1; amount <= 2; amount++)
                        {
                            string[] shiftedScope = originalScope.Take(originalScope.Length - cutoff)
                                .Concat(Enumerable.Range(0, amount).Select(i => $"unused{i}"))
                                .Concat(originalScope.Skip(originalScope.Length - cutoff)).ToArray();
                            if (!Kernel.Shift(term, cutoff, amount).Equals(Named(source, shiftedScope)))
                                throw new KernelException($"shift by {amount} at cutoff {cutoff} disagrees with name resolution: {source}");
                        }
                        foreach (string replacement in new[] { "zero", "__a", "lam((k: __a) => app(__b, k))" })
                        {
                            Term arg = Named(replacement, "__a", "__b");
                            Term expected = Named(source.Replace("__x", replacement), "__a", "__b");
                            if (!Kernel.SubstTop(arg, term).Equals(expected))
                                throw new KernelException($"substitution disagrees with name resolution: {source}");
                        }
                    }
                }
            });
            string soundness = Path.Combine(examples, "..", "tests", "soundness");
            ExpectOk("soundness_accept", () =>
                Syntax.ElaborateSource(File.ReadAllText(Path.Combine(soundness, "accept.mk"))));
            string[] rejected = Directory.GetFiles(Path.Combine(soundness, "reject"), "*.mk");
            if (rejected.Length < 28) Fail("soundness_fixtures", "missing rejection fixtures");
            foreach (string path in rejected.OrderBy(path => path))
                ExpectFail("soundness_" + Path.GetFileNameWithoutExtension(path), () =>
                    Syntax.ElaborateSource(File.ReadAllText(path)));
            foreach (string file in new[] { "logic.mk", "logic-sugar.mk", "nat.mk", "prime-factorization.mk" })
            {
                string path = Path.Combine(examples, file);
                ExpectOk($"example_{file}", () =>
                    Syntax.ElaborateSource(File.ReadAllText(path)));
            }
            static void RoundTripTerms(string path, string tag)
            {
                string src = File.ReadAllText(path);
                List<RawDecl> decls = TsSyntax.ParseFile(src);
                string rendered = string.Join("\n", decls.Select(TsSyntax.RenderDecl));
                List<RawDecl> redecls = TsSyntax.ParseFile(rendered);
                if (redecls.Count != decls.Count)
                    throw new KernelException($"{tag}: decl count diverged");
                var (env1, log1) = Syntax.ElaborateSource(src);
                var (env2, log2) = Syntax.ElaborateSource(rendered);
                if (!log1.SequenceEqual(log2))
                    throw new KernelException($"{tag}: log diverged");
                foreach (RawDecl decl in decls)
                {
                    string? name = decl switch
                    {
                        RawDecl.Axiom(var n, _) => n,
                        RawDecl.Def(var n, _, _) => n,
                        _ => null,
                    };
                    if (name is null) continue;
                    Decl? first = env1.Lookup(name);
                    Decl? second = env2.Lookup(name);
                    if (first is null || second is null || !first.Equals(second))
                        throw new KernelException($"{tag}: term for `{name}` diverged");
                }
            }
            static void RoundTripRejects(string path, string tag)
            {
                string src = File.ReadAllText(path);
                List<RawDecl> decls = TsSyntax.ParseFile(src);
                string rendered = string.Join("\n", decls.Select(TsSyntax.RenderDecl));
                TsSyntax.ParseFile(rendered);
                string? first = null, second = null;
                try { Syntax.ElaborateSource(src); }
                catch (KernelException e) { first = e.Message; }
                try { Syntax.ElaborateSource(rendered); }
                catch (KernelException e) { second = e.Message; }
                if (first is null || second is null || first != second)
                    throw new KernelException($"{tag}: rejection diverged ('{first}' vs '{second}')");
            }
            foreach (string file in new[] { "logic.mk", "logic-sugar.mk", "nat.mk", "prime-factorization.mk" })
                ExpectOk($"ts_roundtrip_{file}", () =>
                    RoundTripTerms(Path.Combine(examples, file), file));
            ExpectOk("ts_roundtrip_prime_four", () =>
                RoundTripRejects(Path.Combine(examples, "..", "tests", "fixtures", "prime-four.mk"), "prime-four.mk"));
            ExpectOk("ts_roundtrip_accept", () =>
                RoundTripTerms(Path.Combine(soundness, "accept.mk"), "accept.mk"));
            foreach (string path in Directory.GetFiles(Path.Combine(soundness, "reject"), "*.mk").OrderBy(p => p))
                ExpectOk("ts_roundtrip_reject_" + Path.GetFileNameWithoutExtension(path), () =>
                    RoundTripRejects(path, Path.GetFileName(path)));
            string nat = File.ReadAllText(Path.Combine(examples, "nat.mk"));
            ExpectFail("rewrite_rejects_absent_nested_subterm", () =>
                Syntax.ElaborateSource(nat +
                    "\ncheck(rewrite(Eq(Nat, app(app(add, 0), 1), app(app(add, 1), 0)), app(app(addComm, 0), 1), rfl)): Eq(Nat, 8, 8);\n"));
            ExpectFail("relational_calc_rejects_incompatible_midpoint", () =>
                Syntax.ElaborateSource(nat +
                    "\ncheck(calc(via(leTrans), step(4, app(app(leAddRight, 1), 2)), done(app(app(leAddRight, 3), 3)))): app(app(Le, 1), 6);\n"));
            ExpectFail("norm_num_rejects_false_order_goal", () =>
                Syntax.ElaborateSource(nat + "\ncheck(normNum()): app(app(Le, 9), 3);\n"));
            ExpectFail("omega_rejects_unjustified_order_goal", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(omega))): (n: Nat) => (h: app(app(Le, n), 4)) => app(app(Le, 5), n);\n"));
            ExpectFail("omega_rejects_unrelated_equality_order_goal", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: Eq(Nat, a, b)) => app(app(Le, a), c);\n"));
            ExpectFail("omega_rejects_unjustified_strict_order_goal", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(omega))): (n: Nat) => (h: app(app(Lt, n), 4)) => app(app(Lt, 5), n);\n"));
            ExpectFail("omega_rejects_unjustified_nat_equality", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(omega))): (a: Nat) => (h: app(app(Le, a), 4)) => Eq(Nat, a, 4);\n"));
            ExpectFail("omega_rejects_reversed_multiplication_monotonicity", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: app(app(Le, b), c)) => app(app(Le, app(app(mul, c), a)), app(app(mul, b), a));\n"));
            ExpectFail("omega_rejects_reversed_additive_bound", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(omega))): (a: Nat) => (k: Nat) => app(app(Le, app(app(add, a), k)), a);\n"));
            ExpectFail("omega_rejects_reversed_additive_cancellation", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: app(app(Le, app(app(add, a), c)), app(app(add, b), c))) => app(app(Le, b), a);\n"));
            ExpectFail("omega_rejects_reversed_nested_additive_cancellation", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(intro(omega)))))): (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => (h: app(app(Le, app(app(add, app(app(add, a), c)), d)), app(app(add, app(app(add, b), c)), d))) => app(app(Le, b), a);\n"));
            ExpectFail("omega_rejects_reversed_successor_additive_cancellation", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: app(app(Le, succ(app(app(add, a), c))), succ(app(app(add, b), c)))) => app(app(Le, b), a);\n"));
            ExpectFail("omega_rejects_reversed_left_additive_cancellation", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: app(app(Le, app(app(add, c), a)), app(app(add, c), b))) => app(app(Le, b), a);\n"));
            ExpectFail("omega_rejects_reversed_componentwise_addition", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(intro(intro(omega))))))): (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => (hab: app(app(Le, a), b)) => (hcd: app(app(Le, c), d)) => app(app(Le, app(app(add, b), d)), app(app(add, a), c));\n"));
            ExpectFail("omega_rejects_reversed_componentwise_multiplication", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(intro(intro(omega))))))): (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => (hab: app(app(Le, a), b)) => (hcd: app(app(Le, c), d)) => app(app(Le, app(app(mul, b), d)), app(app(mul, a), c));\n"));
            ExpectFail("omega_rejects_reversed_mixed_addition", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(omega)))): (a: Nat) => (b: Nat) => (hab: app(app(Le, a), b)) => app(app(Le, app(app(add, b), 5)), app(app(add, a), 2));\n"));
            ExpectFail("omega_rejects_reversed_mixed_multiplication", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(omega)))): (a: Nat) => (b: Nat) => (hab: app(app(Le, a), b)) => app(app(Le, app(app(mul, b), 5)), app(app(mul, a), 2));\n"));
            ExpectFail("omega_rejects_reversed_strict_addition", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: app(app(Lt, a), b)) => app(app(Lt, app(app(add, b), c)), app(app(add, a), c));\n"));
            ExpectFail("omega_rejects_reversed_strict_left_addition", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: app(app(Lt, a), b)) => app(app(Lt, app(app(add, c), b)), app(app(add, c), a));\n"));
            ExpectFail("omega_rejects_reversed_strict_additive_cancellation", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: app(app(Lt, app(app(add, a), c)), app(app(add, b), c))) => app(app(Lt, b), a);\n"));
            ExpectFail("omega_rejects_reversed_strict_left_additive_cancellation", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: app(app(Lt, app(app(add, c), a)), app(app(add, c), b))) => app(app(Lt, b), a);\n"));
            ExpectFail("omega_rejects_reversed_commuted_additive_bound", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(omega))): (a: Nat) => (b: Nat) => app(app(Le, app(app(add, b), a)), a);\n"));
            ExpectFail("omega_rejects_reverse_zero_bound", () =>
                Syntax.ElaborateSource(nat + "\ncheck(omega): app(app(Le, 1), 0);\n"));
            ExpectFail("omega_rejects_reversed_successor_monotonicity", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(omega)))): (a: Nat) => (b: Nat) => (h: app(app(Le, a), b)) => app(app(Le, succ(b)), succ(a));\n"));
            ExpectFail("omega_rejects_reversed_successor_cancellation", () =>
                Syntax.ElaborateSource(nat + "\ncheck(intro(intro(intro(omega)))): (a: Nat) => (b: Nat) => (h: app(app(Le, succ(a)), succ(b))) => app(app(Le, b), a);\n"));
            ExpectFail("norm_num_rejects_false_equality_goal", () =>
                Syntax.ElaborateSource(nat + "\ncheck(normNum()): Eq(Nat, 1, 2);\n"));
            ExpectFail("norm_num_rejects_values_above_certificate_bound", () =>
                Syntax.ElaborateSource(nat + "\ncheck(normNum()): Eq(Nat, 10001, 10001);\n"));
            ExpectFail("norm_num_rejects_nondivisor", () =>
                Syntax.ElaborateSource(nat + "\ncheck(normNum()): app(app(Divides, 5), 12);\n"));
            ExpectFail("norm_num_rejects_false_disequality", () =>
                Syntax.ElaborateSource(nat + "\ncheck(normNum()): (h: Eq(Nat, 3, 3)) => Empty;\n"));
            ExpectFail("norm_num_rejects_false_conjunction", () =>
                Syntax.ElaborateSource(nat + "\ncheck(normNum()): Prop.And(Eq(Nat, 1, 1), Eq(Nat, 2, 3));\n"));
            ExpectFail("norm_num_rejects_false_disjunction", () =>
                Syntax.ElaborateSource(nat + "\ncheck(normNum()): Prop.Or(Eq(Nat, 1, 2), Prop.Not(Eq(Nat, 3, 3)));\n"));
            ExpectFail("norm_num_rejects_false_implication", () =>
                Syntax.ElaborateSource(nat + "\ncheck(normNum()): Prop.Imp(Eq(Nat, 1, 1), Eq(Nat, 2, 3));\n"));
            ExpectFail("norm_num_rejects_false_iff", () =>
                Syntax.ElaborateSource(nat + "\ncheck(normNum()): Prop.Iff(Eq(Nat, 1, 1), Eq(Nat, 2, 3));\n"));
            ExpectFail("auto_rejects_unproved_goal", () =>
                Syntax.ElaborateSource("check(auto()): Eq(Nat, 2, 3);\n"));
            ExpectFail("strong_induction_rejects_ill_typed_step", () =>
                Syntax.ElaborateSource(nat +
                    "\ncheck(strongInduction(intro(intro(zero)))): (n: Nat) => app(app(Le, n), n);\n"));
            ExpectFail("by_cases_rejects_invalid_decider", () =>
                Syntax.ElaborateSource(nat +
                    "\ncheck(byCases(Eq(Nat, 2, 3), zero, intro(left(assumption)), intro(right(assumption)))): Prop.Or(Eq(Nat, 2, 3), Prop.Not(Eq(Nat, 2, 3)));\n"));
            ExpectFail("by_cases_rejects_ill_typed_branch", () =>
                Syntax.ElaborateSource(nat +
                    "\ncheck(byCases(Eq(Nat, 2, 3), app(app(eqDec, 2), 3), intro(zero), intro(right(assumption)))): Prop.Or(Eq(Nat, 2, 3), Prop.Not(Eq(Nat, 2, 3)));\n"));
            ExpectFail("by_contra_rejects_invalid_decider", () =>
                Syntax.ElaborateSource(nat +
                    "\ncheck(byContra(h, zero, app(h, refl(Nat, 2)))): Eq(Nat, 2, 2);\n"));
            ExpectFail("by_contra_rejects_ill_typed_refutation", () =>
                Syntax.ElaborateSource(nat +
                    "\ncheck(byContra(h, app(app(eqDec, 2), 3), zero)): Eq(Nat, 2, 3);\n"));
            string arithmetic = File.ReadAllText(Path.Combine(examples, "prime-factorization.mk"));
            string composite = File.ReadAllText(Path.Combine(examples, "..", "tests", "fixtures", "prime-four.mk"));
            ExpectFail("omega_rejects_reversed_strict_positive_multiplication", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(intro(intro(omega)))))): (a: Nat) => (b: Nat) => (c: Nat) => (positive: Le(1, c)) => (h: Lt(a, b)) => Lt(mul(c, b), mul(c, a));\n"));
            ExpectFail("omega_rejects_reversed_left_strict_multiplication_cancellation", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: Lt(mul(c, a), mul(c, b))) => Lt(b, a);\n"));
            ExpectFail("omega_rejects_reversed_right_strict_multiplication_cancellation", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(intro(omega))))): (a: Nat) => (b: Nat) => (c: Nat) => (h: Lt(mul(a, c), mul(b, c))) => Lt(b, a);\n"));
            ExpectFail("omega_nested_strict_product_cancellation_preserves_direction", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(intro(intro(omega)))))): (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => (h: Lt(mul(c, mul(d, a)), mul(c, mul(d, b)))) => Lt(b, a);\n"));
            ExpectFail("omega_rejects_reversed_left_non_strict_multiplication_cancellation", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(intro(intro(omega)))))): (a: Nat) => (b: Nat) => (c: Nat) => (positive: Le(1, c)) => (h: Le(mul(c, a), mul(c, b))) => Le(b, a);\n"));
            ExpectFail("omega_rejects_reversed_right_non_strict_multiplication_cancellation", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(intro(intro(omega)))))): (a: Nat) => (b: Nat) => (c: Nat) => (positive: Le(1, c)) => (h: Le(mul(a, c), mul(b, c))) => Le(b, a);\n"));
            ExpectFail("omega_nested_product_cancellation_requires_each_factor_positive", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(intro(intro(intro(omega))))))): (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => (positiveC: Le(1, c)) => (h: Le(mul(c, mul(d, a)), mul(c, mul(d, b)))) => Le(a, b);\n"));
            ExpectFail("omega_does_not_treat_zero_as_a_positive_multiplier", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(omega)))): (a: Nat) => (b: Nat) => (h: Le(mul(0, a), mul(0, b))) => Le(a, b);\n"));
            ExpectFail("omega_rejects_reversed_mixed_product", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(intro(intro(intro(intro(omega)))))))): (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => (hab: Le(a, b)) => (hcd: Lt(c, d)) => (positive: Le(1, b)) => Lt(mul(b, d), mul(a, c));\n"));
            ExpectFail("omega_rejects_reversed_strict_product", () =>
                Syntax.ElaborateSource(arithmetic + "\ncheck(intro(intro(intro(intro(intro(intro(intro(intro(omega))))))))): (a: Nat) => (b: Nat) => (c: Nat) => (d: Nat) => (hab: Lt(a, b)) => (hcd: Lt(c, d)) => (positiveB: Le(1, b)) => (positiveC: Le(1, c)) => Lt(mul(b, d), mul(a, c));\n"));
            ExpectFail("rejects_composite_prime_certificate", () =>
                Syntax.ElaborateSource(arithmetic + composite));
            ExpectFail("rejects_wrong_factorization_product", () =>
                Syntax.ElaborateSource(arithmetic +
                    "\ncheck(refl(Nat, Prod(3, twelveFactors))): Eq(Nat, Prod(3, twelveFactors), 13);\n"));
        }

        Console.WriteLine($"selftest: {_passed} passed, {_failed} failed");
        return _failed == 0 ? 0 : 1;
    }

    private static string? FindExamplesDir()
    {
        string? dir = AppContext.BaseDirectory;
        while (dir is not null)
        {
            string candidate = Path.Combine(dir, "examples");
            if (File.Exists(Path.Combine(candidate, "logic.mk")))
            {
                return candidate;
            }
            dir = Path.GetDirectoryName(dir.TrimEnd(Path.DirectorySeparatorChar));
        }
        return null;
    }
}
