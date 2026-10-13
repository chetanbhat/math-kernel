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
    /// <c>pi</c> type.
    private static string NestedLams(int n)
    {
        var sb = new System.Text.StringBuilder("(check ");
        for (int i = 0; i < n; i++)
        {
            sb.Append($"(lam (x{i} : Nat) ");
        }
        sb.Append("zero");
        sb.Append(')', n);
        sb.Append(' ');
        for (int i = 0; i < n; i++)
        {
            sb.Append($"(pi (x{i} : Nat) ");
        }
        sb.Append("Nat");
        sb.Append(')', n);
        sb.Append(')');
        return sb.ToString();
    }

    public static int Run()
    {
        var env = new Env();

        ExpectOk("identity_types", () =>
        {
            Term ty = Typer.Infer(env, Ctx.Empty, LamIdNat(), Fuel.Fresh());
            Term expected = new Term.Pi("n", new Term.NatTy(), new Term.NatTy());
            if (!ty.Equals(expected))
            {
                throw new KernelException($"got {Typer.Pp(ty)}");
            }
        });

        ExpectOk("beta_defeq", () =>
        {
            var applied = new Term.App(LamIdNat(), One());
            if (!Kernel.Defeq(env, Ctx.Empty, applied, One(), Fuel.Fresh()))
            {
                throw new KernelException("not definitionally equal");
            }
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
            Syntax.ElaborateSource("(check zero (pi (n : Nat) Nat))"));

        ExpectFail("rejects_unknown_const", () =>
            Syntax.ElaborateSource("(check nosuchthing Nat)"));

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
            Syntax.ElaborateSource("(check 2 Nat)"));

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

        ExpectOk("nat_literal_cap_boundary", () =>
        {
            Syntax.ElaborateSource("(check 10000000 Nat)");
            Syntax.ElaborateSource("(check 2000000 Nat)");
            RequireKernelError("declaration 1: nat literal too large", () =>
                Syntax.ElaborateSource("(check 10000001 Nat)"));
        });

        ExpectOk("binder_nesting_cap_boundary", () => RunBigStack(() =>
        {
            Syntax.ElaborateSource(NestedLams(Syntax.MaxBinderDepth - 1));
            RequireKernelError("declaration 1: maximum nesting depth exceeded", () =>
                Syntax.ElaborateSource(NestedLams(Syntax.MaxBinderDepth + 1)));
        }));

        ExpectOk("syntax_nesting_cap_is_clean", () => RunBigStack(() =>
        {
            var sb = new System.Text.StringBuilder("(check ");
            for (int i = 0; i < Syntax.MaxSyntaxDepth + 1000; i++)
                sb.Append("(succ ");
            sb.Append("zero");
            sb.Append(')', Syntax.MaxSyntaxDepth + 1000);
            sb.Append(" Nat)");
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
                ("(def P Prop (Eq Nat zero zero)) (def h P (refl Nat zero)) " +
                 "(def P Prop Empty) (check h Empty)", 3, "P"),
                ("(axiom X Prop) (axiom X (Type 0))", 2, "X"),
                ("(axiom X Prop) (def X Prop Empty)", 2, "X"),
                ("(def X Prop Empty) (axiom X Prop)", 2, "X"),
                ("(def x Nat zero) (def x Nat x)", 2, "x"),
            };
            foreach (var (source, tag, name) in cases)
            {
                RequireKernelError($"declaration {tag}: duplicate declaration `{name}`", () =>
                    Syntax.ElaborateSource(source));
            }
            Syntax.ElaborateSource("(def x Nat zero) " +
                "(check (lam (x : Unit) x) (pi (x : Unit) Unit)) (check x Nat)");
        });

        ExpectOk("rejects_universe_overflow", () =>
        {
            foreach (string source in new[]
            {
                "(check (Sort 18446744073709551615) Prop)",
                "(check (Type 18446744073709551615) (Type 0))",
                "(check (Type 18446744073709551614) Prop)",
            })
            {
                RequireKernelError("declaration 1: universe level overflow", () =>
                    Syntax.ElaborateSource(source));
            }
            Syntax.ElaborateSource("(check (Sort 18446744073709551613) (Sort 18446744073709551614))");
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
            if (!Kernel.Shift(new Term.Bound(0), 1, -1).Equals(new Term.Bound(0)))
                throw new KernelException("shift changed a protected local");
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
            ExpectOk("variable_operations_agree_with_name_resolution", () =>
            {
                static Term Named(string source, params string[] scope)
                {
                    var declaration = (RawDecl.Check)Syntax.ParseFile($"(check {source} Nat)")[0];
                    return Syntax.ElabTerm(declaration.Term, scope.ToList());
                }
                foreach (string template in File.ReadLines(Path.Combine(examples, "..", "tests", "substitution.txt"))
                    .Where(s => s.Length != 0 && !s.StartsWith(';')))
                {
                    foreach (string source in new[] { template,
                        $"(lam (y : __x) (let (w : __x := __x) (app {template} __a)))" })
                    {
                        Term term = Named(source, "__a", "__b", "__x");
                        if (!Kernel.Shift(term, 0, 2).Equals(Named(source, "__a", "__b", "__x", "unused1", "unused2")))
                            throw new KernelException($"shift disagrees with name resolution: {source}");
                        foreach (string replacement in new[] { "zero", "__a", "(lam (k : __a) (app __b k))" })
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
            foreach (string file in new[] { "logic.mk", "nat.mk", "prime-factorization.mk" })
            {
                string path = Path.Combine(examples, file);
                ExpectOk($"example_{file}", () =>
                    Syntax.ElaborateSource(File.ReadAllText(path)));
            }
            string arithmetic = File.ReadAllText(Path.Combine(examples, "prime-factorization.mk"));
            string composite = File.ReadAllText(Path.Combine(examples, "..", "tests", "fixtures", "prime-four.mk"));
            ExpectFail("rejects_composite_prime_certificate", () =>
                Syntax.ElaborateSource(arithmetic + composite));
            ExpectFail("rejects_wrong_factorization_product", () =>
                Syntax.ElaborateSource(arithmetic +
                    "\n(check (refl Nat (Prod 3 twelveFactors)) (Eq Nat (Prod 3 twelveFactors) 13))\n"));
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
