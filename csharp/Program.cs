namespace MiniKernel;

/// <summary>
/// CLI (<c>mini-kernel &lt;file.mk&gt;</c>) plus a dependency-free
/// <c>selftest</c> runner, so the port verifies itself with no test
/// framework packages. <c>SelfTest</c> mirrors the Rust unit tests case for
/// case, then elaborates the shared <c>examples/*.mk</c> files (located by
/// walking up from the build output directory), so the two implementations
/// check each other on identical inputs. Exit codes match the Rust CLI:
/// 0 checked, 1 proof/elaboration failure, 2 usage or I/O error.
/// </summary>
public static class Program
{
    public static int Main(string[] args)
    {
        if (args.Length == 1 && args[0] == "selftest")
        {
            return SelfTest.Run();
        }
        if (args.Length != 1)
        {
            Console.Error.WriteLine("usage: mini-kernel <file.mk> | selftest");
            return 2;
        }
        string src;
        try
        {
            src = File.ReadAllText(args[0]);
        }
        catch (Exception e)
        {
            Console.Error.WriteLine($"cannot read {args[0]}: {e.Message}");
            return 2;
        }
        try
        {
            var (_, log) = Syntax.ElaborateSource(src);
            foreach (string line in log)
            {
                Console.WriteLine(line);
            }
            return 0;
        }
        catch (KernelException e)
        {
            Console.Error.WriteLine($"error: {e.Message}");
            return 1;
        }
    }
}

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

        string? examples = FindExamplesDir();
        if (examples is null)
        {
            Fail("examples", "could not locate examples/ directory from " + AppContext.BaseDirectory);
        }
        else
        {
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
