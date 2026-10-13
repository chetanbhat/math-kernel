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

        ExpectOk("nat_literals_work", () =>
            Syntax.ElaborateSource("(check 2 Nat)"));

        string? examples = FindExamplesDir();
        if (examples is null)
        {
            Fail("examples", "could not locate examples/ directory from " + AppContext.BaseDirectory);
        }
        else
        {
            foreach (string file in new[] { "logic.mk", "nat.mk" })
            {
                string path = Path.Combine(examples, file);
                ExpectOk($"example_{file}", () =>
                    Syntax.ElaborateSource(File.ReadAllText(path)));
            }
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
