namespace MiniKernel;

/// <summary>
/// Type synthesis (<c>Infer</c>), checking (<c>Check</c>), universe levels
/// (<c>SortOf</c>), and pretty-printing — the C# port of the last third of
/// <c>src/kernel.rs</c>, rule for rule. The two rules most likely to be
/// misread are documented at their implementations: the hand-built
/// <c>natRec</c> step type in <c>InferNatRec</c> (with its index audit) and
/// the J-rule motive shape in <c>InferEqRec</c>. For the theory behind any
/// rule — Pi formation and impredicativity, application through
/// weak-head-normalized heads, why introduction forms carry annotations —
/// see the matching arm in the Rust file.
/// </summary>
public static class Typer
{
    public static ulong SortOf(Env env, Ctx ctx, Term t, Fuel fuel)
    {
        Term ty = Kernel.Whnf(env, ctx, Infer(env, ctx, t, fuel), fuel);
        if (ty is Term.Sort(var k))
        {
            return k;
        }
        throw new KernelException($"expected a type, got {PpShort(ty)}");
    }

    private static void CheckMotivePi(Env env, Ctx ctx, Term m, Term dom, string what, Fuel fuel)
    {
        Term mty = Kernel.Whnf(env, ctx, Infer(env, ctx, m, fuel), fuel);
        if (mty is Term.Pi(_, var d, var c))
        {
            if (!Kernel.Defeq(env, ctx, d, dom, fuel))
            {
                throw new KernelException($"{what} motive domain mismatch");
            }
            Ctx ctx1 = ctx.Extended(d, null);
            if (Kernel.Whnf(env, ctx1, c, fuel) is Term.Sort)
            {
                return;
            }
            throw new KernelException($"{what} motive must return a Sort");
        }
        throw new KernelException($"{what} motive must be a Pi type into a Sort");
    }

    /// Type synthesis. Returns the type of a well-typed term, else throws.
    public static Term Infer(Env env, Ctx ctx, Term t, Fuel fuel) => t switch
    {
        Term.Sort(var l) => new Term.Sort(Kernel.LevelSuccessor(l)),
        Term.Bound(var i) => ctx.BoundEntry(i) is { } e
            ? Kernel.Shift(e.Ty, 0, i + 1)
            : throw new KernelException($"unbound variable ${i}"),
        Term.Const(var n) => env.Lookup(n) switch
        {
            Decl.Axiom(var ty) => ty,
            Decl.Def(var ty, _) => ty,
            _ => throw new KernelException($"unknown constant `{n}`"),
        },
        Term.Pi(_, var a, var b) => InferPi(env, ctx, a, b, fuel),
        Term.Lam(var x, var d, var b) => InferLam(env, ctx, x, d, b, fuel),
        Term.App(var f, var a) => InferApp(env, ctx, f, a, fuel),
        Term.Let(_, var ty, var v, var b) => InferLet(env, ctx, ty, v, b, fuel),
        Term.NatTy => new Term.Sort(1),
        Term.Zero => new Term.NatTy(),
        Term.NatLit => new Term.NatTy(),
        Term.Succ(var n) => InferSucc(env, ctx, n, fuel),
        Term.NatRec(var m, var z, var s, var n) => InferNatRec(env, ctx, m, z, s, n, fuel),
        Term.Eq(var a, var x, var y) => InferEq(env, ctx, a, x, y, fuel),
        Term.Refl(var a, var x) => InferRefl(env, ctx, a, x, fuel),
        Term.EqRec(var a, var lhs, var m, var h, var x, var e) =>
            InferEqRec(env, ctx, a, lhs, m, h, x, e, fuel),
        _ => InferRest(env, ctx, t, fuel),
    };

    private static Term InferPi(Env env, Ctx ctx, Term a, Term b, Fuel fuel)
    {
        ulong i = SortOf(env, ctx, a, fuel);
        ulong j = SortOf(env, ctx.Extended(a, null), b, fuel);
        return new Term.Sort(j == Kernel.Prop ? Kernel.Prop : Math.Max(i, j));
    }

    private static Term InferLam(Env env, Ctx ctx, string x, Term d, Term b, Fuel fuel)
    {
        SortOf(env, ctx, d, fuel);
        Term bty = Infer(env, ctx.Extended(d, null), b, fuel);
        return new Term.Pi(x, d, bty);
    }

    private static Term InferApp(Env env, Ctx ctx, Term f, Term a, Fuel fuel)
    {
        Term fty = Kernel.Whnf(env, ctx, Infer(env, ctx, f, fuel), fuel);
        if (fty is Term.Pi(_, var dom, var cod))
        {
            CheckKnownType(env, ctx, a, dom, fuel);
            return Kernel.SubstTop(a, cod);
        }
        throw new KernelException($"application head is not a Pi type: {PpShort(fty)}");
    }

    private static Term InferLet(Env env, Ctx ctx, Term ty, Term v, Term b, Fuel fuel)
    {
        SortOf(env, ctx, ty, fuel);
        CheckKnownType(env, ctx, v, ty, fuel);
        Term bty = Infer(env, ctx.Extended(ty, v), b, fuel);
        return Kernel.SubstTop(v, bty);
    }

    private static Term InferSucc(Env env, Ctx ctx, Term n, Fuel fuel)
    {
        // A closed numeral checks iteratively: recursing per Succ overflows
        // the stack on million-scale literals.
        if (Kernel.NatValue(n) is not null)
        {
            return new Term.NatTy();
        }
        CheckKnownType(env, ctx, n, new Term.NatTy(), fuel);
        return new Term.NatTy();
    }

    private static Term InferNatRec(Env env, Ctx ctx, Term m, Term z, Term s, Term n, Fuel fuel)
    {
        CheckKnownType(env, ctx, n, new Term.NatTy(), fuel);
        CheckMotivePi(env, ctx, m, new Term.NatTy(), "natRec", fuel);
        CheckKnownType(env, ctx, z, new Term.App(m, new Term.Zero()), fuel);
        // Expected step type, built by hand: `(n : Nat) -> motive n ->
        // motive (succ n)`. Index audit: inside the inner Pi, Bound(0) is
        // the hypothesis `ih` and Bound(1) is `n`, so `motive n` is
        // `App(Shift(m,0,1), Bound(0))` one binder deep and
        // `App(Shift(m,0,2), Succ(Bound(1)))` two binders deep. Count the
        // lifts or the types silently point at the wrong variables.
        var stepTy = new Term.Pi("n", new Term.NatTy(),
            new Term.Pi("ih",
                new Term.App(Kernel.Shift(m, 0, 1), new Term.Bound(0)),
                new Term.App(Kernel.Shift(m, 0, 2),
                    new Term.Succ(new Term.Bound(1)))));
        CheckKnownType(env, ctx, s, stepTy, fuel);
        return new Term.App(m, n);
    }

    private static Term InferEq(Env env, Ctx ctx, Term a, Term x, Term y, Fuel fuel)
    {
        SortOf(env, ctx, a, fuel);
        CheckKnownType(env, ctx, x, a, fuel);
        CheckKnownType(env, ctx, y, a, fuel);
        return new Term.Sort(Kernel.Prop);
    }

    private static Term InferRefl(Env env, Ctx ctx, Term a, Term x, Fuel fuel)
    {
        SortOf(env, ctx, a, fuel);
        CheckKnownType(env, ctx, x, a, fuel);
        return new Term.Eq(a, x, x);
    }

    // Path induction (the J rule): from `h : motive lhs refl`, conclude
    // `motive x e` for any endpoint `x` and proof `e`. The motive must
    // abstract over both (`Pi (x : A)` then `Pi (e : Eq A lhs x)`) before
    // returning a `Sort`; the nested shape check compares the proof domain
    // against `Eq` up to defeq, not syntactically. `eqSymm` in the shared
    // examples exercises this rule end to end.
    private static Term InferEqRec(
        Env env, Ctx ctx, Term a, Term lhs, Term m, Term h, Term x, Term e, Fuel fuel)
    {
        SortOf(env, ctx, a, fuel);
        CheckKnownType(env, ctx, lhs, a, fuel);
        Term mty = Kernel.Whnf(env, ctx, Infer(env, ctx, m, fuel), fuel);
        if (mty is Term.Pi(_, var dom1, var cod1))
        {
            if (!Kernel.Defeq(env, ctx, dom1, a, fuel))
            {
                throw new KernelException("eqRec motive domain must be A");
            }
            Ctx ctx1 = ctx.Extended(dom1, null);
            Term cod1w = Kernel.Whnf(env, ctx1, cod1, fuel);
            if (cod1w is Term.Pi(_, var dom2, var cod2))
            {
                var expected = new Term.Eq(Kernel.Shift(a, 0, 1), Kernel.Shift(lhs, 0, 1), new Term.Bound(0));
                if (!Kernel.Defeq(env, ctx1, dom2, expected, fuel))
                {
                    throw new KernelException("eqRec motive must take `Eq A a x`");
                }
                Ctx ctx2 = ctx1.Extended(dom2, null);
                if (Kernel.Whnf(env, ctx2, cod2, fuel) is not Term.Sort)
                {
                    throw new KernelException("eqRec motive must return a Sort");
                }
            }
            else
            {
                throw new KernelException("eqRec motive must take the equality proof");
            }
        }
        else
        {
            throw new KernelException("eqRec motive must be a Pi type");
        }
        CheckKnownType(env, ctx, h, new Term.App(new Term.App(m, lhs), new Term.Refl(a, lhs)), fuel);
        CheckKnownType(env, ctx, x, a, fuel);
        CheckKnownType(env, ctx, e, new Term.Eq(a, lhs, x), fuel);
        return new Term.App(new Term.App(m, x), e);
    }

    private static Term InferRest(Env env, Ctx ctx, Term t, Fuel fuel) => t switch
    {
        Term.Empty => new Term.Sort(Kernel.Prop),
        Term.EmptyRec(var m, var h) => InferEmptyRec(env, ctx, m, h, fuel),
        Term.Unit => new Term.Sort(1),
        Term.Star => new Term.Unit(),
        Term.UnitRec(var m, var h, var u) => InferUnitRec(env, ctx, m, h, u, fuel),
        Term.Sigma(var a, var b) => InferSigma(env, ctx, a, b, fuel),
        Term.Pair(var s, var a, var b) => InferPair(env, ctx, s, a, b, fuel),
        Term.Fst(var p) => InferFst(env, ctx, p, fuel),
        Term.Snd(var p) => InferSnd(env, ctx, p, fuel),
        Term.Sum(var a, var b) => InferSum(env, ctx, a, b, fuel),
        Term.Inl(var s, var a) => InferInl(env, ctx, s, a, fuel),
        Term.Inr(var s, var b) => InferInr(env, ctx, s, b, fuel),
        Term.SumRec(var m, var l, var r, var s) => InferSumRec(env, ctx, m, l, r, s, fuel),
        _ => throw new KernelException("infer: unknown term"),
    };

    private static Term InferEmptyRec(Env env, Ctx ctx, Term m, Term h, Fuel fuel)
    {
        SortOf(env, ctx, m, fuel);
        CheckKnownType(env, ctx, h, new Term.Empty(), fuel);
        return m;
    }

    private static Term InferUnitRec(Env env, Ctx ctx, Term m, Term h, Term u, Fuel fuel)
    {
        CheckMotivePi(env, ctx, m, new Term.Unit(), "unitRec", fuel);
        CheckKnownType(env, ctx, h, new Term.App(m, new Term.Star()), fuel);
        CheckKnownType(env, ctx, u, new Term.Unit(), fuel);
        return new Term.App(m, u);
    }

    private static Term InferSigma(Env env, Ctx ctx, Term a, Term b, Fuel fuel)
    {
        ulong i = SortOf(env, ctx, a, fuel);
        ulong j = SortOf(env, ctx.Extended(a, null), b, fuel);
        // A projected witness cannot be hidden in impredicative Prop.
        return new Term.Sort(Math.Max(i, j));
    }

    private static Term InferPair(Env env, Ctx ctx, Term s, Term a, Term b, Fuel fuel)
    {
        SortOf(env, ctx, s, fuel);
        Term sw = Kernel.Whnf(env, ctx, s, fuel);
        if (sw is Term.Sigma(var dom, var cod))
        {
            CheckKnownType(env, ctx, a, dom, fuel);
            CheckKnownType(env, ctx, b, Kernel.SubstTop(a, cod), fuel);
            return s;
        }
        throw new KernelException("pair annotation is not a Sigma type");
    }

    private static Term InferFst(Env env, Ctx ctx, Term p, Fuel fuel)
    {
        Term pty = Kernel.Whnf(env, ctx, Infer(env, ctx, p, fuel), fuel);
        if (pty is Term.Sigma(var dom, _))
        {
            return dom;
        }
        throw new KernelException("fst of a non-Sigma value");
    }

    private static Term InferSnd(Env env, Ctx ctx, Term p, Fuel fuel)
    {
        Term pty = Kernel.Whnf(env, ctx, Infer(env, ctx, p, fuel), fuel);
        if (pty is Term.Sigma(_, var cod))
        {
            return Kernel.SubstTop(new Term.Fst(p), cod);
        }
        throw new KernelException("snd of a non-Sigma value");
    }

    private static Term InferSum(Env env, Ctx ctx, Term a, Term b, Fuel fuel)
    {
        ulong i = SortOf(env, ctx, a, fuel);
        ulong j = SortOf(env, ctx, b, fuel);
        return new Term.Sort(Math.Max(i, j));
    }

    private static Term InferInl(Env env, Ctx ctx, Term s, Term a, Fuel fuel)
    {
        SortOf(env, ctx, s, fuel);
        Term sw = Kernel.Whnf(env, ctx, s, fuel);
        if (sw is Term.Sum(var dom, _))
        {
            CheckKnownType(env, ctx, a, dom, fuel);
            return s;
        }
        throw new KernelException("inl annotation is not a Sum type");
    }

    private static Term InferInr(Env env, Ctx ctx, Term s, Term b, Fuel fuel)
    {
        SortOf(env, ctx, s, fuel);
        Term sw = Kernel.Whnf(env, ctx, s, fuel);
        if (sw is Term.Sum(_, var cod))
        {
            CheckKnownType(env, ctx, b, cod, fuel);
            return s;
        }
        throw new KernelException("inr annotation is not a Sum type");
    }

    private static Term InferSumRec(Env env, Ctx ctx, Term m, Term l, Term r, Term s, Fuel fuel)
    {
        Term mty = Kernel.Whnf(env, ctx, Infer(env, ctx, m, fuel), fuel);
        Term dom;
        if (mty is Term.Pi(_, var d, var c))
        {
            Ctx ctx1 = ctx.Extended(d, null);
            if (Kernel.Whnf(env, ctx1, c, fuel) is Term.Sort)
            {
                dom = d;
            }
            else
            {
                throw new KernelException("sumRec motive must return a Sort");
            }
        }
        else
        {
            throw new KernelException("sumRec motive must be a Pi type");
        }
        Term dw = Kernel.Whnf(env, ctx, dom, fuel);
        if (dw is not Term.Sum(var la, var rb))
        {
            throw new KernelException("sumRec motive domain must be a Sum type");
        }
        Term m1 = Kernel.Shift(m, 0, 1);
        Term dom1 = Kernel.Shift(dom, 0, 1);
        var leftTy = new Term.Pi("a", la,
            new Term.App(m1, new Term.Inl(dom1, new Term.Bound(0))));
        CheckKnownType(env, ctx, l, leftTy, fuel);
        var rightTy = new Term.Pi("b", rb,
            new Term.App(m1, new Term.Inr(dom1, new Term.Bound(0))));
        CheckKnownType(env, ctx, r, rightTy, fuel);
        CheckKnownType(env, ctx, s, dom, fuel);
        return new Term.App(m, s);
    }

    /// Check <paramref name="t"/> against <paramref name="expected"/> up to
    /// definitional equality, else throw.
    public static void Check(Env env, Ctx ctx, Term t, Term expected, Fuel fuel)
    {
        SortOf(env, ctx, expected, fuel);
        CheckKnownType(env, ctx, t, expected, fuel);
    }

    // Expected is validated or built by a typing rule from checked premises.
    private static void CheckKnownType(Env env, Ctx ctx, Term t, Term expected, Fuel fuel)
    {
        Term got = Infer(env, ctx, t, fuel);
        if (!Kernel.Defeq(env, ctx, got, expected, fuel))
        {
            throw new KernelException($"type mismatch: inferred {PpShort(got)} but expected {PpShort(expected)}");
        }
    }

    public static void CheckClosed(Env env, Term t, Term expected) =>
        Check(env, Ctx.Empty, t, expected, Fuel.Fresh());

    public static string Pp(Term t)
    {
        var names = new List<string>();
        return PpRec(t, names);
    }

    /// Maximum characters of a pretty-printed term inside an error message,
    /// matching the Rust <c>PP_LIMIT</c>: longer output is cut at a Unicode
    /// scalar boundary and suffixed with <c>...</c>, byte-identically.
    public const int PpLimit = 2000;

    /// <see cref="Pp(Term)"/>, bounded by <see cref="PpLimit"/> for errors.
    public static string PpShort(Term t)
    {
        string s = Pp(t);
        var sb = new System.Text.StringBuilder();
        int count = 0;
        bool truncated = false;
        foreach (System.Text.Rune r in s.EnumerateRunes())
        {
            if (count >= PpLimit)
            {
                truncated = true;
                break;
            }
            sb.Append(r.ToString());
            count++;
        }
        if (truncated)
        {
            sb.Append("...");
        }
        return sb.ToString();
    }

    private static string PpRec(Term t, List<string> names) => t switch
    {
        Term.Sort(0UL) => "Prop",
        Term.Sort(var n) => $"(Sort {n})",
        Term.Bound(var i) => i >= 0 && i < names.Count ? names[names.Count - 1 - i] : $"${i}",
        Term.Const(var n) => n,
        Term.App(var f, var a) => $"(app {PpRec(f, names)} {PpRec(a, names)})",
        Term.Lam(var x, var d, var b) => PpBinder("lam", x, d, b, names),
        Term.Pi(var x, var d, var b) => PpBinder("pi", x, d, b, names),
        Term.Let(var x, var ty, var v, var b) => PpLet(x, ty, v, b, names),
        Term.NatTy => "Nat",
        Term.Zero => "zero",
        Term.NatLit(var k) => k.ToString(System.Globalization.CultureInfo.InvariantCulture),
        Term.Succ(var n) => $"(succ {PpRec(n, names)})",
        Term.NatRec(var m, var z, var s, var n) =>
            $"(natRec {PpRec(m, names)} {PpRec(z, names)} {PpRec(s, names)} {PpRec(n, names)})",
        Term.Eq(var a, var x, var y) => $"(Eq {PpRec(a, names)} {PpRec(x, names)} {PpRec(y, names)})",
        Term.Refl(var a, var x) => $"(refl {PpRec(a, names)} {PpRec(x, names)})",
        Term.EqRec(var a, var l, var m, var h, var x, var e) =>
            $"(eqRec {PpRec(a, names)} {PpRec(l, names)} {PpRec(m, names)} {PpRec(h, names)} {PpRec(x, names)} {PpRec(e, names)})",
        Term.Empty => "Empty",
        Term.EmptyRec(var m, var h) => $"(emptyRec {PpRec(m, names)} {PpRec(h, names)})",
        Term.Unit => "Unit",
        Term.Star => "star",
        Term.UnitRec(var m, var h, var u) =>
            $"(unitRec {PpRec(m, names)} {PpRec(h, names)} {PpRec(u, names)})",
        Term.Sigma(var a, var b) => PpSigma(a, b, names),
        Term.Pair(var s, var a, var b) =>
            $"(pair {PpRec(s, names)} {PpRec(a, names)} {PpRec(b, names)})",
        Term.Fst(var p) => $"(fst {PpRec(p, names)})",
        Term.Snd(var p) => $"(snd {PpRec(p, names)})",
        Term.Sum(var a, var b) => $"(Sum {PpRec(a, names)} {PpRec(b, names)})",
        Term.Inl(var s, var a) => $"(inl {PpRec(s, names)} {PpRec(a, names)})",
        Term.Inr(var s, var b) => $"(inr {PpRec(s, names)} {PpRec(b, names)})",
        Term.SumRec(var m, var l, var r, var s) =>
            $"(sumRec {PpRec(m, names)} {PpRec(l, names)} {PpRec(r, names)} {PpRec(s, names)})",
        _ => throw new KernelException("pp: unknown term"),
    };

    private static string PpBinder(string head, string x, Term d, Term b, List<string> names)
    {
        string ds = PpRec(d, names);
        names.Add(x);
        string bs = PpRec(b, names);
        names.RemoveAt(names.Count - 1);
        return $"({head} ({x} : {ds}) {bs})";
    }

    private static string PpLet(string x, Term ty, Term v, Term b, List<string> names)
    {
        string ts = PpRec(ty, names);
        string vs = PpRec(v, names);
        names.Add(x);
        string bs = PpRec(b, names);
        names.RemoveAt(names.Count - 1);
        return $"(let ({x} : {ts} := {vs}) {bs})";
    }

    private static string PpSigma(Term a, Term b, List<string> names)
    {
        string head = PpRec(a, names);
        names.Add("_");
        string body = PpRec(b, names);
        names.RemoveAt(names.Count - 1);
        return $"(Sigma (_ : {head}) {body})";
    }
}
