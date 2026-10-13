namespace MiniKernel;

/// <summary>
/// Environment, context, substitution, reduction, and conversion — the C#
/// port of the first two-thirds of <c>src/kernel.rs</c>. The theory is
/// identical (same judgments, same beta/delta/zeta/iota rules); only the
/// error channel differs: where Rust returns <c>Result&lt;_, String&gt;</c>,
/// every failure here throws <see cref="KernelException"/> with the same
/// message text, so both checkers print byte-identical errors.
/// <para>
/// Two C#-specific notes. First, <see cref="Kernel.Defeq"/> dispatches on an
/// <c>if</c>/<c>is</c> chain rather than a tuple <c>switch</c>: C# does not
/// let stacked <c>case</c> labels share pattern variables, nor <c>or</c>
/// patterns declare any, so one branch per head-constructor pair keeps every
/// binding in its own scope. Second, <see cref="Ctx"/> is immutable (each
/// <c>Extended</c> copies the prefix), mirroring the Rust value semantics.
/// </para>
/// </summary>
public sealed class KernelException(string message) : Exception(message);

public abstract record Decl
{
    public sealed record Axiom(Term Ty) : Decl;
    public sealed record Def(Term Ty, Term Value) : Decl;
}

public sealed class Env
{
    private readonly List<(string Name, Decl Decl)> _decls = new();

    public Decl? Lookup(string name)
    {
        for (int i = _decls.Count - 1; i >= 0; i--)
        {
            if (_decls[i].Name == name)
            {
                return _decls[i].Decl;
            }
        }
        return null;
    }

    private void Push(string name, Decl decl)
    {
        // Global references resolve by name; checked declarations must retain
        // the meaning of those names for the lifetime of the environment.
        if (Lookup(name) is not null)
        {
            throw new KernelException($"duplicate declaration `{name}`");
        }
        // Validate against the old environment before making anything visible.
        var fuel = Fuel.Fresh();
        switch (decl)
        {
            case Decl.Axiom(var ty):
                Typer.SortOf(this, Ctx.Empty, ty, fuel);
                break;
            case Decl.Def(var ty, var value):
                Typer.Check(this, Ctx.Empty, value, ty, fuel);
                break;
        }
        _decls.Add((name, decl));
    }

    public void PushAxiom(string name, Term ty) => Push(name, new Decl.Axiom(ty));

    public void PushDef(string name, Term ty, Term value) =>
        Push(name, new Decl.Def(ty, value));
}

public sealed record CtxEntry(Term Ty, Term? Val);

public sealed class Ctx
{
    private readonly List<CtxEntry> _entries = new();

    public int Count => _entries.Count;

    public static Ctx Empty { get; } = new Ctx();

    // Only trusted typing/conversion rules append already validated entries.
    internal Ctx Extended(Term ty, Term? val)
    {
        var next = new Ctx();
        next._entries.AddRange(_entries);
        next._entries.Add(new CtxEntry(ty, val));
        return next;
    }

    /// <summary>
    /// Look up de Bruijn index <c>i</c> (<c>Bound(0)</c> is the innermost
    /// binder). Entries are stored outermost-first, so index from the back:
    /// <c>Bound(i)</c> in a context of length <c>n</c> is
    /// <c>entries[n - 1 - i]</c>. Indexing from the front instead silently
    /// returns the wrong variable past one binder — the port carries the
    /// same <c>nested_binder_lookup</c> regression test as the Rust side.
    /// Returns <c>null</c> when out of range (an unbound variable error).
    /// </summary>
    public CtxEntry? BoundEntry(int i)
    {
        return i >= 0 && i < Count ? _entries[Count - 1 - i] : null;
    }
}

/// Reduction / equality fuel. Exhaustion throws <see cref="KernelException"/>.
public sealed class Fuel
{
    private long _remaining;

    public Fuel(long n) => _remaining = n;

    public static Fuel Fresh() => new(100_000);

    public void Use(string what)
    {
        if (_remaining <= 0)
        {
            throw new KernelException(what + " fuel exhausted");
        }
        _remaining--;
    }
}

public static class Kernel
{
    public const ulong Prop = 0;

    public static ulong LevelSuccessor(ulong level) => level == ulong.MaxValue
        ? throw new KernelException("universe level overflow")
        : level + 1;

    /// Shift de Bruijn indices at or above <paramref name="cutoff"/> by
    /// <paramref name="delta"/> (negative allowed).
    public static Term Shift(Term t, int cutoff, int delta) => t switch
    {
        Term.Sort or Term.Const or Term.NatTy or Term.Zero or Term.Empty
            or Term.Unit or Term.Star => t,
        Term.Bound(var i) => i >= cutoff ? new Term.Bound(i + delta) : t,
        Term.App(var f, var a) => new Term.App(Shift(f, cutoff, delta), Shift(a, cutoff, delta)),
        Term.Lam(var x, var d, var b) => new Term.Lam(x, Shift(d, cutoff, delta), Shift(b, cutoff + 1, delta)),
        Term.Pi(var x, var d, var b) => new Term.Pi(x, Shift(d, cutoff, delta), Shift(b, cutoff + 1, delta)),
        Term.Let(var x, var ty, var v, var b) => new Term.Let(x, Shift(ty, cutoff, delta), Shift(v, cutoff, delta), Shift(b, cutoff + 1, delta)),
        Term.Succ(var p) => new Term.Succ(Shift(p, cutoff, delta)),
        Term.NatRec(var m, var z, var s, var n) => new Term.NatRec(Shift(m, cutoff, delta), Shift(z, cutoff, delta), Shift(s, cutoff, delta), Shift(n, cutoff, delta)),
        Term.Eq(var a, var x, var y) => new Term.Eq(Shift(a, cutoff, delta), Shift(x, cutoff, delta), Shift(y, cutoff, delta)),
        Term.Refl(var a, var x) => new Term.Refl(Shift(a, cutoff, delta), Shift(x, cutoff, delta)),
        Term.EqRec(var a, var l, var m, var h, var x, var e) => new Term.EqRec(Shift(a, cutoff, delta), Shift(l, cutoff, delta), Shift(m, cutoff, delta), Shift(h, cutoff, delta), Shift(x, cutoff, delta), Shift(e, cutoff, delta)),
        Term.EmptyRec(var m, var h) => new Term.EmptyRec(Shift(m, cutoff, delta), Shift(h, cutoff, delta)),
        Term.UnitRec(var m, var h, var u) => new Term.UnitRec(Shift(m, cutoff, delta), Shift(h, cutoff, delta), Shift(u, cutoff, delta)),
        Term.Sigma(var a, var b) => new Term.Sigma(Shift(a, cutoff, delta), Shift(b, cutoff + 1, delta)),
        Term.Pair(var s, var a, var b) => new Term.Pair(Shift(s, cutoff, delta), Shift(a, cutoff, delta), Shift(b, cutoff, delta)),
        Term.Fst(var p) => new Term.Fst(Shift(p, cutoff, delta)),
        Term.Snd(var p) => new Term.Snd(Shift(p, cutoff, delta)),
        Term.Sum(var a, var b) => new Term.Sum(Shift(a, cutoff, delta), Shift(b, cutoff, delta)),
        Term.Inl(var s, var a) => new Term.Inl(Shift(s, cutoff, delta), Shift(a, cutoff, delta)),
        Term.Inr(var s, var b) => new Term.Inr(Shift(s, cutoff, delta), Shift(b, cutoff, delta)),
        Term.SumRec(var m, var l, var r, var s) => new Term.SumRec(Shift(m, cutoff, delta), Shift(l, cutoff, delta), Shift(r, cutoff, delta), Shift(s, cutoff, delta)),
        _ => throw new KernelException("shift: unknown term"),
    };

    /// Substitute <paramref name="s"/> for index <paramref name="j"/>
    /// (TAPL chapter 6): each crossed binder increments <paramref name="j"/>
    /// and weakens <paramref name="s"/> with <c>Shift(s, 0, 1)</c>; at the
    /// replacement site <paramref name="s"/> is used unchanged, the weakening
    /// along the path having already scoped it correctly. An extra shift at
    /// the site is the identity at depth 0 — which is why the bug hid through
    /// every top-level test on the Rust side — and corrupts open terms under
    /// binders; the shared <c>eqSymm</c> example guards both ports.
    public static Term Subst(Term t, int j, Term s) => t switch
    {
        Term.Bound(var i) => i == j ? s : t,
        Term.Lam(var x, var d, var b) => new Term.Lam(x, Subst(d, j, s), Subst(b, j + 1, Shift(s, 0, 1))),
        Term.Pi(var x, var d, var b) => new Term.Pi(x, Subst(d, j, s), Subst(b, j + 1, Shift(s, 0, 1))),
        Term.Let(var x, var ty, var v, var b) => new Term.Let(x, Subst(ty, j, s), Subst(v, j, s), Subst(b, j + 1, Shift(s, 0, 1))),
        Term.Sigma(var a, var b) => new Term.Sigma(Subst(a, j, s), Subst(b, j + 1, Shift(s, 0, 1))),
        Term.App(var f, var a) => new Term.App(Subst(f, j, s), Subst(a, j, s)),
        Term.Sort or Term.Const or Term.NatTy or Term.Zero or Term.Empty
            or Term.Unit or Term.Star => t,
        Term.Succ(var p) => new Term.Succ(Subst(p, j, s)),
        Term.NatRec(var m, var z, var k, var n) => new Term.NatRec(Subst(m, j, s), Subst(z, j, s), Subst(k, j, s), Subst(n, j, s)),
        Term.Eq(var a, var x, var y) => new Term.Eq(Subst(a, j, s), Subst(x, j, s), Subst(y, j, s)),
        Term.Refl(var a, var x) => new Term.Refl(Subst(a, j, s), Subst(x, j, s)),
        Term.EqRec(var a, var l, var m, var h, var x, var e) => new Term.EqRec(Subst(a, j, s), Subst(l, j, s), Subst(m, j, s), Subst(h, j, s), Subst(x, j, s), Subst(e, j, s)),
        Term.EmptyRec(var m, var h) => new Term.EmptyRec(Subst(m, j, s), Subst(h, j, s)),
        Term.UnitRec(var m, var h, var u) => new Term.UnitRec(Subst(m, j, s), Subst(h, j, s), Subst(u, j, s)),
        Term.Pair(var ty, var a, var b) => new Term.Pair(Subst(ty, j, s), Subst(a, j, s), Subst(b, j, s)),
        Term.Fst(var p) => new Term.Fst(Subst(p, j, s)),
        Term.Snd(var p) => new Term.Snd(Subst(p, j, s)),
        Term.Sum(var a, var b) => new Term.Sum(Subst(a, j, s), Subst(b, j, s)),
        Term.Inl(var ty, var a) => new Term.Inl(Subst(ty, j, s), Subst(a, j, s)),
        Term.Inr(var ty, var b) => new Term.Inr(Subst(ty, j, s), Subst(b, j, s)),
        Term.SumRec(var m, var l, var r, var s2) => new Term.SumRec(Subst(m, j, s), Subst(l, j, s), Subst(r, j, s), Subst(s2, j, s)),
        _ => throw new KernelException("subst: unknown term"),
    };

    /// Substitute the outermost binder, with index cleanup.
    public static Term SubstTop(Term s, Term t) => Shift(Subst(t, 0, Shift(s, 0, 1)), 0, -1);

    /// Reduces only the outermost redex, repeatedly: beta on applied
    /// lambdas, delta on <c>def</c> constants, zeta on <c>let</c> and
    /// let-valued context entries, iota on recursors over constructors
    /// (see the rule table on the Rust <c>whnf</c>). Stops weak-head —
    /// never under binders, never into arguments the head does not demand.
    /// A term stopping at a variable, axiom, or stuck eliminator is
    /// <em>neutral</em> and only compares structurally in
    /// <see cref="Defeq"/>.
    public static Term Whnf(Env env, Ctx ctx, Term t, Fuel fuel)
    {
        Term cur = t;
        while (true)
        {
            fuel.Use("reduction");
            switch (cur)
            {
                case Term.App(var f, var a):
                {
                    Term fh = Whnf(env, ctx, f, fuel);
                    if (fh is Term.Lam(_, _, var b))
                    {
                        cur = SubstTop(a, b);
                        continue;
                    }
                    return new Term.App(fh, a);
                }
                case Term.Const(var n):
                    if (env.Lookup(n) is Decl.Def(var _, var value))
                    {
                        cur = value;
                        continue;
                    }
                    return cur;
                case Term.Bound(var i):
                {
                    Term? v = ctx.BoundEntry(i)?.Val;
                    if (v is null)
                    {
                        return cur;
                    }
                    cur = Shift(v, 0, i + 1);
                    continue;
                }
                case Term.Let(_, _, var v, var b):
                    cur = SubstTop(v, b);
                    continue;
                case Term.NatRec(var m, var z, var s, var n):
                {
                    Term nh = Whnf(env, ctx, n, fuel);
                    if (nh is Term.Zero)
                    {
                        cur = z;
                        continue;
                    }
                    if (nh is Term.Succ(var p))
                    {
                        var rec = new Term.NatRec(m, z, s, p);
                        cur = new Term.App(new Term.App(s, p), rec);
                        continue;
                    }
                    return new Term.NatRec(m, z, s, nh);
                }
                case Term.EqRec(var a, var l, var m, var h, var x, var e):
                {
                    Term eh = Whnf(env, ctx, e, fuel);
                    if (eh is Term.Refl)
                    {
                        cur = h;
                        continue;
                    }
                    return new Term.EqRec(a, l, m, h, x, eh);
                }
                case Term.Fst(var p):
                {
                    Term ph = Whnf(env, ctx, p, fuel);
                    if (ph is Term.Pair(_, var a, _))
                    {
                        cur = a;
                        continue;
                    }
                    return new Term.Fst(ph);
                }
                case Term.Snd(var p):
                {
                    Term ph = Whnf(env, ctx, p, fuel);
                    if (ph is Term.Pair(_, _, var b))
                    {
                        cur = b;
                        continue;
                    }
                    return new Term.Snd(ph);
                }
                case Term.SumRec(var m, var l, var r, var s):
                {
                    Term sh = Whnf(env, ctx, s, fuel);
                    if (sh is Term.Inl(_, var a))
                    {
                        cur = new Term.App(l, a);
                        continue;
                    }
                    if (sh is Term.Inr(_, var b))
                    {
                        cur = new Term.App(r, b);
                        continue;
                    }
                    return new Term.SumRec(m, l, r, sh);
                }
                case Term.UnitRec(var m, var h, var u):
                {
                    Term uh = Whnf(env, ctx, u, fuel);
                    if (uh is Term.Star)
                    {
                        cur = h;
                        continue;
                    }
                    return new Term.UnitRec(m, h, uh);
                }
                case Term.EmptyRec(var m, var h):
                {
                    Term hh = Whnf(env, ctx, h, fuel);
                    return new Term.EmptyRec(m, hh);
                }
                default:
                    return cur;
            }
        }
    }

    private static bool DefeqBinder(
        Env env, Ctx ctx, Term dom1, Term bod1, Term dom2, Term bod2, Fuel fuel)
    {
        if (!Defeq(env, ctx, dom1, dom2, fuel))
        {
            return false;
        }
        return Defeq(env, ctx.Extended(dom1, null), bod1, bod2, fuel);
    }

    /// Definitional equality up to weak head normal form, structural below
    /// binders. Binder name hints are ignored.
    public static bool Defeq(Env env, Ctx ctx, Term a, Term b, Fuel fuel)
    {
        if (a.Equals(b))
        {
            return true;
        }
        fuel.Use("definitional-equality");
        Term wa = Whnf(env, ctx, a, fuel);
        Term wb = Whnf(env, ctx, b, fuel);
        if (wa.Equals(wb))
        {
            return true;
        }
        if (wa is Term.Sort s1 && wb is Term.Sort s2)
        {
            return s1.Level == s2.Level;
        }
        if (wa is Term.Bound b1 && wb is Term.Bound b2)
        {
            return b1.Index == b2.Index;
        }
        if (wa is Term.Const c1 && wb is Term.Const c2)
        {
            return c1.Name == c2.Name;
        }
        if (wa is Term.App f1 && wb is Term.App f2)
        {
            return Defeq(env, ctx, f1.Fn, f2.Fn, fuel) && Defeq(env, ctx, f1.Arg, f2.Arg, fuel);
        }
        if (wa is Term.Lam l1 && wb is Term.Lam l2)
        {
            return DefeqBinder(env, ctx, l1.Domain, l1.Body, l2.Domain, l2.Body, fuel);
        }
        if (wa is Term.Pi p1 && wb is Term.Pi p2)
        {
            return DefeqBinder(env, ctx, p1.Domain, p1.Body, p2.Domain, p2.Body, fuel);
        }
        if (wa is Term.Let t1 && wb is Term.Let t2)
        {
            if (!Defeq(env, ctx, t1.Ty, t2.Ty, fuel) || !Defeq(env, ctx, t1.Value, t2.Value, fuel))
            {
                return false;
            }
            return Defeq(env, ctx.Extended(t1.Ty, t1.Value), t1.Body, t2.Body, fuel);
        }
        if (wa is Term.Zero && wb is Term.Zero)
        {
            return true;
        }
        if (wa is Term.Empty && wb is Term.Empty)
        {
            return true;
        }
        if (wa is Term.Unit && wb is Term.Unit)
        {
            return true;
        }
        if (wa is Term.Star && wb is Term.Star)
        {
            return true;
        }
        if (wa is Term.NatTy && wb is Term.NatTy)
        {
            return true;
        }
        if (wa is Term.Succ u1 && wb is Term.Succ u2)
        {
            return Defeq(env, ctx, u1.Pred, u2.Pred, fuel);
        }
        if (wa is Term.Fst f3 && wb is Term.Fst f4)
        {
            return Defeq(env, ctx, f3.Value, f4.Value, fuel);
        }
        if (wa is Term.Snd g1 && wb is Term.Snd g2)
        {
            return Defeq(env, ctx, g1.Value, g2.Value, fuel);
        }
        if (wa is Term.NatRec n1 && wb is Term.NatRec n2)
        {
            return Defeq(env, ctx, n1.Motive, n2.Motive, fuel)
                && Defeq(env, ctx, n1.ZeroCase, n2.ZeroCase, fuel)
                && Defeq(env, ctx, n1.StepCase, n2.StepCase, fuel)
                && Defeq(env, ctx, n1.Target, n2.Target, fuel);
        }
        if (wa is Term.Eq e1 && wb is Term.Eq e2)
        {
            return Defeq(env, ctx, e1.Ty, e2.Ty, fuel)
                && Defeq(env, ctx, e1.Lhs, e2.Lhs, fuel)
                && Defeq(env, ctx, e1.Rhs, e2.Rhs, fuel);
        }
        if (wa is Term.Refl r1 && wb is Term.Refl r2)
        {
            return Defeq(env, ctx, r1.Ty, r2.Ty, fuel)
                && Defeq(env, ctx, r1.Value, r2.Value, fuel);
        }
        if (wa is Term.EqRec q1 && wb is Term.EqRec q2)
        {
            return Defeq(env, ctx, q1.Ty, q2.Ty, fuel)
                && Defeq(env, ctx, q1.Lhs, q2.Lhs, fuel)
                && Defeq(env, ctx, q1.Motive, q2.Motive, fuel)
                && Defeq(env, ctx, q1.Base, q2.Base, fuel)
                && Defeq(env, ctx, q1.Target, q2.Target, fuel)
                && Defeq(env, ctx, q1.Proof, q2.Proof, fuel);
        }
        if (wa is Term.EmptyRec m1 && wb is Term.EmptyRec m2)
        {
            return Defeq(env, ctx, m1.Motive, m2.Motive, fuel)
                && Defeq(env, ctx, m1.Absurd, m2.Absurd, fuel);
        }
        if (wa is Term.Inl i1 && wb is Term.Inl i2)
        {
            return Defeq(env, ctx, i1.SumTy, i2.SumTy, fuel)
                && Defeq(env, ctx, i1.Value, i2.Value, fuel);
        }
        if (wa is Term.Inr j1 && wb is Term.Inr j2)
        {
            return Defeq(env, ctx, j1.SumTy, j2.SumTy, fuel)
                && Defeq(env, ctx, j1.Value, j2.Value, fuel);
        }
        if (wa is Term.UnitRec u3 && wb is Term.UnitRec u4)
        {
            return Defeq(env, ctx, u3.Motive, u4.Motive, fuel)
                && Defeq(env, ctx, u3.Base, u4.Base, fuel)
                && Defeq(env, ctx, u3.Target, u4.Target, fuel);
        }
        if (wa is Term.Sigma s3 && wb is Term.Sigma s4)
        {
            return DefeqBinder(env, ctx, s3.Domain, s3.Codomain, s4.Domain, s4.Codomain, fuel);
        }
        if (wa is Term.Sum t3 && wb is Term.Sum t4)
        {
            return Defeq(env, ctx, t3.Left, t4.Left, fuel)
                && Defeq(env, ctx, t3.Right, t4.Right, fuel);
        }
        if (wa is Term.Pair p3 && wb is Term.Pair p4)
        {
            return Defeq(env, ctx, p3.SigmaTy, p4.SigmaTy, fuel)
                && Defeq(env, ctx, p3.First, p4.First, fuel)
                && Defeq(env, ctx, p3.Second, p4.Second, fuel);
        }
        if (wa is Term.SumRec v1 && wb is Term.SumRec v2)
        {
            return Defeq(env, ctx, v1.Motive, v2.Motive, fuel)
                && Defeq(env, ctx, v1.LeftCase, v2.LeftCase, fuel)
                && Defeq(env, ctx, v1.RightCase, v2.RightCase, fuel)
                && Defeq(env, ctx, v1.Target, v2.Target, fuel);
        }
        return false;
    }
}
