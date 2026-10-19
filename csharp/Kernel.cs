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
        lock (_decls)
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
    }

    private void Push(string name, Decl decl)
    {
        // Validation may be slow; serialize the entire transaction so two
        // callers cannot both pass the name check against an old environment.
        lock (_decls)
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
    }

    public void PushAxiom(string name, Term ty) => Push(name, new Decl.Axiom(ty));

    public void PushDef(string name, Term ty, Term value) =>
        Push(name, new Decl.Def(ty, value));
}

public sealed record CtxEntry(Term Ty, Term? Val);

public sealed class Ctx
{
    // Persistent innermost-first stack: _head is Bound(0), shared with all
    // child contexts, so extending is O(1) (copying the whole prefix per
    // binder made deep-but-legal nesting quadratic in memory).
    private readonly CtxEntry? _head;
    private readonly Ctx? _parent;

    public int Count { get; }

    public static Ctx Empty { get; } = new Ctx();

    private Ctx()
    {
    }

    private Ctx(CtxEntry head, Ctx parent, int count)
    {
        _head = head;
        _parent = parent;
        Count = count;
    }

    // Kernel rules use validated entries. The syntax layer also builds a
    // temporary context for conversion-based proof search; its emitted term
    // is independently checked in the kernel's validated context.
    internal Ctx Extended(Term ty, Term? val) =>
        new(new CtxEntry(ty, val), this, Count + 1);

    /// <summary>
    /// Look up de Bruijn index <c>i</c> (<c>Bound(0)</c> is the innermost
    /// binder, i.e. <c>_head</c>; each step outward follows one parent
    /// link). Indexing from the wrong end silently returns the wrong
    /// variable past one binder — the port carries the same
    /// <c>nested_binder_lookup</c> regression test as the Rust side.
    /// Returns <c>null</c> when out of range (an unbound variable error).
    /// </summary>
    public CtxEntry? BoundEntry(int i)
    {
        if (i < 0 || i >= Count)
        {
            return null;
        }
        Ctx ctx = this;
        for (; i > 0; i--)
        {
            ctx = ctx._parent!;
        }
        return ctx._head;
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

    // Scope rules live here once: only Lam/Pi/Let bodies and Sigma
    // codomains bind. Annotations, let values, and Sum summands do not.
    private static Term MapVars(Term t, int depth, Func<int, int, Term> var)
    {
        Term Child(Term c) => MapVars(c, depth, var);
        Term Body(Term b) => MapVars(b, AddIndex(depth, 1), var);
        return t switch
        {
            Term.Bound(var i) => i < 0 ? throw new KernelException("variable index overflow") : var(i, depth),
            Term.Sort or Term.Const or Term.NatTy or Term.Zero or Term.NatLit or Term.Empty or Term.Unit or Term.Star => t,
            Term.App(var f, var a) => new Term.App(Child(f), Child(a)),
            Term.Lam(var x, var d, var b) => new Term.Lam(x, Child(d), Body(b)),
            Term.Pi(var x, var d, var b) => new Term.Pi(x, Child(d), Body(b)),
            Term.Let(var x, var ty, var v, var b) => new Term.Let(x, Child(ty), Child(v), Body(b)),
            Term.Sigma(var a, var b) => new Term.Sigma(Child(a), Body(b)),
            Term.Succ(var n) => new Term.Succ(Child(n)),
            Term.NatRec(var m, var z, var s, var n) => new Term.NatRec(Child(m), Child(z), Child(s), Child(n)),
            Term.Eq(var a, var x, var y) => new Term.Eq(Child(a), Child(x), Child(y)),
            Term.Refl(var a, var x) => new Term.Refl(Child(a), Child(x)),
            Term.EqRec(var a, var l, var m, var h, var x, var e) => new Term.EqRec(Child(a), Child(l), Child(m), Child(h), Child(x), Child(e)),
            Term.EmptyRec(var m, var h) => new Term.EmptyRec(Child(m), Child(h)),
            Term.UnitRec(var m, var h, var u) => new Term.UnitRec(Child(m), Child(h), Child(u)),
            Term.Pair(var s, var a, var b) => new Term.Pair(Child(s), Child(a), Child(b)),
            Term.Fst(var p) => new Term.Fst(Child(p)),
            Term.Snd(var p) => new Term.Snd(Child(p)),
            Term.Sum(var a, var b) => new Term.Sum(Child(a), Child(b)),
            Term.Inl(var s, var a) => new Term.Inl(Child(s), Child(a)),
            Term.Inr(var s, var b) => new Term.Inr(Child(s), Child(b)),
            Term.SumRec(var m, var l, var r, var s) => new Term.SumRec(Child(m), Child(l), Child(r), Child(s)),
            _ => throw new KernelException("variable traversal: unknown term"),
        };
    }

    private static int AddIndex(int i, int delta)
    {
        long result = (long)i + delta;
        return result >= 0 && result <= int.MaxValue ? (int)result
            : throw new KernelException("variable index overflow");
    }

    /// Shift free indices, rejecting overflow and capture of local binders.
    public static Term Shift(Term t, int cutoff, int delta)
    {
        if (cutoff < 0) throw new KernelException("variable index overflow");
        return MapVars(t, cutoff, (i, depth) =>
        {
            if (i < depth) return new Term.Bound(i);
            int shifted = AddIndex(i, delta);
            return shifted >= depth ? new Term.Bound(shifted)
                : throw new KernelException("variable index overflow");
        });
    }

    /// Remove a binder in one pass: preserve locals, replace its index with
    /// the argument lifted by depth, and decrement references beyond it.
    public static Term SubstTop(Term s, Term t) => MapVars(t, 0, (i, depth) =>
        i < depth ? new Term.Bound(i) : i == depth ? Shift(s, 0, depth) : new Term.Bound(i - 1));

    /// Iterative value of a closed <c>Nat</c> numeral (<c>Zero</c>,
    /// <c>Succ</c> spines, and the compact <c>NatLit</c> form); <c>null</c>
    /// for open terms, non-<c>Nat</c> terms, and values above
    /// <c>ulong</c>. Iterative so million-scale numerals stay cheap.
    public static ulong? NatValue(Term t)
    {
        ulong acc = 0;
        Term cur = t;
        while (true)
        {
            switch (cur)
            {
                case Term.Zero:
                    return acc;
                case Term.NatLit(var k):
                    if (ulong.MaxValue - acc < k)
                    {
                        return null;
                    }
                    return acc + k;
                case Term.Succ(var p):
                    if (acc == ulong.MaxValue)
                    {
                        return null;
                    }
                    acc++;
                    cur = p;
                    break;
                default:
                    return null;
            }
        }
    }

    /// Assumes checked inputs; this is not a proof-checking entry point.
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
                    if (nh is Term.NatLit(var k))
                    {
                        if (k == 0)
                        {
                            cur = z;
                            continue;
                        }
                        Term pred = new Term.NatLit(k - 1);
                        var rec = new Term.NatRec(m, z, s, pred);
                        cur = new Term.App(new Term.App(s, pred), rec);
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
    /// binders. Assumes checked terms. Binder name hints are ignored.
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
        // Numerals compare by value, mixing Succ spines and NatLit: a
        // structural walk would recurse per Succ and burn fuel per step, so a
        // false claim over a million-scale numeral would report fuel
        // exhaustion instead of the correct type mismatch.
        if (NatValue(wa) is { } x && NatValue(wb) is { } y)
        {
            return x == y;
        }
        // One side a Succ spine, the other a compact literal: peel one layer
        // off both (a stuck Succ against zero is simply unequal). Each layer
        // burns fuel through the recursive call, so this still terminates.
        if (wa is Term.Succ { Pred: var px } && wb is Term.NatLit(var kx))
        {
            return kx != 0 && Defeq(env, ctx, px, new Term.NatLit(kx - 1), fuel);
        }
        if (wa is Term.NatLit(var ky) && wb is Term.Succ { Pred: var py })
        {
            return ky != 0 && Defeq(env, ctx, new Term.NatLit(ky - 1), py, fuel);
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
