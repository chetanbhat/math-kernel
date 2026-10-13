namespace MiniKernel;

/// <summary>
/// De Bruijn term language: a line-for-line port of <c>Term</c> in
/// <c>src/kernel.rs</c> — same constructors, same theory, same rule
/// implementations in <c>Kernel.cs</c>/<c>Typer.cs</c>. Read the Rust
/// kernel's module docs for the full design story; what follows is how the
/// same ideas land in C#.
/// <para>
/// Bound variables are nameless numbers with 0 at the innermost binder, so
/// <c>lam x. lam y. x</c> is <c>Lam("x", _, Lam("y", _, Bound(1)))</c>. The
/// <c>string</c> in <c>Lam</c>/<c>Pi</c>/<c>Let</c> is only a
/// pretty-printing hint; alpha-equivalent terms with different hints are
/// definitionally equal.
/// </para>
/// <para>
/// Immutable records give structural equality for free, which definitional
/// equality uses as its fast path (syntactically equal terms are trivially
/// convertible). Introduction forms that synthesis cannot guess carry their
/// types explicitly — <c>Pair</c> its <c>Sigma</c>, <c>Inl</c>/<c>Inr</c>
/// their <c>Sum</c>, <c>Refl</c> its type and value — for exactly the reason
/// documented on the Rust side: the kernel never invents types.
/// </para>
/// </summary>
public abstract record Term
{
    public sealed record Sort(ulong Level) : Term;
    public sealed record Bound(int Index) : Term;
    public sealed record Const(string Name) : Term;
    public sealed record App(Term Fn, Term Arg) : Term;
    public sealed record Lam(string Name, Term Domain, Term Body) : Term;
    public sealed record Pi(string Name, Term Domain, Term Body) : Term;
    public sealed record Let(string Name, Term Ty, Term Value, Term Body) : Term;
    public sealed record NatTy : Term;
    public sealed record Zero : Term;
    public sealed record Succ(Term Pred) : Term;
    /// <summary>
    /// Compact <c>Nat</c> literal: <c>NatLit(k)</c> means <c>k</c>
    /// applications of <c>Succ</c> to <c>Zero</c> with no heap spine.
    /// Conversion compares mixed <c>Succ</c>/<c>NatLit</c> numerals by value.
    /// </summary>
    public sealed record NatLit(ulong Value) : Term;
    public sealed record NatRec(Term Motive, Term ZeroCase, Term StepCase, Term Target) : Term;
    public sealed record Eq(Term Ty, Term Lhs, Term Rhs) : Term;
    public sealed record Refl(Term Ty, Term Value) : Term;
    public sealed record EqRec(Term Ty, Term Lhs, Term Motive, Term Base, Term Target, Term Proof) : Term;
    public sealed record Empty : Term;
    public sealed record EmptyRec(Term Motive, Term Absurd) : Term;
    public sealed record Unit : Term;
    public sealed record Star : Term;
    public sealed record UnitRec(Term Motive, Term Base, Term Target) : Term;
    public sealed record Sigma(Term Domain, Term Codomain) : Term;
    public sealed record Pair(Term SigmaTy, Term First, Term Second) : Term;
    public sealed record Fst(Term Value) : Term;
    public sealed record Snd(Term Value) : Term;
    public sealed record Sum(Term Left, Term Right) : Term;
    public sealed record Inl(Term SumTy, Term Value) : Term;
    public sealed record Inr(Term SumTy, Term Value) : Term;
    public sealed record SumRec(Term Motive, Term LeftCase, Term RightCase, Term Target) : Term;
}
