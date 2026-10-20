namespace MiniKernel;

/// <summary>
/// Tokenizer, tree parser, and name-to-index elaborator: the C# port of
/// <c>src/syntax.rs</c>, whose module docs carry the full grammar and the
/// rationale. The one thing to know here rather than there:
/// <c>ElabTerm</c> threads a <c>List&lt;string&gt;</c> scope stack,
/// outermost first, and a name resolves to its position counted back from
/// the end — so in <c>(lam (x : Nat) (lam (y : Nat) x))</c> the body
/// <c>x</c> elaborates with scope <c>["x", "y"]</c> to <c>Bound(1)</c>.
/// Binder blocks elaborate their annotations <em>before</em> pushing the
/// name (annotations live in the outer scope); the caller pops after the
/// body. Unknown names become global <c>Const</c>s, failing later as
/// "unknown constant" during checking.
/// A declaration body may also use <c>(induction BASE STEP)</c> when its
/// expected type is an outer Pi over Nat; <c>ElabInductionProof</c> expands
/// it to lambda plus the existing <c>NatRec</c> constructor.
/// <c>(cases ZERO_CASE SUCCESSOR_CASE)</c> similarly inserts an ignored
/// induction-hypothesis binder and applies the supplied successor case.
/// The <c>rfl</c> form constructs <c>Refl</c> from the expected equality;
/// conversion remains checked by the kernel.
/// <c>(intro BODY)</c> recursively introduces the expected Pi binder and
/// elaborates <c>BODY</c> against the codomain. <c>(symm PROOF)</c> expands
/// equality symmetry through the existing <c>EqRec</c> constructor.
/// Nested rewrite matching compares parsed syntax trees structurally, including
/// independently parsed application subterms.
/// </summary>
public abstract record RawTerm
{
    public sealed record Atom(string Text) : RawTerm;
    public sealed record Seq(RawTerm[] Items) : RawTerm;
}

public abstract record RawDecl
{
    public sealed record Axiom(string Name, RawTerm Ty) : RawDecl;
    public sealed record Def(string Name, RawTerm Ty, RawTerm Body) : RawDecl;
    public sealed record Check(RawTerm Term, RawTerm Ty) : RawDecl;
}

public static class Syntax
{
    private sealed record LocalFact(string Name, Term Type, int Depth, RawTerm? RawType,
        Env? Environment = null, Term? Value = null);
    /// Largest accepted <c>Nat</c> literal; larger magnitudes fail with
    /// <c>nat literal too large</c>. Matches the Rust
    /// <c>syntax::MAX_NAT_LITERAL</c> exactly.
    public const ulong MaxNatLiteral = 10_000_000;

    /// Largest accepted binder-nesting depth; deeper nesting fails with
    /// <c>maximum nesting depth exceeded</c>. Matches the Rust
    /// <c>syntax::MAX_BINDER_DEPTH</c> exactly.
    public const int MaxBinderDepth = 10_000;

    /// Largest accepted raw parenthesization depth (same clean error as the
    /// binder cap). Matches the Rust <c>syntax::MAX_SYNTAX_DEPTH</c> exactly.
    public const int MaxSyntaxDepth = 100_000;

    public static List<string> Tokenize(string src)
    {
        var toks = new List<string>();
        int i = 0;
        while (i < src.Length)
        {
            char c = src[i];
            if (c == ';')
            {
                while (i < src.Length && src[i] != '\n')
                {
                    i++;
                }
            }
            else if (char.IsWhiteSpace(c))
            {
                i++;
            }
            else if (c == '(' || c == ')')
            {
                toks.Add(c.ToString());
                i++;
            }
            else
            {
                int j = i;
                while (j < src.Length && !char.IsWhiteSpace(src[j]) && src[j] != '(' && src[j] != ')' && src[j] != ';')
                {
                    j++;
                }
                toks.Add(src[i..j]);
                i = j;
            }
        }
        return toks;
    }

    private sealed class Parser
    {
        private readonly List<string> _toks;
        private int _pos;

        public Parser(List<string> toks) => _toks = toks;

        public bool AtEnd => _pos >= _toks.Count;

        private string Next() => _pos < _toks.Count
            ? _toks[_pos++]
            : throw new KernelException("unexpected end of input");

        private string? Peek() => _pos < _toks.Count ? _toks[_pos] : null;

        public RawTerm ParseTerm(int depth = 0)
        {
            if (depth > MaxSyntaxDepth)
            {
                throw new KernelException("maximum nesting depth exceeded");
            }
            string t = Next();
            if (t == "(")
            {
                var items = new List<RawTerm>();
                while (true)
                {
                    string? p = Peek();
                    if (p is null)
                    {
                        throw new KernelException("unclosed `(`");
                    }
                    if (p == ")")
                    {
                        Next();
                        break;
                    }
                    items.Add(ParseTerm(depth + 1));
                }
                return new RawTerm.Seq(items.ToArray());
            }
            if (t == ")")
            {
                throw new KernelException("unexpected `)`");
            }
            return new RawTerm.Atom(t);
        }

        public RawDecl ParseDecl()
        {
            if (ParseTerm() is not RawTerm.Seq(var items) || items.Length == 0
                || items[0] is not RawTerm.Atom(var head))
            {
                throw new KernelException("declaration must be a list starting with a keyword");
            }
            return head switch
            {
                "axiom" when items.Length == 3 && items[1] is RawTerm.Atom(var an) =>
                    new RawDecl.Axiom(an, items[2]),
                "def" when items.Length == 4 && items[1] is RawTerm.Atom(var dn) =>
                    new RawDecl.Def(dn, items[2], items[3]),
                "check" when items.Length == 3 =>
                    new RawDecl.Check(items[1], items[2]),
                "axiom" => throw new KernelException("usage: (axiom NAME TYPE)"),
                "def" => throw new KernelException("usage: (def NAME TYPE BODY)"),
                "check" => throw new KernelException("usage: (check TERM TYPE)"),
                _ => throw new KernelException($"unknown declaration keyword `{head}`"),
            };
        }
    }

    public static List<RawDecl> ParseFile(string src)
    {
        var p = new Parser(Tokenize(src));
        var decls = new List<RawDecl>();
        while (!p.AtEnd)
        {
            decls.Add(p.ParseDecl());
        }
        return decls;
    }

    // Match Rust's unsigned decimal syntax exactly, independently of culture.
    // ulong.TryParse alone also accepts "-0", unlike Rust's u64 parser.
    private static bool TryNatural(string text, out ulong value)
    {
        value = 0;
        ReadOnlySpan<char> digits = text.AsSpan();
        if (!digits.IsEmpty && digits[0] == '+') digits = digits[1..];
        if (digits.IsEmpty) return false;
        foreach (char digit in digits)
            if (digit < '0' || digit > '9') return false;
        return ulong.TryParse(text, System.Globalization.NumberStyles.AllowLeadingSign,
            System.Globalization.CultureInfo.InvariantCulture, out value);
    }

    private static Term NatLiteral(ulong n)
    {
        if (n > MaxNatLiteral)
        {
            throw new KernelException("nat literal too large");
        }
        return new Term.NatLit(n);
    }

    private static Term? Resolve(string name, List<string> scope)
    {
        for (int k = scope.Count - 1, i = 0; k >= 0; k--, i++)
        {
            if (scope[k] == name)
            {
                return new Term.Bound(i);
            }
        }
        return null;
    }

    /// Elaborate one binder block: <c>(X : T)</c> or <c>(X : T := V)</c>.
    /// Pushes the name onto <paramref name="scope"/>; the caller must pop it.
    private static (string Name, Term Ty, Term? Val) ElabBinder(RawTerm raw, List<string> scope)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom(var name))
        {
            throw new KernelException("binder needs a name");
        }
        RawTerm? tyRaw = null;
        RawTerm? valRaw = null;
        if (items.Length == 3 && items[1] is RawTerm.Atom(":"))
        {
            tyRaw = items[2];
        }
        else if (items.Length == 5 && items[1] is RawTerm.Atom(":") && items[3] is RawTerm.Atom(":="))
        {
            tyRaw = items[2];
            valRaw = items[4];
        }
        if (tyRaw is null)
        {
            throw new KernelException("binder must look like `(X : TYPE)` or `(X : TYPE := VALUE)`");
        }
        Term ty = ElabTerm(tyRaw, scope);
        Term? val = valRaw is null ? null : ElabTerm(valRaw, scope);
        if (scope.Count >= MaxBinderDepth)
        {
            throw new KernelException("maximum nesting depth exceeded");
        }
        scope.Add(name);
        return (name, ty, val);
    }

    private static bool RawContainsAtom(RawTerm raw, string name) => raw switch
    {
        RawTerm.Atom(var atom) => atom == name,
        RawTerm.Seq(var items) => items.Any(item => RawContainsAtom(item, name)),
        _ => false,
    };

    private static bool RawContainsFreeAtom(RawTerm raw, string name)
    {
        if (raw is RawTerm.Atom(var atom)) return atom == name;
        var items = ((RawTerm.Seq)raw).Items;
        if (items.Length == 3 && items[0] is RawTerm.Atom(var head)
            && head is "lam" or "pi" or "Sigma" or "Prop.Forall" or "Prop.Exists"
            && items[1] is RawTerm.Seq(var binder) && binder.Length >= 3
            && binder[0] is RawTerm.Atom(var binderName))
            return RawContainsFreeAtom(binder[2], name)
                || (binderName != name && RawContainsFreeAtom(items[2], name));
        if (items.Length == 3 && items[0] is RawTerm.Atom("let")
            && items[1] is RawTerm.Seq(var letBinder) && letBinder.Length == 5
            && letBinder[0] is RawTerm.Atom(var letName))
            return RawContainsFreeAtom(letBinder[2], name) || RawContainsFreeAtom(letBinder[4], name)
                || (letName != name && RawContainsFreeAtom(items[2], name));
        return items.Any(item => RawContainsFreeAtom(item, name));
    }

    private static string FreshAnonymousName(RawTerm raw, List<string> scope)
    {
        for (int index = 0; ; index++)
        {
            string candidate = $"__mini_kernel_anon_{index}";
            if (!scope.Contains(candidate) && !RawContainsAtom(raw, candidate))
            {
                return candidate;
            }
        }
    }

    /// Elaborate an independent Sigma component beneath its anonymous binder
    /// so references to surrounding locals receive the required index shift.
    private static Term ElabUnderAnonymousBinder(RawTerm raw, List<string> scope)
    {
        if (scope.Count >= MaxBinderDepth)
        {
            throw new KernelException("maximum nesting depth exceeded");
        }
        scope.Add(FreshAnonymousName(raw, scope));
        try
        {
            return ElabTerm(raw, scope);
        }
        finally
        {
            scope.RemoveAt(scope.Count - 1);
        }
    }

    private static Term ElabNondependentImplication(RawTerm domain, RawTerm codomain,
        List<string> scope)
    {
        Term domainType = ElabTerm(domain, scope);
        Term codomainType = ElabUnderAnonymousBinder(codomain, scope);
        return new Term.Pi("_imp", domainType, codomainType);
    }

    private static Term ElabSeq(RawTerm[] items, List<string> scope)
    {
        if (items.Length == 0)
        {
            throw new KernelException("empty `( )` is not a term");
        }
        if (items[0] is RawTerm.Atom(var head))
        {
            RawTerm[] args = items[1..];
            RawTerm Arg(int i) => i < args.Length ? args[i]
                : throw new KernelException($"`{head}` needs more arguments");
            Term Elab(int i) => ElabTerm(Arg(i), scope);
            switch (head)
            {
                case "Type" when args.Length == 1 && args[0] is RawTerm.Atom(var tn) && TryNatural(tn, out ulong tk):
                    return new Term.Sort(Kernel.LevelSuccessor(tk));
                case "Type":
                    throw new KernelException("usage: (Type N)");
                case "Sort" when args.Length == 1 && args[0] is RawTerm.Atom(var sn) && TryNatural(sn, out ulong sk):
                    return new Term.Sort(sk);
                case "Sort":
                    throw new KernelException("usage: (Sort N)");
                case "app" when args.Length >= 1:
                {
                    Term f = ElabTerm(args[0], scope);
                    foreach (RawTerm a in args[1..])
                    {
                        f = new Term.App(f, ElabTerm(a, scope));
                    }
                    return f;
                }
                case "app":
                    throw new KernelException("usage: (app F A ...)");
                case "lam" or "pi" when args.Length == 2:
                {
                    var (name, ty, val) = ElabBinder(args[0], scope);
                    if (val is not null)
                    {
                        throw new KernelException($"({head} binder takes no value");
                    }
                    Term body = ElabTerm(args[1], scope);
                    scope.RemoveAt(scope.Count - 1);
                    return head == "lam"
                        ? new Term.Lam(name, ty, body)
                        : new Term.Pi(name, ty, body);
                }
                case "lam" or "pi":
                    throw new KernelException($"usage: ({head} (X : T) BODY)");
                case "let" when args.Length == 2:
                {
                    var (name, ty, val) = ElabBinder(args[0], scope);
                    if (val is null)
                    {
                        throw new KernelException("let binder needs `:= VALUE`");
                    }
                    Term body = ElabTerm(args[1], scope);
                    scope.RemoveAt(scope.Count - 1);
                    return new Term.Let(name, ty, val, body);
                }
                case "let":
                    throw new KernelException("usage: (let (X : T := V) BODY)");
                case "succ" when args.Length == 1:
                    return new Term.Succ(Elab(0));
                case "succ":
                    throw new KernelException("`succ` expects exactly one argument");
                case "natRec" when args.Length == 4:
                    return new Term.NatRec(Elab(0), Elab(1), Elab(2), Elab(3));
                case "natRec":
                    throw new KernelException("usage: (natRec M Z S N)");
                case "Eq" when args.Length == 3:
                    return new Term.Eq(Elab(0), Elab(1), Elab(2));
                case "Eq":
                    throw new KernelException("usage: (Eq A X Y)");
                case "refl" when args.Length == 2:
                    return new Term.Refl(Elab(0), Elab(1));
                case "refl":
                    throw new KernelException("usage: (refl A X)");
                case "eqRec" when args.Length == 6:
                    return new Term.EqRec(Elab(0), Elab(1), Elab(2), Elab(3), Elab(4), Elab(5));
                case "eqRec":
                    throw new KernelException("usage: (eqRec A L M H X E)");
                case "emptyRec" when args.Length == 2:
                    return new Term.EmptyRec(Elab(0), Elab(1));
                case "emptyRec":
                    throw new KernelException("usage: (emptyRec M H)");
                case "unitRec" when args.Length == 3:
                    return new Term.UnitRec(Elab(0), Elab(1), Elab(2));
                case "unitRec":
                    throw new KernelException("usage: (unitRec M H U)");
                case "Prop.Forall" or "Prop.Exists" when args.Length == 2:
                {
                    var (name, a, val) = ElabBinder(args[0], scope);
                    if (val is not null)
                    {
                        throw new KernelException($"{head} binder takes no value");
                    }
                    Term b;
                    try
                    {
                        b = ElabTerm(args[1], scope);
                    }
                    finally
                    {
                        scope.RemoveAt(scope.Count - 1);
                    }
                    return head == "Prop.Forall"
                        ? new Term.Pi(name, a, b)
                        : new Term.Sigma(a, b);
                }
                case "Prop.Forall" or "Prop.Exists":
                    throw new KernelException($"usage: ({head} (X : A) B)");
                case "Prop.And" when args.Length == 2:
                    return new Term.Sigma(Elab(0), ElabUnderAnonymousBinder(args[1], scope));
                case "Prop.And":
                    throw new KernelException("usage: (Prop.And A B)");
                case "Prop.Imp" when args.Length == 2:
                    return ElabNondependentImplication(args[0], args[1], scope);
                case "Prop.Imp":
                    throw new KernelException("usage: (Prop.Imp A B)");
                case "Prop.Iff" when args.Length == 2:
                {
                    Term forward = ElabNondependentImplication(args[0], args[1], scope);
                    RawTerm backward = new RawTerm.Seq(new RawTerm[]
                    {
                        new RawTerm.Atom("Prop.Imp"), args[1], args[0],
                    });
                    return new Term.Sigma(forward, ElabUnderAnonymousBinder(backward, scope));
                }
                case "Prop.Iff":
                    throw new KernelException("usage: (Prop.Iff A B)");
                case "Prop.Or" when args.Length == 2:
                    return new Term.Sum(Elab(0), Elab(1));
                case "Prop.Or":
                    throw new KernelException("usage: (Prop.Or A B)");
                case "Prop.Not" when args.Length == 1:
                    return new Term.Pi("_not", Elab(0), new Term.Empty());
                case "Prop.Not":
                    throw new KernelException("usage: (Prop.Not A)");
                case "Sigma" when args.Length == 2:
                {
                    var (_, a, val) = ElabBinder(args[0], scope);
                    if (val is not null)
                    {
                        throw new KernelException("Sigma binder takes no value");
                    }
                    Term b = ElabTerm(args[1], scope);
                    scope.RemoveAt(scope.Count - 1);
                    return new Term.Sigma(a, b);
                }
                case "Sigma":
                    throw new KernelException("usage: (Sigma (X : A) B)");
                case "pair" when args.Length == 3:
                    return new Term.Pair(Elab(0), Elab(1), Elab(2));
                case "pair":
                    throw new KernelException("usage: (pair S A B)");
                case "fst" when args.Length == 1:
                    return new Term.Fst(Elab(0));
                case "fst":
                    throw new KernelException("`fst` expects exactly one argument");
                case "snd" when args.Length == 1:
                    return new Term.Snd(Elab(0));
                case "snd":
                    throw new KernelException("`snd` expects exactly one argument");
                case "Sum" when args.Length == 2:
                    return new Term.Sum(Elab(0), Elab(1));
                case "Sum":
                    throw new KernelException("usage: (Sum A B)");
                case "inl" when args.Length == 2:
                    return new Term.Inl(Elab(0), Elab(1));
                case "inl":
                    throw new KernelException("usage: (inl S A)");
                case "inr" when args.Length == 2:
                    return new Term.Inr(Elab(0), Elab(1));
                case "inr":
                    throw new KernelException("usage: (inr S B)");
                case "sumRec" when args.Length == 4:
                    return new Term.SumRec(Elab(0), Elab(1), Elab(2), Elab(3));
                case "sumRec":
                    throw new KernelException("usage: (sumRec M L R S)");
                default:
                {
                    Term f = ElabTerm(items[0], scope);
                    foreach (RawTerm a in items[1..])
                    {
                        f = new Term.App(f, ElabTerm(a, scope));
                    }
                    return f;
                }
            }
        }
        Term fn = ElabTerm(items[0], scope);
        foreach (RawTerm a in items[1..])
        {
            fn = new Term.App(fn, ElabTerm(a, scope));
        }
        return fn;
    }

    public static Term ElabTerm(RawTerm raw, List<string> scope)
    {
        if (raw is RawTerm.Atom(var n))
        {
            if (Resolve(n, scope) is { } b)
            {
                return b;
            }
            if (TryNatural(n, out ulong k))
            {
                return NatLiteral(k);
            }
            return n switch
            {
                "Prop" => new Term.Sort(0),
                "Prop.True" => new Term.Pi("_true", new Term.Empty(), new Term.Empty()),
                "Prop.False" => new Term.Empty(),
                "Nat" => new Term.NatTy(),
                "zero" => new Term.Zero(),
                "Empty" => new Term.Empty(),
                "Unit" => new Term.Unit(),
                "star" => new Term.Star(),
                _ => new Term.Const(n),
            };
        }
        if (raw is RawTerm.Seq(var items))
        {
            return ElabSeq(items, scope);
        }
        throw new KernelException("elab: unknown raw term");
    }

    /// Elaborate a top-level natural-induction proof from its expected
    /// universal type. The expansion is an ordinary lambda over NatRec; all
    /// typing remains in the trusted kernel.
    private static RawTerm SubstituteRawName(RawTerm raw, string name, RawTerm replacement)
    {
        if (raw is RawTerm.Atom(var atom)) return atom == name ? replacement : raw;
        var items = ((RawTerm.Seq)raw).Items;
        if (items.Length == 3 && items[0] is RawTerm.Atom(var head)
            && head is "lam" or "pi" or "Sigma" or "Prop.Forall" or "Prop.Exists"
            && items[1] is RawTerm.Seq(var binder) && binder.Length >= 3
            && binder[0] is RawTerm.Atom(var binderName))
        {
            var updatedBinder = (RawTerm[])binder.Clone();
            updatedBinder[2] = SubstituteRawName(binder[2], name, replacement);
            RawTerm body = binderName == name ? items[2] : SubstituteRawName(items[2], name, replacement);
            return new RawTerm.Seq([items[0], new RawTerm.Seq(updatedBinder), body]);
        }
        if (items.Length == 3 && items[0] is RawTerm.Atom("let")
            && items[1] is RawTerm.Seq(var letBinder) && letBinder.Length == 5
            && letBinder[0] is RawTerm.Atom(var letName))
        {
            var updatedBinder = (RawTerm[])letBinder.Clone();
            updatedBinder[2] = SubstituteRawName(letBinder[2], name, replacement);
            updatedBinder[4] = SubstituteRawName(letBinder[4], name, replacement);
            RawTerm body = letName == name ? items[2] : SubstituteRawName(items[2], name, replacement);
            return new RawTerm.Seq([items[0], new RawTerm.Seq(updatedBinder), body]);
        }
        return new RawTerm.Seq(items.Select(item => SubstituteRawName(item, name, replacement)).ToArray());
    }

    /// <summary>Elaborate local dependent Nat induction through the existing NatRec.</summary>
    private static Term? ElabLocalInductionProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length is not (4 or 5) || items[0] is not RawTerm.Atom("induction")
            || items[1] is not RawTerm.Atom(var factName)) return null;
        LocalFact? fact = facts.LastOrDefault(candidate => candidate.Name == factName);
        if (fact?.RawType is not RawTerm.Atom("Nat")) return null;
        var generalizedNames = new List<string>();
        RawTerm baseRaw = items[2], stepRaw = items[3];
        if (items.Length == 5)
        {
            if (items[2] is not RawTerm.Seq(var generalize) || generalize.Length < 2
                || generalize[0] is not RawTerm.Atom("generalize")
                || generalize.Skip(1).Any(item => item is not RawTerm.Atom))
                throw new KernelException("usage: (induction NAT_FACT (generalize LOCAL_FACT...) BASE STEP)");
            generalizedNames.AddRange(generalize.Skip(1).Cast<RawTerm.Atom>().Select(atom => atom.Text));
            baseRaw = items[3]; stepRaw = items[4];
        }
        var generalizedFacts = new List<LocalFact>();
        foreach (string generalizedName in generalizedNames)
        {
            LocalFact? generalizedFact = facts.LastOrDefault(candidate => candidate.Name == generalizedName);
            if (generalizedFact?.RawType is null)
                throw new KernelException($"cannot generalize local fact `{generalizedName}` without its source type");
            generalizedFacts.Add(generalizedFact);
        }
        if (generalizedFacts.Zip(generalizedFacts.Skip(1)).Any(pair => pair.First.Depth >= pair.Second.Depth))
            throw new KernelException("generalized local facts must be unique and listed in context order");
        if (fact.Depth <= 0 || fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name
            || scope.Skip(fact.Depth).Contains(fact.Name))
            throw new KernelException($"induction Nat fact `{factName}` is shadowed or not local");
        foreach (LocalFact generalizedFact in generalizedFacts)
            if (generalizedFact.Depth <= 0 || generalizedFact.Depth > scope.Count
                || scope[generalizedFact.Depth - 1] != generalizedFact.Name || scope.Skip(generalizedFact.Depth).Contains(generalizedFact.Name)
                || generalizedFact.Name == factName || generalizedFact.Depth <= fact.Depth)
                throw new KernelException($"generalized fact `{generalizedFact.Name}` is shadowed or not local");
        RawTerm seed = new RawTerm.Seq([expected, baseRaw, stepRaw]);
        string targetName = FreshAnonymousName(seed, scope);
        RawTerm motiveRaw = SubstituteRawName(expected, factName, new RawTerm.Atom(targetName));
        foreach (LocalFact generalizedFact in generalizedFacts.AsEnumerable().Reverse())
        {
            RawTerm factType = SubstituteRawName(generalizedFact.RawType!, factName, new RawTerm.Atom(targetName));
            motiveRaw = new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(generalizedFact.Name), new RawTerm.Atom(":"), factType]), motiveRaw]);
        }
        scope.Add(targetName);
        Term motiveBody;
        try { motiveBody = ElabTerm(motiveRaw, scope); }
        finally { scope.RemoveAt(scope.Count - 1); }
        Term motive = new Term.Lam(targetName, new Term.NatTy(), motiveBody);
        RawTerm zeroGoal = SubstituteRawName(motiveRaw, targetName, new RawTerm.Atom("zero"));
        string indexName = factName;
        string ihName = "ih";
        RawTerm ihGoal = SubstituteRawName(motiveRaw, targetName, new RawTerm.Atom(indexName));
        RawTerm successor = new RawTerm.Seq([new RawTerm.Atom("succ"), new RawTerm.Atom(indexName)]);
        RawTerm successorGoal = SubstituteRawName(motiveRaw, targetName, successor);
        RawTerm stepGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(indexName), new RawTerm.Atom(":"), new RawTerm.Atom("Nat")]),
            new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(ihName), new RawTerm.Atom(":"), ihGoal]), successorGoal])]);
        Term baseCase = ElabProof(baseRaw, zeroGoal, scope, facts);
        Term stepCase = ElabProof(stepRaw, stepGoal, scope, facts);
        Term rec = new Term.NatRec(motive, baseCase, stepCase, new Term.Bound(scope.Count - fact.Depth));
        foreach (LocalFact generalizedFact in generalizedFacts)
            rec = new Term.App(rec, new Term.Bound(scope.Count - generalizedFact.Depth));
        return rec;
    }

    private static Term? ElabInductionProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("induction"))
        {
            return null;
        }
        if (items.Length != 3)
        {
            throw new KernelException("usage: (induction BASE STEP)");
        }
        if (expected is not RawTerm.Seq(var expectedItems) || expectedItems.Length != 3
            || expectedItems[0] is not RawTerm.Atom(var expectedHead)
            || expectedHead is not ("pi" or "Prop.Forall"))
        {
            throw new KernelException("induction proof expects an outer `(pi (n : Nat) MOTIVE)` goal");
        }

        var (name, domain, value) = ElabBinder(expectedItems[1], scope);
        if (value is not null)
        {
            scope.RemoveAt(scope.Count - 1);
            throw new KernelException("induction goal binder takes no value");
        }
        Term motiveBody;
        RawTerm motiveRaw = expectedItems[2];
        try
        {
            motiveBody = ElabTerm(expectedItems[2], scope);
        }
        finally
        {
            scope.RemoveAt(scope.Count - 1);
        }
        if (expectedItems[1] is not RawTerm.Seq(var binder) || binder.Length < 3)
            throw new KernelException("induction binder must look like `(NAME : Nat)`");
        RawTerm zero = new RawTerm.Atom("zero");
        RawTerm baseGoal = SubstituteRawName(motiveRaw, name, zero);
        RawTerm stepVariable = new RawTerm.Atom(name);
        RawTerm successor = new RawTerm.Seq([new RawTerm.Atom("succ"), stepVariable]);
        RawTerm stepResult = SubstituteRawName(motiveRaw, name, successor);
        RawTerm ihBinder = new RawTerm.Seq([new RawTerm.Atom("ih"), new RawTerm.Atom(":"), motiveRaw]);
        RawTerm stepBody = new RawTerm.Seq([new RawTerm.Atom("pi"), ihBinder, stepResult]);
        RawTerm stepGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([binder[0], new RawTerm.Atom(":"), binder[2]]), stepBody]);
        Term baseCase = Kernel.Shift(ElabProof(items[1], baseGoal, scope, facts), 0, 1);
        Term stepCase = Kernel.Shift(ElabProof(items[2], stepGoal, scope, facts), 0, 1);
        Term motive = Kernel.Shift(new Term.Lam(name, domain, motiveBody), 0, 1);
        Term induction = new Term.NatRec(motive, baseCase, stepCase, new Term.Bound(0));
        return new Term.Lam(name, domain, induction);
    }

    /// <summary>Apply the checked strongInduction theorem to a universal Nat goal.</summary>
    private static Term? ElabStrongInductionProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("strong_induction")) return null;
        if (items.Length != 2) throw new KernelException("usage: (strong_induction STEP)");
        if (expected is not RawTerm.Seq(var goal) || goal.Length != 3
            || goal[0] is not RawTerm.Atom(var head) || head is not ("pi" or "Prop.Forall"))
            throw new KernelException("strong_induction expects a universal Nat goal");
        var (name, domain, value) = ElabBinder(goal[1], scope);
        scope.RemoveAt(scope.Count - 1);
        if (value is not null || goal[1] is not RawTerm.Seq(var binder) || binder.Length < 3
            || binder[2] is not RawTerm.Atom("Nat") || domain is not Term.NatTy)
            throw new KernelException("strong_induction goal binder must have type Nat");

        RawTerm family = new RawTerm.Seq([new RawTerm.Atom("lam"), goal[1], goal[2]]);
        RawTerm seed = new RawTerm.Seq([expected, items[1]]);
        string smallerName = FreshAnonymousName(seed, scope);
        seed = new RawTerm.Seq([seed, new RawTerm.Atom(smallerName)]);
        string indexName = FreshAnonymousName(seed, scope);
        seed = new RawTerm.Seq([seed, new RawTerm.Atom(indexName)]);
        string boundName = FreshAnonymousName(seed, scope);
        RawTerm strictBound = new RawTerm.Seq([new RawTerm.Atom("app"),
            new RawTerm.Seq([new RawTerm.Atom("app"), new RawTerm.Atom("Lt"), new RawTerm.Atom(indexName)]),
            new RawTerm.Atom(name)]);
        RawTerm smallerMotive = SubstituteRawName(goal[2], name, new RawTerm.Atom(indexName));
        RawTerm smallerType = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(indexName), new RawTerm.Atom(":"), new RawTerm.Atom("Nat")]),
            new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(boundName), new RawTerm.Atom(":"), strictBound]), smallerMotive])]);
        RawTerm stepGoal = new RawTerm.Seq([new RawTerm.Atom("pi"), goal[1],
            new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(smallerName), new RawTerm.Atom(":"), smallerType]), goal[2]])]);
        Term familyTerm = ElabTerm(family, scope);
        Term step = ElabProof(items[1], stepGoal, scope, facts);
        Env env = facts.AsEnumerable().Reverse().FirstOrDefault(fact => fact.Depth == 0 && fact.Environment is not null)?.Environment ?? new Env();
        Ctx context = ProofSearchContext(scope, facts);
        Term familyType = Typer.Infer(env, context, familyTerm, Fuel.Fresh());
        Term propType = ElabTerm(new RawTerm.Seq([new RawTerm.Atom("pi"), goal[1], new RawTerm.Atom("Prop")]), scope);
        Term dataType = ElabTerm(new RawTerm.Seq([new RawTerm.Atom("pi"), goal[1],
            new RawTerm.Seq([new RawTerm.Atom("Type"), new RawTerm.Atom("0")])]), scope);
        bool isProp = Kernel.Defeq(env, context, familyType, propType, Fuel.Fresh());
        bool isData = Kernel.Defeq(env, context, familyType, dataType, Fuel.Fresh());
        string theorem = isProp ? "strongInductionProp" : isData ? "strongInduction"
            : throw new KernelException("strong_induction motive must return Prop or Type 0");
        Term strong = ElabTerm(new RawTerm.Atom(theorem), scope);
        return new Term.App(new Term.App(strong, familyTerm), step);
    }

    /// Elaborate reflexivity from an explicit expected Eq type. Definitional
    /// equality of the endpoints is still checked by the trusted kernel.
    private const ulong NormNumMax = 10_000;

    private static RawTerm NatRaw(ulong value) => new RawTerm.Atom(value.ToString(System.Globalization.CultureInfo.InvariantCulture));

    private static RawTerm? RawSpine(RawTerm raw, List<RawTerm> args)
    {
        if (raw is RawTerm.Seq(var xs) && xs.Length == 3 && xs[0] is RawTerm.Atom("app"))
        {
            RawTerm? head = RawSpine(xs[1], args);
            args.Add(xs[2]);
            return head;
        }
        return raw;
    }

    private static ulong? NatValue(RawTerm raw)
    {
        if (raw is RawTerm.Atom(var atom))
        {
            if (atom == "zero") return 0;
            return ulong.TryParse(atom, out ulong value) && value <= NormNumMax ? value : null;
        }
        if (raw is not RawTerm.Seq(var xs)) return null;
        if (xs.Length == 2 && xs[0] is RawTerm.Atom("succ"))
        {
            ulong? value = NatValue(xs[1]);
            return value is not null && value.Value < NormNumMax ? value.Value + 1 : null;
        }
        string? op = null;
        RawTerm? leftRaw = null, rightRaw = null;
        if (xs.Length == 3 && xs[0] is RawTerm.Atom(var direct) && direct is "add" or "mul" or "sub" or "pow")
        { op = direct; leftRaw = xs[1]; rightRaw = xs[2]; }
        else
        {
            var args = new List<RawTerm>();
            RawTerm? headRaw = RawSpine(raw, args);
            if (headRaw is RawTerm.Atom(var head) && args.Count == 2 && head is "add" or "mul" or "sub" or "pow")
            { op = head; leftRaw = args[0]; rightRaw = args[1]; }
            else if (headRaw is RawTerm.Atom("succ") && args.Count == 1)
            {
                ulong? value = NatValue(args[0]);
                return value is not null && value.Value < NormNumMax ? value.Value + 1 : null;
            }
        }
        if (op is null) return null;
        ulong? left = NatValue(leftRaw!), right = NatValue(rightRaw!);
        if (left is null || right is null) return null;
        try
        {
            ulong result;
            switch (op)
            {
                case "add": result = checked(left.Value + right.Value); break;
                case "mul": result = checked(left.Value * right.Value); break;
                case "sub": result = left.Value >= right.Value ? left.Value - right.Value : 0; break;
                default:
                    result = 1;
                    for (ulong i = 0; i < right.Value; i++) result = checked(result * left.Value);
                    break;
            }
            return result <= NormNumMax ? result : null;
        }
        catch (OverflowException) { return null; }
    }

    private static (RawTerm Head, RawTerm Left, RawTerm Right)? RawBinaryArgs(RawTerm raw)
    {
        if (raw is not RawTerm.Seq(var xs) || xs.Length != 3) return null;
        if (xs[0] is RawTerm.Atom("app") && xs[1] is RawTerm.Seq(var inner)
            && inner.Length == 3 && inner[0] is RawTerm.Atom("app"))
            return (inner[1], inner[2], xs[2]);
        if (xs[0] is not RawTerm.Atom("app")) return (xs[0], xs[1], xs[2]);
        return null;
    }

    private static (RawTerm Left, RawTerm Right)? RawNatEqualityArgs(RawTerm raw)
    {
        if (raw is RawTerm.Seq(var direct) && direct.Length == 4
            && direct[0] is RawTerm.Atom("Eq") && direct[1] is RawTerm.Atom("Nat"))
            return (direct[2], direct[3]);
        RawTerm Spine(RawTerm term, List<RawTerm> arguments)
        {
            if (term is RawTerm.Seq(var items) && items.Length == 3 && items[0] is RawTerm.Atom("app"))
            {
                RawTerm head = Spine(items[1], arguments);
                arguments.Add(items[2]);
                return head;
            }
            return term;
        }
        var args = new List<RawTerm>();
        RawTerm head = Spine(raw, args);
        return head is RawTerm.Atom("Eq") && args.Count == 3 && args[0] is RawTerm.Atom("Nat")
            ? (args[1], args[2]) : null;
    }

    // Polynomial normalization only constructs equality certificates. The
    // ordinary elaborator and trusted kernel validate every emitted step.
    private const int RingListLimit = 512;
    private static int RingRawDepth(RawTerm root)
    {
        int maximum = 0;
        var pending = new Stack<(RawTerm Term, int Depth)>();
        pending.Push((root, 0));
        while (pending.TryPop(out var item))
        {
            maximum = Math.Max(maximum, item.Depth);
            if (item.Term is RawTerm.Seq(var items))
                foreach (RawTerm child in items) pending.Push((child, item.Depth + 1));
        }
        return maximum;
    }
    private static RawTerm RingCall(string name, params RawTerm[] args) => new RawTerm.Seq([new RawTerm.Atom(name), .. args]);
    private static RawTerm RingApp(string name, params RawTerm[] args) => args.Aggregate<RawTerm, RawTerm>(new RawTerm.Atom(name), (f, a) => new RawTerm.Seq([new RawTerm.Atom("app"), f, a]));
    private static RawTerm RingAdd(RawTerm a, RawTerm b) => RingCall("add", a, b);
    private static RawTerm RingMul(RawTerm a, RawTerm b) => RingCall("mul", a, b);
    private static RawTerm RingOp(string kind, RawTerm a, RawTerm b) => kind == "add" ? RingAdd(a, b) : RingMul(a, b);
    private static RawTerm RingEq(RawTerm a, RawTerm b) => RingCall("Eq", new RawTerm.Atom("Nat"), a, b);
    private static RawTerm RingRefl(RawTerm a) => RingCall("refl", new RawTerm.Atom("Nat"), a);
    private static RawTerm RingTrans(RawTerm a, RawTerm b, RawTerm c, RawTerm h, RawTerm k) => RingCall("eqTrans", new RawTerm.Atom("Nat"), a, b, c, h, k);
    private static RawTerm RingSymm(RawTerm a, RawTerm b, RawTerm h) => RingCall("eqSymm", new RawTerm.Atom("Nat"), a, b, h);
    private static RawTerm RingLemma(string name, params RawTerm[] args) => RingApp(name, args);
    private static string RingKey(RawTerm raw) => raw switch
    {
        RawTerm.Atom(var name) => $"A{name.Length}:{name}",
        RawTerm.Seq(var items) => $"L{items.Length}:{string.Concat(items.Select(RingKey))}",
        _ => throw new InvalidOperationException()
    };
    private static int RingCompare(List<RawTerm> a, List<RawTerm> b)
    {
        for (int i = 0; i < Math.Min(a.Count, b.Count); i++)
        {
            int c = StringComparer.Ordinal.Compare(RingKey(a[i]), RingKey(b[i]));
            if (c != 0) return c;
        }
        return a.Count.CompareTo(b.Count);
    }
    private static RawTerm RingProduct(List<RawTerm> factors) => factors.Count switch
    {
        0 => new RawTerm.Atom("1"),
        1 => factors[0],
        _ => RingMul(factors[0], RingProduct(factors.Skip(1).ToList()))
    };
    private static RawTerm RingFactorList(List<List<RawTerm>> factors) => factors.Count switch
    {
        0 => new RawTerm.Atom("1"),
        1 => factors[0][0],
        _ => RingMul(factors[0][0], RingFactorList(factors.Skip(1).ToList()))
    };
    private static RawTerm RingPolynomial(List<List<RawTerm>> terms) => terms.Count switch
    {
        0 => new RawTerm.Atom("zero"),
        1 => RingProduct(terms[0]),
        _ => RingAdd(RingProduct(terms[0]), RingPolynomial(terms.Skip(1).ToList()))
    };
    private static RawTerm RingPower(RawTerm basis, ulong exponent) => exponent == 0
        ? new RawTerm.Atom("1") : RingMul(basis, RingPower(basis, exponent - 1));
    private static RawTerm RingMiddleSwap(RawTerm a, RawTerm b, RawTerm c, string kind)
    {
        string assoc = kind == "add" ? "addAssoc" : "mulAssoc";
        string comm = kind == "add" ? "addComm" : "mulComm";
        string congr = kind == "add" ? "addCongLeft" : "mulCongLeft";
        RawTerm lhs = RingOp(kind, a, RingOp(kind, b, c));
        RawTerm mid = RingOp(kind, RingOp(kind, a, b), c);
        RawTerm mid2 = RingOp(kind, RingOp(kind, b, a), c);
        RawTerm rhs = RingOp(kind, b, RingOp(kind, a, c));
        RawTerm inner = RingTrans(mid, mid2, rhs,
            RingLemma(congr, RingOp(kind, a, b), RingOp(kind, b, a), c, RingLemma(comm, a, b)), RingLemma(assoc, b, a, c));
        return RingTrans(lhs, mid, rhs, RingSymm(mid, lhs, RingLemma(assoc, a, b, c)), inner);
    }
    private static (List<List<RawTerm>> Terms, RawTerm Proof) RingInsert(List<RawTerm> item, List<List<RawTerm>> items, string kind, ref int budget)
    {
        if (items.Count >= RingListLimit) throw new KernelException("ring intermediate polynomial exceeds 512 terms");
        if (budget-- <= 0) throw new KernelException("ring certificate exceeds its normalization budget");
        RawTerm Term(List<List<RawTerm>> xs) => kind == "add" ? RingPolynomial(xs) : RingFactorList(xs);
        RawTerm iterm = kind == "add" ? RingProduct(item) : item[0];
        RawTerm before = RingOp(kind, iterm, Term(items));
        if (items.Count == 0)
            return ([item], kind == "add" ? RingRefl(iterm) : RingLemma("mulOneRight", iterm));
        if (RingCompare(item, items[0]) <= 0)
            return ([item, .. items], RingRefl(before));
        RawTerm head = kind == "add" ? RingProduct(items[0]) : items[0][0];
        if (items.Count == 1)
        {
            string comm = kind == "add" ? "addComm" : "mulComm";
            return ([items[0], item], RingLemma(comm, iterm, head));
        }
        RawTerm tail = Term(items.Skip(1).ToList());
        var (inserted, h) = RingInsert(item, items.Skip(1).ToList(), kind, ref budget);
        RawTerm mid = RingOp(kind, head, RingOp(kind, iterm, tail));
        var result = new List<List<RawTerm>> { items[0] };
        result.AddRange(inserted);
        RawTerm output = Term(result);
        string congr = kind == "add" ? "addCongRight" : "mulCongRight";
        RawTerm changed = RingLemma(congr, RingOp(kind, iterm, tail), Term(result.Skip(1).ToList()), head, h);
        return (result, RingTrans(before, mid, output, RingMiddleSwap(iterm, head, tail, kind), changed));
    }
    private static (List<List<RawTerm>> Terms, RawTerm Proof) RingMerge(List<List<RawTerm>> left, List<List<RawTerm>> right, string kind, ref int budget)
    {
        if (left.Count > RingListLimit || right.Count > RingListLimit) throw new KernelException("ring intermediate polynomial exceeds 512 terms");
        if (budget-- <= 0) throw new KernelException("ring certificate exceeds its normalization budget");
        RawTerm Term(List<List<RawTerm>> xs) => kind == "add" ? RingPolynomial(xs) : RingFactorList(xs);
        RawTerm original = RingOp(kind, Term(left), Term(right));
        if (left.Count == 0)
            return (right, RingLemma(kind == "add" ? "addZeroLeft" : "mulOneLeft", Term(right)));
        if (right.Count == 0)
            return (left, kind == "add" ? RingRefl(Term(left)) : RingLemma("mulOneRight", Term(left)));
        if (left.Count == 1) return RingInsert(left[0], right, kind, ref budget);
        RawTerm head = kind == "add" ? RingProduct(left[0]) : left[0][0];
        RawTerm tail = Term(left.Skip(1).ToList());
        var (merged, h) = RingMerge(left.Skip(1).ToList(), right, kind, ref budget);
        RawTerm mid = RingOp(kind, head, RingOp(kind, tail, Term(right)));
        RawTerm mid2 = RingOp(kind, head, Term(merged));
        var (result, k) = RingInsert(left[0], merged, kind, ref budget);
        RawTerm output = Term(result);
        string assoc = kind == "add" ? "addAssoc" : "mulAssoc";
        string congr = kind == "add" ? "addCongRight" : "mulCongRight";
        RawTerm hterm = RingLemma(congr, RingOp(kind, tail, Term(right)), Term(merged), head, h);
        RawTerm first = RingLemma(assoc, head, Term(left.Skip(1).ToList()), Term(right));
        return (result, RingTrans(original, mid, output, first, RingTrans(mid, mid2, output, hterm, k)));
    }
    private static (List<List<RawTerm>> Terms, RawTerm Proof) RingMultiply(List<List<RawTerm>> left, List<List<RawTerm>> right, ref int budget)
    {
        if (budget-- <= 0) throw new KernelException("ring certificate exceeds its normalization budget");
        RawTerm original = RingMul(RingPolynomial(left), RingPolynomial(right));
        if (left.Count == 0) return ([], RingLemma("mulZeroLeft", RingPolynomial(right)));
        if (right.Count == 0) return ([], RingRefl(new RawTerm.Atom("zero")));
        if (left.Count == 1 && right.Count == 1)
        {
            var lf = left[0].Select(f => new List<RawTerm> { f }).ToList();
            var rf = right[0].Select(f => new List<RawTerm> { f }).ToList();
            var (factors, h) = RingMerge(lf, rf, "mul", ref budget);
            return ([factors.Select(f => f[0]).ToList()], h);
        }
        bool leftSide = left.Count > 1;
        List<List<RawTerm>> first = (leftSide ? left : right).Take(1).ToList();
        List<List<RawTerm>> rest = (leftSide ? left : right).Skip(1).ToList();
        if (leftSide)
        {
            var (p, h) = RingMultiply(first, right, ref budget);
            var (q, k) = RingMultiply(rest, right, ref budget);
            RawTerm mid = RingAdd(RingMul(RingPolynomial(first), RingPolynomial(right)), RingMul(RingPolynomial(rest), RingPolynomial(right)));
            RawTerm mid2 = RingAdd(RingPolynomial(p), RingMul(RingPolynomial(rest), RingPolynomial(right)));
            RawTerm mid3 = RingAdd(RingPolynomial(p), RingPolynomial(q));
            var (result, merge) = RingMerge(p, q, "add", ref budget);
            RawTerm output = RingPolynomial(result);
            RawTerm firstProof = RingLemma("mulAddLeft", RingPolynomial(first), RingPolynomial(rest), RingPolynomial(right));
            RawTerm second = RingLemma("addCongLeft", RingMul(RingPolynomial(first), RingPolynomial(right)), RingPolynomial(p), RingMul(RingPolynomial(rest), RingPolynomial(right)), h);
            RawTerm third = RingLemma("addCongRight", RingMul(RingPolynomial(rest), RingPolynomial(right)), RingPolynomial(q), RingPolynomial(p), k);
            return (result, RingTrans(original, mid, output, firstProof, RingTrans(mid, mid2, output, second, RingTrans(mid2, mid3, output, third, merge))));
        }
        else
        {
            var (p, h) = RingMultiply(left, first, ref budget);
            var (q, k) = RingMultiply(left, rest, ref budget);
            RawTerm mid = RingAdd(RingMul(RingPolynomial(left), RingPolynomial(first)), RingMul(RingPolynomial(left), RingPolynomial(rest)));
            RawTerm mid2 = RingAdd(RingPolynomial(p), RingMul(RingPolynomial(left), RingPolynomial(rest)));
            RawTerm mid3 = RingAdd(RingPolynomial(p), RingPolynomial(q));
            var (result, merge) = RingMerge(p, q, "add", ref budget);
            RawTerm output = RingPolynomial(result);
            RawTerm firstProof = RingLemma("mulAddRight", RingPolynomial(left), RingPolynomial(first), RingPolynomial(rest));
            RawTerm second = RingLemma("addCongLeft", RingMul(RingPolynomial(left), RingPolynomial(first)), RingPolynomial(p), RingMul(RingPolynomial(left), RingPolynomial(rest)), h);
            RawTerm third = RingLemma("addCongRight", RingMul(RingPolynomial(left), RingPolynomial(rest)), RingPolynomial(q), RingPolynomial(p), k);
            return (result, RingTrans(original, mid, output, firstProof, RingTrans(mid, mid2, output, second, RingTrans(mid2, mid3, output, third, merge))));
        }
    }
    private static (List<List<RawTerm>> Terms, RawTerm Proof) RingNormalize(RawTerm raw, ref int budget)
    {
        if (budget-- <= 0) throw new KernelException("ring certificate exceeds its normalization budget");
        if (raw is RawTerm.Atom(var atom) && (atom == "zero" || atom == "0")) return ([], RingRefl(new RawTerm.Atom("zero")));
        if (raw is RawTerm.Atom("1")) return ([new List<RawTerm>()], RingRefl(raw));
        if (raw is RawTerm.Atom(var number) && ulong.TryParse(number, out ulong n))
        {
            if (n > 256) throw new KernelException("ring certificate exceeds 256 numeral successors");
            if (n == 0) return ([], RingRefl(new RawTerm.Atom("zero")));
            return RingNormalize(RingCall("succ", new RawTerm.Atom((n - 1).ToString(System.Globalization.CultureInfo.InvariantCulture))), ref budget);
        }
        var binary = RawBinaryArgs(raw);
        if (binary is { } powerParts && powerParts.Head is RawTerm.Atom(var powerName) && powerName is "pow" or "Pow")
        {
            ulong? exponent = NatValue(powerParts.Right);
            if (exponent is <= 64)
            {
                RawTerm expanded = RingPower(powerParts.Left, exponent.Value);
                var (polynomial, proof) = RingNormalize(expanded, ref budget);
                RawTerm normal = RingPolynomial(polynomial);
                return (polynomial, RingTrans(raw, expanded, normal, RingRefl(expanded), proof));
            }
            return ([new List<RawTerm> { raw }], RingRefl(raw));
        }
        if (binary is { } parts && parts.Head is RawTerm.Atom(var kind) && kind is "add" or "mul")
        {
            var (p, h) = RingNormalize(parts.Left, ref budget);
            var (q, k) = RingNormalize(parts.Right, ref budget);
            RawTerm mid = RingOp(kind, RingPolynomial(p), parts.Right);
            RawTerm mid2 = RingOp(kind, RingPolynomial(p), RingPolynomial(q));
            var (result, norm) = kind == "add" ? RingMerge(p, q, "add", ref budget) : RingMultiply(p, q, ref budget);
            RawTerm output = RingPolynomial(result);
            RawTerm c1 = RingLemma(kind == "add" ? "addCongLeft" : "mulCongLeft", parts.Left, RingPolynomial(p), parts.Right, h);
            RawTerm c2 = RingLemma(kind == "add" ? "addCongRight" : "mulCongRight", parts.Right, RingPolynomial(q), RingPolynomial(p), k);
            return (result, RingTrans(raw, mid, output, c1, RingTrans(mid, mid2, output, c2, norm)));
        }
        if (raw is RawTerm.Seq(var xs) && xs.Length == 2 && xs[0] is RawTerm.Atom("succ"))
        {
            var (p, h) = RingNormalize(xs[1], ref budget);
            var (result, k) = RingMerge(p, [new List<RawTerm>()], "add", ref budget);
            RawTerm mid = RingAdd(RingPolynomial(p), new RawTerm.Atom("1"));
            return (result, RingTrans(raw, mid, RingPolynomial(result), RingLemma("addCongLeft", xs[1], RingPolynomial(p), new RawTerm.Atom("1"), h), k));
        }
        return ([new List<RawTerm> { raw }], RingRefl(raw));
    }
    private static Term? ElabRingProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        bool invoked = raw is RawTerm.Atom("ring")
            || raw is RawTerm.Seq(var call) && call.Length == 1 && call[0] is RawTerm.Atom("ring");
        if (!invoked) return null;
        if (expected is not RawTerm.Seq(var eq) || eq.Length != 4 || eq[0] is not RawTerm.Atom("Eq") || eq[1] is not RawTerm.Atom("Nat"))
            throw new KernelException("ring supports Nat equality goals");
        int budget = 20_000;
        if (Math.Max(RingRawDepth(eq[2]), RingRawDepth(eq[3])) > RingListLimit)
            throw new KernelException("ring input exceeds 512 nested syntax levels");
        var (left, lp) = RingNormalize(eq[2], ref budget);
        var (right, rp) = RingNormalize(eq[3], ref budget);
        if (!RingPolyEqual(left, right)) throw new KernelException("ring could not prove the polynomial identity");
        RawTerm normal = RingPolynomial(left);
        RawTerm cert = RingTrans(eq[2], normal, eq[3], lp, RingSymm(eq[3], normal, rp));
        return ElabProof(cert, expected, scope, facts);
    }
    private static bool RingPolyEqual(List<List<RawTerm>> a, List<List<RawTerm>> b) =>
        a.Count == b.Count && a.Zip(b).All(pair => RingCompare(pair.First, pair.Second) == 0);

    /// <summary>Compose one visible Nat order fact with a closed numeric gap; the kernel checks every result.</summary>
    private static Term? ElabOmegaProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        bool invoked = raw is RawTerm.Atom("omega")
            || raw is RawTerm.Seq(var call) && call.Length > 0 && call[0] is RawTerm.Atom("omega");
        if (!invoked) return null;
        if (raw is RawTerm.Seq(var callItems) && callItems.Length != 1)
            throw new KernelException("usage: (omega)");
        RawTerm Atom(string name) => new RawTerm.Atom(name);
        if (expected is RawTerm.Seq(var equality) && equality.Length == 4
            && equality[0] is RawTerm.Atom("Eq") && equality[1] is RawTerm.Atom("Nat"))
        {
            RawTerm left = equality[2], right = equality[3];
            if (RawTermsEqual(left, right))
                return ElabProof(Atom("rfl"), expected, new List<string>(scope), new List<LocalFact>(facts));
            string abName = "__omega_eq_ab", baName = "__omega_eq_ba";
            while (scope.Contains(abName) || RawContainsAtom(expected, abName) || facts.Any(f => f.Name == abName)) abName += "_";
            while (scope.Contains(baName) || RawContainsAtom(expected, baName) || facts.Any(f => f.Name == baName) || baName == abName) baName += "_";
            RawTerm Relation(RawTerm a, RawTerm b) => new RawTerm.Seq([Atom("app"),
                new RawTerm.Seq([Atom("app"), Atom("Le"), a]), b]);
            RawTerm App(RawTerm function, RawTerm argument) => new RawTerm.Seq([Atom("app"), function, argument]);
            RawTerm result = Atom("leAntisymm");
            foreach (RawTerm argument in new[] { left, right, Atom(abName), Atom(baName) }) result = App(result, argument);
            RawTerm second = new RawTerm.Seq([Atom("have"),
                new RawTerm.Seq([Atom(baName), Atom(":"), Relation(right, left)]), Atom("omega"), result]);
            RawTerm equalityProof = new RawTerm.Seq([Atom("have"),
                new RawTerm.Seq([Atom(abName), Atom(":"), Relation(left, right)]), Atom("omega"), second]);
            return ElabProof(equalityProof, expected, new List<string>(scope), new List<LocalFact>(facts));
        }
        var goal = RawBinaryArgs(expected);
        if (goal is null || goal.Value.Head is not RawTerm.Atom("Le") and not RawTerm.Atom("Lt"))
            throw new KernelException("omega supports Nat Le/Lt goals with one closed numeric gap");
        (RawTerm Left, RawTerm Right)? OrderEndpoints(RawTerm type)
        {
            var relation = RawBinaryArgs(type);
            if (relation is null) return null;
            if (relation.Value.Head is RawTerm.Atom("Le")) return (relation.Value.Left, relation.Value.Right);
            if (relation.Value.Head is RawTerm.Atom("Lt"))
                return (new RawTerm.Seq([Atom("succ"), relation.Value.Left]), relation.Value.Right);
            return null;
        }
        var goalEndpoints = OrderEndpoints(expected);
        if (goalEndpoints is null) throw new KernelException("omega supports Nat Le/Lt goals with one closed numeric gap");
        if (goal.Value.Head is RawTerm.Atom("Lt"))
        {
            RawTerm normalizedGoal = new RawTerm.Seq([Atom("app"),
                new RawTerm.Seq([Atom("app"), Atom("Le"), goalEndpoints.Value.Left]), goalEndpoints.Value.Right]);
            RawTerm normalizedProof = new RawTerm.Seq([Atom("change"), normalizedGoal, Atom("omega")]);
            return ElabProof(normalizedProof, expected, new List<string>(scope), new List<LocalFact>(facts));
        }
        if (RawTermsEqual(goalEndpoints.Value.Left, goalEndpoints.Value.Right))
        {
            RawTerm reflexive = new RawTerm.Seq([Atom("app"), Atom("leRefl"), goalEndpoints.Value.Left]);
            return ElabProof(reflexive, expected, new List<string>(scope), new List<LocalFact>(facts));
        }
        var edges = new List<(RawTerm From, RawTerm To, string? Proof, RawTerm? ProofTerm)>();
        var strictAddFacts = new List<(RawTerm From, RawTerm To, string Proof)>();
        var strictMulFacts = new List<(RawTerm From, RawTerm To, string Proof)>();
        var positiveMultipliers = new List<(RawTerm Multiplier, string Proof)>();
        bool hasMulLtMono = facts.Any(fact => fact.Depth == 0 && fact.Name == "mulLtMono");
        bool hasMulLtRightMono = facts.Any(fact => fact.Depth == 0 && fact.Name == "mulLtRightMono");
        bool hasLtAddLeftMono = facts.Any(fact => fact.Depth == 0 && fact.Name == "ltAddLeftMono");
        bool hasLtAddRightMono = facts.Any(fact => fact.Depth == 0 && fact.Name == "ltAddRightMono");
        bool hasLtAddRightCancel = facts.Any(fact => fact.Depth == 0 && fact.Name == "ltAddRightCancel");
        bool hasLtAddLeftCancel = facts.Any(fact => fact.Depth == 0 && fact.Name == "ltAddLeftCancel");
        bool hasMulLtCancel = facts.Any(fact => fact.Depth == 0 && fact.Name == "mulLtCancel");
        bool hasMulLtRightCancel = facts.Any(fact => fact.Depth == 0 && fact.Name == "mulLtRightCancel");
        bool hasMulLeCancel = facts.Any(fact => fact.Depth == 0 && fact.Name == "mulLeCancel");
        bool hasMulLeRightCancel = facts.Any(fact => fact.Depth == 0 && fact.Name == "mulLeRightCancel");
        bool hasLeAddRight = facts.Any(fact => fact.Depth == 0 && fact.Name == "leAddRight");
        bool hasLeOfEq = facts.Any(fact => fact.Depth == 0 && fact.Name == "leOfEq");
        foreach (LocalFact fact in facts.AsEnumerable().Reverse())
        {
            if (edges.Count >= 64) break;
            bool visible = fact.Depth == 0
                ? !scope.Contains(fact.Name)
                : fact.Depth <= scope.Count && scope[fact.Depth - 1] == fact.Name
                    && !scope.Skip(fact.Depth).Contains(fact.Name)
                    && (fact.RawType is null || !scope.Skip(fact.Depth).Any(name => RawContainsFreeAtom(fact.RawType, name)));
            if (!visible || fact.RawType is null) continue;
            if (hasLeOfEq)
            {
                var natEquality = RawNatEqualityArgs(fact.RawType);
                if (natEquality is not null)
                {
                    RawTerm App(RawTerm function, RawTerm argument) => new RawTerm.Seq([Atom("app"), function, argument]);
                    RawTerm forward = new[] { natEquality.Value.Left, natEquality.Value.Right, Atom(fact.Name) }
                        .Aggregate(Atom("leOfEq"), App);
                    RawTerm symmetry = new[] { Atom("Nat"), natEquality.Value.Left, natEquality.Value.Right, Atom(fact.Name) }
                        .Aggregate(Atom("eqSymm"), App);
                    RawTerm reverse = new[] { natEquality.Value.Right, natEquality.Value.Left, symmetry }
                        .Aggregate(Atom("leOfEq"), App);
                    edges.Add((natEquality.Value.Left, natEquality.Value.Right, null, forward));
                    edges.Add((natEquality.Value.Right, natEquality.Value.Left, null, reverse));
                }
            }
            var rawRelation = RawBinaryArgs(fact.RawType);
            if (rawRelation is not null && rawRelation.Value.Head is RawTerm.Atom("Lt"))
            {
                strictAddFacts.Add((rawRelation.Value.Left, rawRelation.Value.Right, fact.Name));
                strictMulFacts.Add((rawRelation.Value.Left, rawRelation.Value.Right, fact.Name));
            }
            else if (rawRelation is not null && rawRelation.Value.Head is RawTerm.Atom("Le"))
            {
                if (rawRelation.Value.Left is RawTerm.Atom("1"))
                    positiveMultipliers.Add((rawRelation.Value.Right, fact.Name));
            }
            var endpoints = OrderEndpoints(fact.RawType);
            if (endpoints is null) continue;
            RawTerm factLeft = endpoints.Value.Left, factRight = endpoints.Value.Right;
            edges.Add((factLeft, factRight, fact.Name, null));
        }
        int baseEdgeCount = edges.Count;
        var additiveCandidates = new List<RawTerm>();
        void AddSubterms(RawTerm term)
        {
            if (additiveCandidates.Count >= 130) return;
            if (!additiveCandidates.Any(node => RawTermsEqual(node, term))) additiveCandidates.Add(term);
            if (term is RawTerm.Seq(var items))
                foreach (RawTerm item in items) AddSubterms(item);
        }
        AddSubterms(goalEndpoints.Value.Left);
        AddSubterms(goalEndpoints.Value.Right);
        foreach (var edge in edges.Take(baseEdgeCount))
        {
            AddSubterms(edge.From);
            AddSubterms(edge.To);
        }
        var generatedNodes = new List<RawTerm>(additiveCandidates);
        // Revisit generated bounds so nested products can be canceled one
        // positive factor at a time. Each step removes one outer product.
        int cancellationIndex = 0;
        while (cancellationIndex < edges.Count && edges.Count < 1024)
        {
            var edge = edges[cancellationIndex++];
            var left = RawBinaryArgs(edge.From);
            var right = RawBinaryArgs(edge.To);
            if (left is null || right is null
                || left.Value.Head is not RawTerm.Atom("mul")
                || right.Value.Head is not RawTerm.Atom("mul")) continue;
            bool cancelLeft = RawTermsEqual(left.Value.Left, right.Value.Left) && hasMulLeCancel;
            bool cancelRight = !cancelLeft && RawTermsEqual(left.Value.Right, right.Value.Right) && hasMulLeRightCancel;
            if (!cancelLeft && !cancelRight) continue;
            RawTerm a = cancelLeft ? left.Value.Right : left.Value.Left;
            RawTerm b = cancelLeft ? right.Value.Right : right.Value.Left;
            RawTerm common = cancelLeft ? left.Value.Left : left.Value.Right;
            if (!additiveCandidates.Any(node => RawTermsEqual(node, a))
                || !additiveCandidates.Any(node => RawTermsEqual(node, b))
                || edges.Any(existing => RawTermsEqual(existing.From, a) && RawTermsEqual(existing.To, b))) continue;
            var positive = positiveMultipliers.FirstOrDefault(candidate => RawTermsEqual(candidate.Multiplier, common));
            string? generatedPositiveName = null;
            RawTerm positiveProof;
            if (positive.Proof is not null)
                positiveProof = Atom(positive.Proof);
            else if (NatValue(common) is ulong numericMultiplier && numericMultiplier is >= 1 and <= 10_000)
            {
                generatedPositiveName = "__omega_positive_numeric";
                while (scope.Contains(generatedPositiveName) || RawContainsAtom(expected, generatedPositiveName)
                    || facts.Any(fact => fact.Name == generatedPositiveName)) generatedPositiveName += "_";
                positiveProof = Atom(generatedPositiveName);
            }
            else continue;
            RawTerm? sourceProof = edge.ProofTerm ?? (edge.Proof is null ? null : Atom(edge.Proof));
            if (sourceProof is null) continue;
            string lemma = cancelLeft ? "mulLeCancel" : "mulLeRightCancel";
            RawTerm proof = new[] { a, b, common, positiveProof, sourceProof }
                .Aggregate(Atom(lemma), (function, argument) =>
                    new RawTerm.Seq([Atom("app"), function, argument]));
            if (generatedPositiveName is not null)
            {
                RawTerm positiveType = new RawTerm.Seq([Atom("app"),
                    new RawTerm.Seq([Atom("app"), Atom("Le"), Atom("1")]), common]);
                proof = new RawTerm.Seq([Atom("have"),
                    new RawTerm.Seq([Atom(generatedPositiveName), Atom(":"), positiveType]), Atom("norm_num"), proof]);
            }
            edges.Add((a, b, null, proof));
        }
        foreach (var strictFact in strictAddFacts)
        {
            if (edges.Count >= 1024) break;
            foreach (RawTerm common in additiveCandidates)
            {
                RawTerm Add(RawTerm left, RawTerm right) => new RawTerm.Seq([Atom("app"),
                    new RawTerm.Seq([Atom("app"), Atom("add"), left]), right]);
                foreach (bool left in new[] { false, true })
                {
                    if ((left && !hasLtAddLeftMono) || (!left && !hasLtAddRightMono)) continue;
                    string lemma = left ? "ltAddLeftMono" : "ltAddRightMono";
                    RawTerm derivedFrom = new RawTerm.Seq([Atom("succ"), left
                        ? Add(common, strictFact.From) : Add(strictFact.From, common)]);
                    RawTerm derivedTo = left ? Add(common, strictFact.To) : Add(strictFact.To, common);
                    if (!additiveCandidates.Any(node => RawTermsEqual(node, derivedFrom))
                        || !additiveCandidates.Any(node => RawTermsEqual(node, derivedTo))) continue;
                    RawTerm proof = new[] { strictFact.From, strictFact.To, common, Atom(strictFact.Proof) }
                        .Aggregate(Atom(lemma), (function, argument) =>
                            new RawTerm.Seq([Atom("app"), function, argument]));
                    edges.Add((derivedFrom, derivedTo, null, proof));
                }
            }
        }
        foreach (var strictFact in strictAddFacts)
        {
            var left = RawBinaryArgs(strictFact.From);
            var right = RawBinaryArgs(strictFact.To);
            if (left is null || right is null
                || left.Value.Head is not RawTerm.Atom("add")
                || right.Value.Head is not RawTerm.Atom("add")) continue;
            bool cancelRight = RawTermsEqual(left.Value.Right, right.Value.Right) && hasLtAddRightCancel;
            bool cancelLeft = !cancelRight && RawTermsEqual(left.Value.Left, right.Value.Left) && hasLtAddLeftCancel;
            if (!cancelRight && !cancelLeft) continue;
            RawTerm a = cancelLeft ? left.Value.Right : left.Value.Left;
            RawTerm b = cancelLeft ? right.Value.Right : right.Value.Left;
            RawTerm common = cancelLeft ? left.Value.Left : left.Value.Right;
            if (!additiveCandidates.Any(node => RawTermsEqual(node, a))
                || !additiveCandidates.Any(node => RawTermsEqual(node, b))) continue;
            string lemma = cancelLeft ? "ltAddLeftCancel" : "ltAddRightCancel";
            RawTerm proof = new[] { a, b, common, Atom(strictFact.Proof) }
                .Aggregate(Atom(lemma), (function, argument) =>
                    new RawTerm.Seq([Atom("app"), function, argument]));
            RawTerm derivedFrom = new RawTerm.Seq([Atom("succ"), a]);
            edges.Add((derivedFrom, b, null, proof));
        }
        // Cancellation yields a new strict bound; revisit it to cancel nested
        // common factors one layer at a time.
        var pendingStrictCancellations = strictMulFacts
            .Select(fact => (fact.From, fact.To, Proof: Atom(fact.Proof))).ToList();
        int strictCancelIndex = 0;
        while (strictCancelIndex < pendingStrictCancellations.Count && edges.Count < 1024)
        {
            var strictFact = pendingStrictCancellations[strictCancelIndex++];
            var left = RawBinaryArgs(strictFact.From);
            var right = RawBinaryArgs(strictFact.To);
            if (left is null || right is null
                || left.Value.Head is not RawTerm.Atom("mul")
                || right.Value.Head is not RawTerm.Atom("mul")) continue;
            bool cancelLeft = RawTermsEqual(left.Value.Left, right.Value.Left) && hasMulLtCancel;
            bool cancelRight = !cancelLeft && RawTermsEqual(left.Value.Right, right.Value.Right) && hasMulLtRightCancel;
            if (!cancelLeft && !cancelRight) continue;
            RawTerm a = cancelLeft ? left.Value.Right : left.Value.Left;
            RawTerm b = cancelLeft ? right.Value.Right : right.Value.Left;
            RawTerm common = cancelLeft ? left.Value.Left : left.Value.Right;
            if (!additiveCandidates.Any(node => RawTermsEqual(node, a))
                || !additiveCandidates.Any(node => RawTermsEqual(node, b))
                || pendingStrictCancellations.Any(existing => RawTermsEqual(existing.From, a) && RawTermsEqual(existing.To, b))) continue;
            string lemma = cancelLeft ? "mulLtCancel" : "mulLtRightCancel";
            RawTerm proof = new[] { a, b, common, strictFact.Proof }
                .Aggregate(Atom(lemma), (function, argument) =>
                    new RawTerm.Seq([Atom("app"), function, argument]));
            RawTerm derivedFrom = new RawTerm.Seq([Atom("succ"), a]);
            edges.Add((derivedFrom, b, null, proof));
            pendingStrictCancellations.Add((a, b, proof));
        }
        if (hasMulLtMono || hasMulLtRightMono)
        foreach (var strictFact in strictMulFacts)
        foreach (var positive in positiveMultipliers)
        foreach (bool rightMultiplier in new[] { false, true })
        foreach (bool applicationSyntax in new[] { false, true })
        {
            if ((rightMultiplier && !hasMulLtRightMono) || (!rightMultiplier && !hasMulLtMono)) continue;
            string lemma = rightMultiplier ? "mulLtRightMono" : "mulLtMono";
            RawTerm Multiply(RawTerm left, RawTerm right) => applicationSyntax
                ? new RawTerm.Seq([Atom("app"), new RawTerm.Seq([Atom("app"), Atom("mul"), left]), right])
                : new RawTerm.Seq([Atom("mul"), left, right]);
            RawTerm derivedFrom = new RawTerm.Seq([Atom("succ"), rightMultiplier
                ? Multiply(strictFact.From, positive.Multiplier) : Multiply(positive.Multiplier, strictFact.From)]);
            RawTerm derivedTo = rightMultiplier
                ? Multiply(strictFact.To, positive.Multiplier) : Multiply(positive.Multiplier, strictFact.To);
            int needed = (generatedNodes.Any(node => RawTermsEqual(node, derivedFrom)) ? 0 : 1)
                + (generatedNodes.Any(node => RawTermsEqual(node, derivedTo)) ? 0 : 1);
            if (generatedNodes.Count + needed > 130) continue;
            if (!generatedNodes.Any(node => RawTermsEqual(node, derivedFrom))) generatedNodes.Add(derivedFrom);
            if (!generatedNodes.Any(node => RawTermsEqual(node, derivedTo))) generatedNodes.Add(derivedTo);
            RawTerm proof = new[] { strictFact.From, strictFact.To, positive.Multiplier,
                    Atom(positive.Proof), Atom(strictFact.Proof) }
                .Aggregate(Atom(lemma), (function, argument) =>
                    new RawTerm.Seq([Atom("app"), function, argument]));
            edges.Add((derivedFrom, derivedTo, null, proof));
        }
        while (true)
        {
            int sourceCount = edges.Count;
            foreach (string op in new[] { "add", "mul" })
            {
                string lemma = op == "add" ? "leAddMono" : "leMulMono";
                for (int firstIndex = 0; firstIndex < sourceCount; firstIndex++)
                {
                    if (edges.Count >= 1024) break;
                    var first = edges[firstIndex];
                    RawTerm? firstProof = first.ProofTerm ?? (first.Proof is string firstName ? Atom(firstName) : null);
                    if (firstProof is null) continue;
                    for (int secondIndex = 0; secondIndex < sourceCount; secondIndex++)
                    {
                        if (edges.Count >= 1024) break;
                        var second = edges[secondIndex];
                        RawTerm? secondProof = second.ProofTerm ?? (second.Proof is string secondName ? Atom(secondName) : null);
                        if (secondProof is null) continue;
                        foreach (bool applicationSyntax in new[] { false, true })
                        {
                            RawTerm Binary(RawTerm left, RawTerm right) => applicationSyntax
                                ? new RawTerm.Seq([Atom("app"), new RawTerm.Seq([Atom("app"), Atom(op), left]), right])
                                : new RawTerm.Seq([Atom(op), left, right]);
                            RawTerm derivedLeft = Binary(first.From, second.From);
                            RawTerm derivedRight = Binary(first.To, second.To);
                            if (!additiveCandidates.Any(node => RawTermsEqual(node, derivedLeft))
                                || !additiveCandidates.Any(node => RawTermsEqual(node, derivedRight))
                                || edges.Any(edge => RawTermsEqual(edge.From, derivedLeft) && RawTermsEqual(edge.To, derivedRight))) continue;
                            RawTerm proof = new[] { first.From, first.To, second.From, second.To, firstProof, secondProof }
                                .Aggregate(Atom(lemma), (function, argument) =>
                                    new RawTerm.Seq([Atom("app"), function, argument]));
                            edges.Add((derivedLeft, derivedRight, null, proof));
                        }
                    }
                }
            }
            if (edges.Count == sourceCount || edges.Count >= 1024) break;
        }
        foreach (string op in new[] { "add", "mul" })
        {
            string lemma = op == "add" ? "leAddMono" : "leMulMono";
            var numericCandidates = additiveCandidates
                .Select(term => (Term: term, Value: NatValue(term)))
                .Where(item => item.Value is not null)
                .Select(item => (item.Term, Value: item.Value!.Value)).ToList();
            for (int edgeIndex = 0; edgeIndex < baseEdgeCount; edgeIndex++)
            {
                if (edges.Count >= 1024) break;
                var edge = edges[edgeIndex];
                if (edge.Proof is not string proofName) continue;
                foreach (var numericLeft in numericCandidates)
                {
                    foreach (var numericRight in numericCandidates)
                    {
                        if (edges.Count >= 1024) break;
                        if (numericLeft.Value > numericRight.Value) continue;
                        string gapName = "__omega_component_gap";
                        while (scope.Contains(gapName) || RawContainsAtom(expected, gapName) || facts.Any(f => f.Name == gapName)) gapName += "_";
                        RawTerm gapProof = Atom(gapName);
                        RawTerm gapType = new RawTerm.Seq([Atom("app"),
                            new RawTerm.Seq([Atom("app"), Atom("Le"), numericLeft.Term]), numericRight.Term]);
                        var candidates = new[]
                        {
                            (LeftFirst: edge.From, LeftSecond: numericLeft.Term, RightFirst: edge.To, RightSecond: numericRight.Term,
                                ProofArguments: new[] { edge.From, edge.To, numericLeft.Term, numericRight.Term, Atom(proofName), gapProof }),
                            (LeftFirst: numericLeft.Term, LeftSecond: edge.From, RightFirst: numericRight.Term, RightSecond: edge.To,
                                ProofArguments: new[] { numericLeft.Term, numericRight.Term, edge.From, edge.To, gapProof, Atom(proofName) })
                        };
                        foreach (var candidate in candidates)
                        {
                            RawTerm derivedLeft = new RawTerm.Seq([Atom("app"),
                                new RawTerm.Seq([Atom("app"), Atom(op), candidate.LeftFirst]), candidate.LeftSecond]);
                            RawTerm derivedRight = new RawTerm.Seq([Atom("app"),
                                new RawTerm.Seq([Atom("app"), Atom(op), candidate.RightFirst]), candidate.RightSecond]);
                            if (!additiveCandidates.Any(node => RawTermsEqual(node, derivedLeft))
                                || !additiveCandidates.Any(node => RawTermsEqual(node, derivedRight))) continue;
                            RawTerm proof = candidate.ProofArguments.Aggregate(Atom(lemma), (function, argument) =>
                                new RawTerm.Seq([Atom("app"), function, argument]));
                            RawTerm binder = new RawTerm.Seq([Atom(gapName), Atom(":"), gapType]);
                            proof = new RawTerm.Seq([Atom("have"), binder, Atom("norm_num"), proof]);
                            edges.Add((derivedLeft, derivedRight, null, proof));
                            if (edges.Count >= 1024) break;
                        }
                    }
                }
            }
        }
        while (true)
        {
            int sourceCount = edges.Count;
            for (int edgeIndex = 0; edgeIndex < sourceCount; edgeIndex++)
            {
                if (edges.Count >= 1024) break;
                var edge = edges[edgeIndex];
                RawTerm? baseProof = edge.ProofTerm ?? (edge.Proof is string proofName ? Atom(proofName) : null);
                if (baseProof is null) continue;
                var from = RawBinaryArgs(edge.From);
                var to = RawBinaryArgs(edge.To);
                if (from is null || to is null
                    || from.Value.Head is not RawTerm.Atom("add")
                    || to.Value.Head is not RawTerm.Atom("add")) continue;
                if (RawTermsEqual(from.Value.Right, to.Value.Right)
                    && additiveCandidates.Any(node => RawTermsEqual(node, from.Value.Left))
                    && additiveCandidates.Any(node => RawTermsEqual(node, to.Value.Left))
                    && !edges.Any(existing => RawTermsEqual(existing.From, from.Value.Left) && RawTermsEqual(existing.To, to.Value.Left)))
                {
                    RawTerm proof = new[] { from.Value.Left, to.Value.Left, from.Value.Right, baseProof }
                        .Aggregate(Atom("leAddRightCancel"), (function, argument) =>
                            new RawTerm.Seq([Atom("app"), function, argument]));
                    edges.Add((from.Value.Left, to.Value.Left, null, proof));
                }
                if (RawTermsEqual(from.Value.Left, to.Value.Left)
                    && additiveCandidates.Any(node => RawTermsEqual(node, from.Value.Right))
                    && additiveCandidates.Any(node => RawTermsEqual(node, to.Value.Right))
                    && !edges.Any(existing => RawTermsEqual(existing.From, from.Value.Right) && RawTermsEqual(existing.To, to.Value.Right)))
                {
                    RawTerm proof = new[] { from.Value.Right, to.Value.Right, from.Value.Left, baseProof }
                        .Aggregate(Atom("leAddLeftCancel"), (function, argument) =>
                            new RawTerm.Seq([Atom("app"), function, argument]));
                    edges.Add((from.Value.Right, to.Value.Right, null, proof));
                }
            }
            if (edges.Count == sourceCount || edges.Count >= 1024) break;
        }
        int successorSourceCount = edges.Count;
        for (int edgeIndex = 0; edgeIndex < successorSourceCount; edgeIndex++)
        {
            if (edges.Count >= 1024) break;
            var edge = edges[edgeIndex];
            if (edge.Proof is not string proofName) continue;
            RawTerm probeFrom = edge.From, probeTo = edge.To;
            int successorDepth = 0;
            for (int layer = 1; layer <= 8; layer++)
            {
                probeFrom = new RawTerm.Seq([Atom("succ"), probeFrom]);
                probeTo = new RawTerm.Seq([Atom("succ"), probeTo]);
                if (additiveCandidates.Any(node => RawTermsEqual(node, probeFrom))
                    || additiveCandidates.Any(node => RawTermsEqual(node, probeTo))) successorDepth = layer;
            }
            RawTerm previousFrom = edge.From, previousTo = edge.To, previousProof = Atom(proofName);
            for (int depth = 0; depth < successorDepth; depth++)
            {
                RawTerm liftedFrom = new RawTerm.Seq([Atom("succ"), previousFrom]);
                RawTerm liftedTo = new RawTerm.Seq([Atom("succ"), previousTo]);
                int needed = (generatedNodes.Any(node => RawTermsEqual(node, liftedFrom)) ? 0 : 1)
                    + (generatedNodes.Any(node => RawTermsEqual(node, liftedTo)) ? 0 : 1);
                if (generatedNodes.Count + needed > 130) break;
                RawTerm proof = new[] { previousFrom, previousTo, previousProof }
                    .Aggregate(Atom("leSucc"), (function, argument) =>
                        new RawTerm.Seq([Atom("app"), function, argument]));
                edges.Add((liftedFrom, liftedTo, null, proof));
                if (!generatedNodes.Any(node => RawTermsEqual(node, liftedFrom))) generatedNodes.Add(liftedFrom);
                if (!generatedNodes.Any(node => RawTermsEqual(node, liftedTo))) generatedNodes.Add(liftedTo);
                previousFrom = liftedFrom;
                previousTo = liftedTo;
                previousProof = proof;
            }
        }
        RawTerm? Predecessor(RawTerm term) => term is RawTerm.Seq(var items)
            && items.Length == 2 && items[0] is RawTerm.Atom("succ") ? items[1] : null;
        int predecessorSourceCount = edges.Count;
        for (int edgeIndex = 0; edgeIndex < predecessorSourceCount; edgeIndex++)
        {
            if (edges.Count >= 1024) break;
            var edge = edges[edgeIndex];
            if (edge.Proof is not string proofName) continue;
            RawTerm probeFrom = edge.From, probeTo = edge.To;
            int predecessorDepth = 0;
            for (int layer = 1; layer <= 8; layer++)
            {
                RawTerm? nextFrom = Predecessor(probeFrom), nextTo = Predecessor(probeTo);
                if (nextFrom is null || nextTo is null) break;
                probeFrom = nextFrom;
                probeTo = nextTo;
                if (additiveCandidates.Any(node => RawTermsEqual(node, probeFrom))
                    && additiveCandidates.Any(node => RawTermsEqual(node, probeTo))) predecessorDepth = layer;
            }
            RawTerm previousFrom = edge.From, previousTo = edge.To, previousProof = Atom(proofName);
            for (int depth = 0; depth < predecessorDepth; depth++)
            {
                RawTerm? predFrom = Predecessor(previousFrom), predTo = Predecessor(previousTo);
                if (predFrom is null || predTo is null) break;
                int needed = (generatedNodes.Any(node => RawTermsEqual(node, predFrom)) ? 0 : 1)
                    + (generatedNodes.Any(node => RawTermsEqual(node, predTo)) ? 0 : 1);
                if (generatedNodes.Count + needed > 130) break;
                RawTerm proof = new[] { predFrom, predTo, previousProof }
                    .Aggregate(Atom("lePred"), (function, argument) =>
                        new RawTerm.Seq([Atom("app"), function, argument]));
                edges.Add((predFrom, predTo, null, proof));
                if (!generatedNodes.Any(node => RawTermsEqual(node, predFrom))) generatedNodes.Add(predFrom);
                if (!generatedNodes.Any(node => RawTermsEqual(node, predTo))) generatedNodes.Add(predTo);
                previousFrom = predFrom;
                previousTo = predTo;
                previousProof = proof;
            }
        }
        // Successor cancellation can expose a common summand that the earlier
        // additive-cancellation pass could not see. Close that interaction too.
        while (true)
        {
            int sourceCount = edges.Count;
            for (int edgeIndex = 0; edgeIndex < sourceCount; edgeIndex++)
            {
                if (edges.Count >= 1024) break;
                var edge = edges[edgeIndex];
                RawTerm? baseProof = edge.ProofTerm ?? (edge.Proof is string proofName ? Atom(proofName) : null);
                if (baseProof is null) continue;
                var from = RawBinaryArgs(edge.From);
                var to = RawBinaryArgs(edge.To);
                if (from is null || to is null
                    || from.Value.Head is not RawTerm.Atom("add")
                    || to.Value.Head is not RawTerm.Atom("add")) continue;
                if (RawTermsEqual(from.Value.Right, to.Value.Right)
                    && additiveCandidates.Any(node => RawTermsEqual(node, from.Value.Left))
                    && additiveCandidates.Any(node => RawTermsEqual(node, to.Value.Left))
                    && !edges.Any(existing => RawTermsEqual(existing.From, from.Value.Left) && RawTermsEqual(existing.To, to.Value.Left)))
                {
                    RawTerm proof = new[] { from.Value.Left, to.Value.Left, from.Value.Right, baseProof }
                        .Aggregate(Atom("leAddRightCancel"), (function, argument) =>
                            new RawTerm.Seq([Atom("app"), function, argument]));
                    edges.Add((from.Value.Left, to.Value.Left, null, proof));
                }
                if (RawTermsEqual(from.Value.Left, to.Value.Left)
                    && additiveCandidates.Any(node => RawTermsEqual(node, from.Value.Right))
                    && additiveCandidates.Any(node => RawTermsEqual(node, to.Value.Right))
                    && !edges.Any(existing => RawTermsEqual(existing.From, from.Value.Right) && RawTermsEqual(existing.To, to.Value.Right)))
                {
                    RawTerm proof = new[] { from.Value.Right, to.Value.Right, from.Value.Left, baseProof }
                        .Aggregate(Atom("leAddLeftCancel"), (function, argument) =>
                            new RawTerm.Seq([Atom("app"), function, argument]));
                    edges.Add((from.Value.Right, to.Value.Right, null, proof));
                }
            }
            if (edges.Count == sourceCount || edges.Count >= 1024) break;
        }
        List<RawTerm> zeroCandidates = additiveCandidates.Where(node => NatValue(node) == 0).ToList();
        if (zeroCandidates.Count == 0) zeroCandidates.Add(Atom("zero"));
        if (additiveCandidates.Count + (additiveCandidates.Any(node => RawTermsEqual(node, zeroCandidates[0])) ? 0 : 1) <= 130)
        {
            foreach (RawTerm from in zeroCandidates)
            foreach (RawTerm to in additiveCandidates)
            {
                if (edges.Count >= 1024) break;
                RawTerm proof = new RawTerm.Seq([Atom("app"), Atom("zeroLe"), to]);
                edges.Add((from, to, null, proof));
            }
        }
        int monotonicityStart = edges.Count;
        while (true)
        {
            int sourceCount = edges.Count;
            for (int edgeIndex = 0; edgeIndex < sourceCount; edgeIndex++)
            {
                if (edges.Count >= 1024) break;
                var edge = edges[edgeIndex];
                RawTerm? factProof = edge.ProofTerm ?? (edge.Proof is string factName ? Atom(factName) : null);
                if (factProof is null) continue;
                foreach (RawTerm candidate in additiveCandidates)
                {
                    if (edges.Count >= 1024) break;
                    var addition = RawBinaryArgs(candidate);
                    if (addition is null || addition.Value.Head is not RawTerm.Atom(var op)) continue;
                    string lemma;
                    RawTerm varyingArgument, derivedLeftArgument, derivedRightArgument;
                    if (op == "add" && RawTermsEqual(addition.Value.Left, edge.From))
                    {
                        lemma = "leAddLeftMono";
                        varyingArgument = addition.Value.Right;
                        derivedLeftArgument = edge.To;
                        derivedRightArgument = addition.Value.Right;
                    }
                    else if (op == "mul" && RawTermsEqual(addition.Value.Left, edge.From))
                    {
                        lemma = "leMulRightMono";
                        varyingArgument = addition.Value.Right;
                        derivedLeftArgument = edge.To;
                        derivedRightArgument = addition.Value.Right;
                    }
                    else if (op == "mul" && RawTermsEqual(addition.Value.Right, edge.From))
                    {
                        lemma = "leMulLeftMono";
                        varyingArgument = addition.Value.Left;
                        derivedLeftArgument = addition.Value.Left;
                        derivedRightArgument = edge.To;
                    }
                    else continue;
                    bool applicationSyntax = candidate is RawTerm.Seq(var syntax) && syntax.Length > 0 && syntax[0] is RawTerm.Atom("app");
                    RawTerm derivedRight = applicationSyntax
                        ? new RawTerm.Seq([Atom("app"), new RawTerm.Seq([Atom("app"), Atom(op), derivedLeftArgument]), derivedRightArgument])
                        : new RawTerm.Seq([Atom(op), derivedLeftArgument, derivedRightArgument]);
                    if (edges.Any(existing => RawTermsEqual(existing.From, candidate) && RawTermsEqual(existing.To, derivedRight))) continue;
                    if (!generatedNodes.Any(node => RawTermsEqual(node, derivedRight)) && generatedNodes.Count >= 130) continue;
                    if (!generatedNodes.Any(node => RawTermsEqual(node, derivedRight))) generatedNodes.Add(derivedRight);
                    RawTerm proof = new[] { edge.From, edge.To, varyingArgument, factProof }
                        .Aggregate(Atom(lemma), (function, argument) =>
                            new RawTerm.Seq([Atom("app"), function, argument]));
                    edges.Add((candidate, derivedRight, null, proof));
                }
            }
            if (edges.Count == sourceCount || edges.Count >= 1024) break;
        }
        int monotonicityEnd = edges.Count;
        for (int edgeIndex = monotonicityStart; edgeIndex < monotonicityEnd; edgeIndex++)
        {
            if (edges.Count >= 1024) break;
            var edge = edges[edgeIndex];
            if (edge.ProofTerm is not RawTerm baseProof) continue;
            RawTerm probeFrom = edge.From, probeTo = edge.To;
            int depth = 0;
            for (int layer = 1; layer <= 8; layer++)
            {
                probeFrom = new RawTerm.Seq([Atom("succ"), probeFrom]);
                probeTo = new RawTerm.Seq([Atom("succ"), probeTo]);
                if (additiveCandidates.Any(node => RawTermsEqual(node, probeFrom))
                    || additiveCandidates.Any(node => RawTermsEqual(node, probeTo))) depth = layer;
            }
            RawTerm previousFrom = edge.From, previousTo = edge.To, proof = baseProof;
            for (int layer = 0; layer < depth; layer++)
            {
                RawTerm liftedFrom = new RawTerm.Seq([Atom("succ"), previousFrom]);
                RawTerm liftedTo = new RawTerm.Seq([Atom("succ"), previousTo]);
                int needed = (generatedNodes.Any(node => RawTermsEqual(node, liftedFrom)) ? 0 : 1)
                    + (generatedNodes.Any(node => RawTermsEqual(node, liftedTo)) ? 0 : 1);
                if (generatedNodes.Count + needed > 130) break;
                proof = new[] { previousFrom, previousTo, proof }
                    .Aggregate(Atom("leSucc"), (function, argument) =>
                        new RawTerm.Seq([Atom("app"), function, argument]));
                edges.Add((liftedFrom, liftedTo, null, proof));
                if (!generatedNodes.Any(node => RawTermsEqual(node, liftedFrom))) generatedNodes.Add(liftedFrom);
                if (!generatedNodes.Any(node => RawTermsEqual(node, liftedTo))) generatedNodes.Add(liftedTo);
                previousFrom = liftedFrom;
                previousTo = liftedTo;
            }
        }
        foreach (RawTerm from in additiveCandidates)
        foreach (RawTerm to in additiveCandidates)
        {
            var addition = RawBinaryArgs(to);
            if (addition is null || addition.Value.Head is not RawTerm.Atom("add")
                || edges.Count >= 1024) continue;
            RawTerm proof;
            if (RawTermsEqual(addition.Value.Left, from))
                proof = new RawTerm.Seq([Atom("app"),
                    new RawTerm.Seq([Atom("app"), Atom("leAddRight"), from]), addition.Value.Right]);
            else if (RawTermsEqual(addition.Value.Right, from))
                proof = new RawTerm.Seq([Atom("app"),
                    new RawTerm.Seq([Atom("app"), Atom("leAddComm"), from]), addition.Value.Left]);
            else continue;
            edges.Add((from, to, null, proof));
        }
        if (hasLeAddRight)
        {
            RawTerm[] bridgeSources = edges.Select(edge => edge.From)
                .Where(from => from is RawTerm.Seq(var items) && items.Length == 2 && items[0] is RawTerm.Atom("succ"))
                .Select(from => ((RawTerm.Seq)from).Items[1]).Distinct().ToArray();
            foreach (RawTerm source in bridgeSources)
            {
                if (edges.Count >= 1024) break;
                RawTerm target = new RawTerm.Seq([Atom("succ"), source]);
                int needed = (generatedNodes.Any(node => RawTermsEqual(node, source)) ? 0 : 1)
                    + (generatedNodes.Any(node => RawTermsEqual(node, target)) ? 0 : 1);
                if (generatedNodes.Count + needed > 130) continue;
                if (!generatedNodes.Any(node => RawTermsEqual(node, source))) generatedNodes.Add(source);
                if (!generatedNodes.Any(node => RawTermsEqual(node, target))) generatedNodes.Add(target);
                RawTerm proof = new RawTerm.Seq([Atom("app"), new RawTerm.Seq([Atom("app"), Atom("leAddRight"), source]), Atom("1")]);
                edges.Add((source, target, null, proof));
            }
        }
        var nodes = new List<RawTerm> { goalEndpoints.Value.Left, goalEndpoints.Value.Right };
        foreach (var edge in edges)
        {
            if (!nodes.Any(node => RawTermsEqual(node, edge.From))) nodes.Add(edge.From);
            if (!nodes.Any(node => RawTermsEqual(node, edge.To))) nodes.Add(edge.To);
        }
        if (nodes.Count <= 130)
        {
            ulong?[] constants = nodes.Select(NatValue).ToArray();
            for (int i = 0; i < nodes.Count && edges.Count < 4096; i++)
                for (int j = 0; j < nodes.Count && edges.Count < 4096; j++)
                    if (constants[i] is ulong left && constants[j] is ulong right && left <= right)
                        edges.Add((nodes[i], nodes[j], null, null));
        }
        int start = nodes.FindIndex(node => RawTermsEqual(node, goalEndpoints.Value.Left));
        int finish = nodes.FindIndex(node => RawTermsEqual(node, goalEndpoints.Value.Right));
        var visited = new bool[nodes.Count];
        int?[] previousNode = new int?[nodes.Count];
        int?[] previousEdge = new int?[nodes.Count];
        var queue = new List<int> { start };
        visited[start] = true;
        for (int cursor = 0; cursor < queue.Count && !visited[finish]; cursor++)
        {
            int current = queue[cursor];
            for (int edgeIndex = 0; edgeIndex < edges.Count; edgeIndex++)
            {
                if (!RawTermsEqual(edges[edgeIndex].From, nodes[current])) continue;
                int next = nodes.FindIndex(node => RawTermsEqual(node, edges[edgeIndex].To));
                if (next < 0 || visited[next]) continue;
                visited[next] = true;
                previousNode[next] = current;
                previousEdge[next] = edgeIndex;
                queue.Add(next);
            }
        }
        if (visited[finish] && finish != start)
        {
            var path = new List<int>();
            int current = finish;
            while (current != start && previousNode[current] is int prior && previousEdge[current] is int edgeIndex)
            {
                path.Add(edgeIndex);
                current = prior;
            }
            path.Reverse();
            if (path.Count > 0)
            {
                var localNames = new string?[path.Count];
                var edgeProofs = new RawTerm[path.Count];
                for (int pathIndex = 0; pathIndex < path.Count; pathIndex++)
                {
                    var edge = edges[path[pathIndex]];
                    if (edge.Proof is string factName) edgeProofs[pathIndex] = Atom(factName);
                    else if (edge.ProofTerm is RawTerm proofTerm) edgeProofs[pathIndex] = proofTerm;
                    else
                    {
                        string local = $"__omega_gap_{pathIndex}";
                        while (scope.Contains(local) || RawContainsAtom(expected, local) || facts.Any(f => f.Name == local)) local += "_";
                        localNames[pathIndex] = local;
                        edgeProofs[pathIndex] = Atom(local);
                    }
                }
                RawTerm proof = edgeProofs[^1];
                for (int pathIndex = path.Count - 2; pathIndex >= 0; pathIndex--)
                {
                    var edge = edges[path[pathIndex]];
                    RawTerm[] arguments = [edge.From, edge.To, goal.Value.Right, edgeProofs[pathIndex], proof];
                    proof = arguments.Aggregate<RawTerm, RawTerm>(Atom("leTrans"),
                        (function, argument) => new RawTerm.Seq([Atom("app"), function, argument]));
                }
                for (int pathIndex = path.Count - 1; pathIndex >= 0; pathIndex--)
                {
                    if (localNames[pathIndex] is not string local) continue;
                    var edge = edges[path[pathIndex]];
                    RawTerm gapType = new RawTerm.Seq([Atom("app"),
                        new RawTerm.Seq([Atom("app"), Atom("Le"), edge.From]), edge.To]);
                    proof = new RawTerm.Seq([Atom("have"),
                        new RawTerm.Seq([Atom(local), Atom(":"), gapType]), Atom("norm_num"), proof]);
                }
                try { return ElabProof(proof, expected, new List<string>(scope), new List<LocalFact>(facts)); }
                catch (KernelException) { }
            }
        }
        foreach (LocalFact fact in facts.AsEnumerable().Reverse().Take(64))
        {
            if (fact.RawType is null) continue;
            var premise = OrderEndpoints(fact.RawType);
            if (premise is null) continue;
            RawTerm factLeft = premise.Value.Left, factRight = premise.Value.Right;
            var (_, goalLeft, goalRight) = goal.Value;
            var candidates = new List<(RawTerm Midpoint, RawTerm GapLeft, RawTerm GapRight, bool FactFirst)>();
            if (RawTermsEqual(factLeft, goalEndpoints.Value.Left)) candidates.Add((factRight, factRight, goalEndpoints.Value.Right, true));
            if (RawTermsEqual(factRight, goalEndpoints.Value.Right)) candidates.Add((factLeft, goalEndpoints.Value.Left, factLeft, false));
            foreach (var candidate in candidates)
            {
                ulong? leftValue = NatValue(candidate.GapLeft), rightValue = NatValue(candidate.GapRight);
                if (leftValue is null || rightValue is null || leftValue.Value > rightValue.Value) continue;
                string gapName = FreshAnonymousName(expected, scope);
                RawTerm gapType = new RawTerm.Seq([Atom("app"),
                    new RawTerm.Seq([Atom("app"), Atom("Le"), candidate.GapLeft]), candidate.GapRight]);
                RawTerm gapLocal = Atom(gapName);
                RawTerm firstProof = candidate.FactFirst ? Atom(fact.Name) : gapLocal;
                RawTerm secondProof = candidate.FactFirst ? gapLocal : Atom(fact.Name);
                RawTerm body = new RawTerm.Seq([Atom("apply"), Atom("leTrans"),
                    goalLeft, candidate.Midpoint, goalRight, firstProof, secondProof]);
                RawTerm proof = new RawTerm.Seq([Atom("have"),
                    new RawTerm.Seq([Atom(gapName), Atom(":"), gapType]), Atom("norm_num"), body]);
                try { return ElabProof(proof, expected, new List<string>(scope), new List<LocalFact>(facts)); }
                catch (KernelException) { }
            }
        }
        throw new KernelException("omega could not compose a visible Nat order fact with a closed numeric gap");
    }

    /// <summary>Build bounded Nat certificates from closed literals; the kernel checks every result.</summary>
    private static Term? ElabNormNumProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        bool invoked = raw is RawTerm.Atom("norm_num")
            || raw is RawTerm.Seq(var call) && call.Length > 0 && call[0] is RawTerm.Atom("norm_num");
        if (!invoked) return null;
        if (raw is RawTerm.Seq(var callItems) && callItems.Length != 1)
            throw new KernelException("usage: (norm_num)");
        RawTerm normalizedExpected = expected is RawTerm.Seq(var not) && not.Length == 2 && not[0] is RawTerm.Atom("Prop.Not")
            ? new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom("_not"), new RawTerm.Atom(":"), not[1]]), new RawTerm.Atom("Empty")])
            : expected;
        if (expected is RawTerm.Seq(var conjunction) && conjunction.Length == 3 && conjunction[0] is RawTerm.Atom("Prop.And"))
            return ElabProof(new RawTerm.Seq([new RawTerm.Atom("split"), new RawTerm.Atom("norm_num"), new RawTerm.Atom("norm_num")]), expected, scope, facts);
        if (expected is RawTerm.Seq(var existential) && existential.Length == 3
            && existential[0] is RawTerm.Atom("Prop.Exists")
            && existential[1] is RawTerm.Seq(var existsBinder) && existsBinder.Length == 3
            && existsBinder[1] is RawTerm.Atom(":") && existsBinder[2] is RawTerm.Atom("Nat"))
        {
            var candidates = new List<RawTerm>();
            if (existsBinder[0] is RawTerm.Atom(var binderName)
                && existential[2] is RawTerm.Seq(var existsBody) && existsBody.Length == 4
                && existsBody[0] is RawTerm.Atom("Eq") && existsBody[1] is RawTerm.Atom("Nat"))
            {
                if (existsBody[2] is RawTerm.Atom(var leftName) && leftName == binderName
                    && NatValue(existsBody[3]) is not null)
                    candidates.Add(existsBody[3]);
                if (existsBody[3] is RawTerm.Atom(var rightName) && rightName == binderName
                    && NatValue(existsBody[2]) is not null)
                    candidates.Add(existsBody[2]);
            }
            candidates.AddRange(Enumerable.Range(0, 33).Select(value => NatRaw((ulong)value)));
            foreach (RawTerm witnessCandidate in candidates)
            {
                RawTerm existentialProof = new RawTerm.Seq([new RawTerm.Atom("exists"), witnessCandidate, new RawTerm.Atom("norm_num")]);
                try { return ElabProof(existentialProof, expected, new List<string>(scope), new List<LocalFact>(facts)); }
                catch (KernelException) { }
            }
            throw new KernelException("norm_num found no Nat witness from 0 through 32");
        }
        if (expected is RawTerm.Seq(var disjunction) && disjunction.Length == 3 && disjunction[0] is RawTerm.Atom("Prop.Or"))
        {
            foreach (string side in new[] { "left", "right" })
            {
                try { return ElabProof(new RawTerm.Seq([new RawTerm.Atom(side), new RawTerm.Atom("norm_num")]),
                    expected, new List<string>(scope), new List<LocalFact>(facts)); }
                catch (KernelException) { }
            }
            throw new KernelException("norm_num could not prove either disjunct");
        }
        if (expected is RawTerm.Seq(var implication) && implication.Length == 3 && implication[0] is RawTerm.Atom("Prop.Imp"))
        {
            string name = FreshAnonymousName(expected, scope);
            RawTerm piGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(name), new RawTerm.Atom(":"), implication[1]]), implication[2]]);
            RawTerm piProof = new RawTerm.Seq([new RawTerm.Atom("intro"), new RawTerm.Atom("norm_num")]);
            return ElabProof(piProof, piGoal, new List<string>(scope), new List<LocalFact>(facts));
        }
        if (expected is RawTerm.Seq(var iff) && iff.Length == 3 && iff[0] is RawTerm.Atom("Prop.Iff"))
        {
            RawTerm Implication(RawTerm left, RawTerm right) => new RawTerm.Seq([new RawTerm.Atom("Prop.Imp"), left, right]);
            RawTerm iffConjunction = new RawTerm.Seq([new RawTerm.Atom("Prop.And"),
                Implication(iff[1], iff[2]), Implication(iff[2], iff[1])]);
            RawTerm Branch() => new RawTerm.Atom("norm_num");
            RawTerm iffSplit = new RawTerm.Seq([new RawTerm.Atom("split"), Branch(), Branch()]);
            RawTerm iffProof = new RawTerm.Seq([new RawTerm.Atom("change"), iffConjunction, iffSplit]);
            return ElabProof(iffProof, expected, scope, facts);
        }
        if (normalizedExpected is RawTerm.Seq(var eq) && eq.Length == 4 && eq[0] is RawTerm.Atom("Eq") && eq[1] is RawTerm.Atom("Nat"))
        {
            ulong left = NatValue(eq[2]) ?? throw new KernelException("norm_num supports closed Nat expressions up to 10000");
            ulong right = NatValue(eq[3]) ?? throw new KernelException("norm_num supports closed Nat expressions up to 10000");
            if (left != right) throw new KernelException($"norm_num found unequal Nat values {left} and {right}");
            return ElabProof(new RawTerm.Atom("rfl"), expected, scope, facts);
        }
        if (normalizedExpected is RawTerm.Seq(var pi) && pi.Length == 3 && pi[0] is RawTerm.Atom("pi")
            && pi[2] is RawTerm.Atom("Empty") && pi[1] is RawTerm.Seq(var binder)
            && binder.Length == 3 && binder[1] is RawTerm.Atom(":")
            && binder[2] is RawTerm.Seq(var disequality) && disequality.Length == 4
            && disequality[0] is RawTerm.Atom("Eq") && disequality[1] is RawTerm.Atom("Nat"))
        {
            ulong left = NatValue(disequality[2]) ?? throw new KernelException("norm_num supports closed Nat expressions up to 10000");
            ulong right = NatValue(disequality[3]) ?? throw new KernelException("norm_num supports closed Nat expressions up to 10000");
            if (left == right) throw new KernelException($"norm_num found equal Nat values {left} and {right}");
            ulong cancellations = Math.Min(left, right);
            if (cancellations > 256) throw new KernelException("norm_num disequality certificate exceeds 256 successor cancellations");
            RawTerm Atom(string name) => new RawTerm.Atom(name);
            RawTerm App(RawTerm f, RawTerm a) => new RawTerm.Seq([Atom("app"), f, a]);
            RawTerm App2(RawTerm f, RawTerm a, RawTerm b) => App(App(f, a), b);
            ulong smallerLeft = left, smallerRight = right;
            RawTerm evidence = binder[0];
            for (ulong i = 0; i < cancellations; i++)
            {
                evidence = new RawTerm.Seq([Atom("app"),
                    new RawTerm.Seq([Atom("app"),
                        new RawTerm.Seq([Atom("app"), Atom("succInjective"), NatRaw(smallerLeft - 1)]),
                        NatRaw(smallerRight - 1)]), evidence]);
                smallerLeft--; smallerRight--;
            }
            evidence = smallerLeft == 0
                ? App2(Atom("zeroNotSucc"), NatRaw(smallerRight - 1), evidence)
                : App2(Atom("succNotZero"), NatRaw(smallerLeft - 1), evidence);
            RawTerm disequalityProof = new RawTerm.Seq([Atom("lam"), new RawTerm.Seq(binder), evidence]);
            return ElabProof(disequalityProof, expected, scope, facts);
        }
        var parts = RawBinaryArgs(expected);
        if (parts is null || parts.Value.Head is not RawTerm.Atom(var relation)
            || relation is not ("Le" or "Lt" or "Divides"))
            throw new KernelException("norm_num supports Nat equality, Le, Lt, and Divides goals");
        ulong a = NatValue(parts.Value.Left) ?? throw new KernelException("norm_num supports closed Nat expressions up to 10000");
        ulong b = NatValue(parts.Value.Right) ?? throw new KernelException("norm_num supports closed Nat expressions up to 10000");
        if (relation == "Divides")
        {
            ulong quotient;
            if (a == 0)
            {
                if (b != 0) throw new KernelException($"norm_num found that {a} does not divide {b}");
                quotient = 0;
            }
            else
            {
                if (b % a != 0) throw new KernelException($"norm_num found that {a} does not divide {b}");
                quotient = b / a;
            }
            RawTerm product = new RawTerm.Seq([new RawTerm.Atom("app"),
                new RawTerm.Seq([new RawTerm.Atom("app"), new RawTerm.Atom("mul"), NatRaw(a)]), NatRaw(quotient)]);
            RawTerm equalityProof = new RawTerm.Seq([new RawTerm.Atom("refl"), new RawTerm.Atom("Nat"), product]);
            RawTerm certificate = new RawTerm.Seq([new RawTerm.Atom("pair"), expected, NatRaw(quotient), equalityProof]);
            return ElabProof(certificate, expected, scope, facts);
        }
        ulong start;
        if (relation == "Le" && a <= b) start = a;
        else if (relation == "Lt" && a < b) start = checked(a + 1);
        else throw new KernelException($"norm_num found the order goal false for {a} and {b}");
        ulong witness = b - start;
        RawTerm proof = new RawTerm.Seq([new RawTerm.Atom("app"),
            new RawTerm.Seq([new RawTerm.Atom("app"), new RawTerm.Atom("leAddRight"), NatRaw(start)]), NatRaw(witness)]);
        return ElabProof(proof, expected, scope, facts);
    }

    private static Term? ElabRflProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Atom("rfl"))
            return null;
        if (expected is not RawTerm.Seq(var items) || items.Length != 4
            || items[0] is not RawTerm.Atom("Eq"))
            throw new KernelException("rfl proof expects an equality goal `(Eq A lhs rhs)`");
        return new Term.Refl(ElabTerm(items[1], scope), ElabTerm(items[2], scope));
    }

    /// <summary>Eliminate a local Sum fact through the existing SumRec.</summary>
    /// <summary>Eliminate an explicit constructive decision Sum P (P -> Empty).</summary>
    private static Term? ElabByCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("by_cases")) return null;
        if (items.Length != 5)
            throw new KernelException("usage: (by_cases PROPOSITION DECIDER TRUE_BRANCH FALSE_BRANCH)");
        Term propositionType = ElabTerm(items[1], scope);
        string negName = FreshAnonymousName(raw, scope);
        RawTerm notProposition = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(negName), new RawTerm.Atom(":"), items[1]]),
            new RawTerm.Atom("Empty")]);
        Term sumType = new Term.Sum(propositionType, ElabTerm(notProposition, scope));
        string motiveName = FreshAnonymousName(raw, scope);
        scope.Add(motiveName);
        Term motiveBody;
        try { motiveBody = ElabTerm(expected, scope); }
        finally { scope.RemoveAt(scope.Count - 1); }
        Term motive = new Term.Lam(motiveName, sumType, motiveBody);
        string branchName = FreshAnonymousName(raw, scope);
        RawTerm leftGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(branchName), new RawTerm.Atom(":"), items[1]]), expected]);
        RawTerm rightGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(branchName), new RawTerm.Atom(":"), notProposition]), expected]);
        Term left = ElabProof(items[3], leftGoal, scope, facts);
        Term right = ElabProof(items[4], rightGoal, scope, facts);
        Term decider = ElabTerm(items[2], scope);
        return new Term.SumRec(motive, left, right, decider);
    }

    /// <summary>Prove a decidable goal from a checked contradiction under its negation.</summary>
    private static Term? ElabByContraProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("by_contra")) return null;
        if (items.Length != 4 || items[1] is not RawTerm.Atom(var name))
            throw new KernelException("usage: (by_contra NEGATION_NAME DECIDER CONTRADICTION_PROOF)");
        if (scope.Contains(name)) throw new KernelException("by_contra binder may not shadow an existing name");
        Term propositionType = ElabTerm(expected, scope);
        string negName = FreshAnonymousName(raw, scope);
        RawTerm notProposition = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(negName), new RawTerm.Atom(":"), expected]),
            new RawTerm.Atom("Empty")]);
        Term sumType = new Term.Sum(propositionType, ElabTerm(notProposition, scope));
        string motiveName = FreshAnonymousName(raw, scope);
        scope.Add(motiveName);
        Term motiveBody;
        try { motiveBody = ElabTerm(expected, scope); }
        finally { scope.RemoveAt(scope.Count - 1); }
        Term motive = new Term.Lam(motiveName, sumType, motiveBody);
        string trueName = FreshAnonymousName(raw, scope);
        RawTerm leftGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(trueName), new RawTerm.Atom(":"), expected]), expected]);
        RawTerm rightGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(name), new RawTerm.Atom(":"), notProposition]), expected]);
        RawTerm leftRaw = new RawTerm.Seq([new RawTerm.Atom("intro"), new RawTerm.Atom("assumption")]);
        RawTerm rightRaw = new RawTerm.Seq([new RawTerm.Atom("intro"),
            new RawTerm.Seq([new RawTerm.Atom("absurd"), items[3]])]);
        Term left = ElabProof(leftRaw, leftGoal, scope, facts);
        Term right = ElabProof(rightRaw, rightGoal, scope, facts);
        Term decider = ElabTerm(items[2], scope);
        return new Term.SumRec(motive, left, right, decider);
    }

    private static Term? ElabSumFactCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length is not (4 or 5) || items[0] is not RawTerm.Atom("cases")
            || items[1] is not RawTerm.Atom(var factName)) return null;
        LocalFact? fact = facts.LastOrDefault(candidate => candidate.Name == factName);
        if (fact is null) throw new KernelException($"cases expects a local Sum fact `{factName}`");
        if (fact.Depth <= 0 || fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name
            || scope.Skip(fact.Depth).Contains(fact.Name))
            throw new KernelException($"cases Sum fact `{factName}` is shadowed or not local");
        if (fact.RawType is not RawTerm.Seq(var sumItems) || sumItems.Length != 3
            || sumItems[0] is not RawTerm.Atom("Sum" or "Prop.Or"))
            return null;
        var generalizedNames = new List<string>();
        RawTerm leftRaw = items[2], rightRaw = items[3];
        if (items.Length == 5)
        {
            if (items[2] is not RawTerm.Seq(var generalize) || generalize.Length < 2
                || generalize[0] is not RawTerm.Atom("generalize") || generalize.Skip(1).Any(item => item is not RawTerm.Atom))
                throw new KernelException("usage: (cases SUM_FACT (generalize LOCAL_FACT...) LEFT_CASE RIGHT_CASE)");
            generalizedNames.AddRange(generalize.Skip(1).Cast<RawTerm.Atom>().Select(atom => atom.Text));
            leftRaw = items[3]; rightRaw = items[4];
        }
        var generalizedFacts = new List<LocalFact>();
        foreach (string generalizedName in generalizedNames)
        {
            LocalFact? generalizedFact = facts.LastOrDefault(candidate => candidate.Name == generalizedName);
            if (generalizedFact?.RawType is null)
                throw new KernelException($"cannot generalize local fact `{generalizedName}` without its source type");
            generalizedFacts.Add(generalizedFact);
        }
        if (generalizedFacts.Zip(generalizedFacts.Skip(1)).Any(pair => pair.First.Depth >= pair.Second.Depth))
            throw new KernelException("generalized local facts must be unique and listed in context order");
        foreach (LocalFact generalizedFact in generalizedFacts)
            if (generalizedFact.Depth <= 0 || generalizedFact.Depth > scope.Count
                || scope[generalizedFact.Depth - 1] != generalizedFact.Name || scope.Skip(generalizedFact.Depth).Contains(generalizedFact.Name)
                || generalizedFact.Name == factName || generalizedFact.Depth <= fact.Depth)
                throw new KernelException($"generalized fact `{generalizedFact.Name}` is shadowed or not local");
        Term left = ElabTerm(sumItems[1], scope), right = ElabTerm(sumItems[2], scope);
        RawTerm seed = new RawTerm.Seq([expected, fact.RawType!, leftRaw, rightRaw]);
        string motiveName = FreshAnonymousName(seed, scope);
        RawTerm motiveRaw = SubstituteRawName(expected, factName, new RawTerm.Atom(motiveName));
        foreach (LocalFact generalizedFact in generalizedFacts.AsEnumerable().Reverse())
        {
            RawTerm factType = SubstituteRawName(generalizedFact.RawType!, factName, new RawTerm.Atom(motiveName));
            motiveRaw = new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(generalizedFact.Name), new RawTerm.Atom(":"), factType]), motiveRaw]);
        }
        scope.Add(motiveName);
        Term motiveBody;
        try { motiveBody = ElabTerm(motiveRaw, scope); }
        finally { scope.RemoveAt(scope.Count - 1); }
        Term motive = new Term.Lam(motiveName, new Term.Sum(left, right), motiveBody);
        string branchName = FreshAnonymousName(seed, scope);
        RawTerm leftValue = new RawTerm.Seq([new RawTerm.Atom("inl"), fact.RawType!, new RawTerm.Atom(branchName)]);
        RawTerm rightValue = new RawTerm.Seq([new RawTerm.Atom("inr"), fact.RawType!, new RawTerm.Atom(branchName)]);
        RawTerm leftResult = SubstituteRawName(motiveRaw, motiveName, leftValue);
        RawTerm rightResult = SubstituteRawName(motiveRaw, motiveName, rightValue);
        RawTerm leftGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(branchName), new RawTerm.Atom(":"), sumItems[1]]), leftResult]);
        RawTerm rightGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(branchName), new RawTerm.Atom(":"), sumItems[2]]), rightResult]);
        Term leftBranch = ElabProof(leftRaw, leftGoal, scope, facts);
        Term rightBranch = ElabProof(rightRaw, rightGoal, scope, facts);
        Term result = new Term.SumRec(motive, leftBranch, rightBranch, new Term.Bound(scope.Count - fact.Depth));
        foreach (LocalFact generalizedFact in generalizedFacts)
            result = new Term.App(result, new Term.Bound(scope.Count - generalizedFact.Depth));
        return result;
    }

    /// <summary>Eliminate a local Nat fact by dependent cases using NatRec.</summary>
    private static Term? ElabNatFactCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length is not (4 or 5 or 6) || items[0] is not RawTerm.Atom("cases")
            || items[1] is not RawTerm.Atom(var factName)) return null;
        LocalFact? fact = facts.LastOrDefault(candidate => candidate.Name == factName);
        if (fact?.RawType is not RawTerm.Atom("Nat")) return null;
        if (fact.Depth <= 0 || fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name
            || scope.Skip(fact.Depth).Contains(fact.Name))
            throw new KernelException($"cases Nat fact `{factName}` is shadowed or not local");
        var generalizedNames = new List<string>();
        string? explicitBranchName = null;
        RawTerm zeroRaw = items[2], successorRaw = items[3];
        if (items.Length >= 5)
        {
            if (items[2] is not RawTerm.Seq(var generalize) || generalize.Length < 2
                || generalize[0] is not RawTerm.Atom("generalize") || generalize.Skip(1).Any(item => item is not RawTerm.Atom))
                throw new KernelException("usage: (cases NAT_FACT (generalize LOCAL_FACT...) [ (as PREDECESSOR) ] ZERO_CASE SUCCESSOR_CASE)");
            generalizedNames.AddRange(generalize.Skip(1).Cast<RawTerm.Atom>().Select(atom => atom.Text));
            if (items.Length == 6)
            {
                if (items[3] is not RawTerm.Seq(var binder) || binder.Length != 2
                    || binder[0] is not RawTerm.Atom("as") || binder[1] is not RawTerm.Atom(var namedBranch))
                    throw new KernelException("successor binder uses `(as NAME)`");
                explicitBranchName = namedBranch;
                zeroRaw = items[4]; successorRaw = items[5];
            }
            else { zeroRaw = items[3]; successorRaw = items[4]; }
        }
        var generalizedFacts = new List<LocalFact>();
        foreach (string generalizedName in generalizedNames)
        {
            LocalFact? generalizedFact = facts.LastOrDefault(candidate => candidate.Name == generalizedName);
            if (generalizedFact?.RawType is null)
                throw new KernelException($"cannot generalize local fact `{generalizedName}` without its source type");
            generalizedFacts.Add(generalizedFact);
        }
        if (generalizedFacts.Zip(generalizedFacts.Skip(1)).Any(pair => pair.First.Depth >= pair.Second.Depth))
            throw new KernelException("generalized local facts must be unique and listed in context order");
        foreach (LocalFact generalizedFact in generalizedFacts)
            if (generalizedFact.Depth <= 0 || generalizedFact.Depth > scope.Count
                || scope[generalizedFact.Depth - 1] != generalizedFact.Name || scope.Skip(generalizedFact.Depth).Contains(generalizedFact.Name)
                || generalizedFact.Name == factName || generalizedFact.Depth <= fact.Depth)
                throw new KernelException($"generalized fact `{generalizedFact.Name}` is shadowed or not local");
        RawTerm seed = new RawTerm.Seq([expected, zeroRaw, successorRaw]);
        string targetName = FreshAnonymousName(seed, scope);
        RawTerm motiveRaw = SubstituteRawName(expected, factName, new RawTerm.Atom(targetName));
        foreach (LocalFact generalizedFact in generalizedFacts.AsEnumerable().Reverse())
        {
            RawTerm factType = SubstituteRawName(generalizedFact.RawType!, factName, new RawTerm.Atom(targetName));
            motiveRaw = new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(generalizedFact.Name), new RawTerm.Atom(":"), factType]), motiveRaw]);
        }
        scope.Add(targetName);
        Term motiveBody;
        try { motiveBody = ElabTerm(motiveRaw, scope); }
        finally { scope.RemoveAt(scope.Count - 1); }
        Term motive = new Term.Lam(targetName, new Term.NatTy(), motiveBody);
        RawTerm zeroGoal = SubstituteRawName(motiveRaw, targetName, new RawTerm.Atom("zero"));
        string branchName = explicitBranchName ?? FreshAnonymousName(seed, scope);
        if (scope.Contains(branchName))
            throw new KernelException($"Nat successor branch binder `{branchName}` shadows an existing name");
        RawTerm successor = new RawTerm.Seq([new RawTerm.Atom("succ"), new RawTerm.Atom(branchName)]);
        RawTerm successorResult = SubstituteRawName(motiveRaw, targetName, successor);
        RawTerm successorGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(branchName), new RawTerm.Atom(":"), new RawTerm.Atom("Nat")]), successorResult]);
        Term baseCase = ElabProof(zeroRaw, zeroGoal, scope, facts);
        Term successorCase = ElabProof(successorRaw, successorGoal, scope, facts);
        Term ihType = new Term.App(Kernel.Shift(motive, 0, 1), new Term.Bound(0));
        Term successorBody = new Term.App(Kernel.Shift(successorCase, 0, 2), new Term.Bound(1));
        Term step = new Term.Lam("_case", new Term.NatTy(),
            new Term.Lam("_ignored_ih", ihType, successorBody));
        Term result = new Term.NatRec(motive, baseCase, step, new Term.Bound(scope.Count - fact.Depth));
        foreach (LocalFact generalizedFact in generalizedFacts)
            result = new Term.App(result, new Term.Bound(scope.Count - generalizedFact.Depth));
        return result;
    }

    /// <summary>Elaborate Sum elimination with branch proofs checked against the substituted motive.</summary>
    private static Term? ElabSumCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("cases"))
            return null;
        if (expected is not RawTerm.Seq(var expectedItems) || expectedItems.Length != 3
            || expectedItems[0] is not RawTerm.Atom(var expectedHead)
            || expectedHead is not ("pi" or "Prop.Forall")
            || expectedItems[1] is not RawTerm.Seq(var binderItems) || binderItems.Length < 3
            || binderItems[2] is not RawTerm.Seq(var domainItems) || domainItems.Length != 3
            || domainItems[0] is not RawTerm.Atom(var domainHead)
            || domainHead is not ("Sum" or "Prop.Or"))
            return null;
        if (items.Length != 3)
            throw new KernelException("usage: (cases LEFT_CASE RIGHT_CASE)");
        string targetName = binderItems[0] is RawTerm.Atom(var target) ? target : "";
        if (RawContainsFreeAtom(binderItems[2], targetName))
            throw new KernelException("cases scrutinee binder occurs in its Sum domain");
        var domainParts = ((RawTerm.Seq)binderItems[2]).Items;
        RawTerm sumType = binderItems[2];
        RawTerm motiveRaw = expectedItems[2];
        var (name, domain, value) = ElabBinder(expectedItems[1], scope);
        if (value is not null)
        {
            scope.RemoveAt(scope.Count - 1);
            throw new KernelException("cases goal binder takes no value");
        }
        Term motiveBody;
        try
        {
            motiveBody = ElabTerm(expectedItems[2], scope);
        }
        finally
        {
            scope.RemoveAt(scope.Count - 1);
        }
        Term motive = Kernel.Shift(new Term.Lam(name, domain, motiveBody), 0, 1);
        RawTerm caseVariable = new RawTerm.Atom(name);
        RawTerm leftInjection = new RawTerm.Seq([new RawTerm.Atom("inl"), sumType, caseVariable]);
        RawTerm rightInjection = new RawTerm.Seq([new RawTerm.Atom("inr"), sumType, caseVariable]);
        RawTerm leftResult = SubstituteRawName(motiveRaw, name, leftInjection);
        RawTerm rightResult = SubstituteRawName(motiveRaw, name, rightInjection);
        RawTerm leftGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(name), new RawTerm.Atom(":"), domainParts[1]]), leftResult]);
        RawTerm rightGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([new RawTerm.Atom(name), new RawTerm.Atom(":"), domainParts[2]]), rightResult]);
        Term left = Kernel.Shift(ElabProof(items[1], leftGoal, scope, facts), 0, 1);
        Term right = Kernel.Shift(ElabProof(items[2], rightGoal, scope, facts), 0, 1);
        var sumCases = new Term.SumRec(motive, left, right, new Term.Bound(0));
        return new Term.Lam(name, domain, sumCases);
    }

    /// <summary>Eliminate Unit from a universal goal through the existing UnitRec.</summary>
    private static Term? ElabUnitCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom("cases"))
            return null;
        if (expected is not RawTerm.Seq(var expectedItems) || expectedItems.Length != 3
            || expectedItems[0] is not RawTerm.Atom(var expectedHead)
            || expectedHead is not ("pi" or "Prop.Forall")
            || expectedItems[1] is not RawTerm.Seq(var binderItems) || binderItems.Length != 3
            || binderItems[2] is not RawTerm.Atom("Unit"))
            return null;
        if (items.Length != 2) throw new KernelException("usage: (cases UNIT_CASE)");
        var (name, domain, value) = ElabBinder(expectedItems[1], scope);
        if (value is not null)
        {
            scope.RemoveAt(scope.Count - 1);
            throw new KernelException("cases goal binder takes no value");
        }
        Term motiveBody;
        try { motiveBody = ElabTerm(expectedItems[2], scope); }
        finally { scope.RemoveAt(scope.Count - 1); }
        Term motive = Kernel.Shift(new Term.Lam(name, domain, motiveBody), 0, 1);
        RawTerm caseGoal = SubstituteRawName(expectedItems[2], name, new RawTerm.Atom("star"));
        Term caseProof = Kernel.Shift(ElabProof(items[1], caseGoal, scope, facts), 0, 1);
        return new Term.Lam(name, domain, new Term.UnitRec(motive, caseProof, new Term.Bound(0)));
    }

    /// <summary>Eliminate a local Unit fact through UnitRec, including dependent goals.</summary>
    private static Term? ElabUnitFactCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length is not (3 or 4) || items[0] is not RawTerm.Atom("cases")
            || items[1] is not RawTerm.Atom(var factName)) return null;
        LocalFact? fact = facts.LastOrDefault(candidate => candidate.Name == factName);
        if (fact?.RawType is not RawTerm.Atom("Unit")) return null;
        if (fact.Depth <= 0 || fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name
            || scope.Skip(fact.Depth).Contains(fact.Name))
            throw new KernelException($"cases Unit fact `{factName}` is shadowed or not local");
        var generalizedNames = new List<string>();
        RawTerm baseRaw = items[2];
        if (items.Length == 4)
        {
            if (items[2] is not RawTerm.Seq(var generalize) || generalize.Length < 2
                || generalize[0] is not RawTerm.Atom("generalize") || generalize.Skip(1).Any(item => item is not RawTerm.Atom))
                throw new KernelException("usage: (cases UNIT_FACT (generalize LOCAL_FACT...) BASE)");
            generalizedNames.AddRange(generalize.Skip(1).Cast<RawTerm.Atom>().Select(atom => atom.Text));
            baseRaw = items[3];
        }
        var generalizedFacts = new List<LocalFact>();
        foreach (string generalizedName in generalizedNames)
        {
            LocalFact? generalizedFact = facts.LastOrDefault(candidate => candidate.Name == generalizedName);
            if (generalizedFact?.RawType is null)
                throw new KernelException($"cannot generalize local fact `{generalizedName}` without its source type");
            generalizedFacts.Add(generalizedFact);
        }
        if (generalizedFacts.Zip(generalizedFacts.Skip(1)).Any(pair => pair.First.Depth >= pair.Second.Depth))
            throw new KernelException("generalized local facts must be unique and listed in context order");
        foreach (LocalFact generalizedFact in generalizedFacts)
            if (generalizedFact.Depth <= 0 || generalizedFact.Depth > scope.Count
                || scope[generalizedFact.Depth - 1] != generalizedFact.Name || scope.Skip(generalizedFact.Depth).Contains(generalizedFact.Name)
                || generalizedFact.Name == factName || generalizedFact.Depth <= fact.Depth)
                throw new KernelException($"generalized fact `{generalizedFact.Name}` is shadowed or not local");
        RawTerm seed = new RawTerm.Seq(new[] { expected, baseRaw }.Concat(generalizedFacts.Select(item => item.RawType!)).ToArray());
        string targetName = FreshAnonymousName(seed, scope);
        RawTerm motiveRaw = SubstituteRawName(expected, factName, new RawTerm.Atom(targetName));
        foreach (LocalFact generalizedFact in generalizedFacts.AsEnumerable().Reverse())
        {
            RawTerm factType = SubstituteRawName(generalizedFact.RawType!, factName, new RawTerm.Atom(targetName));
            motiveRaw = new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(generalizedFact.Name), new RawTerm.Atom(":"), factType]), motiveRaw]);
        }
        scope.Add(targetName);
        Term motiveBody;
        try { motiveBody = ElabTerm(motiveRaw, scope); }
        finally { scope.RemoveAt(scope.Count - 1); }
        var motive = new Term.Lam(targetName, new Term.Unit(), motiveBody);
        RawTerm baseGoal = SubstituteRawName(expected, factName, new RawTerm.Atom("star"));
        foreach (LocalFact generalizedFact in generalizedFacts.AsEnumerable().Reverse())
        {
            RawTerm factType = SubstituteRawName(generalizedFact.RawType!, factName, new RawTerm.Atom("star"));
            baseGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(generalizedFact.Name), new RawTerm.Atom(":"), factType]), baseGoal]);
        }
        Term baseCase = ElabProof(baseRaw, baseGoal, scope, facts);
        Term result = new Term.UnitRec(motive, baseCase, new Term.Bound(scope.Count - fact.Depth));
        foreach (LocalFact generalizedFact in generalizedFacts)
            result = new Term.App(result, new Term.Bound(scope.Count - generalizedFact.Depth));
        return result;
    }

    /// <summary>Eliminate Empty from a universal goal with no branches.</summary>
    private static Term? ElabEmptyCasesProof(RawTerm raw, RawTerm expected, List<string> scope)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom("cases"))
            return null;
        if (expected is not RawTerm.Seq(var expectedItems) || expectedItems.Length != 3
            || expectedItems[0] is not RawTerm.Atom(var expectedHead)
            || expectedHead is not ("pi" or "Prop.Forall")
            || expectedItems[1] is not RawTerm.Seq(var binderItems) || binderItems.Length != 3
            || binderItems[2] is not RawTerm.Atom("Empty"))
            return null;
        if (items.Length != 1) throw new KernelException("usage: (cases) for an Empty goal");
        var (name, domain, value) = ElabBinder(expectedItems[1], scope);
        if (value is not null)
        {
            scope.RemoveAt(scope.Count - 1);
            throw new KernelException("cases goal binder takes no value");
        }
        Term motiveBody;
        try { motiveBody = ElabTerm(expectedItems[2], scope); }
        finally { scope.RemoveAt(scope.Count - 1); }
        return new Term.Lam(name, domain,
            new Term.EmptyRec(motiveBody, new Term.Bound(0)));
    }

    /// <summary>Eliminate a local equality by kernel-checked path induction.</summary>
    private static Term? ElabEqualityCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length is not (3 or 4)
            || items[0] is not RawTerm.Atom("cases" or "casesEq")
            || items[1] is not RawTerm.Atom(var factName)) return null;
        if (items[1] is RawTerm.Atom("zero" or "succ" or "inl" or "inr")) return null;
        bool explicitEqualityCases = items[0] is RawTerm.Atom("casesEq");
        var generalizedNames = new List<string>();
        RawTerm baseRaw = items[^1];
        if (items.Length == 4)
        {
            if (items[2] is not RawTerm.Seq(var generalize) || generalize.Length < 2
                || generalize[0] is not RawTerm.Atom("generalize") || generalize.Skip(1).Any(item => item is not RawTerm.Atom))
                throw new KernelException("usage: (cases[Eq] EQUALITY_FACT (generalize LOCAL_FACT...) BASE)");
            generalizedNames.AddRange(generalize.Skip(1).Cast<RawTerm.Atom>().Select(atom => atom.Text));
        }
        bool datatypeGoal = expected is RawTerm.Seq(var goal) && goal.Length == 3
            && goal[0] is RawTerm.Atom("pi" or "Prop.Forall")
            && goal[1] is RawTerm.Seq(var binder) && binder.Length >= 3
            && (binder[2] is RawTerm.Atom("Nat" or "Unit" or "Empty")
                || binder[2] is RawTerm.Seq(var sum) && sum.Length == 3 && sum[0] is RawTerm.Atom("Sum" or "Prop.Or"));
        if (!explicitEqualityCases && datatypeGoal) return null;
        LocalFact? fact = facts.LastOrDefault(candidate => candidate.Name == factName);
        if (fact is null)
        {
            if (datatypeGoal) return null;
            throw new KernelException($"cases equality `{factName}` is not a local fact");
        }
        if (fact.RawType is not RawTerm.Seq(var equalityShape) || equalityShape.Length != 4
            || equalityShape[0] is not RawTerm.Atom("Eq")) return null;
        if (fact.Depth <= 0 || fact.Depth > scope.Count
            || scope[fact.Depth - 1] != fact.Name || scope.Skip(fact.Depth).Contains(fact.Name))
            throw new KernelException($"cases equality `{factName}` is shadowed or not local");
        RawTerm equalityRaw = fact.RawType
            ?? throw new KernelException($"cases equality `{factName}` needs an explicit type");
        if (scope.Skip(fact.Depth).Any(name => RawContainsFreeAtom(equalityRaw, name)))
            throw new KernelException($"cases equality `{factName}` is shadowed; use an unshadowed binder");
        if (equalityRaw is not RawTerm.Seq(var equalityItems) || equalityItems.Length != 4
            || equalityItems[0] is not RawTerm.Atom("Eq"))
            throw new KernelException($"cases expects an equality fact, got `{factName}`");
        var generalizedFacts = new List<LocalFact>();
        foreach (string generalizedName in generalizedNames)
        {
            LocalFact? generalizedFact = facts.LastOrDefault(candidate => candidate.Name == generalizedName);
            if (generalizedFact?.RawType is null)
                throw new KernelException($"cannot generalize local fact `{generalizedName}` without its source type");
            generalizedFacts.Add(generalizedFact);
        }
        if (generalizedFacts.Zip(generalizedFacts.Skip(1)).Any(pair => pair.First.Depth >= pair.Second.Depth))
            throw new KernelException("generalized local facts must be unique and listed in context order");
        foreach (LocalFact generalizedFact in generalizedFacts)
            if (generalizedFact.Depth <= 0 || generalizedFact.Depth > scope.Count
                || scope[generalizedFact.Depth - 1] != generalizedFact.Name || scope.Skip(generalizedFact.Depth).Contains(generalizedFact.Name)
                || generalizedFact.Name == factName || generalizedFact.Depth <= fact.Depth)
                throw new KernelException($"generalized fact `{generalizedFact.Name}` is shadowed or not local");

        RawTerm typeRaw = equalityItems[1], lhsRaw = equalityItems[2], rhsRaw = equalityItems[3];
        Term type = ElabTerm(typeRaw, scope), lhs = ElabTerm(lhsRaw, scope), target = ElabTerm(rhsRaw, scope);
        RawTerm seed = new RawTerm.Seq(new[] { expected, equalityRaw, baseRaw }.Concat(generalizedFacts.Select(item => item.RawType!)).ToArray());
        string targetName = FreshAnonymousName(seed, scope);
        var targetRaw = new RawTerm.Atom(targetName);
        RawTerm motiveRaw = ReplaceRewriteRaw(expected, rhsRaw, targetRaw, scope).Item1;
        scope.Add(targetName);
        string proofName;
        try { proofName = FreshAnonymousName(seed, scope); }
        finally { scope.RemoveAt(scope.Count - 1); }
        motiveRaw = SubstituteRawName(motiveRaw, factName, new RawTerm.Atom(proofName));
        foreach (LocalFact generalizedFact in generalizedFacts.AsEnumerable().Reverse())
        {
            RawTerm factType = ReplaceRewriteRaw(generalizedFact.RawType!, rhsRaw, targetRaw, scope).Item1;
            factType = SubstituteRawName(factType, factName, new RawTerm.Atom(proofName));
            motiveRaw = new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(generalizedFact.Name), new RawTerm.Atom(":"), factType]), motiveRaw]);
        }
        RawTerm reflRaw = new RawTerm.Seq([new RawTerm.Atom("refl"), typeRaw, lhsRaw]);
        RawTerm baseGoal = SubstituteRawName(expected, factName, reflRaw);
        baseGoal = ReplaceRewriteRaw(baseGoal, rhsRaw, lhsRaw, scope).Item1;
        foreach (LocalFact generalizedFact in generalizedFacts.AsEnumerable().Reverse())
        {
            RawTerm factType = SubstituteRawName(generalizedFact.RawType!, factName, reflRaw);
            factType = ReplaceRewriteRaw(factType, rhsRaw, lhsRaw, scope).Item1;
            baseGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
                new RawTerm.Seq([new RawTerm.Atom(generalizedFact.Name), new RawTerm.Atom(":"), factType]), baseGoal]);
        }

        Term motiveBody;
        scope.Add(targetName);
        scope.Add(proofName);
        try { motiveBody = ElabTerm(motiveRaw, scope); }
        finally { scope.RemoveRange(scope.Count - 2, 2); }
        Term equalityDomain = new Term.Eq(Kernel.Shift(type, 0, 1), Kernel.Shift(lhs, 0, 1), new Term.Bound(0));
        Term motive = new Term.Lam(targetName, type,
            new Term.Lam(proofName, equalityDomain, motiveBody));
        Term baseProof = ElabProof(baseRaw, baseGoal, scope, facts);
        int delta = scope.Count - fact.Depth;
        Term result = new Term.EqRec(type, lhs, motive, baseProof, target, new Term.Bound(delta));
        foreach (LocalFact generalizedFact in generalizedFacts)
            result = new Term.App(result, new Term.Bound(scope.Count - generalizedFact.Depth));
        return result;
    }

    /// Elaborate Nat cases from a universal goal. The successor case is a
    /// function proving P (succ n); its motive-typed induction-hypothesis
    /// argument is introduced by the expansion and ignored.
    private static Term? ElabNatCasesProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("cases"))
        {
            return null;
        }
        if (expected is not RawTerm.Seq(var expectedItems) || expectedItems.Length != 3
            || expectedItems[0] is not RawTerm.Atom(var expectedHead)
            || expectedHead is not ("pi" or "Prop.Forall"))
        {
            if (expected is RawTerm.Atom("Nat"))
                throw new KernelException("cases proof expects an outer `(pi (n : Nat) MOTIVE)` goal");
            return null;
        }

        if (expectedItems[1] is not RawTerm.Seq(var binderShape) || binderShape.Length < 3
            || binderShape[2] is not RawTerm.Atom("Nat"))
            return null;
        if (items.Length != 3)
            throw new KernelException("usage: (cases ZERO_CASE SUCCESSOR_CASE)");

        RawTerm motiveRaw = expectedItems[2];
        var (name, domain, value) = ElabBinder(expectedItems[1], scope);
        if (value is not null)
        {
            scope.RemoveAt(scope.Count - 1);
            throw new KernelException("cases goal binder takes no value");
        }
        Term motiveBody;
        try
        {
            motiveBody = ElabTerm(expectedItems[2], scope);
        }
        finally
        {
            scope.RemoveAt(scope.Count - 1);
        }
        if (expectedItems[1] is not RawTerm.Seq(var binder) || binder.Length < 3)
            throw new KernelException("cases binder must look like `(NAME : Nat)`");
        RawTerm zeroGoal = SubstituteRawName(motiveRaw, name, new RawTerm.Atom("zero"));
        RawTerm successorVariable = new RawTerm.Atom(name);
        RawTerm successor = new RawTerm.Seq([new RawTerm.Atom("succ"), successorVariable]);
        RawTerm successorResult = SubstituteRawName(motiveRaw, name, successor);
        RawTerm successorGoal = new RawTerm.Seq([new RawTerm.Atom("pi"),
            new RawTerm.Seq([binder[0], new RawTerm.Atom(":"), binder[2]]), successorResult]);
        Term zeroCase = Kernel.Shift(ElabProof(items[1], zeroGoal, scope, facts), 0, 1);
        Term successorCase = ElabProof(items[2], successorGoal, scope, facts);
        Term motive = Kernel.Shift(new Term.Lam(name, domain, motiveBody), 0, 1);
        Term liftedMotive = Kernel.Shift(motive, 0, 1);
        Term ihType = new Term.App(liftedMotive, new Term.Bound(0));
        Term liftedSuccessor = Kernel.Shift(successorCase, 0, 3);
        Term successorBody = new Term.App(liftedSuccessor, new Term.Bound(1));
        Term step = new Term.Lam("_case", new Term.NatTy(),
            new Term.Lam("_ignored_ih", ihType, successorBody));
        Term cases = new Term.NatRec(motive, zeroCase, step, new Term.Bound(0));
        return new Term.Lam(name, domain, cases);
    }

    private static Term? ElabIntroProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("intro"))
            return null;
        if (items.Length is not (2 or 3))
            throw new KernelException("usage: (intro [NAME] BODY)");
        string? requestedName = null;
        RawTerm proofBody;
        if (items.Length == 3)
        {
            requestedName = items[1] is RawTerm.Atom(var requested)
                ? requested
                : throw new KernelException("intro binder name must be an identifier");
            proofBody = items[2];
        }
        else
        {
            proofBody = items[1];
        }
        if (expected is not RawTerm.Seq(var expectedItems) || expectedItems.Length != 3
            || expectedItems[0] is not RawTerm.Atom(var expectedHead)
            || expectedHead is not ("pi" or "Prop.Forall"))
            throw new KernelException("intro expects a universal Pi goal");
        RawTerm binder = expectedItems[1];
        RawTerm bodyType = expectedItems[2];
        if (requestedName is not null)
        {
            if (binder is not RawTerm.Seq(var binderItems) || binderItems.Length < 3)
                throw new KernelException("intro expected a named Pi binder");
            if (binderItems[0] is RawTerm.Atom(var originalName)
                && originalName != "_" && originalName != requestedName)
                bodyType = SubstituteRawName(bodyType, originalName, new RawTerm.Atom(requestedName));
            var renamedBinder = binderItems.ToArray();
            renamedBinder[0] = new RawTerm.Atom(requestedName);
            binder = new RawTerm.Seq(renamedBinder);
        }
        var (name, domain, value) = ElabBinder(binder, scope);
        if (value is not null)
        {
            scope.RemoveAt(scope.Count - 1);
            throw new KernelException("intro goal binder takes no value");
        }
        Term body;
        int factCount = facts.Count;
        try
        {
            RawTerm rawDomain = ((RawTerm.Seq)expectedItems[1]).Items[2];
            facts.Add(new LocalFact(name, Kernel.Shift(domain, 0, 1), scope.Count, rawDomain));
            body = ElabProof(proofBody, bodyType, scope, facts);
        }
        finally
        {
            facts.RemoveRange(factCount, facts.Count - factCount);
            scope.RemoveAt(scope.Count - 1);
        }
        return new Term.Lam(name, domain, body);
    }

    /// <summary>Elaborate symmetry through the existing identity eliminator.</summary>
    private static Term? ElabSymmProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("symm"))
            return null;
        if (items.Length != 2)
            throw new KernelException("usage: (symm PROOF)");
        if (expected is not RawTerm.Seq(var eqItems) || eqItems.Length != 4
            || eqItems[0] is not RawTerm.Atom("Eq"))
            throw new KernelException("symm proof expects an equality goal `(Eq A lhs rhs)`");
        Term ty = ElabTerm(eqItems[1], scope);
        Term lhs = ElabTerm(eqItems[2], scope);
        Term rhs = ElabTerm(eqItems[3], scope);
        RawTerm proofType = new RawTerm.Seq([
            new RawTerm.Atom("Eq"), eqItems[1], eqItems[3], eqItems[2]]);
        Term proof = ElabProof(items[1], proofType, scope, facts);
        Term shiftedTy1 = Kernel.Shift(ty, 0, 1);
        Term shiftedTy2 = Kernel.Shift(ty, 0, 2);
        Term shiftedRhs1 = Kernel.Shift(rhs, 0, 1);
        Term shiftedRhs2 = Kernel.Shift(rhs, 0, 2);
        var innerDomain = new Term.Eq(shiftedTy1, shiftedRhs1, new Term.Bound(0));
        var motiveResult = new Term.Eq(shiftedTy2, new Term.Bound(1), shiftedRhs2);
        var motive = new Term.Lam("_symm_target", Kernel.Shift(ty, 0, 1),
            new Term.Lam("_symm_eq", innerDomain, motiveResult));
        return new Term.EqRec(ty, rhs, motive, new Term.Refl(ty, rhs), lhs, proof);
    }

    /// <summary>Elaborate transitivity through identity elimination.</summary>
    private static Term? ElabTransProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("trans"))
            return null;
        if (items.Length != 4)
            throw new KernelException("usage: (trans MIDPOINT LEFT_PROOF RIGHT_PROOF)");
        if (expected is not RawTerm.Seq(var goal) || goal.Length != 4
            || goal[0] is not RawTerm.Atom("Eq"))
            throw new KernelException("trans proof expects an equality goal `(Eq A lhs rhs)`");
        Term ty = ElabTerm(goal[1], scope);
        Term lhs = ElabTerm(goal[2], scope);
        Term rhs = ElabTerm(goal[3], scope);
        Term midpoint = ElabTerm(items[1], scope);
        RawTerm leftType = new RawTerm.Seq([new RawTerm.Atom("Eq"), goal[1], goal[2], items[1]]);
        RawTerm rightType = new RawTerm.Seq([new RawTerm.Atom("Eq"), goal[1], items[1], goal[3]]);
        Term left = ElabProof(items[2], leftType, scope, facts);
        Term right = ElabProof(items[3], rightType, scope, facts);

        Term a1 = Kernel.Shift(ty, 0, 1);
        Term a2 = Kernel.Shift(ty, 0, 2);
        Term a3 = Kernel.Shift(ty, 0, 3);
        Term lhs1 = Kernel.Shift(lhs, 0, 1);
        Term lhs2 = Kernel.Shift(lhs, 0, 2);
        Term lhs3 = Kernel.Shift(lhs, 0, 3);
        Term rhs2 = Kernel.Shift(rhs, 0, 2);
        Term rhs3 = Kernel.Shift(rhs, 0, 3);
        var eqBinderDomain = new Term.Eq(a1, lhs1, new Term.Bound(0));
        var thirdDomain = new Term.Eq(a2, new Term.Bound(1), rhs2);
        var result = new Term.Eq(a3, lhs3, rhs3);
        var motive = new Term.Lam("_trans_target", Kernel.Shift(ty, 0, 1),
            new Term.Lam("_trans_left", eqBinderDomain,
                new Term.Pi("_trans_right", thirdDomain, result)));
        var baseDomain = new Term.Eq(ty, lhs, rhs);
        var baseCase = new Term.Lam("_trans_base", baseDomain, new Term.Bound(0));
        var transported = new Term.EqRec(ty, lhs, motive, baseCase, midpoint, left);
        return new Term.App(transported, right);
    }

    /// <summary>Lower equality chains or explicit relational chains to ordinary checked terms.</summary>
    private static Term? ElabCalcProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("calc")) return null;
        RawTerm? trans = null;
        int firstStep = 1;
        if (items.Length > 1 && items[1] is RawTerm.Seq(var via) && via.Length == 2
            && via[0] is RawTerm.Atom("via"))
        {
            trans = via[1];
            firstStep = 2;
        }
        if (expected is not RawTerm.Seq(var goal))
            throw new KernelException("calc expects a supported equality or binary relation goal");
        RawTerm? lhs = null, rhs = null;
        if (trans is not null)
        {
            if (goal.Length == 3 && goal[0] is RawTerm.Atom("app")
                && goal[1] is RawTerm.Seq(var inner) && inner.Length == 3
                && inner[0] is RawTerm.Atom("app"))
            { lhs = inner[2]; rhs = goal[2]; }
            else if (goal.Length == 3)
            { lhs = goal[1]; rhs = goal[2]; }
            else throw new KernelException("relational calc expects a binary relation goal `(REL lhs rhs)`");
        }
        else if (goal.Length != 4 || goal[0] is not RawTerm.Atom("Eq"))
            throw new KernelException(trans is null
                ? "calc proof expects an equality goal `(Eq A lhs rhs)`"
                : "relational calc expects a binary relation goal `(REL lhs rhs)`");
        if (items.Length < firstStep + 2)
            throw new KernelException("usage: (calc (step MIDPOINT PROOF)... (done PROOF))");
        if (items[^1] is not RawTerm.Seq(var end) || end.Length != 2 || end[0] is not RawTerm.Atom("done"))
            throw new KernelException("calc must end with `(done PROOF)`");
        var steps = items[firstStep..^1];
        if (steps.Length == 0) throw new KernelException("calc requires at least one `(step MIDPOINT PROOF)`");
        RawTerm BuildEquality(int index)
        {
            if (index == items.Length - 1) return end[1];
            if (items[index] is not RawTerm.Seq(var step) || step.Length != 3 || step[0] is not RawTerm.Atom("step"))
                throw new KernelException("calc steps use `(step MIDPOINT PROOF)`");
            return new RawTerm.Seq([new RawTerm.Atom("trans"), step[1], step[2], BuildEquality(index + 1)]);
        }
        RawTerm BuildRelation(int index, RawTerm from)
        {
            if (items[index] is not RawTerm.Seq(var step) || step.Length != 3
                || step[0] is not RawTerm.Atom("step"))
                throw new KernelException("calc steps use `(step MIDPOINT PROOF)`");
            RawTerm mid = step[1];
            RawTerm tail = index == items.Length - 2
                ? end[1]
                : BuildRelation(index + 1, mid);
            static RawTerm App(RawTerm f, RawTerm x) => new RawTerm.Seq([new RawTerm.Atom("app"), f, x]);
            RawTerm composed = App(App(App(App(App(trans!, from), mid), rhs!), step[2]), tail);
            return composed;
        }
        return ElabProof(trans is null ? BuildEquality(firstStep) : BuildRelation(firstStep, lhs!), expected, scope, facts);
    }

    /// <summary>Introduce a checked local fact through Let, optionally synthesizing its type.</summary>
    private static Term? ElabHaveProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("have")) return null;
        if (items[1] is not RawTerm.Seq(var binder) || binder.Length != 3
            || binder[0] is not RawTerm.Atom(var name) || binder[1] is not RawTerm.Atom(var op)
            || op is not (":" or ":="))
            throw new KernelException("have binder must be `(NAME : TYPE)` or `(NAME := TERM)`");
        bool inferred = op == ":=";
        if (inferred ? items.Length != 3 : items.Length != 4)
            throw new KernelException("usage: (have (NAME : TYPE) PROOF BODY) or (have (NAME := TERM) BODY)");
        if (scope.Contains(name)) throw new KernelException("have binder may not shadow an existing name");
        Term proof;
        Term ty;
        RawTerm? rawType;
        RawTerm bodyRaw;
        if (inferred)
        {
            proof = ElabTerm(binder[2], scope);
            Env env = facts.AsEnumerable().Reverse().FirstOrDefault(fact => fact.Depth == 0 && fact.Environment is not null)?.Environment ?? new Env();
            ty = Typer.Infer(env, ProofSearchContext(scope, facts), proof, Fuel.Fresh());
            rawType = null;
            bodyRaw = items[2];
        }
        else
        {
            ty = ElabTerm(binder[2], scope);
            proof = ElabProof(items[2], binder[2], scope, facts);
            rawType = binder[2];
            bodyRaw = items[3];
        }
        scope.Add(name);
        int factCount = facts.Count;
        Term body;
        try
        {
            facts.Add(new LocalFact(name, Kernel.Shift(ty, 0, 1), scope.Count, rawType, Value: proof));
            body = ElabProof(bodyRaw, expected, scope, facts);
        }
        finally { facts.RemoveRange(factCount, facts.Count - factCount); scope.RemoveAt(scope.Count - 1); }
        return new Term.Let(name, ty, proof, body);
    }

    /// <summary>Bind an explicitly specialized local function through checked have/Let syntax.</summary>
    private static Term? ElabSpecializeProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom("specialize")) return null;
        if (items.Length < 4 || items[1] is not RawTerm.Atom(var name))
            throw new KernelException("usage: (specialize LOCAL_FUNCTION ARGUMENT... BODY)");
        bool visible = facts.AsEnumerable().Reverse().Any(fact => fact.Name == name && fact.Depth > 0
            && fact.Depth <= scope.Count && scope[fact.Depth - 1] == fact.Name
            && !scope.Skip(fact.Depth).Contains(fact.Name));
        if (!visible) throw new KernelException($"specialize target `{name}` is not a visible local fact");
        string fresh = FreshAnonymousName(raw, scope);
        var application = new RawTerm.Seq(new[] { new RawTerm.Atom("app"), new RawTerm.Atom(name) }
            .Concat(items[2..^1]).ToArray());
        var binder = new RawTerm.Seq([new RawTerm.Atom(fresh), new RawTerm.Atom(":="), application]);
        RawTerm body = SubstituteRawName(items[^1], name, new RawTerm.Atom(fresh));
        return ElabHaveProof(new RawTerm.Seq([new RawTerm.Atom("have"), binder, body]), expected, scope, facts)
            ?? throw new KernelException("internal specialize expansion error");
    }

    /// <summary>Eliminate a dependent pair through Let, fst, and snd.</summary>
    private static Term? ElabObtainProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom("obtain")) return null;
        if (items.Length < 5) throw new KernelException("usage: (obtain (WITNESS : TYPE) (EVIDENCE : BODY) PAIR BODY)");
        if (items.Length > 5)
        {
            RawTerm[] binders = items[1..^2];
            if (binders[^1] is not RawTerm.Seq(var finalBinder) || finalBinder.Length != 3
                || finalBinder[1] is not RawTerm.Atom(":"))
                throw new KernelException("obtain evidence binder must be `(NAME : BODY)`");
            RawTerm nestedType = finalBinder[2];
            for (int i = binders.Length - 2; i >= 1; i--)
                nestedType = new RawTerm.Seq([new RawTerm.Atom("Sigma"), binders[i], nestedType]);
            RawTerm seed = new RawTerm.Seq([raw, expected]);
            string restName = FreshAnonymousName(seed, scope);
            RawTerm restBinder = new RawTerm.Seq([new RawTerm.Atom(restName), new RawTerm.Atom(":"), nestedType]);
            var innerItems = new List<RawTerm> { new RawTerm.Atom("obtain") };
            innerItems.AddRange(items[2..^2]);
            innerItems.Add(new RawTerm.Atom(restName));
            innerItems.Add(items[^1]);
            RawTerm inner = new RawTerm.Seq(innerItems.ToArray());
            RawTerm expanded = new RawTerm.Seq([new RawTerm.Atom("obtain"), items[1], restBinder, items[^2], inner]);
            return ElabObtainProof(expanded, expected, scope, facts)
                ?? throw new KernelException("internal nested obtain expansion error");
        }
        static (string Name, RawTerm Type) Binder(RawTerm raw, string role)
        {
            if (raw is not RawTerm.Seq(var xs) || xs.Length != 3 || xs[1] is not RawTerm.Atom(":" ) || xs[0] is not RawTerm.Atom(var name))
                throw new KernelException($"obtain {role} binder must be `(NAME : TYPE)`");
            return (name, xs[2]);
        }
        var (witnessName, witnessTyRaw) = Binder(items[1], "witness");
        var (evidenceName, evidenceTyRaw) = Binder(items[2], "evidence");
        if (witnessName == evidenceName || scope.Contains(witnessName) || scope.Contains(evidenceName))
            throw new KernelException("obtain binders must be distinct and must not shadow active names");
        if (RawContainsAtom(expected, witnessName) || RawContainsAtom(expected, evidenceName))
            throw new KernelException("obtain binders must not shadow names used by the outer goal");
        RawTerm sigmaRaw = new RawTerm.Seq([new RawTerm.Atom("Sigma"), items[1], evidenceTyRaw]);
        Term sigmaTy = ElabTerm(sigmaRaw, scope);
        Term pair = ElabProof(items[3], sigmaRaw, scope, facts);
        Term witnessTy = ElabTerm(witnessTyRaw, scope);
        string pairName = FreshAnonymousName(raw, scope);
        scope.Add(pairName);
        scope.Add(witnessName);
        Term evidenceTy;
        try { evidenceTy = ElabTerm(evidenceTyRaw, scope); }
        finally { scope.RemoveRange(scope.Count - 2, 2); }
        scope.Add(pairName);
        scope.Add(witnessName);
        scope.Add(evidenceName);
        int factCount = facts.Count;
        Term body;
        try
        {
            facts.Add(new LocalFact(pairName, Kernel.Shift(sigmaTy, 0, 1), scope.Count - 2, sigmaRaw, Value: pair));
            facts.Add(new LocalFact(witnessName, Kernel.Shift(witnessTy, 0, 2), scope.Count - 1, witnessTyRaw,
                Value: new Term.Fst(new Term.Bound(0))));
            facts.Add(new LocalFact(evidenceName, Kernel.Shift(evidenceTy, 0, 1), scope.Count, evidenceTyRaw,
                Value: new Term.Snd(new Term.Bound(1))));
            body = ElabProof(items[4], expected, scope, facts);
        }
        finally { facts.RemoveRange(factCount, facts.Count - factCount); scope.RemoveRange(scope.Count - 3, 3); }
        var evidenceLet = new Term.Let(evidenceName, evidenceTy, new Term.Snd(new Term.Bound(1)), body);
        var witnessLet = new Term.Let(witnessName, Kernel.Shift(witnessTy, 0, 1), new Term.Fst(new Term.Bound(0)), evidenceLet);
        return new Term.Let(pairName, sigmaTy, pair, witnessLet);
    }

    /// <summary>Check at an explicit goal and rely on kernel conversion to the outer goal.</summary>
    private static Term? ElabChangeProof(RawTerm raw, RawTerm _expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom("change")) return null;
        if (items.Length != 3) throw new KernelException("usage: (change GOAL PROOF)");
        Term goalTy = ElabTerm(items[1], scope);
        Term proof = ElabProof(items[2], items[1], scope, facts);
        return new Term.Let("_change_goal", goalTy, proof, new Term.Bound(0));
    }

    private static Term? AutoApplyFrom(Term function, Term functionType, Term targetType,
        Env env, List<string> scope, List<LocalFact> facts, List<string> usedGlobals, int steps, ref int budget)
    {
        Ctx context = ProofSearchContext(scope, facts);
        if (ApplyDefeq(env, context, functionType, targetType)) return function;
        if (steps >= 256 || budget <= 0 || functionType is not Term.Pi(_, var domain, var codomain)) return null;
        foreach (bool directPass in new[] { true, false })
        foreach (LocalFact fact in facts.AsEnumerable().Reverse())
        {
            if (budget <= 0) return null;
            Term factType;
            Term argument;
            if (fact.Depth == 0)
            {
                if (scope.Contains(fact.Name)) continue;
                factType = fact.Type;
                argument = new Term.Const(fact.Name);
            }
            else
            {
                if (fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name
                    || scope.Skip(fact.Depth).Contains(fact.Name)) continue;
                int shift = scope.Count - fact.Depth;
                factType = Kernel.Shift(fact.Type, 0, shift);
                argument = new Term.Bound(shift);
            }
            bool factMatches = ApplyDefeq(env, context, factType, domain);
            if (factMatches != directPass) continue;
            if (budget <= 0) return null;
            budget--;
            Term? proof = directPass
                ? argument
                : factType is Term.Pi && !usedGlobals.Contains(fact.Name)
                    ? RecurseFunctionFact(argument, factType, domain, fact.Name, env, scope, facts, usedGlobals, steps, ref budget)
                    : null;
            if (proof is null) continue;
            Term nextType = Kernel.SubstTop(proof, codomain);
            Term nextFunction = new Term.App(function, proof);
            Term? result = AutoApplyFrom(nextFunction, nextType, targetType, env, scope, facts, usedGlobals, steps + 1, ref budget);
            if (result is not null) return result;
        }
        return null;
    }

    private static bool ApplyDefeq(Env env, Ctx context, Term left, Term right) =>
        Kernel.Defeq(env, context, left, right, Fuel.Fresh());

    private static Term? RecurseFunctionFact(Term function, Term functionType, Term targetType, string name,
        Env env, List<string> scope, List<LocalFact> facts, List<string> usedGlobals, int steps, ref int budget)
    {
        usedGlobals.Add(name);
        int branchBudget = Math.Min(budget, 24);
        int remaining = branchBudget;
        Term? result = InferApplyArguments(function, functionType, targetType, env, scope, facts, usedGlobals, steps + 1, ref remaining)
            ?? AutoApplyFrom(function, functionType, targetType, env, scope, facts, usedGlobals, steps + 1, ref remaining);
        budget -= branchBudget - remaining;
        usedGlobals.RemoveAt(usedGlobals.Count - 1);
        return result;
    }

    private static Term? InferApplyArguments(Term function, Term functionType, Term targetType,
        Env env, List<string> scope, List<LocalFact> facts, List<string> usedGlobals, int initialSteps, ref int budget)
    {
        Ctx context = ProofSearchContext(scope, facts);
        bool Match(Term pattern, Term target, List<(string Name, Term? Value)> holes, int depth)
        {
            if (pattern is Term.Const(var name))
            {
                int index = holes.FindIndex(hole => hole.Name == name);
                if (index >= 0)
                {
                    Term value;
                    try { value = Kernel.Shift(target, 0, -depth); }
                    catch (KernelException) { return false; }
                    if (holes[index].Value is Term previous) return previous == value;
                    holes[index] = (name, value);
                    return true;
                }
            }
            if (ApplyDefeq(env, context, pattern, target)) return true;
            bool structural = (pattern, target) switch
            {
                (Term.App(var f, var a), Term.App(var g, var b)) => Match(f, g, holes, depth) && Match(a, b, holes, depth),
                (Term.NatRec(var m, var z, var s, var n), Term.NatRec(var m2, var z2, var s2, var n2)) => Match(m, m2, holes, depth) && Match(z, z2, holes, depth) && Match(s, s2, holes, depth) && Match(n, n2, holes, depth),
                (Term.Eq(var a, var l, var r), Term.Eq(var b, var m, var n)) => Match(a, b, holes, depth) && Match(l, m, holes, depth) && Match(r, n, holes, depth),
                (Term.Refl(var a, var x), Term.Refl(var b, var y)) => Match(a, b, holes, depth) && Match(x, y, holes, depth),
                (Term.EqRec(var a, var l, var m, var h, var x, var e), Term.EqRec(var a2, var l2, var m2, var h2, var x2, var e2)) => Match(a, a2, holes, depth) && Match(l, l2, holes, depth) && Match(m, m2, holes, depth) && Match(h, h2, holes, depth) && Match(x, x2, holes, depth) && Match(e, e2, holes, depth),
                (Term.EmptyRec(var m, var h), Term.EmptyRec(var m2, var h2)) => Match(m, m2, holes, depth) && Match(h, h2, holes, depth),
                (Term.UnitRec(var m, var h, var u), Term.UnitRec(var m2, var h2, var u2)) => Match(m, m2, holes, depth) && Match(h, h2, holes, depth) && Match(u, u2, holes, depth),
                (Term.Pair(var s, var a, var b), Term.Pair(var s2, var a2, var b2)) => Match(s, s2, holes, depth) && Match(a, a2, holes, depth) && Match(b, b2, holes, depth),
                (Term.Succ(var a), Term.Succ(var b)) => Match(a, b, holes, depth),
                (Term.Fst(var a), Term.Fst(var b)) => Match(a, b, holes, depth),
                (Term.Snd(var a), Term.Snd(var b)) => Match(a, b, holes, depth),
                (Term.Sigma(var a, var b), Term.Sigma(var c, var d)) => Match(a, c, holes, depth) && Match(b, d, holes, depth + 1),
                (Term.Sum(var a, var b), Term.Sum(var c, var d)) => Match(a, c, holes, depth) && Match(b, d, holes, depth),
                (Term.Inl(var s, var a), Term.Inl(var t, var b)) => Match(s, t, holes, depth) && Match(a, b, holes, depth),
                (Term.Inr(var s, var a), Term.Inr(var t, var b)) => Match(s, t, holes, depth) && Match(a, b, holes, depth),
                (Term.SumRec(var m, var l, var r, var s), Term.SumRec(var m2, var l2, var r2, var s2)) => Match(m, m2, holes, depth) && Match(l, l2, holes, depth) && Match(r, r2, holes, depth) && Match(s, s2, holes, depth),
                (Term.Pi(_, var a, var b), Term.Pi(_, var c, var d)) => Match(a, c, holes, depth) && Match(b, d, holes, depth + 1),
                (Term.Lam(_, var a, var b), Term.Lam(_, var c, var d)) => Match(a, c, holes, depth) && Match(b, d, holes, depth + 1),
                (Term.Let(_, var a, var v, var b), Term.Let(_, var c, var w, var d)) => Match(a, c, holes, depth) && Match(v, w, holes, depth) && Match(b, d, holes, depth + 1),
                _ => false
            };
            return structural;
        }

        int arity = 0;
        Term probe = functionType;
        while (probe is Term.Pi(_, _, var next)) { arity++; probe = next; }
        for (int inferredCount = arity; inferredCount >= 1; inferredCount--)
        {
            if (budget <= 0) return null;
            var holes = new List<(string Name, Term? Value)>();
            Term resultType = functionType;
            for (int index = 0; index < arity; index++)
            {
                if (resultType is not Term.Pi(_, _, var codomain)) break;
                string name;
                if (index < inferredCount)
                {
                    name = $"$mini_apply_hole_{index}";
                    holes.Add((name, null));
                }
                else name = $"$mini_apply_rigid_{index}";
                resultType = Kernel.SubstTop(new Term.Const(name), codomain);
            }
            if (!Match(resultType, targetType, holes, 0) || holes.Any(hole => hole.Value is null)) continue;

            Term application = function;
            Term currentType = functionType;
            bool valid = true;
            foreach (var hole in holes)
            {
                if (currentType is not Term.Pi(_, _, var nextType) || hole.Value is not Term argument)
                { valid = false; break; }
                currentType = Kernel.SubstTop(argument, nextType);
                application = new Term.App(application, argument);
            }
            if (!valid) continue;
            Term? applied = AutoApplyFrom(application, currentType, targetType, env, scope, facts, usedGlobals, initialSteps + inferredCount, ref budget);
            if (applied is not null) return applied;
        }
        return null;
    }

    /// <summary>Elaborate explicit theorem application; kernel checks the resulting term.</summary>
    private static Term? ElabApplyProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom("apply")) return null;
        if (items.Length < 2) throw new KernelException("usage: (apply FUNCTION [ARGUMENT...])");
        if (items.Length == 2)
        {
            if (items[1] is not RawTerm.Atom(var name))
                throw new KernelException("automatic apply currently requires a local theorem name");
            LocalFact? functionFact = facts.AsEnumerable().Reverse().FirstOrDefault(fact =>
                fact.Name == name && (fact.Depth == 0
                    ? !scope.Contains(fact.Name)
                    : fact.Depth <= scope.Count && scope[fact.Depth - 1] == fact.Name
                        && !scope.Skip(fact.Depth).Contains(fact.Name)));
            if (functionFact is null) throw new KernelException($"no function `{name}` is available");
            int functionShift = functionFact.Depth == 0 ? 0 : scope.Count - functionFact.Depth;
            Term functionType = functionFact.Depth == 0
                ? functionFact.Type : Kernel.Shift(functionFact.Type, 0, functionShift);
            Term function = functionFact.Depth == 0
                ? new Term.Const(name) : new Term.Bound(functionShift);
            Term targetType = ElabTerm(expected, scope);
            Env env = facts.AsEnumerable().Reverse().FirstOrDefault(fact => fact.Depth == 0 && fact.Environment is not null)?.Environment ?? new Env();
            if (functionType is not Term.Pi)
                throw new KernelException($"local `{name}` does not have a Pi type");
            int budget = 4096;
            var usedGlobals = new List<string> { name };
            return InferApplyArguments(function, functionType, targetType, env, scope, facts, usedGlobals, 0, ref budget)
                ?? AutoApplyFrom(function, functionType, targetType, env, scope, facts, usedGlobals, 0, ref budget)
                ?? throw new KernelException("automatic apply could not match all premises and the goal");
        }
        RawTerm application = items[1];
        for (int i = 2; i < items.Length; i++)
            application = new RawTerm.Seq([new RawTerm.Atom("app"), application, items[i]]);
        return ElabTerm(application, scope);
    }

    /// <summary>Rewrite the left endpoint of an equality goal through EqRec.</summary>
    private static Term? ElabSimpProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom("simp")) return null;
        RawTerm Expand(string closing)
        {
            if (items.Length == 1) return new RawTerm.Atom(closing);
            var chain = new List<RawTerm> { new RawTerm.Atom("rw") };
            chain.AddRange(items[1..]);
            chain.Add(new RawTerm.Atom(closing));
            return new RawTerm.Seq(chain.ToArray());
        }
        try { return ElabProof(Expand("assumption"), expected, new List<string>(scope), new List<LocalFact>(facts)); }
        catch (KernelException) { }
        try { return ElabProof(Expand("rfl"), expected, new List<string>(scope), new List<LocalFact>(facts)); }
        catch (KernelException) { }
        try { return ElabProof(Expand("contradiction"), expected, new List<string>(scope), new List<LocalFact>(facts)); }
        catch (KernelException) { }
        try { return ElabProof(Expand("auto"), expected, new List<string>(scope), new List<LocalFact>(facts)); }
        catch (KernelException) { }
        {
            RawTerm goal = expected;
            var steps = items[1..].ToList();
            var usedNames = new HashSet<string>();
            int rewriteBudget = 4096;
            bool canExtend = true;
            foreach (RawTerm step in items[1..])
            {
                if (step is not RawTerm.Atom(var name)) { canExtend = false; break; }
                LocalFact? explicitFact = facts.LastOrDefault(fact => fact.Name == name);
                if (explicitFact?.RawType is not RawTerm.Seq(var explicitEq) || explicitEq.Length != 4 || explicitEq[0] is not RawTerm.Atom("Eq"))
                { canExtend = false; break; }
                usedNames.Add(name);
                if (TrySimpRewriteGoal(goal, explicitEq, scope, out RawTerm afterExplicit)) goal = afterExplicit;
            }
            if (canExtend) for (int pass = 0; pass < facts.Count; pass++)
            {
                bool changed = false;
                foreach (LocalFact fact in facts.AsEnumerable().Reverse())
                {
                    if (rewriteBudget == 0) break;
                    rewriteBudget--;
                    if (usedNames.Contains(fact.Name)) continue;
                    if (fact.Depth == 0)
                    {
                        if (scope.Contains(fact.Name)) continue;
                    }
                    else if (fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name || scope.Skip(fact.Depth).Contains(fact.Name)
                        || fact.RawType is not null && scope.Skip(fact.Depth).Any(newName => RawContainsFreeAtom(fact.RawType, newName))) continue;
                    if (fact.RawType is not RawTerm.Seq(var eq) || eq.Length != 4 || eq[0] is not RawTerm.Atom("Eq")) continue;
                    if (TrySimpRewriteGoal(goal, eq, scope, out RawTerm next))
                    { goal = next; steps.Add(new RawTerm.Atom(fact.Name)); usedNames.Add(fact.Name); changed = true; }
                    else
                    {
                        RawTerm[] reversed = [eq[0], eq[1], eq[3], eq[2]];
                        if (TrySimpRewriteGoal(goal, reversed, scope, out next))
                        {
                            goal = next;
                            steps.Add(new RawTerm.Seq([
                                new RawTerm.Seq(reversed),
                                new RawTerm.Seq([new RawTerm.Atom("symm"), new RawTerm.Atom(fact.Name)])
                            ]));
                            usedNames.Add(fact.Name);
                            changed = true;
                        }
                    }
                }
                if (!changed || rewriteBudget == 0) break;
            }
            if (steps.Count > 0)
            {
                foreach (string closing in new[] { "assumption", "rfl", "contradiction", "auto" })
                {
                    var chain = new List<RawTerm> { new RawTerm.Atom("rw") };
                    chain.AddRange(steps);
                    chain.Add(new RawTerm.Atom(closing));
                    try { return ElabProof(new RawTerm.Seq(chain.ToArray()), expected, new List<string>(scope), new List<LocalFact>(facts)); }
                    catch (KernelException) { }
                }
            }
        }
        try { return ElabProof(Expand("rfl"), expected, new List<string>(scope), new List<LocalFact>(facts)); }
        catch (KernelException rflError)
        {
            try { return ElabProof(Expand("contradiction"), expected, new List<string>(scope), new List<LocalFact>(facts)); }
            catch (KernelException)
            {
                try { return ElabProof(Expand("auto"), expected, new List<string>(scope), new List<LocalFact>(facts)); }
                catch (KernelException) { throw rflError; }
            }
        }
    }

    private static bool TrySimpRewriteGoal(RawTerm goal, RawTerm[] equality, List<string> scope, out RawTerm rewritten)
    {
        bool equalityGoal = goal is RawTerm.Seq(var goalParts) && goalParts.Length == 4 && goalParts[0] is RawTerm.Atom("Eq");
        if (equalityGoal && goal is RawTerm.Seq(var parts))
        {
            var (lhs, found) = ReplaceRewriteRaw(parts[2], equality[2], equality[3], new List<string>(scope));
            rewritten = found ? new RawTerm.Seq([parts[0], parts[1], lhs, parts[3]]) : goal;
            return found;
        }
        var (result, hit) = ReplaceRewriteRaw(goal, equality[2], equality[3], new List<string>(scope));
        rewritten = result;
        return hit;
    }

    private static Term? ElabRwChainProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom(var head) || head is not ("rw" or "rw-rhs")) return null;
        bool rightSide = head == "rw-rhs";
        if (items.Length < 3)
            throw new KernelException($"usage: ({head} ((Eq B FROM TO) EQUALITY_PROOF)... BODY)");
        RawTerm expanded = items[^1];
        for (int i = items.Length - 2; i >= 1; i--)
        {
            RawTerm stepType;
            RawTerm proof;
            if (items[i] is RawTerm.Seq(var pair) && pair.Length == 2)
            {
                stepType = pair[0];
                proof = pair[1];
            }
            else if (items[i] is RawTerm.Atom(var name))
            {
                LocalFact? fact = facts.LastOrDefault(candidate => candidate.Name == name);
                if (fact is null) throw new KernelException($"rw equality `{name}` is not a local fact");
                stepType = fact.RawType ?? throw new KernelException($"rw equality `{name}` needs an explicit type");
                if (fact.Depth > scope.Count || scope.Skip(fact.Depth).Any(newName => RawContainsFreeAtom(stepType, newName)))
                    throw new KernelException($"rw equality `{name}` is shadowed; use an explicit typed step");
                proof = new RawTerm.Atom(name);
            }
            else throw new KernelException("rw steps must be an equality name or `((Eq B FROM TO) EQUALITY_PROOF)`");
            if (stepType is not RawTerm.Seq(var eq) || eq.Length != 4 || eq[0] is not RawTerm.Atom("Eq"))
                throw new KernelException("rw step needs an equality type `(Eq B FROM TO)`");
            expanded = new RawTerm.Seq([new RawTerm.Atom(rightSide ? "rewrite-rhs" : "rewrite"), stepType, proof, expanded]);
        }
        return ElabProof(expanded, expected, scope, facts);
    }

    private static Term? ElabRewriteProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom(var head) || head is not ("rewrite" or "rewrite-rhs")) return null;
        bool rightSide = head == "rewrite-rhs";
        if (items.Length != 4) throw new KernelException("usage: (rewrite (Eq B FROM TO) EQUALITY_PROOF BODY)");
        Term stepTy;
        if (items[1] is not RawTerm.Seq(var step) || step.Length != 4 || step[0] is not RawTerm.Atom("Eq"))
            throw new KernelException("rewrite expects an explicit `(Eq B FROM TO)` step");
        stepTy = ElabTerm(step[1], scope);
        Term from = ElabTerm(step[2], scope);
        Term to = ElabTerm(step[3], scope);
        ElabProof(items[2], items[1], scope, facts);
        bool equalityGoal = expected is RawTerm.Seq(var eqGoal) && eqGoal.Length == 4 && eqGoal[0] is RawTerm.Atom("Eq");
        int? selected = equalityGoal ? rightSide ? 3 : 2 : null;
        RawTerm source = selected is int selectedIndex ? ((RawTerm.Seq)expected).Items[selectedIndex] : expected;
        (RawTerm rewrittenRaw, bool rawFound) = ReplaceRewriteRaw(source, step[2], step[3], scope);
        if (!rawFound) throw new KernelException("rewrite FROM does not occur in the goal");
        RawTerm bodyGoal;
        if (selected is int bodyIndex)
        {
            RawTerm[] bodyItems = ((RawTerm.Seq)expected).Items.ToArray();
            bodyItems[bodyIndex] = rewrittenRaw;
            bodyGoal = new RawTerm.Seq(bodyItems);
        }
        else bodyGoal = rewrittenRaw;
        Term body = ElabProof(items[3], bodyGoal, scope, facts);
        Term reversed = ElabSymmProof(new RawTerm.Seq([new RawTerm.Atom("symm"), items[2]]),
            new RawTerm.Seq([new RawTerm.Atom("Eq"), step[1], step[3], step[2]]), scope, facts)
            ?? throw new KernelException("internal rewrite symmetry error");
        var seed = new RawTerm.Seq([expected, step[2], step[3]]);
        string targetName = FreshAnonymousName(seed, scope);
        var targetRaw = new RawTerm.Atom(targetName);
        RawTerm motiveSource = selected is int motiveIndex ? ((RawTerm.Seq)expected).Items[motiveIndex] : expected;
        (RawTerm motiveRaw, bool motiveFound) result;
        scope.Add(targetName);
        string proofName = FreshAnonymousName(seed, scope);
        scope.Add(proofName);
        try { result = ReplaceRewriteRaw(motiveSource, step[2], targetRaw, scope); }
        finally { scope.RemoveRange(scope.Count - 2, 2); }
        if (!result.motiveFound) throw new KernelException("rewrite FROM does not occur in the goal");
        RawTerm motiveGoal;
        if (selected is int motiveGoalIndex)
        {
            RawTerm[] goalItems = ((RawTerm.Seq)expected).Items.ToArray();
            goalItems[motiveGoalIndex] = result.motiveRaw;
            motiveGoal = new RawTerm.Seq(goalItems);
        }
        else motiveGoal = result.motiveRaw;
        Term motiveType;
        scope.Add(targetName);
        scope.Add(proofName);
        try { motiveType = ElabTerm(motiveGoal, scope); }
        finally { scope.RemoveRange(scope.Count - 2, 2); }
        var motive = new Term.Lam(targetName, Kernel.Shift(stepTy, 0, 1),
            new Term.Lam("_rewrite_eq",
                new Term.Eq(Kernel.Shift(stepTy, 0, 1), Kernel.Shift(to, 0, 1), new Term.Bound(0)),
                motiveType));
        return new Term.EqRec(stepTy, to, motive, body, from, reversed);
    }

    private static (RawTerm, bool) ReplaceRewriteRaw(RawTerm raw, RawTerm fromRaw, RawTerm toRaw, List<string> scope)
    {
        if (RawTermsEqual(raw, fromRaw)) return (toRaw, true);
        if (raw is not RawTerm.Seq(var items)) return (raw, false);
        string head = items.Length > 0 && items[0] is RawTerm.Atom(var h) ? h : "";
        if (items.Length == 3 && head is ("lam" or "pi" or "Sigma" or "Prop.Forall" or "Prop.Exists") &&
            items[1] is RawTerm.Seq(var binder) && binder.Length == 3 && binder[0] is RawTerm.Atom(var name))
        {
            var (domain, domainFound) = ReplaceRewriteRaw(binder[2], fromRaw, toRaw, scope);
            var newBinder = new RawTerm.Seq([binder[0], binder[1], domain]);
            bool capture = RawContainsAtom(fromRaw, name) || RawContainsAtom(toRaw, name);
            scope.Add(name);
            (RawTerm body, bool bodyFound) result;
            try { result = capture ? (items[2], false) : ReplaceRewriteRaw(items[2], fromRaw, toRaw, scope); }
            finally { scope.RemoveAt(scope.Count - 1); }
            return (new RawTerm.Seq([items[0], newBinder, result.body]), domainFound || result.bodyFound);
        }
        if (head == "let") return (raw, false);
        bool found = false;
        var replaced = items.Select(item =>
        {
            var (result, hit) = ReplaceRewriteRaw(item, fromRaw, toRaw, scope);
            found |= hit;
            return result;
        }).ToArray();
        return (new RawTerm.Seq(replaced), found);
    }

    /// <summary>Compare parsed syntax trees structurally; record equality on Seq arrays is reference based.</summary>
    private static bool RawTermsEqual(RawTerm left, RawTerm right) => (left, right) switch
    {
        (RawTerm.Atom(var a), RawTerm.Atom(var b)) => a == b,
        (RawTerm.Seq(var a), RawTerm.Seq(var b)) => a.Length == b.Length
            && a.Zip(b).All(pair => RawTermsEqual(pair.First, pair.Second)),
        _ => false
    };

    /// <summary>Elaborate conjunction introduction through its Sigma encoding.</summary>
    private static Term? ElabSplitProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("split"))
            return null;
        if (items.Length != 3)
            throw new KernelException("usage: (split LEFT_PROOF RIGHT_PROOF)");
        if (expected is not RawTerm.Seq(var parts) || parts.Length != 3
            || parts[0] is not RawTerm.Atom("Prop.And"))
            throw new KernelException("split proof expects a `(Prop.And LEFT RIGHT)` goal");
        Term sigmaTy = ElabTerm(expected, scope);
        Term left = ElabProof(items[1], parts[1], scope, facts);
        Term right = ElabProof(items[2], parts[2], scope, facts);
        return new Term.Pair(sigmaTy, left, right);
    }

    /// <summary>Elaborate existential introduction through the Sigma pair constructor.</summary>
    private static Term? ElabExistsProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("exists"))
            return null;
        if (items.Length != 3)
            throw new KernelException("usage: (exists WITNESS PROOF)");
        if (expected is not RawTerm.Seq(var expectedItems) || expectedItems.Length != 3
            || expectedItems[0] is not RawTerm.Atom("Prop.Exists"))
            throw new KernelException("exists proof expects a `(Prop.Exists (x : A) BODY)` goal");
        if (expectedItems[1] is not RawTerm.Seq(var binder) || binder.Length != 3
            || binder[0] is not RawTerm.Atom(var binderName))
            throw new KernelException("exists goal binder must be `(NAME : TYPE)`");
        Term sigmaTy = ElabTerm(expected, scope);
        Term witness = ElabTerm(items[1], scope);
        RawTerm proofGoal = SubstituteRawName(expectedItems[2], binderName, items[1]);
        Term proof = ElabProof(items[2], proofGoal, scope, facts);
        return new Term.Pair(sigmaTy, witness, proof);
    }

    /// <summary>Build a dependent pair from its expected Sigma goal.</summary>
    private static Term? ElabSigmaConstructorProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("constructor")) return null;
        if (items.Length != 3) throw new KernelException("usage: (constructor WITNESS EVIDENCE)");
        if (expected is RawTerm.Seq(var conjunction) && conjunction.Length == 3
            && conjunction[0] is RawTerm.Atom("Prop.And"))
            return ElabSplitProof(new RawTerm.Seq([new RawTerm.Atom("split"), items[1], items[2]]), expected, scope, facts);
        if (expected is not RawTerm.Seq(var sigma) || sigma.Length != 3
            || sigma[0] is not RawTerm.Atom("Sigma"))
            throw new KernelException("constructor expects a conjunction or Sigma goal");
        if (sigma[1] is not RawTerm.Seq(var binder) || binder.Length != 3
            || binder[0] is not RawTerm.Atom(var name))
            throw new KernelException("Sigma goal binder must be `(NAME : TYPE)`");
        RawTerm proofGoal = SubstituteRawName(sigma[2], name, items[1]);
        Term sigmaTy = ElabTerm(expected, scope);
        Term witness = ElabTerm(items[1], scope);
        Term proof = ElabProof(items[2], proofGoal, scope, facts);
        return new Term.Pair(sigmaTy, witness, proof);
    }

    /// <summary>Elaborate disjunction introduction through Sum injections.</summary>
    private static Term? ElabOrIntroProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom(var head) || head is not ("left" or "right"))
            return null;
        if (items.Length != 2)
            throw new KernelException("usage: (left PROOF) or (right PROOF)");
        if (expected is not RawTerm.Seq(var parts) || parts.Length != 3
            || parts[0] is not RawTerm.Atom(var expectedHead)
            || expectedHead is not ("Prop.Or" or "Sum"))
            throw new KernelException("left/right proof expects a `(Prop.Or LEFT RIGHT)` or `(Sum LEFT RIGHT)` goal");
        Term sumTy = ElabTerm(expected, scope);
        Term value = ElabProof(items[1], parts[head == "left" ? 1 : 2], scope, facts);
        return head == "left"
            ? new Term.Inl(sumTy, value)
            : new Term.Inr(sumTy, value);
    }

    /// <summary>Elaborate empty elimination into any expected goal.</summary>
    private static Term? ElabAbsurdProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0
            || items[0] is not RawTerm.Atom("absurd"))
            return null;
        if (items.Length != 2)
            throw new KernelException("usage: (absurd EMPTY_PROOF)");
        Term target = ElabTerm(expected, scope);
        Term emptyProof = ElabProof(items[1], new RawTerm.Atom("Empty"), scope, facts);
        return new Term.EmptyRec(target, emptyProof);
    }

    private static Ctx ProofSearchContext(List<string> scope, List<LocalFact> facts)
    {
        Ctx context = Ctx.Empty;
        for (int index = 0; index < scope.Count; index++)
        {
            int depth = index + 1;
            LocalFact? fact = facts.LastOrDefault(candidate => candidate.Depth == depth && candidate.Name == scope[index]);
            if (fact is null) return Ctx.Empty;
            try { context = context.Extended(Kernel.Shift(fact.Type, 0, -1), fact.Value); }
            catch (KernelException) { return Ctx.Empty; }
        }
        return context;
    }

    private static Term? ElabAssumptionProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Atom("assumption")) return null;
        Term expectedType = ElabTerm(expected, scope);
        Env env = facts.AsEnumerable().Reverse().FirstOrDefault(fact => fact.Depth == 0 && fact.Environment is not null)?.Environment ?? new Env();
        Ctx context = ProofSearchContext(scope, facts);
        for (int i = facts.Count - 1; i >= 0; i--)
        {
            LocalFact fact = facts[i];
            if (fact.Depth <= 0 || fact.Depth > scope.Count
                || scope[fact.Depth - 1] != fact.Name
                || scope.Skip(fact.Depth).Contains(fact.Name)) continue;
            int shift = scope.Count - fact.Depth;
            Term candidateType = Kernel.Shift(fact.Type, 0, shift);
            if (Kernel.Defeq(env, context, candidateType, expectedType, Fuel.Fresh())) return new Term.Bound(shift);
        }
        throw new KernelException("no local assumption has the expected type");
    }

    /// <summary>Eliminate a local Empty proof or apply a checked refutation theorem.</summary>
    private static Term? ElabContradictionProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Atom("contradiction")) return null;
        Term target = ElabTerm(expected, scope);
        Env env = facts.AsEnumerable().Reverse().FirstOrDefault(fact => fact.Depth == 0 && fact.Environment is not null)?.Environment ?? new Env();
        Ctx context = ProofSearchContext(scope, facts);
        for (int i = facts.Count - 1; i >= 0; i--)
        {
            LocalFact fact = facts[i];
            if (fact.Depth <= 0 || fact.Depth > scope.Count
                || scope[fact.Depth - 1] != fact.Name
                || scope.Skip(fact.Depth).Contains(fact.Name)) continue;
            int shift = scope.Count - fact.Depth;
            Term candidateType = Kernel.Shift(fact.Type, 0, shift);
            if (Kernel.Defeq(env, context, candidateType, new Term.Empty(), Fuel.Fresh()))
                return new Term.EmptyRec(target, new Term.Bound(shift));
        }
        foreach (LocalFact fact in facts.AsEnumerable().Reverse())
        {
            Term functionType;
            Term function;
            if (fact.Depth == 0)
            {
                if (scope.Contains(fact.Name)) continue;
                functionType = fact.Type;
                function = new Term.Const(fact.Name);
            }
            else
            {
                if (fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name
                    || scope.Skip(fact.Depth).Contains(fact.Name)) continue;
                int shift = scope.Count - fact.Depth;
                functionType = Kernel.Shift(fact.Type, 0, shift);
                function = new Term.Bound(shift);
            }
            if (functionType is not Term.Pi) continue;
            int budget = 4096;
            var usedGlobals = new List<string> { fact.Name };
            Term? proof = AutoApplyFrom(function, functionType, new Term.Empty(), env, scope, facts,
                usedGlobals, 0, ref budget);
            if (proof is not null) return new Term.EmptyRec(target, proof);
        }
        throw new KernelException("no local contradiction proves Empty");
    }

    private static Term? ElabSimpInProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom("simp-in")) return null;
        if (items.Length != 3 || items[1] is not RawTerm.Atom(var targetName))
            throw new KernelException("usage: (simp-in LOCAL_FACT BODY)");
        LocalFact? target = facts.LastOrDefault(fact => fact.Name == targetName && fact.Depth > 0
            && fact.Depth <= scope.Count && scope[fact.Depth - 1] == fact.Name
            && !scope.Skip(fact.Depth).Contains(fact.Name)
            && (fact.RawType is not null && !scope.Skip(fact.Depth).Any(newName => RawContainsFreeAtom(fact.RawType, newName))));
        if (target?.RawType is null) throw new KernelException($"simp-in target `{targetName}` is not a visible typed local fact");
        RawTerm goal = target.RawType;
        var steps = new List<string>();
        var usedNames = new HashSet<string>();
        int budget = 4096;
        for (int pass = 0; pass < facts.Count; pass++)
        {
            bool changed = false;
            foreach (LocalFact fact in facts.AsEnumerable().Reverse())
            {
                if (budget == 0) break;
                budget--;
                if (fact.Name == targetName || usedNames.Contains(fact.Name)) continue;
                if (fact.Depth == 0)
                {
                    if (scope.Contains(fact.Name)) continue;
                }
                else if (fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name
                    || scope.Skip(fact.Depth).Contains(fact.Name)
                    || fact.RawType is not null && scope.Skip(fact.Depth).Any(newName => RawContainsFreeAtom(fact.RawType, newName))) continue;
                if (fact.RawType is not RawTerm.Seq(var eq) || eq.Length != 4 || eq[0] is not RawTerm.Atom("Eq")) continue;
                var (forward, found) = ReplaceRewriteRaw(goal, eq[2], eq[3], new List<string>(scope));
                RawTerm? rewritten = found ? forward : null;
                if (!found)
                {
                    var (backward, reverseFound) = ReplaceRewriteRaw(goal, eq[3], eq[2], new List<string>(scope));
                    if (reverseFound) rewritten = backward;
                }
                if (rewritten is not null)
                { goal = rewritten; steps.Add(fact.Name); usedNames.Add(fact.Name); changed = true; }
            }
            if (!changed || budget == 0) break;
        }
        RawTerm expanded = items[2];
        foreach (string equality in steps.AsEnumerable().Reverse())
            expanded = new RawTerm.Seq([new RawTerm.Atom("rw-in"), new RawTerm.Atom(targetName), new RawTerm.Atom(equality), expanded]);
        return ElabProof(expanded, expected, new List<string>(scope), new List<LocalFact>(facts));
    }

    /// <summary>
    /// Simplify visible local facts through checked rw-in transports, then
    /// simplify the goal using the resulting context. The kernel checks every
    /// generated transport and the final proof.
    /// </summary>
    private static Term? ElabSimpAllProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length != 1 || items[0] is not RawTerm.Atom("simp_all")) return null;
        RawTerm expanded = new RawTerm.Seq([new RawTerm.Atom("simp")]);
        int count = 0;
        foreach (LocalFact fact in facts)
        {
            if (count >= 128) break;
            if (fact.Depth == 0 || fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name
                || scope.Skip(fact.Depth).Contains(fact.Name)
                || RawContainsFreeAtom(expected, fact.Name) || fact.RawType is null
                || fact.RawType is RawTerm.Seq(var factType) && factType.Length == 4 && factType[0] is RawTerm.Atom("Eq")) continue;
            expanded = new RawTerm.Seq([new RawTerm.Atom("simp-in"), new RawTerm.Atom(fact.Name), expanded]);
            count++;
        }
        return ElabProof(expanded, expected, new List<string>(scope), new List<LocalFact>(facts));
    }

    private static Term? ElabRwInProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Seq(var items) || items.Length == 0 || items[0] is not RawTerm.Atom("rw-in")) return null;
        if (items.Length != 4 || items[1] is not RawTerm.Atom(var targetName) || items[2] is not RawTerm.Atom(var eqName))
            throw new KernelException("usage: (rw-in LOCAL_FACT EQUALITY_FACT BODY)");
        if (RawContainsFreeAtom(expected, targetName))
            throw new KernelException("rw-in cannot rewrite a fact used in the outer goal");
        LocalFact? target = facts.LastOrDefault(fact => fact.Name == targetName && fact.Depth > 0
            && fact.Depth <= scope.Count && scope[fact.Depth - 1] == fact.Name
            && !scope.Skip(fact.Depth).Contains(fact.Name)
            && (fact.RawType is null || !scope.Skip(fact.Depth).Any(newName => RawContainsFreeAtom(fact.RawType, newName))));
        if (target is null) throw new KernelException($"rw-in target `{targetName}` is not a visible local fact");
        RawTerm targetType = target.RawType ?? throw new KernelException("rw-in target needs a surface type");
        LocalFact? equality = facts.LastOrDefault(fact => fact.Name == eqName
            && (fact.Depth == 0 && !scope.Contains(fact.Name)
                || fact.Depth > 0 && fact.Depth <= scope.Count && scope[fact.Depth - 1] == fact.Name
                    && !scope.Skip(fact.Depth).Contains(fact.Name)
                    && (fact.RawType is null || !scope.Skip(fact.Depth).Any(newName => RawContainsFreeAtom(fact.RawType, newName)))));
        if (equality?.RawType is not RawTerm.Seq(var eq) || eq.Length != 4 || eq[0] is not RawTerm.Atom("Eq"))
            throw new KernelException("rw-in equality must be visible and have type `(Eq A FROM TO)`");
        RawTerm newRawType;
        RawTerm stepType;
        RawTerm equalityProof;
        var (forwardType, forwardFound) = ReplaceRewriteRaw(targetType, eq[2], eq[3], new List<string>(scope));
        if (forwardFound)
        {
            newRawType = forwardType;
            stepType = new RawTerm.Seq([eq[0], eq[1], eq[3], eq[2]]);
            equalityProof = new RawTerm.Seq([new RawTerm.Atom("symm"), new RawTerm.Atom(eqName)]);
        }
        else
        {
            var (reverseType, reverseFound) = ReplaceRewriteRaw(targetType, eq[3], eq[2], new List<string>(scope));
            if (!reverseFound) throw new KernelException("neither equality endpoint occurs in the local fact type");
            newRawType = reverseType;
            stepType = equality.RawType;
            equalityProof = new RawTerm.Atom(eqName);
        }
        if (RawContainsFreeAtom(newRawType, targetName))
            throw new KernelException("rw-in would capture the rewritten fact name");
        var rewrite = new RawTerm.Seq([new RawTerm.Atom("rewrite"), stepType, equalityProof, new RawTerm.Atom(targetName)]);
        Term proof = ElabProof(rewrite, newRawType, new List<string>(scope), new List<LocalFact>(facts));
        Term newType = ElabTerm(newRawType, scope);
        var bodyScope = new List<string>(scope) { targetName };
        var bodyFacts = new List<LocalFact>(facts)
        {
            new LocalFact(targetName, Kernel.Shift(newType, 0, 1), bodyScope.Count, newRawType, Value: proof)
        };
        Term body = ElabProof(items[3], expected, bodyScope, bodyFacts);
        return new Term.Let(targetName, newType, proof, body);
    }

    private static Term? ElabAutoProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is not RawTerm.Atom("auto") && !(raw is RawTerm.Seq(var items)
            && items.Length == 1 && items[0] is RawTerm.Atom("auto"))) return null;
        string? ConclusionHead(Term type) => type switch
        {
            Term.Pi(_, _, var body) => ConclusionHead(body),
            Term.App(var function, _) => ConclusionHead(function),
            Term.Const(var name) => name,
            Term.Eq => "Eq",
            _ => null
        };
        Term target = ElabTerm(expected, scope);
        string? targetHead = ConclusionHead(target);
        Env env = facts.AsEnumerable().Reverse().FirstOrDefault(fact => fact.Environment is not null)?.Environment ?? new Env();
        Ctx context = ProofSearchContext(scope, facts);
        Term? TryCandidate(RawTerm candidate)
        {
            try
            {
                Term proof = ElabProof(candidate, expected, new List<string>(scope), new List<LocalFact>(facts));
                Typer.Check(env, context, proof, target, Fuel.Fresh());
                return proof;
            }
            catch (KernelException) { return null; }
        }
        if (expected is RawTerm.Seq(var piGoal) && piGoal.Length == 3
            && piGoal[0] is RawTerm.Atom("pi" or "Prop.Forall"))
        {
            Term? proof = TryCandidate(new RawTerm.Seq([new RawTerm.Atom("intro"), new RawTerm.Atom("auto")]));
            if (proof is not null) return proof;
        }
        if (expected is RawTerm.Seq(var sumGoal) && sumGoal.Length == 3
            && sumGoal[0] is RawTerm.Atom("Sum" or "Prop.Or"))
        {
            foreach (string branch in new[] { "left", "right" })
            {
                Term? proof = TryCandidate(new RawTerm.Seq([new RawTerm.Atom(branch), new RawTerm.Atom("auto")]));
                if (proof is not null) return proof;
            }
        }
        if (expected is RawTerm.Seq(var pairGoal) && pairGoal.Length == 3
            && pairGoal[0] is RawTerm.Atom("Sigma" or "Prop.And"))
        {
            Term? proof = TryCandidate(new RawTerm.Seq([new RawTerm.Atom("constructor"),
                new RawTerm.Atom("auto"), new RawTerm.Atom("auto")]));
            if (proof is not null) return proof;
        }
        if (expected is RawTerm.Atom("Unit"))
        {
            Term? proof = TryCandidate(new RawTerm.Atom("star"));
            if (proof is not null) return proof;
        }
        foreach (string primitive in new[] { "rfl", "assumption", "contradiction" })
        {
            Term? proof = TryCandidate(new RawTerm.Atom(primitive));
            if (proof is not null) return proof;
        }
        int exactCount = 0;
        foreach (LocalFact fact in facts.AsEnumerable().Reverse())
        {
            if (exactCount++ >= 4096) break;
            Term proof, proofType;
            if (fact.Depth == 0)
            {
                if (scope.Contains(fact.Name)) continue;
                proof = new Term.Const(fact.Name);
                proofType = fact.Type;
            }
            else
            {
                if (fact.Depth > scope.Count || scope[fact.Depth - 1] != fact.Name
                    || scope.Skip(fact.Depth).Contains(fact.Name)) continue;
                int shift = scope.Count - fact.Depth;
                proof = new Term.Bound(shift);
                proofType = Kernel.Shift(fact.Type, 0, shift);
            }
            if (Kernel.Defeq(env, context, proofType, target, Fuel.Fresh())) return proof;
        }
        int tried = 0;
        foreach (LocalFact fact in facts.AsEnumerable().Reverse())
        {
            if (tried >= 64) break;
            string? candidateHead = ConclusionHead(fact.Type);
            if (targetHead is not null && candidateHead is not null && targetHead != candidateHead) continue;
            tried++;
            RawTerm candidate = new RawTerm.Seq([new RawTerm.Atom("apply"), new RawTerm.Atom(fact.Name)]);
            Term? proof = TryCandidate(candidate);
            if (proof is not null) return proof;
        }
        throw new KernelException("auto could not find a proof within its bounded search");
    }

    private static Term ElabProof(RawTerm raw, RawTerm expected, List<string> scope, List<LocalFact> facts)
    {
        if (raw is RawTerm.Seq(var exactItems) && exactItems.Length > 0
            && exactItems[0] is RawTerm.Atom("exact"))
        {
            if (exactItems.Length != 2) throw new KernelException("usage: (exact TERM)");
            return ElabTerm(exactItems[1], scope);
        }
        Term? elaborated = ElabSimpAllProof(raw, expected, scope, facts)
            ?? ElabSimpInProof(raw, expected, scope, facts)
            ?? ElabRwInProof(raw, expected, scope, facts)
            ?? ElabContradictionProof(raw, expected, scope, facts)
            ?? ElabAutoProof(raw, expected, scope, facts)
            ?? ElabAssumptionProof(raw, expected, scope, facts)
            ?? ElabIntroProof(raw, expected, scope, facts)
            ?? ElabByCasesProof(raw, expected, scope, facts)
            ?? ElabByContraProof(raw, expected, scope, facts)
            ?? ElabSumFactCasesProof(raw, expected, scope, facts)
            ?? ElabNatFactCasesProof(raw, expected, scope, facts)
            ?? ElabEqualityCasesProof(raw, expected, scope, facts)
            ?? ElabSumCasesProof(raw, expected, scope, facts)
            ?? ElabUnitCasesProof(raw, expected, scope, facts)
            ?? ElabUnitFactCasesProof(raw, expected, scope, facts)
            ?? ElabEmptyCasesProof(raw, expected, scope)
            ?? ElabLocalInductionProof(raw, expected, scope, facts)
            ?? ElabInductionProof(raw, expected, scope, facts)
            ?? ElabStrongInductionProof(raw, expected, scope, facts)
            ?? ElabNatCasesProof(raw, expected, scope, facts)
            ?? ElabOmegaProof(raw, expected, scope, facts)
            ?? ElabNormNumProof(raw, expected, scope, facts)
            ?? ElabRingProof(raw, expected, scope, facts)
            ?? ElabRflProof(raw, expected, scope, facts)
            ?? ElabSymmProof(raw, expected, scope, facts)
            ?? ElabTransProof(raw, expected, scope, facts)
            ?? ElabCalcProof(raw, expected, scope, facts)
            ?? ElabSpecializeProof(raw, expected, scope, facts)
            ?? ElabHaveProof(raw, expected, scope, facts)
            ?? ElabObtainProof(raw, expected, scope, facts)
            ?? ElabChangeProof(raw, expected, scope, facts)
            ?? ElabSimpProof(raw, expected, scope, facts)
            ?? ElabRwChainProof(raw, expected, scope, facts)
            ?? ElabApplyProof(raw, expected, scope, facts)
            ?? ElabRewriteProof(raw, expected, scope, facts)
            ?? ElabSplitProof(raw, expected, scope, facts)
            ?? ElabSigmaConstructorProof(raw, expected, scope, facts)
            ?? ElabOrIntroProof(raw, expected, scope, facts)
            ?? ElabExistsProof(raw, expected, scope, facts)
            ?? ElabAbsurdProof(raw, expected, scope, facts);
        return elaborated ?? ElabTerm(raw, scope);
    }

    /// Elaborate a whole source file, checking each declaration in order.
    /// Returns the environment plus one log line per declaration.
    public static (Env Env, List<string> Log) ElaborateSource(string src)
    {
        List<RawDecl> decls = ParseFile(src);
        var env = new Env();
        var log = new List<string>();
        var globalFacts = new List<LocalFact>();
        for (int i = 0; i < decls.Count; i++)
        {
            int tag = i + 1;
            try
            {
                switch (decls[i])
                {
                    case RawDecl.Axiom(var name, var tyRaw):
                    {
                        Term ty = ElabTerm(tyRaw, new List<string>());
                        env.PushAxiom(name, ty);
                        globalFacts.Add(new LocalFact(name, ty, 0, tyRaw, env));
                        log.Add($"{tag}: ok axiom {name}");
                        break;
                    }
                    case RawDecl.Def(var name, var tyRaw, var bodyRaw):
                    {
                        Term ty = ElabTerm(tyRaw, new List<string>());
                        Term body = ElabProof(bodyRaw, tyRaw, new List<string>(), new List<LocalFact>(globalFacts));
                        env.PushDef(name, ty, body);
                        globalFacts.Add(new LocalFact(name, ty, 0, tyRaw, env));
                        log.Add($"{tag}: ok def {name}");
                        break;
                    }
                    case RawDecl.Check(var termRaw, var tyRaw):
                    {
                        Term term = ElabProof(termRaw, tyRaw, new List<string>(), new List<LocalFact>(globalFacts));
                        Term ty = ElabTerm(tyRaw, new List<string>());
                        Typer.Check(env, Ctx.Empty, term, ty, Fuel.Fresh());
                        log.Add($"{tag}: ok check");
                        break;
                    }
                }
            }
            catch (KernelException e)
            {
                throw new KernelException($"declaration {tag}: {e.Message}");
            }
        }
        return (env, log);
    }
}
