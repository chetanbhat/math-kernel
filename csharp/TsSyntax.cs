namespace MiniKernel;

/// <summary>
/// TypeScript-like surface syntax frontend: the C# port of Rust
/// <c>src/ts_syntax.rs</c>, whose module docs carry the rationale. It parses
/// the notation defined in <c>TYPESCRIPT_SYNTAX.md</c> and desugars it to the
/// <c>RawTerm</c>/<c>RawDecl</c> AST the elaborator consumes, so elaboration
/// and checking are shared. Arity and shape errors still come from the
/// existing <c>usage: ...</c> strings.
/// </summary>
public static class TsSyntax
{
    private enum Mode { Type, Term }

    private abstract record Tok
    {
        public sealed record Ident(string Text) : Tok;
        public sealed record Num(string Text) : Tok;
        public sealed record LParen : Tok;
        public sealed record RParen : Tok;
        public sealed record LBrace : Tok;
        public sealed record RBrace : Tok;
        public sealed record Colon : Tok;
        public sealed record Semi : Tok;
        public sealed record Comma : Tok;
        public sealed record Eq : Tok;
        public sealed record Arrow : Tok;
    }

    private static bool IsIdentStart(char c) =>
        (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z')
        || c == '_' || c == '.' || c == '\'' || c == '?' || c == '!'
        || c == '-' || c == '+';

    private static bool IsIdentContinue(char c) =>
        IsIdentStart(c) || (c >= '0' && c <= '9');

    private static List<Tok> Lex(string src)
    {
        var toks = new List<Tok>();
        int i = 0;
        while (i < src.Length)
        {
            char c = src[i];
            if (char.IsWhiteSpace(c))
            {
                i++;
            }
            else if (c == '/' && i + 1 < src.Length && src[i + 1] == '/')
            {
                while (i < src.Length && src[i] != '\n') i++;
            }
            else if (c == '/' && i + 1 < src.Length && src[i + 1] == '*')
            {
                i += 2;
                bool closed = false;
                while (i + 1 < src.Length)
                {
                    if (src[i] == '*' && src[i + 1] == '/')
                    {
                        closed = true;
                        i += 2;
                        break;
                    }
                    i++;
                }
                if (!closed) throw new KernelException("unterminated `/*` comment");
            }
            else if (c == '(') { toks.Add(new Tok.LParen()); i++; }
            else if (c == ')') { toks.Add(new Tok.RParen()); i++; }
            else if (c == '{') { toks.Add(new Tok.LBrace()); i++; }
            else if (c == '}') { toks.Add(new Tok.RBrace()); i++; }
            else if (c == ':') { toks.Add(new Tok.Colon()); i++; }
            else if (c == ';') { toks.Add(new Tok.Semi()); i++; }
            else if (c == ',') { toks.Add(new Tok.Comma()); i++; }
            else if (c == '=')
            {
                if (i + 1 < src.Length && src[i + 1] == '>')
                {
                    toks.Add(new Tok.Arrow());
                    i += 2;
                }
                else
                {
                    toks.Add(new Tok.Eq());
                    i++;
                }
            }
            else if ((c >= '0' && c <= '9') || (c == '+' && i + 1 < src.Length && src[i + 1] >= '0' && src[i + 1] <= '9'))
            {
                int j = i;
                if (src[j] == '+') j++;
                while (j < src.Length && src[j] >= '0' && src[j] <= '9') j++;
                toks.Add(new Tok.Num(src[i..j]));
                i = j;
            }
            else if (IsIdentStart(c))
            {
                int j = i;
                while (j < src.Length && IsIdentContinue(src[j])) j++;
                toks.Add(new Tok.Ident(src[i..j]));
                i = j;
            }
            else
            {
                throw new KernelException($"unexpected character `{c}`");
            }
        }
        return toks;
    }

    private static string Renamed(string head) => head switch
    {
        "strongInduction" => "strong_induction",
        "byCases" => "by_cases",
        "byContra" => "by_contra",
        "rewriteRhs" => "rewrite-rhs",
        "rwRhs" => "rw-rhs",
        "rwIn" => "rw-in",
        "simpIn" => "simp-in",
        "simpAll" => "simp_all",
        "normNum" => "norm_num",
        _ => head,
    };

    private static string Unrenamed(string head) => head switch
    {
        "strong_induction" => "strongInduction",
        "by_cases" => "byCases",
        "by_contra" => "byContra",
        "rewrite-rhs" => "rewriteRhs",
        "rw-rhs" => "rwRhs",
        "rw-in" => "rwIn",
        "simp-in" => "simpIn",
        "simp_all" => "simpAll",
        "norm_num" => "normNum",
        _ => head,
    };

    private static RawTerm Atom(string text) => new RawTerm.Atom(text);

    private static RawTerm HeadList(string head, List<RawTerm> args)
    {
        var items = new List<RawTerm> { Atom(head) };
        items.AddRange(args);
        return new RawTerm.Seq(items.ToArray());
    }

    private static RawTerm BinderBlock(string name, RawTerm ty) =>
        new RawTerm.Seq([Atom(name), Atom(":"), ty]);

    private sealed class Parser
    {
        private readonly List<Tok> _toks;
        private int _pos;

        public Parser(List<Tok> toks) => _toks = toks;

        public bool AtEnd => _pos >= _toks.Count;

        private Tok? Peek() => _pos < _toks.Count ? _toks[_pos] : null;

        private Tok? Peek2() => _pos + 1 < _toks.Count ? _toks[_pos + 1] : null;

        private Tok Next() => _pos < _toks.Count
            ? _toks[_pos++]
            : throw new KernelException("unexpected end of input");

        private void Expect(Tok want, string msg)
        {
            Tok got = Next();
            if (got.GetType() != want.GetType()) throw new KernelException(msg);
        }

        private string ParseName()
        {
            if (Next() is Tok.Ident(var name)) return name;
            throw new KernelException("expected a name");
        }

        /// Token-level lookahead for `( ... ) =>`. Mirrors the Rust parser.
        private bool PeekIsArrow()
        {
            if (Peek() is not Tok.LParen) return false;
            int j = _pos + 1;
            Tok? At(int k) => k < _toks.Count ? _toks[k] : null;
            if (At(j) is Tok.RParen) return false;
            while (true)
            {
                if (At(j) is not Tok.Ident) return false;
                j++;
                if (At(j) is Tok.Colon)
                {
                    j++;
                    int paren = 0, brace = 0;
                    while (true)
                    {
                        var t = At(j);
                        if (t is null) return false;
                        if (t is Tok.LParen) { paren++; j++; }
                        else if (t is Tok.RParen && paren > 0) { paren--; j++; }
                        else if (t is Tok.LBrace) { brace++; j++; }
                        else if (t is Tok.RBrace && brace > 0) { brace--; j++; }
                        else if ((t is Tok.Comma || t is Tok.RParen || t is Tok.RBrace) && paren == 0 && brace == 0) break;
                        else j++;
                    }
                }
                if (At(j) is Tok.Comma) { j++; continue; }
                if (At(j) is Tok.RParen) return At(j + 1) is Tok.Arrow;
                return false;
            }
        }

        private List<(string Name, RawTerm? Ann)> ParseBinders(int depth, string what)
        {
            if (depth > Syntax.MaxSyntaxDepth)
                throw new KernelException("maximum nesting depth exceeded");
            Expect(new Tok.LParen(), $"{what} needs a binder list");
            var binders = new List<(string, RawTerm?)>();
            if (Peek() is Tok.RParen)
                throw new KernelException($"{what} needs at least one binder");
            while (true)
            {
                string name = ParseName();
                RawTerm? ann = null;
                if (Peek() is Tok.Colon)
                {
                    Next();
                    ann = ParseExpr(Mode.Type, depth + 1);
                }
                binders.Add((name, ann));
                if (Peek() is Tok.Comma) { Next(); continue; }
                if (Peek() is Tok.RParen) { Next(); break; }
                throw new KernelException($"{what} needs `(binders) => body`");
            }
            Expect(new Tok.Arrow(), $"{what} needs `(binders) => body`");
            return binders;
        }

        private List<(string Key, RawTerm Value)> ParseObject(int depth)
        {
            if (depth > Syntax.MaxSyntaxDepth)
                throw new KernelException("maximum nesting depth exceeded");
            Expect(new Tok.LBrace(), "expected `{`");
            var fields = new List<(string, RawTerm)>();
            while (true)
            {
                if (Peek() is null) throw new KernelException("unclosed `{`");
                if (Peek() is Tok.RBrace) { Next(); break; }
                string key = ParseName();
                Expect(new Tok.Colon(), "expected `:` after the field name");
                RawTerm value = ParseExpr(Mode.Term, depth + 1);
                if (fields.Any(f => f.Item1 == key))
                    throw new KernelException($"duplicate field `{key}`");
                fields.Add((key, value));
                if (Peek() is Tok.Comma) Next();
            }
            if (fields.Count == 0)
                throw new KernelException("expected at least one field `name: value`");
            return fields;
        }

        private static RawTerm? FuseArrowInduction(string binder, RawTerm body)
        {
            if (body is RawTerm.Seq(var items) && items.Length >= 2
                && items[0] is RawTerm.Atom(var head))
            {
                if ((head == "induction" || head == "cases")
                    && items[1] is RawTerm.Atom(var target) && target == binder)
                {
                    var fused = new List<RawTerm> { items[0] };
                    fused.AddRange(items[2..]);
                    return new RawTerm.Seq(fused.ToArray());
                }
                if (head == "strong_induction") return body;
            }
            return null;
        }

        public RawTerm ParseExpr(Mode mode, int depth)
        {
            if (depth > Syntax.MaxSyntaxDepth)
                throw new KernelException("maximum nesting depth exceeded");
            RawTerm func;
            var first = Peek();
            if (first is Tok.LParen)
            {
                if (PeekIsArrow())
                {
                    func = ParseArrow(mode, depth);
                }
                else
                {
                    Next();
                    var items = new List<RawTerm>();
                    while (true)
                    {
                        if (Peek() is null) throw new KernelException("unclosed `(`");
                        if (Peek() is Tok.RParen) { Next(); break; }
                        items.Add(ParseExpr(Mode.Term, depth + 1));
                        if (Peek() is Tok.Comma) Next();
                    }
                    if (items.Count == 0)
                        throw new KernelException("empty `( )` is not a term");
                    func = new RawTerm.Seq(items.ToArray());
                }
            }
            else if (first is Tok.Ident(var kw) && kw == "let" && Peek2() is Tok.Ident)
            {
                Next();
                string name = ParseName();
                Expect(new Tok.Colon(), "expected `:` after the `let` name");
                RawTerm ty = ParseExpr(Mode.Type, depth + 1);
                Expect(new Tok.Eq(), "expected `=` after the `let` type");
                RawTerm val = ParseExpr(Mode.Term, depth + 1);
                Expect(new Tok.Semi(), "expected `;` after the `let` value");
                RawTerm body = ParseExpr(mode, depth + 1);
                func = new RawTerm.Seq([Atom("let"),
                    new RawTerm.Seq([Atom(name), Atom(":"), ty, Atom(":="), val]), body]);
            }
            else if (first is Tok.Ident(var name))
            {
                Next();
                func = Atom(name);
            }
            else if (first is Tok.Num(var digits))
            {
                Next();
                func = Atom(digits);
            }
            else if (first is Tok.LBrace)
            {
                throw new KernelException("object literals are only valid as induction/cases arguments");
            }
            else
            {
                throw new KernelException("expected a term");
            }
            while (Peek() is Tok.LParen)
            {
                string? callee = func is RawTerm.Atom(var head) ? head : null;
                switch (callee)
                {
                    case "have": func = ParseHave(depth); break;
                    case "obtain": func = ParseObtain(depth); break;
                    case "Sigma":
                    case "Prop.Forall":
                    case "Prop.Exists":
                        func = ParseBinderCall(callee, depth); break;
                    case "pi":
                    case "lam":
                        func = ParseEscape(callee, depth); break;
                    case "change": func = ParseChange(depth); break;
                    case "induction": func = ParseInduction(depth); break;
                    case "cases":
                    case "casesEq":
                        func = ParseCases(callee, depth); break;
                    default:
                    {
                        Next();
                        var items = new List<RawTerm> { func };
                        while (true)
                        {
                            if (Peek() is null) throw new KernelException("unclosed `(`");
                            if (Peek() is Tok.RParen) { Next(); break; }
                            items.Add(ParseExpr(Mode.Term, depth + 1));
                            if (Peek() is Tok.Comma) Next();
                        }
                        if (items[0] is RawTerm.Atom(var h)
                            && !(h == "strongInduction" && items.Count != 2))
                        {
                            items[0] = Atom(Renamed(h));
                        }
                        func = new RawTerm.Seq(items.ToArray());
                        break;
                    }
                }
            }
            return func;
        }

        private RawTerm ParseArrow(Mode mode, int depth)
        {
            var binders = ParseBinders(depth, "arrow");
            RawTerm body = ParseExpr(mode, depth + 1);
            if (mode == Mode.Term && binders.Count == 1)
            {
                RawTerm? fused = FuseArrowInduction(binders[0].Name, body);
                if (fused is not null) return fused;
            }
            if (mode == Mode.Type)
            {
                RawTerm term = body;
                for (int i = binders.Count - 1; i >= 0; i--)
                {
                    if (binders[i].Ann is null)
                        throw new KernelException("type arrows need annotations `(x: A) => B`");
                    term = new RawTerm.Seq([Atom("pi"), BinderBlock(binders[i].Name, binders[i].Ann!), term]);
                }
                return term;
            }
            if (binders.All(b => b.Ann is not null))
            {
                RawTerm term = body;
                for (int i = binders.Count - 1; i >= 0; i--)
                    term = new RawTerm.Seq([Atom("lam"), BinderBlock(binders[i].Name, binders[i].Ann!), term]);
                return term;
            }
            if (binders.All(b => b.Ann is null))
            {
                RawTerm term = body;
                for (int i = binders.Count - 1; i >= 0; i--)
                    term = HeadList("intro", [Atom(binders[i].Name), term]);
                return term;
            }
            throw new KernelException("arrow binders must be either all annotated or all bare");
        }

        private RawTerm ParseHave(int depth)
        {
            Expect(new Tok.LParen(), "expected `(` after `have`");
            const string usage = "usage: have(x: T, proof, body) or have(x = v, body)";
            if (Next() is not Tok.Ident(var name)) throw new KernelException(usage);
            if (Peek() is Tok.Colon)
            {
                Next();
                RawTerm ty = ParseExpr(Mode.Type, depth + 1);
                Expect(new Tok.Comma(), usage);
                RawTerm proof = ParseExpr(Mode.Term, depth + 1);
                Expect(new Tok.Comma(), usage);
                RawTerm body = ParseExpr(Mode.Term, depth + 1);
                Expect(new Tok.RParen(), usage);
                return HeadList("have", [BinderBlock(name, ty), proof, body]);
            }
            if (Peek() is Tok.Eq)
            {
                Next();
                RawTerm val = ParseExpr(Mode.Term, depth + 1);
                Expect(new Tok.Comma(), usage);
                RawTerm body = ParseExpr(Mode.Term, depth + 1);
                Expect(new Tok.RParen(), usage);
                return HeadList("have",
                    [new RawTerm.Seq([Atom(name), Atom(":="), val]), body]);
            }
            throw new KernelException(usage);
        }

        private RawTerm ParseObtain(int depth)
        {
            const string usage = "usage: obtain(pair, (w: W, e: E) => body)";
            Expect(new Tok.LParen(), "expected `(` after `obtain`");
            RawTerm pair = ParseExpr(Mode.Term, depth + 1);
            Expect(new Tok.Comma(), usage);
            var binders = ParseBinders(depth, "obtain");
            if (binders.Count == 0) throw new KernelException(usage);
            var items = new List<RawTerm> { Atom("obtain") };
            foreach (var (name, ann) in binders)
            {
                if (ann is null)
                    throw new KernelException("obtain binders need types `(w: W, e: E) => body`");
                items.Add(BinderBlock(name, ann));
            }
            RawTerm body = ParseExpr(Mode.Term, depth + 1);
            Expect(new Tok.RParen(), usage);
            items.Add(pair);
            items.Add(body);
            return new RawTerm.Seq(items.ToArray());
        }

        private RawTerm ParsePlainCallArgs(string head, int depth)
        {
            var items = new List<RawTerm> { Atom(head) };
            while (true)
            {
                if (Peek() is null) throw new KernelException("unclosed `(`");
                if (Peek() is Tok.RParen) { Next(); break; }
                items.Add(ParseExpr(Mode.Term, depth + 1));
                if (Peek() is Tok.Comma) Next();
            }
            return new RawTerm.Seq(items.ToArray());
        }

        private RawTerm ParseBinderCall(string head, int depth)
        {
            Expect(new Tok.LParen(), $"expected `(` after `{head}`");
            if (PeekIsArrow())
            {
                var binders = ParseBinders(depth, head);
                if (binders.Count != 1)
                    throw new KernelException($"{head} takes a single-binder arrow");
                if (binders[0].Ann is null)
                    throw new KernelException($"{head} binder needs a type");
                // The body is a type (the legacy binder+body pair), so nested
                // arrows read as `pi`, matching the old elaborator.
                RawTerm body = ParseExpr(Mode.Type, depth + 1);
                Expect(new Tok.RParen(), $"expected `)` after `{head}`");
                return new RawTerm.Seq([Atom(head), BinderBlock(binders[0].Name, binders[0].Ann!), body]);
            }
            return ParsePlainCallArgs(head, depth);
        }

        private RawTerm ParseEscape(string head, int depth)
        {
            Expect(new Tok.LParen(), $"expected `(` after `{head}`");
            if (PeekIsArrow())
            {
                var binders = ParseBinders(depth, head);
                RawTerm body = ParseExpr(head == "pi" ? Mode.Type : Mode.Term, depth + 1);
                Expect(new Tok.RParen(), $"expected `)` after `{head}`");
                RawTerm term = body;
                for (int i = binders.Count - 1; i >= 0; i--)
                {
                    if (binders[i].Ann is null)
                        throw new KernelException($"{head} binders need types");
                    term = new RawTerm.Seq([Atom(head), BinderBlock(binders[i].Name, binders[i].Ann!), term]);
                }
                return term;
            }
            return ParsePlainCallArgs(head, depth);
        }

        private RawTerm ParseChange(int depth)
        {
            Expect(new Tok.LParen(), "expected `(` after `change`");
            RawTerm goal = ParseExpr(Mode.Type, depth + 1);
            Expect(new Tok.Comma(), "usage: change(goal, proof)");
            RawTerm proof = ParseExpr(Mode.Term, depth + 1);
            Expect(new Tok.RParen(), "usage: change(goal, proof)");
            return HeadList("change", [goal, proof]);
        }

        private abstract record CallArg
        {
            public sealed record Obj(List<(string Key, RawTerm Value)> Fields) : CallArg;
            public sealed record Tm(RawTerm Term) : CallArg;
        }

        private List<CallArg> ParseCallArgsWithObjects(int depth)
        {
            var args = new List<CallArg>();
            while (true)
            {
                if (Peek() is null) throw new KernelException("unclosed `(`");
                if (Peek() is Tok.RParen) { Next(); break; }
                if (Peek() is Tok.LBrace)
                    args.Add(new CallArg.Obj(ParseObject(depth + 1)));
                else
                    args.Add(new CallArg.Tm(ParseExpr(Mode.Term, depth + 1)));
                if (Peek() is Tok.Comma) Next();
            }
            return args;
        }

        private RawTerm ParseInduction(int depth)
        {
            Expect(new Tok.LParen(), "expected `(` after `induction`");
            var args = ParseCallArgsWithObjects(depth);
            const string usage = "usage: induction(base, step), induction(n, base, step), or induction(n, { zero: ..., succ: ... })";
            RawTerm Named(RawTerm target, List<(string Key, RawTerm Value)> fields, RawTerm? gen)
            {
                if (fields.Count != 2)
                    throw new KernelException("induction cases need exactly `{ zero: ..., succ: ... }`");
                RawTerm? base_ = fields.FirstOrDefault(f => f.Key == "zero").Value;
                RawTerm? step = fields.FirstOrDefault(f => f.Key == "succ").Value;
                if (base_ is null || step is null)
                    throw new KernelException("induction cases need exactly `{ zero: ..., succ: ... }`");
                var items = new List<RawTerm> { Atom("induction"), target };
                if (gen is not null) items.Add(gen);
                items.Add(base_);
                items.Add(step);
                return new RawTerm.Seq(items.ToArray());
            }
            if (args.Count == 2 && args[0] is CallArg.Tm(var a) && args[1] is CallArg.Tm(var b))
                return HeadList("induction", [a, b]);
            if (args.Count == 2 && args[0] is CallArg.Tm(var t) && args[1] is CallArg.Obj(var o))
                return Named(t, o, null);
            if (args.Count == 3 && args[0] is CallArg.Tm(var a3) && args[1] is CallArg.Tm(var b3) && args[2] is CallArg.Tm(var c3))
                return HeadList("induction", [a3, b3, c3]);
            if (args.Count == 3 && args[0] is CallArg.Tm(var t3) && args[1] is CallArg.Tm(var g3) && args[2] is CallArg.Obj(var o3))
                return Named(t3, o3, g3);
            if (args.Count == 4 && args.All(a => a is CallArg.Tm))
                return HeadList("induction", args.Cast<CallArg.Tm>().Select(a => a.Term).ToList());
            throw new KernelException(usage);
        }

        private RawTerm ParseCases(string head, int depth)
        {
            Expect(new Tok.LParen(), $"expected `(` after `{head}`");
            var args = ParseCallArgsWithObjects(depth);
            const string usage = "usage: cases(zero, succ), cases(fact, ...) or cases(v, { ... })";
            if (head == "cases")
            {
                RawTerm Named(RawTerm target, List<(string Key, RawTerm Value)> fields, RawTerm? gen)
                {
                    RawTerm? Get(string key) => fields.FirstOrDefault(f => f.Key == key).Value;
                    var items = new List<RawTerm> { Atom("cases"), target };
                    if (gen is not null) items.Add(gen);
                    if (fields.Count == 2 && Get("inl") is not null && Get("inr") is not null)
                    {
                        items.Add(Get("inl")!);
                        items.Add(Get("inr")!);
                        return new RawTerm.Seq(items.ToArray());
                    }
                    if (fields.Count == 2 && Get("zero") is not null && Get("succ") is not null)
                    {
                        items.Add(Get("zero")!);
                        items.Add(Get("succ")!);
                        return new RawTerm.Seq(items.ToArray());
                    }
                    if (fields.Count == 1 && Get("star") is not null)
                    {
                        items.Add(Get("star")!);
                        return new RawTerm.Seq(items.ToArray());
                    }
                    throw new KernelException("cases objects need `{ inl:, inr: }`, `{ zero:, succ: }`, or `{ star: }`");
                }
                if (args.Count == 2 && args[0] is CallArg.Tm(var t) && args[1] is CallArg.Obj(var o))
                    return Named(t, o, null);
                if (args.Count == 3 && args[0] is CallArg.Tm(var t3) && args[1] is CallArg.Tm(var g3) && args[2] is CallArg.Obj(var o3))
                    return Named(t3, o3, g3);
                if (args.All(a => a is CallArg.Tm))
                    return HeadList("cases", args.Cast<CallArg.Tm>().Select(a => a.Term).ToList());
                throw new KernelException(usage);
            }
            if (args.All(a => a is CallArg.Tm))
                return HeadList(head, args.Cast<CallArg.Tm>().Select(a => a.Term).ToList());
            throw new KernelException(usage);
        }

        public RawDecl ParseDecl()
        {
            if (Next() is not Tok.Ident(var kw))
                throw new KernelException("expected a declaration keyword (`axiom`, `theorem`, `def`, `check`)");
            switch (kw)
            {
                case "axiom":
                {
                    string name = ParseName();
                    Expect(new Tok.Colon(), "expected `:` after the axiom name");
                    RawTerm ty = ParseExpr(Mode.Type, 0);
                    Expect(new Tok.Semi(), "expected `;` after the axiom type");
                    return new RawDecl.Axiom(name, ty);
                }
                case "theorem":
                case "def":
                {
                    string name = ParseName();
                    Expect(new Tok.Colon(), "expected `:` after the declaration name");
                    RawTerm ty = ParseExpr(Mode.Type, 0);
                    Expect(new Tok.Eq(), "expected `=` after the declaration type");
                    RawTerm body = ParseExpr(Mode.Term, 0);
                    Expect(new Tok.Semi(), "expected `;` after the declaration body");
                    return new RawDecl.Def(name, ty, body);
                }
                case "check":
                {
                    Expect(new Tok.LParen(), "expected `(` after `check`");
                    RawTerm term = ParseExpr(Mode.Term, 0);
                    Expect(new Tok.RParen(), "expected `)` after the checked term");
                    Expect(new Tok.Colon(), "expected `:` after the checked term");
                    RawTerm ty = ParseExpr(Mode.Type, 0);
                    Expect(new Tok.Semi(), "expected `;` after the checked type");
                    return new RawDecl.Check(term, ty);
                }
                default:
                    throw new KernelException($"unknown declaration keyword `{kw}`");
            }
        }
    }

    /// <summary>Parse a whole TypeScript-syntax source file.</summary>
    public static List<RawDecl> ParseFile(string src)
    {
        var parser = new Parser(Lex(src));
        var decls = new List<RawDecl>();
        while (!parser.AtEnd) decls.Add(parser.ParseDecl());
        return decls;
    }

    /// <summary>
    /// Render a legacy <c>RawTerm</c> in the TypeScript syntax (round-trip
    /// testing and future bulk migration). Mirrors the Rust renderer.
    /// </summary>
    public static string RenderTerm(RawTerm raw, bool inType)
    {
        if (raw is RawTerm.Atom(var name)) return name;
        var items = ((RawTerm.Seq)raw).Items;
        if (items.Length == 0) return "()";
        if (items[0] is RawTerm.Atom(var head))
        {
            if ((head == "pi" || head == "lam") && items.Length == 3
                && items[1] is RawTerm.Seq(var binder) && binder.Length == 3
                && binder[0] is RawTerm.Atom(var bn) && binder[1] is RawTerm.Atom(":"))
            {
                string arrow = $"({bn}: {RenderTerm(binder[2], true)})";
                if (head == "pi")
                {
                    string body = RenderTerm(items[2], true);
                    return inType ? $"{arrow} => {body}" : $"pi({arrow} => {body})";
                }
                string lbody = RenderTerm(items[2], false);
                return !inType ? $"{arrow} => {lbody}" : $"lam({arrow} => {lbody})";
            }
            if (head == "let" && items.Length == 3
                && items[1] is RawTerm.Seq(var block) && block.Length == 5
                && block[0] is RawTerm.Atom(var ln) && block[1] is RawTerm.Atom(":")
                && block[3] is RawTerm.Atom(":="))
            {
                return $"let {ln}: {RenderTerm(block[2], true)} = {RenderTerm(block[4], false)}; {RenderTerm(items[2], inType)}";
            }
            if ((head == "Sigma" || head == "Prop.Forall" || head == "Prop.Exists") && items.Length == 3
                && items[1] is RawTerm.Seq(var sb) && sb.Length == 3
                && sb[0] is RawTerm.Atom(var sn) && sb[1] is RawTerm.Atom(":"))
            {
                return $"{head}(({sn}: {RenderTerm(sb[2], true)}) => {RenderTerm(items[2], true)})";
            }
            if (head == "have" && items.Length == 4
                && items[1] is RawTerm.Seq(var hb) && hb.Length == 3
                && hb[0] is RawTerm.Atom(var hn) && hb[1] is RawTerm.Atom(":"))
            {
                return $"have({hn}: {RenderTerm(hb[2], true)}, {RenderTerm(items[2], false)}, {RenderTerm(items[3], false)})";
            }
            if (head == "have" && items.Length == 3
                && items[1] is RawTerm.Seq(var hb2) && hb2.Length == 3
                && hb2[0] is RawTerm.Atom(var hn2) && hb2[1] is RawTerm.Atom(":="))
            {
                return $"have({hn2} = {RenderTerm(hb2[2], false)}, {RenderTerm(items[2], false)})";
            }
            if (head == "obtain" && items.Length >= 5)
            {
                var binders = new List<string>();
                bool ok = true;
                foreach (RawTerm blk in items[1..^2])
                {
                    if (blk is RawTerm.Seq(var parts) && parts.Length == 3
                        && parts[0] is RawTerm.Atom(var wn) && parts[1] is RawTerm.Atom(":"))
                        binders.Add($"{wn}: {RenderTerm(parts[2], true)}");
                    else { ok = false; break; }
                }
                if (ok)
                    return $"obtain({RenderTerm(items[^2], false)}, ({string.Join(", ", binders)}) => {RenderTerm(items[^1], false)})";
            }
            if (head == "intro" && (items.Length == 2 || items.Length == 3))
                return $"intro({string.Join(", ", items[1..].Select(t => RenderTerm(t, false)))})";
            if (head == "induction" && (items.Length == 3 || items.Length == 4 || items.Length == 5))
                return $"induction({string.Join(", ", items[1..].Select(t => RenderTerm(t, false)))})";
            if (head == "change" && items.Length == 3)
                return $"change({RenderTerm(items[1], true)}, {RenderTerm(items[2], false)})";
            return $"{Unrenamed(head)}({string.Join(", ", items[1..].Select(t => RenderTerm(t, false)))})";
        }
        return $"({string.Join(", ", items.Select(t => RenderTerm(t, false)))})";
    }

    /// <summary>Render one legacy declaration in the TypeScript syntax.</summary>
    public static string RenderDecl(RawDecl decl) => decl switch
    {
        RawDecl.Axiom(var name, var ty) => $"axiom {name}: {RenderTerm(ty, true)};",
        RawDecl.Def(var name, var ty, var body) =>
            $"def {name}: {RenderTerm(ty, true)} = {RenderTerm(body, false)};",
        RawDecl.Check(var term, var ty) =>
            $"check({RenderTerm(term, false)}): {RenderTerm(ty, true)};",
        _ => throw new KernelException("unknown declaration"),
    };
}
