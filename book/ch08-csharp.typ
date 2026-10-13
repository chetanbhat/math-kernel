#import "reading.typ": checkpoint, intuition, recap

= The C\# twin

#intuition[
Prove it to yourself with the smallest rule in the book: `succ`.
Rust says "the argument must be a `Nat`, the result is `Nat`."
Find `Succ` in the C\# column and you will read the same sentence in
different punctuation. Nothing new is being claimed; the same check
was written twice, on purpose, so a mistake in one copy can be caught
by the other. So read this chapter as translation practice: pick any
rule you already understand (start with `Succ`, then try application),
read it in your stronger language first, then confirm the other
column says the same thing. You are not learning a second kernel.
]

The C\# port implements the same term language and checking rules as
the Rust version. If you are more comfortable with C\#, start there;
you do not need to learn Rust ownership syntax to understand beta
reduction or a dependent function type.

Agreement on shared inputs gives us a useful check on the translation.
It can catch a porting mistake, though agreement alone cannot establish
that a rule shared by both implementations is correct.

== Find the same idea in either language

#table(
  columns: (auto, auto, 1fr),
  [*Rust*], [*C\#*], [*Responsibility*],
  [`Term` enum], [`Term` records], [Represent the language's syntax trees.],
  [`Ctx`], [`Ctx`], [Store local types and optional let-values.],
  [`shift` / `subst_top`], [`Kernel.Shift` / `SubstTop`], [Keep references correct when scope changes.],
  [`whnf` / `defeq`], [`Kernel.Whnf` / `Defeq`], [Compute and compare terms.],
  [`infer` / `check`], [`Typer.Infer` / `Check`], [Validate evidence and compute its type.],
  [`elaborate_source`], [`Syntax.ElaborateSource`], [Process the declarations in a source file.],
)

Choose one small rule, such as `Succ`, and follow it across the two
languages. Both require a natural-number argument and return `Nat`.
Once that connection is clear, repeat it for `App`, where both versions
expose a `Pi`, check its domain, and substitute into its codomain.

== Records for terms

The term language is a family of immutable records:

```csharp
public abstract record Term
{
    public sealed record Sort(ulong Level) : Term;
    public sealed record Bound(int Index) : Term;
    // ... one sealed record per constructor
}
```

`Bound(0)` and `Bound(1)` are different syntax trees. Two separately
constructed `Bound(0)` records are structurally equal. That equality
supplies the fast path of `Defeq`, just as Rust's derived `PartialEq`
does for the enum.

Structural equality is only the first step. Records with different
binder hints or a definition on one side may still agree by conversion.
The rest of `Defeq` handles those cases explicitly.

== Errors and the shared fuel counter

Rust returns `Result<_, String>` and propagates errors with `?`.
C\# throws `KernelException`, caught at the CLI boundary. Both carry
matching error message text for the same checking failure.

Rust shares fuel through a mutable reference, `&mut u64`. C\# uses
one mutable `Fuel` object passed through the calls. If a nested call
consumes fuel, the caller sees the reduced budget too. Allocating a
fresh counter at each nested call would change the behavior.

`Ctx.Extended` copies the existing prefix and adds a new entry, matching
Rust's context value semantics. Returning from a binder restores the
outer context because the outer value was never modified.

== Read patterns as rules

The C\# `switch` expressions for shifting, substitution, and inference
closely follow the Rust match arms. `Kernel.Defeq` uses an `if`/`is`
chain for pairs of constructors. The syntax differs, but each branch
still answers the same question: do these constructors match, and
which subterms must be compared?

When reviewing the port, focus on scope boundaries and argument
positions. A missing shift in `App`'s result type changes the theory's
behavior; a different way of expressing a pattern need not.

== Run the second checker

From the repository root, with `dotnet` available on your path:

```sh
dotnet run --project csharp -- examples/nat.mk
dotnet run --project csharp -- examples/logic.mk
dotnet run --project csharp -- selftest
```

On this machine, `~/.dotnet/dotnet` is available if `dotnet` is absent
from the path. `SelfTest` uses plain assertions and no test framework
packages. It exercises accepted and rejected terms, then checks the
shared examples found relative to the build output directory.

For the same successful `.mk` file, compare the CLI verdicts. Matching
output means the two implementations agree on that input. Also try a
rejected term: matching successful examples would not catch a port
that accidentally accepts invalid evidence.

#checkpoint[
Why is record equality insufficient for the complete conversion check?

*Answer:* computation can make different trees agree, and binder name
hints do not affect meaning. `Defeq` handles those additional cases.
]

Sources: `csharp/Term.cs`, `csharp/Kernel.cs`, `csharp/Typer.cs`,
`csharp/Syntax.cs`, and `csharp/Program.cs`, `csharp/SelfTest.cs`.
