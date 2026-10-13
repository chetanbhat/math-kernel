#import "reading.typ": checkpoint, intuition, recap

= The C\# Twin

#intuition[
Prove it to yourself with the smallest rule in the entire book: `succ`.

In Rust, the rule says: "The argument inside must be a `Nat`, and the result
is a `Nat`."
Find `Succ` in the C\# codebase (`csharp/Typer.cs`), and you will read the exact
same sentence—just with slightly different punctuation!

Nothing new is being introduced here. The exact same mathematical kernel was
written twice, on purpose. If one implementation has a sneaky bug or an off-by-one
error, comparing it against the other catches it instantly.
So read this chapter as an enjoyable translation tour: pick a rule you already
understand, read it in your favorite language first, and confirm that the other
column says the exact same thing.
]

#recap[
One theory, two implementations.
Rust uses enums, `Result`, and mutable references.
C\# uses sealed record hierarchies, exceptions, and a mutable `Fuel` object.
Both produce byte-identical verdicts on every `.mk` file.
]

In *Crafting Interpreters*, Bob Nystrom pulled off a brilliant pedagogical feat:
he built the exact same language (Lox) twice. First, as a high-level tree-walk
interpreter in Java (`jlox`), and second, as a fast, low-level bytecode virtual
machine in C (`clox`).

Why build the exact same engine twice?
Because nothing solidifies your understanding of an architecture quite like
seeing it expressed in two different programming paradigms.

In this project, we have done something very similar: our trusted kernel has an
identical twin written in modern C\# (`net8.0`, located in `csharp/`).

If you are a C\#, TypeScript, or Java developer, this chapter will feel like
coming home. If you are a Rustacean, it offers a fascinating look at how
algebraic datatypes, immutable contexts, and pattern matching translate into
modern object-oriented idioms without losing an ounce of rigor.

== The Rosetta Stone: Finding the Same Idea

Let's place the two implementations side by side. Notice how every major component
in Rust has a direct, one-to-one mirror in C\#:

#table(
  columns: (auto, auto, 1fr),
  [*Rust (`src/`)*], [*C\# (`csharp/`)*], [*Responsibility in the pipeline*],
  [`Term` enum], [`Term` record hierarchy], [Represents the abstract syntax tree.],
  [`Ctx`], [`Ctx`], [Stores local variables in scope and optional `let` values.],
  [`shift` / `subst_top`], [`Kernel.Shift` / `SubstTop`], [Adjusts de Bruijn indices across scope boundaries.],
  [`whnf` / `defeq`], [`Kernel.Whnf` / `Defeq`], [Evaluates heads and compares terms up to computation.],
  [`infer` / `check`], [`Typer.Infer` / `Check`], [Synthesizes types and verifies proofs.],
  [`elaborate_source`], [`Syntax.ElaborateSource`], [Parses S-expressions and resolves variable names.],
)

Notice that the architecture is completely preserved.
The C\# twin is not a rough approximation or a loose port; it is an exact,
rule-for-rule twin.

== Modeling Syntax Trees with Records

In Rust, abstract syntax trees are usually modeled with an `enum`.
Every constructor is a variant: `Term::Bound(usize)`, `Term::Lam(...)`, and so on.

In modern C\#, we get the exact same expressive power using *sealed record hierarchies*:

```csharp
public abstract record Term
{
    public sealed record Sort(ulong Level) : Term;
    public sealed record Bound(int Index) : Term;
    public sealed record Lam(string Hint, Term Domain, Term Body) : Term;
    // ... one sealed record per constructor
}
```

Notice why C\# `record` types are so well suited for this job:
- *Immutability:* Records are shallow-immutable by default, preventing accidental
  mutation of shared syntax subtrees.
- *Structural Equality:* Two independently constructed `new Term.Bound(0)` records
  are automatically equal according to `Equals()` and `==`.

This structural equality gives `Defeq` a blistering fast path: if two terms have
the exact same record structure, the kernel knows they are equal instantly,
without having to evaluate a single reduction step!

== Handling Errors and the Fuel Gauge

Rust and C\# have very different philosophies when it comes to errors:

In Rust, functions return `Result<Term, String>`, and errors bubble up using the
terse `?` operator:

```rust
let got = infer(env, ctx, t, fuel)?;
```

In C\#, the methods return `Term` directly. If a proof check fails, the typer
throws a custom `KernelException`:

```csharp
throw new KernelException($"type mismatch: inferred {pp(got)} but expected {pp(expected)}");
```

At the very top of the CLI (`Program.cs`), a single `try/catch` block catches
the exception and formats the diagnostic.
Crucially, both engines produce matching error message strings for the same
failure!

=== Sharing the Fuel Counter

Remember our fuel gauge from Chapter 4?
In Rust, fuel is passed down the call tree as a mutable reference: `&mut u64`.
Each reduction decrements the integer directly.

In C\#, primitive integers are passed by value. To prevent nested helper functions
from accidentally getting their own disconnected copy of the fuel budget, C\#
wraps the counter in a small mutable class:

```csharp
public sealed class Fuel
{
    public ulong Remaining { get; set; }
}
```

Every nested method receives a reference to the exact same `Fuel` instance.
When an inner beta step burns a unit of fuel, the caller sees the reduced counter
immediately.

== Reading Pattern Matching as Typing Rules

Modern C\# has adopted expressive pattern-matching syntax.
Look at how cleanly the `switch` expressions in `csharp/Typer.cs` mirror the
Rust match arms.

Here is the rule for checking a successor:

```csharp
Term.Succ s => InferSucc(env, ctx, s, fuel),
```

And inside `InferSucc`:
1. It infers the type of the child.
2. It asserts that the child's type is `NatTy`.
3. It returns `NatTy`.

The syntax differs slightly from Rust, but the operational meaning is 100%
identical: inspect the constructor, check the prerequisites, and return the
synthesized type.

== Running the C\# Twin

You don't need to take my word for it—let's run the C\# twin right now!
From your repository root, if you have `.NET 8` installed (or `~/.dotnet/dotnet`):

```sh
dotnet run --project csharp -- examples/nat.mk
dotnet run --project csharp -- examples/logic.mk
```

Both commands will output the exact same column of `ok` messages that you saw
from the Rust checker.

The C\# port also includes a built-in selftest suite:

```sh
dotnet run --project csharp -- selftest
```

The selftest executes accepted terms, deliberately rejected terms, and runs the
full suite of shared examples.
When both independent engines agree byte-for-byte on hundreds of theorems and
counterexamples, our confidence in the soundness of the mathematics reaches a
whole new level.

#checkpoint[
Why is record equality (`a == b`) not enough on its own to decide whether two
terms are definitionally equal?

*Answer:* Because two terms might look completely different on the surface but
evaluate to the same thing through computation!
For example, `((lam x. x) zero)` and `zero` are different record objects, but
`Defeq` recognizes that they reduce to the same value.
Record equality is just the fast path.
]

Sources: Check out `csharp/Term.cs`, `csharp/Kernel.cs`, `csharp/Typer.cs`,
`csharp/Syntax.cs`, and `csharp/SelfTest.cs`.
