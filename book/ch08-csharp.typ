#import "reading.typ": checkpoint, intuition, recap

= The C\# Twin

#intuition[
Consider the rule for `succ`.

In Rust, the typing rule states that if the inner argument is a `Nat`, the result
is a `Nat`.
In the C\# implementation (`csharp/Typer.cs`), the logic is identical—expressed
through C\# record patterns rather than Rust enum matching.

The exact same mathematical kernel is implemented in both languages. Running both
engines against the same test suite provides an independent cross-check: if one
implementation harbors an off-by-one error or subtle edge case, comparing their
diagnostics and verdicts reveals it immediately.
]

#recap[
One theory, two implementations.
Rust uses enums, `Result`, and mutable references.
C\# uses sealed record hierarchies, exceptions, and a mutable `Fuel` object.
Both produce identical verdicts on every `.mk` file.
]

In *Crafting Interpreters*, Bob Nystrom demonstrated the value of building the same
language twice: first as a tree-walk interpreter in Java (`jlox`), then as a bytecode
virtual machine in C (`clox`).
Implementing an architecture across two different language ecosystems clarifies the
essential theory by separating invariant mathematical semantics from language-specific
idioms.

In this project, our trusted kernel has an identical twin written in modern C\#
(`net8.0`, located in `csharp/`).

It demonstrates how algebraic datatypes, persistent contexts, and pattern matching
translate into modern C\# while maintaining identical typing and conversion semantics.

== The Rosetta Stone: Component Mapping

Let's place the two implementations side by side. Every major component in Rust
has a direct mirror in C\#:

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

The C\# twin is not an approximation; it is a rule-for-rule port designed to
mirror the Rust implementation exactly.

== Modeling Syntax Trees with Records

In Rust, abstract syntax trees are modeled with an `enum`.
Every constructor is a variant: `Term::Bound(usize)`, `Term::Lam(...)`, and so on.

In modern C\#, we obtain equivalent modeling using *sealed record hierarchies*:

```csharp
public abstract record Term
{
    public sealed record Sort(ulong Level) : Term;
    public sealed record Bound(int Index) : Term;
    public sealed record Lam(string Name, Term Domain, Term Body) : Term;
    // ... one sealed record per constructor
}
```

C\# `record` types provide two key properties:
- *Immutability:* Records are shallow-immutable by default, preventing accidental
  mutation of shared syntax subtrees.
- *Structural Equality:* Two independently constructed `new Term.Bound(0)` records
  compare equal under `Equals()` and `==`.

This structural equality gives `Defeq` an efficient fast path: if two terms have the
identical record structure, `Defeq` detects equality immediately (`a.Equals(b)`),
without evaluating reduction steps.

Likewise, `Ctx` in C\# (`csharp/Kernel.cs`) is implemented as an immutable linked
stack with `_head` and `_parent` references, mirroring Rust's `Rc<CtxNode>`. Extending
the context takes $O(1)$ time and shares prefixes across branches.

== Handling Errors and the Fuel Gauge

Rust and C\# take different approaches to error handling:

In Rust, functions return `Result<Term, String>`, and errors propagate using the `?`
operator:

```rust
let got = infer(env, ctx, t, fuel)?;
```

In C\#, the methods return `Term` directly. If type checking fails, the typer throws
a custom `KernelException`:

```csharp
throw new KernelException($"type mismatch: inferred {pp(got)} but expected {pp(expected)}");
```

At the top of the CLI (`Program.cs`), a `try/catch` block catches the exception and
formats the diagnostic. Both engines produce matching error strings for the same
failure conditions.

=== Sharing the Fuel Counter

As discussed in Chapter 4, reduction requires a fuel bound to guarantee termination.
In Rust, fuel is passed down the call tree as a mutable reference: `&mut u64`.
Each reduction step decrements the integer directly.

In C\#, primitive integers are passed by value. To ensure all recursive calls share a
single decreasing budget without passing ref parameters throughout, C\# wraps the
counter in a small reference object:

```csharp
public sealed class Fuel
{
    public ulong Remaining { get; set; }
}
```

Every nested method receives a reference to the same `Fuel` instance. When an inner
reduction step burns a unit of fuel, the caller sees the reduced counter immediately.

== Pattern Matching as Typing Rules

Modern C\# supports expressive pattern matching. The `switch` expressions in
`csharp/Typer.cs` mirror the Rust match arms:

```csharp
Term.Succ(var n) => InferSucc(env, ctx, n, fuel),
```

Inside `InferSucc`:
1. It infers the type of the child.
2. It asserts that the child's type is `NatTy`.
3. It returns `NatTy`.

The operational meaning is identical: inspect the constructor, verify prerequisites,
and return the synthesized type.

== Running the C\# Twin

To run the C\# twin using the .NET 8 SDK:

```sh
dotnet run --project csharp -- examples/nat.mk
dotnet run --project csharp -- examples/logic.mk
```

Both commands output the same verification verdicts as the Rust checker.

The C\# port also includes a selftest suite:

```sh
dotnet run --project csharp -- selftest
```

The selftest executes valid terms, verifies that invalid terms are properly rejected,
and checks the shared example files. Having two independent implementations agree
on both accepted proofs and rejected counterexamples provides strong validation of the
underlying logic.

#checkpoint[
Why is record equality (`a.Equals(b)`) not sufficient on its own to decide definitional equality?

*Answer:* Two terms may be syntactically distinct yet definitionally equal through
computation. For example, `((lam x. x) zero)` and `zero` are different record objects,
but `Defeq` recognizes that they reduce to the same normal form. Record equality is only
a fast-path optimization.
]

Sources: See `csharp/Term.cs`, `csharp/Kernel.cs`, `csharp/Typer.cs`, `csharp/Syntax.cs`, and `csharp/SelfTest.cs`.
