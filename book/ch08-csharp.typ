= The C\# twin

The `csharp/` port implements the same kernel rule for rule, so both
checkers verify each other: they print byte-identical verdicts on every
shared file. Read the Rust first; each C\# header names its Rust
counterpart and documents only what differs.

== Records for terms

```csharp
public abstract record Term
{
    public sealed record Sort(ulong Level) : Term;
    public sealed record Bound(int Index) : Term;
    // ... one sealed record per constructor
}
```

Immutable records supply structural equality — the fast path of
definitional equality — with no derived-trait machinery. Compare the
Rust `enum` plus `#[derive(PartialEq)]`: same datatype, same equality,
idiomatic packaging in each language.

== Errors as exceptions

Rust returns `Result<_, String>`; C\# throws `KernelException` carrying
the identical message text. That sameness is load-bearing for the
differential test. `Fuel` becomes a small mutable object threaded
through calls where Rust threads `&mut u64`.

== Patterns under constraint

`Kernel.Defeq` dispatches on an `if`/`is` chain, one branch per
head-constructor pair, because C\# forbids declared variables in
`or`-patterns and will not share bindings across stacked `case` labels.
The `switch` expressions for `shift`/`subst`/`infer` port almost symbol
for symbol. `Ctx.Extended` copies the prefix (immutable style), matching
the Rust value semantics.

== Testing without a framework

`Program.SelfTest` mirrors the Rust unit tests case for case with plain
asserts, then elaborates the shared examples (found by walking up from
the build output directory) — the whole port verifies itself with zero
NuGet packages, hence offline-safe.

Sources: `csharp/Term.cs`, `csharp/Kernel.cs`, `csharp/Typer.cs`,
`csharp/Syntax.cs`, `csharp/Program.cs`.
