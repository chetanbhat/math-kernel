# mini-kernel (C# port)

A rule-for-rule port of the Rust clean-room kernel to modern .NET
(C# 12, `net8.0`, zero external packages so it builds offline).
Terms are immutable `record` hierarchies, which give structural equality
for the definitional-equality fast path; errors throw
`KernelException` instead of returning `Result`.

Layout mirrors the Rust side: [Term.cs](Term.cs),
[Kernel.cs](Kernel.cs) (reduction, equality),
[Typer.cs](Typer.cs) (typing, pretty-printer),
[Syntax.cs](Syntax.cs) (name-to-index elaborator),
[TsSyntax.cs](TsSyntax.cs) (source frontend: lexer, parser, renderer),
[Program.cs](Program.cs) (CLI), [SelfTest.cs](SelfTest.cs) (tests).

```sh
dotnet run --project csharp -- examples/logic.mk   # from repo root
dotnet run --project csharp -- examples/nat.mk
dotnet run --project csharp -- examples/prime-factorization.mk
dotnet run --project csharp -- selftest
```

It shares the `../examples/*.mk` files with the Rust checker; both
produce byte-identical output on them. `dotnet` here lives at
`~/.dotnet/dotnet` rather than on `PATH`.

The prime-factorization example proves existence and uniqueness for all
naturals greater than one, using the same core term language and no
axiom declarations. The selftest also rejects a primality certificate for
four and an incorrect product for the factors of twelve. See the
[arithmetic library guide](../arithmetic/README.md) for the proof map.

Global names cannot be redefined, and universe successors use checked
arithmetic with matching Rust error messages. The selftest covers both
guards, preservation of an existing declaration after a collision, and
valid local shadowing and representable universe boundaries.

Environment insertion serializes validation and mutation under a reentrant lock,
so concurrent callers cannot install duplicate names. Public
`Check` validates the claimed type before conversion. `Sigma` uses the maximum
component universe level; projected data witnesses stay in `Type`, while
`Pi` into `Prop` remains impredicative. The shared adversarial fixtures in
`../tests/soundness` run in the selftest and the Rust suite. See
[the audit notes](../AUDIT.md) and `python3 scripts/check_ports.py` for the
cross-port verification procedure.

## How to read the two implementations together

Start with the [root README](../README.md) (theory, judgments, worked
trace of `1 + 1 = 2`) and the module docs in `src/kernel.rs` — they are
the primary design record and are not duplicated here. Each C# file's
header says which Rust file it ports and calls out only what differs:

- **Error channel.** Rust returns `Result<_, String>`; C# throws
  `KernelException` with the same message text. That sameness is load
  bearing: it is what makes the differential test byte-identical.
- **Equality dispatch.** `Kernel.Defeq` uses an `if`/`is` chain, one
  branch per head-constructor pair, because C# forbids declared variables
  in `or`-patterns and stacked `case` labels will not share bindings.
- **Values, not borrows.** `Ctx.Extended` copies the prefix (immutable
  style); `Fuel` is a small mutable object threaded through calls where
  Rust threads `&mut u64`.
- **No test framework.** `SelfTest` mirrors the Rust unit tests
  case for case with plain asserts, then elaborates the shared examples
  (found by walking up from the build output directory), so the port
  verifies itself with no NuGet packages.

## Managed-language specifics worth noticing

Records make the term language a one-page algebraic datatype with
equality included — compare with the Rust `enum` plus derived
`PartialEq`. Shifting and substitution use one shared variable traversal
in each language. Regression tests in both ports guard the historical
context-indexing and extra-substitution-shift bugs.

`Kernel.SubstTop` directly removes a binder; the old general `Kernel.Subst`
helper has been removed. `Shift` and `SubstTop` report index arithmetic failures
with `KernelException`, including negative C# indices. The equivalent Rust
helpers now return `Result<Term, String>`.
