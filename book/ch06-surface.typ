= Surface syntax and elaboration

The kernel speaks indices; humans speak names. The surface module is the
entire bridge — tokenizer, tree parser, elaborator — and deliberately
*not* an elaborator in Lean's sense: no unification, no implicits, no
guessing. Every ascription the kernel needs must be written by hand.

== Files and grammar

A file is declarations checked strictly in order — each fully verified
before it enters the environment, so use can only point backwards:

```lisp
(axiom NAME TYPE)      trusted assumption; TYPE must be a type
(def NAME TYPE BODY)   BODY checked against TYPE, stored for unfolding
(check TERM TYPE)      anonymous obligation
```

Terms are prefix S-expressions with fully applied builtins (`natRec`
takes all four arguments; `refl` takes `A`; `pair`/`inl`/`inr` carry
their types). A list headed by anything else — `(add x y)` — is
left-nested application. `;` comments to end of line; bare integers are
`Nat` literals.

== Names to indices

Elaboration threads a scope stack, outermost first; a name resolves to
its position counted back from the end. In
`(lam (x : Nat) (lam (y : Nat) x))` the body sees `["x", "y"]`, so `x`
is `Bound(1)`. Binder blocks elaborate their annotations *before*
pushing the name (annotations live outside) and pop after the body;
pushing early leaks the binder into its own type, forgetting to pop
resurrects it for siblings. Unknown names become global `Const`s, so a
typo fails as "unknown constant" during checking — never as a silent
new axiom.

== The CLI

One file in, one `ok` line per declaration out; the first failure aborts
with its 1-based number. Exit 0 means checked, 1 means a proof failed,
2 means usage or I/O error — scripts can tell "invoked wrong" from
"proved wrong".

Sources: `src/syntax.rs`, `src/main.rs`; `csharp/Syntax.cs`,
`csharp/Program.cs` (whose `SelfTest` needs no test-framework packages).
