#import "reading.typ": checkpoint, intuition, recap

= Surface Syntax and Elaboration

#intuition[
Follow one short line of code as it travels from your keyboard all the way into
the kernel:

```lisp
(lam (n : Nat) n)
```

The journey has five clean steps:
1. *Text:* The raw ASCII string in your file: `"(lam (n : Nat) n)"`.
2. *Tokens:* The lexer chops it into pieces: `(`, `lam`, `(`, `n`, `:`, `Nat`, `)`, `n`, `)`.
3. *Tree:* The parser nests the parentheses into an S-expression tree—a `lam`
   form containing a binder `(n : Nat)` and a body `n`.
4. *Elaboration:* The elaborator walks the tree with a scope stack. When it reaches
   the body `n`, the stack is `[n]`. So `n` becomes `Bound(0)`, producing
   `Lam("n", NatTy, Bound(0))`.
5. *Type Checking:* Only now does the kernel step in and verify the types!

If you can narrate those five steps for this tiny line, you understand the entire
front-end pipeline of our compiler.
]

#recap[
Text $->$ Tokens $->$ Tree $->$ Indices $->$ Type Check.
Always in that exact order. A misspelled variable name fails at step 4 (elaboration),
long before the kernel type checker is even invoked!
]

Up to this point, we have focused on internal kernel data structures: syntax
trees with de Bruijn indices, substitution algorithms, and reduction rules.
Writing raw syntax trees directly in host code would be cumbersome. Instead,
users author definitions and proofs in a lightweight surface syntax.

This chapter presents the front-end pipeline: the surface syntax, the parser,
and the *elaborator* that converts human-readable identifiers into indexed core
terms.

== Design of the Surface Syntax

When designing a surface syntax for a proof assistant, it is tempting to introduce
custom mathematical operators, Unicode symbols ($forall$, $exists$, $->$), and
complex precedence rules.

In our mini-kernel, we deliberately adopt *S-expressions* (symbolic expressions):

- *Unambiguous structure:* Fully parenthesized prefix expressions eliminate operator
  precedence and associativity ambiguities.
- *Prefix notation:* Operations precede their arguments uniformly: `(succ zero)`
  applies `succ` to `zero`; `(Eq Nat zero zero)` supplies the carrier type and
  endpoints to `Eq`.
- *Auditable implementation:* The parser remains compact and transparent, keeping
  the trusted base easy to inspect.

There are only three top-level declaration forms in the language:

```lisp
(axiom NAME TYPE)
(def NAME TYPE BODY)
(check TERM TYPE)
```

Each serves a distinct role:
- `(axiom NAME TYPE)` introduces an assumed premise. It validates that `TYPE`
  is a well-formed type, and adds `NAME` to the global environment without a body.
- `(def NAME TYPE BODY)` defines a named constant. It validates `TYPE`, checks
  that `BODY` has that type, and records both in the environment for delta reduction.
- `(check TERM TYPE)` runs an anonymous test. It validates that `TYPE` is a type,
  type-checks `TERM` against `TYPE`, prints `ok`, and leaves the environment
  unmodified.

Declarations are processed sequentially. A definition may reference previously
declared identifiers, but mutual or direct syntactic recursion is disallowed:
all recursion must be expressed through recursors like `natRec`.

Global identifiers must be unique: re-declaring an existing name halts elaboration
with a duplicate-name error.

== Hands On: A Complete File You Can Run

Create a file called `book-scratch.mk` in the repository root:

```lisp
; A function, a call, and evidence about the call.
(def idNat (pi (n : Nat) Nat)
  (lam (n : Nat) n))

(check (idNat 2) Nat)

(check (refl Nat (idNat 2)) (Eq Nat (idNat 2) 2))
```

Run the file from the command line:

```sh
cargo run -- book-scratch.mk
```

The output displays three confirmations:

```text
ok
ok
ok
```

Let's trace each declaration:
1. The first validates `(pi (n : Nat) Nat)`, checks that `(lam (n : Nat) n)` has
   that type, and registers `idNat`.
2. The second applies `idNat` to `2` and confirms the result has type `Nat`.
3. The third checks that `(refl Nat (idNat 2))` proves `Eq Nat (idNat 2) 2`.
   The kernel unrolls `idNat` by delta reduction, beta-reduces the application,
   and confirms that both endpoints compute to `2`.

Additional surface syntax conventions include:
- Semicolons (`;`) denote comments extending to the end of the line.
- Decimal integer literals (such as `2`) elaborate to compact `NatLit` nodes
  capped at `MAX_NAT_LITERAL = 10_000_000`, checking in $O(1)$ memory while
  converting identically to explicit successor chains.

== Currying and Multi-Argument Application

In our surface syntax, you can write multi-argument function calls in natural
curried style:

```lisp
(idNat 2)       ; expands to (app idNat 2)
(add m n)       ; expands to (app (app add m) n)
```

Under the hood, every multi-argument call is just nested single-argument `app`
nodes. `add` is applied to `m`, producing a function, which is then applied to `n`.

Built-in forms, by contrast, have fixed arities:
- `natRec` always takes exactly 4 arguments: motive, base, step, and target.
- `eqRec` always takes exactly 6 arguments: type, left endpoint, motive, base proof,
  right endpoint, and evidence.
- `pair` takes 3 arguments: the Sigma type, the first value, and the second value.
- `inl` and `inr` take 2 arguments: the Sum type and the payload.
- `refl` takes 2 arguments: the endpoint type and the term.

Our surface language is deliberately explicit. It does not synthesize missing type
arguments through unification heuristics. While this requires explicit type annotations,
it ensures that elaboration remains transparent and fully deterministic.

== From Text to Indexed Terms: Elaboration

Let's watch how the elaborator translates friendly variable names into de Bruijn
indices.

Take the nested function `(lam (x : Nat) (lam (y : Nat) x))`.
As the elaborator walks down into the AST, it maintains a *scope stack* of
names:

#table(
  columns: (1fr, auto, 1fr),
  [*Compiler action*], [*Scope stack*], [*What gets generated*],
  [Read the type annotation of `x`.], [`[]`], [`Nat` becomes `NatTy`.],
  [Push `x` onto stack; read `y`'s annotation.], [`[x]`], [`Nat` becomes `NatTy`.],
  [Push `y` onto stack; elaborate body `x`.], [`[x, y]`], [`x` resolves to `Bound(1)`!],
  [Finish inner lambda; pop `y`.], [`[x]`], [Returns inner `Lam` record.],
  [Finish outer lambda; pop `x`.], [`[]`], [Returns outer `Lam` record.],
)

Look at row 3: when the compiler elaborates the variable `x`, the scope stack is
`[x, y]`.
The compiler searches the stack from the most recent entry backward:
- Entry 0 is `y`—not a match!
- Entry 1 is `x`—match found at index 1!

So the variable `x` becomes `Bound(1)`.
Notice that the parameter type annotations are elaborated *before* the variable
is pushed onto the stack. Why? Because a variable is not in scope inside its own
type annotation!

== What Happens When a Name is Missing?

What if the compiler encounters a name that is *not* on the local scope stack?

It treats that name as a global identifier: `Const(name)`.
When the kernel evaluates `Const(name)`, it looks up that identifier in the global
environment.
- If the name was previously declared with `def` or `axiom`, the lookup succeeds.
- If you made a typo (like typing `pluss` instead of `add`), the lookup fails
  with an unknown-identifier error.

A typo never silently invents a variable or an axiom. The separation between
local distances and global constants keeps your programs completely safe.

== Diagnostics and Exit Codes

When an error occurs during checking, the CLI reports the location and nature
of the mismatch. Consider introducing an intentional error:

```lisp
(check (idNat star) Nat)
```

Run it with `cargo run -- book-scratch.mk`.
Instead of an `ok`, the compiler prints:

```text
book-scratch.mk: line 4: type mismatch: inferred Unit but expected Nat
```

The error tells you the exact declaration number and line where the discrepancy
occurred. It explains what type was synthesized (`Unit`, because `star : Unit`)
and what type the function demanded (`Nat`).

The CLI uses Unix standard exit codes:
- *Exit 0:* Every declaration in the file passed inspection!
- *Exit 1:* A parse error, an elaboration error, or a typing failure occurred.
- *Exit 2:* File not found or command-line usage error.

#checkpoint[
Does the fact that an S-expression parses into a valid tree mean that it is
well-typed?

*Answer:* Not at all! Parsing only verifies that your parentheses match.
Elaboration resolves names into de Bruijn indices, and only then does the kernel
validate that the types and terms follow the mathematical rules.
]

Sources: Check out `src/syntax.rs` and `src/main.rs`;
or `csharp/Syntax.cs` and `csharp/Program.cs`.
