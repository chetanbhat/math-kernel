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

Up to this point in the book, we have lived deep inside the engine room.
We have talked about syntax trees, de Bruijn indices, and recursive pattern matching.
It is a wonderful, pristine world for a compiler.

It is not, however, a world where human beings want to spend their afternoons.

Nobody wants to sit down and write Rust expressions like
`Term::Lam("n".into(), Box::new(Term::NatTy), Box::new(Term::Bound(0)))`.
You want to fire up your favorite text editor, write clean, readable code like
`(lam (n : Nat) n)`, and let the computer do the grunt work.

This chapter is where we build the front door to our system: the *surface language*
and the *elaborator*.
This is the bridge that takes human-friendly text and converts it into the precise,
indexed data structures that the kernel requires.

== Why S-Expressions?

When designing a surface syntax for a proof assistant, it is tempting to invent
fancy mathematical notation with unicode arrows ($->$), quantifiers ($forall$, $exists$),
and custom operator precedence.

In our mini-kernel, we deliberately take a simpler, wiser path: we use
*S-expressions* (symbolic expressions), the time-tested notation of Lisp and Scheme.

Why S-expressions?
- *Zero operator precedence headaches:* Because every operation is enclosed in
  parentheses, there is never any ambiguity about whether `+` binds tighter than `*`.
- *Prefix notation:* The operation always comes first: `(succ zero)` calls `succ`
  on `zero`. `(Eq Nat zero zero)` supplies the type and endpoints to `Eq`.
- *Trivial parsing:* The parser can be written in an afternoon, leaving our
  focus where it belongs—on the pedagogical beauty of the kernel!

There are only three top-level declaration forms in the entire language:

```lisp
(axiom NAME TYPE)
(def NAME TYPE BODY)
(check TERM TYPE)
```

Let's look at each one:
- `(axiom NAME TYPE)` introduces an assumed mathematical premise. It checks that
  `TYPE` is a valid type, and then installs `NAME` into the global environment
  without a body.
- `(def NAME TYPE BODY)` is a definition. It validates `TYPE`, checks that `BODY`
  has that type, and saves both the type and the body in the environment for later
  delta unfolding.
- `(check TERM TYPE)` is an anonymous test. It type-checks `TERM` against `TYPE`,
  prints `ok`, and moves on without polluting the global environment.

Declarations are processed in strict sequential order. A definition can freely
reference any name defined earlier in the file. However, you cannot refer to a
definition inside its own body: all recursion must be performed explicitly through
built-in recursors like `natRec`.

Global names must be unique. If you try to define two things with the same name,
the elaborator halts with a duplicate-name error.

== Hands On: A Complete File You Can Run

Let's write a real `.mk` file from scratch and run it!
Create a file called `book-scratch.mk` in your repository root with these lines:

```lisp
; A function, a call, and evidence about the call.
(def idNat (pi (n : Nat) Nat)
  (lam (n : Nat) n))

(check (idNat 2) Nat)

(check (refl Nat (idNat 2)) (Eq Nat (idNat 2) 2))
```

Now open your terminal and run:

```sh
cargo run -- book-scratch.mk
```

You will see:

```text
ok
ok
ok
```

Look at what just happened across those three lines:
1. The first declaration verifies that `(lam (n : Nat) n)` has type `(pi (n : Nat) Nat)`
   and installs `idNat` into the global environment.
2. The second declaration calls `(idNat 2)` and confirms that the call returns a `Nat`.
3. The third declaration verifies a mathematical theorem! It checks that
   `(refl Nat (idNat 2))` is valid evidence that `(idNat 2)` equals `2`.
   The kernel used delta reduction to inline `idNat`, beta reduction to compute
   the call, and verified that both sides evaluated to `2`!

Notice a few convenient surface shortcuts:
- Natural number literals like `2` are automatically expanded into nested
  constructors: `(succ (succ zero))`.
- Semicolons (`;`) start comments that run to the end of the line.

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

Our surface language is deliberately explicit. It does not try to guess missing
arguments with type-inference magic. That makes writing proofs slightly more
verbose, but it gives you total, transparent control over every single piece of
evidence.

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

== Reading Diagnostics Without Panic

What does it look like when something goes wrong?
Let's deliberately introduce an error into our `book-scratch.mk` file:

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
