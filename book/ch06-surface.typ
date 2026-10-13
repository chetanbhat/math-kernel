#import "reading.typ": checkpoint, intuition, recap

= Surface syntax and elaboration

#intuition[
Follow one short line through all three stages, and the chapter is
done. You type `(lam (n : Nat) n)`. Stage 1, tokenize: split into
pieces `(`, `lam`, `(`, `n`, `:`, `Nat`, `)`, `n`, `)`. Stage 2,
parse: group the pieces into a tree — a `lam` node holding a binder
`(n : Nat)` and a body `n`. Stage 3, elaborate: walk the tree with a
list of names in scope; when you reach the body `n`, the list is
`[n]`, so `n` becomes `Bound(0)`, giving `Lam("n", NatTy, Bound(0))`.
Only then does the kernel check types. If you can narrate those three
stages for this line, you can narrate them for any file in this book;
larger files just repeat the walk.
]

#recap[
Text → tokens → tree → indices → type check. Five steps, always in
that order. A misspelled name fails at step 4, not in the kernel.
]

The kernel represents variables with indices. We want to write names.
The surface module is the bridge: it tokenizes a file, parses its
parentheses into a tree, and turns that tree into kernel terms. This
last step is called *elaboration*. Here it resolves names and expands
simple shorthand; it does not search for missing arguments or proofs.

== Read an S-expression outside in

An S-expression puts the operation first and its arguments after it.
`(succ zero)` calls the constructor `succ` with one argument.
`(Eq Nat zero zero)` supplies a type and two endpoints to `Eq`.
Parentheses delimit the complete expression, so no operator-precedence
rules are needed.

There are three top-level declaration forms:

```lisp
(axiom NAME TYPE)
(def NAME TYPE BODY)
(check TERM TYPE)
```

An axiom installs an assumption after checking that `TYPE` is a type.
A definition also checks its body against the declared type, then
stores the body for later unfolding. A check validates an anonymous
term and adds no global name.

Declarations are processed in order. A definition may use earlier
names, but its body is checked before its own name is installed.
You cannot define recursion by referring to the definition currently
being checked; use a built-in recursor.

Global names are unique. A second declaration using the same name is
rejected, whether the declarations are axioms or definitions. This keeps
an earlier proof's global references stable. Local binders can still
shadow names because their scope is recorded explicitly by indices.

== A complete file you can run

Save this block as `book-scratch.mk` in the repository root:

```lisp
; A function, a call, and evidence about the call.
(def idNat (pi (n : Nat) Nat)
  (lam (n : Nat) n))
(check (idNat 2) Nat)
(check (refl Nat (idNat 2)) (Eq Nat (idNat 2) 2))
```

Then run:

```sh
cargo run -- book-scratch.mk
```

The first declaration checks a function body. The second checks the
call's ordinary type. The third checks evidence for an equality,
using beta and delta computation to recognize the repeated value.
These are three separate obligations, even though they use the same
function.

Bare integers are natural-number literals: `2` expands to
`(succ (succ zero))`. A semicolon starts a comment through the end
of the line. Binder blocks look like `(n : Nat)`; a let-binder also
has a value, as in `(n : Nat := zero)`.

== Application and explicit arguments

`(idNat 2)` abbreviates `(app idNat 2)`. A general call with two
arguments, `(add m n)`, abbreviates `(app (app add m) n)`:

```text
first:   apply add to m, obtaining a function
second:  apply that function to n, obtaining a number
```

Built-in forms have their own fixed syntax. Write all four arguments
of `natRec` and all six of `eqRec`. `pair` carries a `Sigma` type;
`inl` and `inr` carry a sum type; `refl` carries the endpoint type.
The surface layer does not fill any of these in.

Nest binders explicitly: there is one binder per `lam` or `pi`.
For example, a two-input function returning its first input is
`(lam (x : Nat) (lam (y : Nat) x))`.

== From text to an indexed term

Follow the identity function through the three stages:

```text
source:  (lam (n : Nat) n)
tokens:  (  lam  (  n  :  Nat  )  n  )
tree:    a list headed by lam, with a binder list and body n
term:    Lam("n", NatTy, Bound(0))
```

The last line sketches the constructor tree, omitting Rust boxes.
Parsing only finds the nested structure; elaboration decides what
names and forms mean. Type checking happens after that.

For `(lam (x : Nat) (lam (y : Nat) x))`, elaboration's scope stack
changes as follows:

#table(
  columns: (1fr, auto, 1fr),
  [*Action*], [*Scope*], [*Result*],
  [Read the annotation of x.], [`[]`], [`Nat` becomes `NatTy`.],
  [Push x; read the annotation of y.], [`[x]`], [`Nat` still becomes `NatTy`.],
  [Push y; read the body x.], [`[x, y]`], [x resolves to `Bound(1)`.],
  [Finish the y body; pop y.], [`[x]`], [Return the inner lambda.],
  [Finish the x body; pop x.], [`[]`], [Return the outer lambda.],
)

An annotation is elaborated before the new name is pushed, because
the binder is not in scope in its own annotation. The name is popped
after the body so it cannot leak into a sibling expression.

== Names that are absent from the local stack

A name that cannot be resolved locally becomes a global `Const`.
The kernel then looks it up in the environment. A typo does not
create a new assumption: it fails with an unknown-constant error.
If a local name shadows an outer name, resolution starts from the
back and selects the nearest binder.

Global definitions and local variables therefore take different
paths. `add` is looked up by its global name; a function argument is
looked up by its distance from the current binder. The kernel keeps
those categories explicit.

== Reading failures without guessing

Try changing the second declaration of the scratch file to:

```lisp
(check (idNat star) Nat)
```

The function still requires a `Nat`, but `star` has type `Unit`.
The checker reports a type mismatch in the argument before it can
return the application's result type. Alternatively, `(check zero
(pi (n : Nat) Nat))` fails because a number is not a function.

The CLI uses exit zero for a checked file, one for a parse, elaboration,
or proof failure, and two for usage or I/O errors. Declaration-level
checking errors identify the 1-based declaration number. A parse error
can happen before the checker reaches a particular declaration. The
successful log is printed after the whole file has checked.

#checkpoint[
Does parsing `(lam (n : Nat) n)` establish that it is well typed?

*Answer:* no. Parsing finds its structure, elaboration resolves the
binder, and the kernel validates the annotation and body.
]

Sources: `src/syntax.rs`, `src/main.rs`; `csharp/Syntax.cs`,
`csharp/Program.cs`.
