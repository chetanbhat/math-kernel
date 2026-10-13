#import "reading.typ": checkpoint, intuition, recap

= Preface: what this book is

#intuition[
You hand the kernel exactly two things. First, a claim, for example
"1 + 1 equals 2." Second, your evidence for it. The kernel does only
one job: it checks that the evidence really matches the claim. It
will not find evidence for you, and it will not fix a gap. If the two
match, it prints `ok`. If not, it prints an error. Every chapter in
this book explains one part of that single check, so you never need
to hold the whole system in your head at once.
]

#recap[
Claim = type. Evidence = term. Checking = "does this term have this
type?" That one sentence is the whole book.
]

This book explains how a small program can check a mathematical proof.
The program is a *trusted kernel*: the part of a proof assistant that
decides whether supplied evidence establishes a supplied claim. We
build the idea in plain language, then connect it to the Rust
implementation in `src/` and the C\# implementation in `csharp/`.

You do not need to know dependent type theory before starting. You do
need some familiarity with functions, variables, and ordinary types
such as integers. We will use those familiar ideas as stepping stones.
When an explanation introduces a new word, try the small example before
reading the implementation. The example is the meaning; the code is how
we preserve that meaning.

== Begin with a claim and some evidence

Suppose someone claims that one plus one equals two. A calculator can
evaluate the expression and compare the result with two. Now suppose
someone claims that adding zero on the right leaves *every* natural
number unchanged. A calculator cannot test every number one by one.
We need evidence that works for an arbitrary number.

The kernel has a common format for both jobs:

```text
claim:     a type describing the evidence required
evidence:  a term built from the kernel's small language
question:  does this term have this type?
```

The phrase "a proof is a program" can sound mysterious. Here it has a
precise meaning: we represent the claim as a type and ask the type
checker to validate a term of that type. Some terms compute numbers;
others supply evidence. Both are built from the same language.

== Where the kernel sits

In a larger proof assistant, a user might write a tactic such as "solve
this by induction." That tactic constructs evidence. The kernel checks
the evidence it receives, using explicit rules for each term form.
This separation makes a small checker useful even when the tools that
produce proofs become complicated.

Our repository makes the pipeline unusually visible:

```text
examples/nat.mk          human-readable declarations
        |
        v
src/syntax.rs           parse; replace local names with indices
        |
        v
src/kernel.rs           check types; compute; compare
        |
        v
ok or error             the verdict for each declaration
```

The surface language is intentionally explicit. It does not fill in
missing arguments or invent proofs. That gives us less convenience but
lets us follow the whole journey from written evidence to verdict.
An `axiom` is a declared assumption; its truth is assumed rather than
proved. A checked result can therefore depend on assumptions already
in the environment.

== How not to get stuck

If a paragraph feels heavy, do this: read the blue box, run the small
code example under it, then re-read the paragraph. Skip Rust and C\#
listings on your first pass; they repeat the same idea in code. Stop
at each "Pause and check" box; if you can say the answer in your own
words, you are ready to continue.

== Two ways through the book

For a first pass, read "The language of proofs," then the examples in
"Surface syntax and elaboration" and "Proofs, traced." This gives you
something concrete to run before you study variable bookkeeping.
Then read "Prime factorization: a complete theorem" for a larger result
built from those same rules. Come back to contexts, substitution,
reduction, and typing when you want to understand how the checker
reaches its answer.

For an implementation pass, read in order. Contexts explain where
variables live; substitution explains how a function call replaces a
variable; reduction explains how terms compute; typing explains which
computations are allowed. Equality, pairs, and sums then reuse those
pieces. The C\# chapter is a second view of the same rules.

Each chapter ends with source pointers and a small checkpoint with an
answer. Use these as places to stop. You do not need to memorize a
recursor's full type or a block of nested Rust constructors on first
contact.

== Notation we will use

`t : T` reads "term `t` has type `T`." For example, `zero : Nat`
says that zero is a natural number. `A -> B` is a function type.
`(x : A) -> B(x)` is a function type whose result type may depend on
the argument. The arrow describes a *type*; `lam` constructs an actual
function with that type.

Code blocks marked `lisp` use the runnable `.mk` surface syntax.
Blocks marked `text` are explanatory traces or pseudocode. Rust and
C\# listings show selected implementation pieces; surrounding details
live at the source pointers. In a trace we often write `add m n` rather
than spelling out both nested `app` constructors.

== Your first run

From the repository root:

```sh
cargo run -- examples/nat.mk
```

You should see one `ok` line for each declaration. You have just asked
the kernel to check the definition of addition and proofs about concrete
inputs. Keep that file open as you read: our eventual goal is to explain
why its final equality checks succeed.

#checkpoint[
What does the kernel receive when a tactic has finished its work?

*Answer:* an explicit term and a claimed type. The kernel validates
that evidence using its typing and computation rules.
]
