#import "reading.typ": checkpoint, intuition, recap

= The Big Idea: A Tiny Trusted Core

#intuition[
Imagine you hand a program two things. First, a claim: "one plus one equals two."
Second, an argument: your step-by-step evidence for why that claim is true.
The program does exactly one job: it checks whether your evidence actually
supports your claim. It will not search for a proof, and it will not gloss over
a missing step. If the evidence fits, it prints `ok`. If there is a flaw, it
reports an error. That compact, impartial referee is called a *trusted kernel*.
Every chapter in this book builds one piece of that referee, so you can examine
each component in isolation.
]

#recap[
A claim is a type. Evidence is a term. Checking a proof is asking:
"does this term have this type?" That single principle organizes the entire book.
]

Modern proof assistants like Lean, Coq, and Agda can seem formidable from the
outside. Terms like impredicative universes, dependent Pi-types, and path
induction can suggest that understanding their inner workings requires years
of study in mathematical logic.

In truth, the core of a proof assistant is a specialized compiler. Its heart is
a compact, elegant interpreter for a typed lambda calculus. If you know what a
function is, how conditional branches behave, and how to pass arguments into
parameters, you already have the conceptual tools needed to understand every
component in this codebase.

This book is a step-by-step guide to building a *trusted kernel*—the tiny core
at the bottom of a proof assistant that determines whether an argument is valid.
We will build every concept from first principles, and then examine the exact
code that executes it in Rust (`src/`) and C\# (`csharp/`).

We begin with familiar programming constructs—integers, function application,
and variable lookup—and extend them until they can verify genuine mathematical
proofs. Each chapter opens with an intuitive example before presenting the
underlying theory and implementation.

== Claims, Evidence, and a Mechanical Referee

Suppose someone claims: "One plus one equals two."
You do not need a proof assistant to verify this. A calculator or short script
can compute $1 + 1$ and confirm that it equals $2$.

Now suppose they make a universal claim:
"For *every* natural number $n$, adding zero on the left leaves $n$ unchanged:
$0 + n = n$."

A calculator cannot verify this directly. You can test $0 + 0 = 0$. You can test
$0 + 1 = 1$. You can write a loop that tests millions of values.
The loop will run and every test will pass, but testing individual cases can
never establish a universal statement over an infinite domain.

To be certain, we need an *argument*: a finite recipe demonstrating why the
property holds for an arbitrary number $n$.

Our kernel frames both tasks—verifying concrete arithmetic and checking universal
claims—as a single uniform interaction:

```text
claim:     a TYPE describing what we want to establish
evidence:  a TERM written in the kernel's language
question:  does this term have this type?
```

This connection is known as the *Curry-Howard correspondence*:

*A theorem is a type. A proof is a program.*

In ordinary programming, types like `String` or `int` ensure you do not pass
incompatible data to a function. In a proof kernel, we apply the same mechanism
to mathematical reasoning. A claim such as "for all $n$, $0 + n = n$" is written
as a type. Evidence for that claim is written as an expression (a *term*).

Checking a proof is running a type checker. If the term type-checks against the
claimed type, the proof is verified. The remainder of this book explains how
to build the type checker that performs this verification.

== Where the Kernel Sits

In full-featured proof assistants, users often spend most of their time using
*tactics*—high-level instructions such as "simplify this", "rewrite using lemma 3",
or "solve by induction."

Tactics are convenient, but they involve large, complex codebases with search
heuristics, unification algorithms, and solver backends. If all of that machinery
had to be completely bug-free for a proof to be trustworthy, verification would
be fragile.

Instead, proof assistants isolate trust through a clean division of responsibilities:

```text
examples/nat.mk          human-readable definitions and proofs
        |
        v
src/syntax.rs           parse text; replace variable names with indices
        |
        v
src/kernel.rs           check types; compute; compare
        |
        v
ok or error             the final verdict
```

Tactics operate outside the trusted perimeter. Their role is to generate a proof
term. Once assembled, that term is handed to the *kernel*.

The kernel is intentionally small, conservative, and explicit. It does not use
tactics, heuristics, or proof search. It simply inspects the term, inspects the
claimed type, and mechanically checks each typing and reduction rule. Because
the kernel is compact—just a few hundred lines of code—it can be audited line
by line.

In our repository, this pipeline is completely open. When you write a definition
(`def`), an assumed premise (`axiom`), or an anonymous test (`check`), the kernel
checks it directly.

== Reading This Book

To make the most of the material:
1. *Start with the Intuition box.* Each chapter begins with a small worked
   example that provides the mental model before formal rules appear.
2. *Run the code.* Execute the example files with `cargo run` or `dotnet run`
   to see the kernel in action.
3. *Work through the checkpoints.* Each chapter concludes with a checkpoint
   question to reinforce the central concept.
4. *Follow the code references.* Rust and C\# snippets highlight the core logic.
   Consult the referenced source files for the surrounding implementation details.

== Two Ways Through the Book

Depending on your background and goals, there are two recommended paths:

*The Conceptual Tour:*
Start with Chapter 2 ("The Language of Proofs") to see how claims and evidence
are expressed. Then proceed to Chapter 7 ("Surface Syntax and Elaboration") and
Chapter 8 ("Proofs and Propositions as Types") to see practical proofs verified by
the kernel. Finally, read Chapter 9 ("Case Study: Mechanizing Arithmetic") to see
the system verify a major theorem of elementary number theory.

*The Systems Tour:*
Read the chapters sequentially to build the complete implementation from scratch:
Chapter 2 introduces abstract syntax. Chapter 3 covers variable representation
and substitution. Chapter 4 explains evaluation and definitional equality.
Chapters 5 and 6 present the typing rules. Chapter 10 examines the equivalent
C\# implementation, and Chapter 11 covers soundness audits, common bugs, and
exercises.

== Notation We Will Use

Before we dive in, let's establish a few friendly ground rules for our notation:

- `t : T` is read aloud as *"term `t` has type `T`."* For example, `zero : Nat`
  means `zero` is an expression whose type is `Nat`.
- `A -> B` is an ordinary function type: give it an `A`, and it hands you back a `B`.
- `(x : A) -> B(x)` is a *dependent* function type: the type of the result can
  actually mention the argument `x`!
- An arrow in a type slot is the type of a function; an arrow in a term slot
  is the actual function body itself.
- Code blocks marked `ts` show our runnable `.mk` surface syntax (which uses
  TypeScript-like calls, arrows, and braces).
- Code blocks marked `text` show computation traces or conceptual diagrams.
- Rust and C\# blocks show the actual production code from the repository.

== Your Very First Run

Let's make sure everything works before we write another word. Open your terminal,
navigate to the repository root, and run:

```sh
cargo run -- examples/nat.mk
```

If everything is working, your screen will light up with a tidy column of `ok`
messages:

```text
ok
ok
ok
...
```

Each `ok` represents a real mathematical definition or proof that the kernel
just verified from scratch—including the definition of addition and proofs about
concrete numbers.

Keep that file handy! Our mission over the next few chapters is to understand
every single gear inside the engine that produced those `ok`s.

#checkpoint[
When a tactic in a proof assistant finishes its search, what does it hand over
to the kernel?

*Answer:* It hands over an explicit proof term (the evidence) and the claimed
theorem (the type). The kernel never searches for proofs; it simply checks that
the term matches the type according to strict rules.
]
