#import "reading.typ": checkpoint, intuition, recap

= Preface: Welcome to the Machine

#intuition[
Imagine you hand a program two things. First, a claim: "one plus one equals two."
Second, an argument: your step-by-step evidence for why that claim is true.
The program does exactly one job: it checks whether your evidence actually
supports your claim. It won't find the proof for you, and it won't gloss over
a missing step. If the evidence fits, it prints `ok`. If there's a flaw, it
prints an error. That tiny, incorruptible referee is called a *trusted kernel*.
Every chapter in this book builds one piece of that referee, so you never have
to hold the whole machine in your head at once.
]

#recap[
A claim is a type. Evidence is a term. Checking a proof is just asking:
"does this term have this type?" That single punchline is the entire book.
]

Welcome! If you have ever opened up a modern proof assistant like Lean, Coq, or
Agda, you might have felt like you stumbled into an ancient cathedral where monks
chant in Greek letters. Impredicative universes! Dependent Pi-types! Path
induction! It is easy to assume that you need a PhD in mathematical logic just to
open the front door.

I have wonderful news: you don't.

Underneath the intimidating academic vocabulary, a proof assistant is just a
compiler. In fact, its heart is one of the cleanest, most elegant little
interpreters you will ever build. If you know what a function is, how an `if`
statement branches, and how to pass an argument into a method, you already have
all the equipment you need to understand every single line of this codebase.

This book is a step-by-step guide to building a *trusted kernel*—the tiny core
at the bottom of a proof assistant that decides whether an argument holds water.
We will build every concept from intuitive first principles, and then we will look
at the exact code that runs it in Rust (`src/`) and C\# (`csharp/`).

You don't need any prior background in type theory. We will start with everyday
ideas—integers, function calls, and variable lookup—and gently stretch them
until they can check genuine mathematical proofs. Whenever a new concept
arrives, we will play with a tiny example first. The example gives you the
mental model; the code is just how we teach that model to the machine.

== Claims, Evidence, and a Picky Referee

Suppose your friend Alice turns to you and says, "One plus one equals two."
You don't need a supercomputer or a philosopher to believe her. You can count
on your fingers, or pop open a Python shell and type `1 + 1 == 2`. The machine
runs the arithmetic, sees `2 == 2`, and prints `True`.

Now suppose Alice looks you in the eye and makes a much bolder claim:
"For *every* natural number $n$, adding zero on the right leaves $n$ completely
unchanged."

Suddenly, your Python shell is helpless. You can test $0 + 0 = 0$. You can test
$1 + 0 = 1$. You can write a loop that tests the first hundred million numbers.
The loop will run, the fans on your laptop will spin up, and every test will pass.
Yet you still haven't proved Alice's claim. Why? Because the natural numbers
never end. Testing individual cases can find a bug, but it can never establish a
universal truth.

To be truly convinced, you don't need a calculator that runs forever. You need
an *argument*. You need a recipe that explains why the property holds for an
arbitrary number $n$, sight unseen.

Our kernel reduces both problems—testing $1 + 1 = 2$ and proving facts about all
numbers—into a single, uniform conversation:

```text
claim:     a TYPE describing what we want to establish
evidence:  a TERM written in the kernel's tiny language
question:  does this term have this type?
```

You might have heard logicians talk about the *Curry-Howard isomorphism*. Don't
let the multi-syllable name intimidate you. It is simply a brilliant, practical
pun:

*A theorem is just a type. A proof is just a program.*

In ordinary programming, you write a type like `String` or `int`, and the
compiler makes sure you don't accidentally pass a string where an integer was
expected. In our proof kernel, we do the exact same thing! A mathematical claim
like "for all $n$, $n + 0 = n$" is written down as a type. A proof of that claim
is an expression (which we call a *term*).

Checking a proof is literally just running a type checker. If your term type-checks
against the claimed type, your proof is valid. That's the whole magic trick.
The rest of this book is just us rolling up our sleeves to build the type checker
that pulls it off.

== Where the Kernel Sits

If you use a full-featured proof assistant like Lean or Coq, you spend most of
your time writing *tactics*—high-level instructions like "simplify this",
"rewrite using lemma 3", or "solve this by induction."

Tactics are wonderful conveniences, but they are also complicated, sprawling
pieces of software. They have heuristics, search algorithms, and thousands of lines
of helper code. If all of that complex code had to be 100% bug-free for a proof
to be trusted, we would be in trouble.

Instead, proof assistants use a clever architectural division of labor:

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
ok or error             the final, uncompromised verdict
```

Tactics live on the outside. Their only job is to assemble a proof term. Once
the tactic finishes, it hands that term over to the *kernel*.

The kernel is intentionally small, paranoid, and simple. It doesn't know about
tactics. It doesn't guess, search, or fill in missing steps. It just looks at the
term, looks at the claimed type, and mechanically checks each rule. Because the
kernel is tiny—just a few hundred lines of code—you and I can inspect every single
line and satisfy ourselves that it contains no sneaky backdoors.

In our repository, the pipeline is completely laid bare. There are no magic
black boxes. When you write a definition (`def`), an assumed premise (`axiom`),
or an anonymous test (`check`), the kernel checks it right in front of your eyes.

== How Not to Get Stuck

Learning type theory often feels like climbing a steep cliff because authors
tend to dump all the formal syntax, typing rules, and operational semantics on
page two. We won't do that.

Here is my recommended recipe whenever a paragraph feels a bit dense:
1. *Read the blue box first.* It gives you the concrete mental model with a
   single toy example before any technical terminology appears.
2. *Run the snippet.* Don't just read the code; run it using the CLI and watch
   the output.
3. *Pause at the checkpoints.* Each chapter ends with a "Pause and check" box.
   If you can answer it in your own words, you are in great shape to move on.
4. *Don't panic over code listings.* The Rust and C\# snippets show the engine
   gears. If you get bogged down in syntax, focus on the prose and the traces
   first, then return to the code once the idea clicks.

== Two Ways Through the Book

Depending on what brings you here, there are two great paths through these pages:

*The Conceptual Tour (The Gentle Ramp):*
Start with Chapter 2 ("The language of proofs") to see how claims and evidence
are written. Then skip straight to Chapter 6 ("Surface syntax and elaboration")
and Chapter 7 ("Proofs, traced"). This lets you see real proofs in action, run
concrete examples, and watch the kernel verify addition and symmetry before you
worry about internal compiler plumbing. After that, explore Chapter 7b for the
complete Fundamental Theorem of Arithmetic.

*The Systems Tour (Under the Hood):*
If you love compiler architecture and want to build a kernel from scratch, read
straight through in order. Chapter 2 introduces the abstract syntax. Chapter 3
tackles variables and substitution (how function arguments actually get plugged
in). Chapter 4 shows how terms compute and reduce. Chapters 5 and 5b build the
typing rules. Chapter 8 tours the identical C\# twin, and Chapter 9 explores
soundness bugs, verification audits, and exercises.

== The Notation We Will Use

Before we dive in, let's establish a few friendly ground rules for our notation:

- `t : T` is read aloud as *"term `t` has type `T`."* For example, `zero : Nat`
  means `zero` is an expression whose type is `Nat`.
- `A -> B` is an ordinary function type: give it an `A`, and it hands you back a `B`.
- `(x : A) -> B(x)` is a *dependent* function type: the type of the result can
  actually mention the argument `x`!
- `pi` is the type of a function; `lam` is the actual function body itself.
- Code blocks marked `lisp` show our runnable `.mk` surface syntax (which uses
  clean S-expressions).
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
