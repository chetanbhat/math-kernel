= Preface: what this book is

This book tells one story three times: first in plain language, then in
Rust, then in C\#. The story is how to build a *trusted kernel* for
mathematics — the small program at the heart of proof assistants like
Lean, through which every proof must pass.

The repository alongside this book contains two complete implementations
of the same kernel (`src/` in Rust, `csharp/` in C\#), a surface syntax
for writing proofs (`.mk` files in `examples/`), and test suites that
check both. This book is written in literate-programming style: every
design decision is explained first, then shown as the code that carries
it. Code listings are excerpts of the real sources, accurate as written;
consult the sources for the remaining mechanical arms, which all follow
the patterns taught here.

== How to read it

Chapters 2–3 assume nothing beyond basic programming and a willingness
to count from zero. Each chapter ends with the exact place in the
sources where its ideas live, so you can read prose and code side by
side. If a claim ever feels hand-wavy, the cited test or example is the
appeal court: run it.

== The one idea

Most mathematics fits in a tiny core: dependent function types, one
universe of propositions, a hierarchy of data universes, and a handful
of datatypes with dependent eliminators. Everything else a proof
assistant does — tactics, typeclasses, notation, libraries — elaborates
down to terms in that core. So only the core must be correct. That is
the whole bet of this book, and the kernel is small enough that you can
check the bet yourself: the Rust core is about a thousand lines
including tests, and every rule in it is derived in Chapters 4–6.
