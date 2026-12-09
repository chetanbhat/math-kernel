// A literate-programming book for the mini-kernel project.
// Build from the repository root: typst compile book/book.typ book/mini-kernel.pdf
#set document(title: "The Mini-Kernel Book", author: "Chetan Bhat")
#set page(paper: "a4", margin: (x: 2.5cm, y: 2.5cm), numbering: "1")
#set text(font: "New Computer Modern", size: 11pt)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => {
  pagebreak(weak: true)
  it
}
#set par(justify: false, leading: 0.7em)
#set text(hyphenate: false)
#show raw: set text(size: 9pt)
#show raw.where(block: true): it => block(
  fill: luma(245),
  inset: 8pt,
  radius: 4pt,
  width: 100%,
  breakable: false,
  it,
)

#align(center)[
  #text(size: 24pt, weight: "bold")[The Mini-Kernel Book]
  #v(0.3cm)
  #text(size: 14pt)[by Chetan Bhat]
  #v(0.5cm)
  #text(size: 14pt)[A tiny trusted core for mathematics, built step by step]
  #v(0.5cm)
  #text(size: 11pt)[A literate companion to the Rust and C\# implementations]
  #v(0.8cm)
  #emph[Built with assistance from Claude, Codex, and Muse over many fun nights.]
]

#outline(title: "Contents", depth: 2)
#pagebreak()

#include "ch01-idea.typ"
#include "ch02-language.typ"
#include "ch03-substitution.typ"
#include "ch04-reduction.typ"
#include "ch05-typing.typ"
#include "ch05b-typing2.typ"
#include "ch06-surface.typ"
#include "ch07-proofs.typ"
#include "ch07b-arithmetic.typ"
#include "ch08-csharp.typ"
#include "ch09-verification.typ"
