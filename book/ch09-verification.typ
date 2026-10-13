= Verification, omissions, exercises

== What is tested

Every rule has a witness. Kernel units cover identity typing, beta
conversion, ill-typed application, open terms, `refl` acceptance and
rejection, and the `nested_binder_lookup` regression test. Syntax tests
cover rejection of bad checks and unknown constants plus `Nat` literals.
`examples_pass` elaborates both example files — the maintained
end-to-end gate. The C\# `selftest` mirrors all of it, and the two CLIs
are diffed for byte-identical output on every shared input, accept and
reject alike.

== Bugs caught, kept caught

Two real defects fell to this suite, and both are fenced in prose at
the repair site: context entries indexed from the front (wrong variable
past one binder) and a spurious extra shift at the substitution site
(invisible at depth 0 and for closed terms, corrupting open terms under
binders). Touch `shift`, `subst`, or contexts, and these are the tests
that must stay green.

== Deliberate omissions

Universe polymorphism, user-declared inductives, quotient types, eta
conversion, coercions, elaboration with unification and implicits, and
partial application of recursors. Each is named where it would otherwise
be a silent hole — notably the missing eta in `defeq`. They are future
chapters, not oversights.

== Exercises

1. Prove right identity of addition by induction (`natRec` into
   `Prop`): the file tells you where to start.
2. Break a universe claim in `logic.mk` and read the resulting error;
   predict it first from the formation rules.
3. Add `eta` to `defeq` (compare `Lam` against neutral terms) and find
   which tests change character.
4. Port one chapter's rule to a third language; the differential test
   tells you when you agree.

Build this book with `typst compile book/book.typ book/mini-kernel.pdf`
from the repository root.
