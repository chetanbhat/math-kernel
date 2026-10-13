//! Clean-room minimal dependent-type kernel.
//!
//! # What this is
//!
//! A tiny, self-contained kernel in the spirit of Lean's trusted core: the
//! small program that every proof must pass through, so it — and only it —
//! has to be correct for the whole system to be trustworthy. Everything a
//! full assistant does (tactics, typeclasses, notation, Mathlib) elaborates
//! down to terms in the language below, and this file checks them.
//!
//! The implemented theory is a fragment of the Calculus of Inductive
//! Constructions with:
//!
//! * dependent function types (`Pi`), with an impredicative `Prop`
//!   (`Sort 0`) and a predicative hierarchy `Type 0, Type 1, ...`
//!   (`Sort 1`, `Sort 2`, ...). Impredicative means a `Pi` landing in
//!   `Prop` itself lives in `Prop`, no matter how large its domain is —
//!   that is what lets propositions quantify over arbitrary types.
//! * non-recursive `let` (checked, then substituted away),
//! * a fixed menu of inductive-like types, each with constructors and a
//!   dependent eliminator (recursor): `Nat` (`zero`/`succ`/`natRec`),
//!   `Eq` (`refl`/`eqRec`, i.e. Martin-Löf identity with J),
//!   `Empty`/`emptyRec` (explosion), `Unit`/`star`/`unitRec`,
//!   `Sigma`/`pair`/`fst`/`snd` (dependent pairs: conjunction, existence),
//!   `Sum`/`inl`/`inr`/`sumRec` (disjunction).
//!
//! Conversion (definitional equality) is beta + delta + zeta + iota:
//! function application, unfolding of `def`s, unfolding of `let` and of
//! let-bound context variables, and recursor computation on constructors.
//! There is deliberately no elaborator, no universe polymorphism, no
//! general/user-declared inductives, no quotient types, and no eta.
//!
//! # The three judgments
//!
//! The code implements three classic judgments. `Env` holds the global
//! declarations (axioms and defs); `Ctx` holds the types (and optional
//! values) of the local variables currently in scope.
//!
//! * `infer(env, ctx, t)` — synthesis: given a term, compute its type.
//!   Fails on ill-typed or ill-scoped input.
//! * `check(env, ctx, t, expected)` — checking: synthesize `t`'s type and
//!   compare it with `expected` up to [`defeq`]. This is the single entry
//!   point used for every declaration body.
//! * `defeq(env, ctx, a, b)` — conversion: are `a` and `b` the same term
//!   after reduction? Implemented as weak-head normalization on both sides
//!   ([`whnf`]) followed by structural comparison under binders.
//!
//! # Variables: de Bruijn indices
//!
//! Bound variables are nameless numbers. `Bound(0)` is the variable bound
//! by the *innermost* enclosing binder. Example: `lam x. lam y. x` is
//! `Lam("x", _, Lam("y", _, Bound(1)))` — inside both lambdas, `x` sits
//! one binder out, hence index 1. The `String` stored in `Lam`/`Pi`/`Let`
//! is only a pretty-printing hint: alpha-equivalent terms with different
//! hints are definitionally equal (see [`defeq`]).
//!
//! `Ctx.entries` is stored outermost-first (`entries[0]` is the first
//! variable pushed), so looking up `Bound(i)` indexes from the *back*;
//! see [`Ctx::bound_entry`]. A type stored in the context was elaborated
//! under a shorter prefix, so on lookup it is shifted up by `i + 1` to
//! account for the binders between its home prefix and the current end.
//!
//! # Fuel
//!
//! Reduction and equality take a `&mut u64` fuel counter that is decremented
//! on every step; exhaustion is an error, never a silent success. This turns
//! potential non-termination (e.g. unfolding a recursive `def` forever) into
//! a loud failure instead of a hang.

/// Universe level: 0 is `Prop`, n >= 1 is `Type (n - 1)`.
///
/// The hierarchy answers "what is the type of this type?": `Sort(l)` itself
/// has type `Sort(l + 1)` (see `infer`). `Prop` is impredicative — a `Pi`
/// whose codomain lives in `Prop` itself lives in `Prop` — while every
/// `Type n` is predicative: a `Pi` over `Type` levels lives at their maximum.
pub type Level = u64;
pub const PROP: Level = 0;

/// A universe successor must remain representable; wrapping would reach Prop.
pub fn level_successor(level: Level) -> Result<Level, String> {
    level.checked_add(1).ok_or_else(|| "universe level overflow".to_string())
}

/// The term language. Read each constructor as a typing rule with the shape
/// `name(inputs...)`; the rule itself (premises and conclusion) lives in
/// `infer`/`whnf`/`defeq` below.
///
/// A recurring design point: introduction forms that would need type
/// *inference* to guess a missing type instead carry it explicitly, so that
/// synthesis never has to guess. That is why `Pair` carries its `Sigma`
/// type, `Inl`/`Inr` carry their `Sum` type, and `Refl` carries both its
/// type `A` and its value: from `pair S a b` the checker verifies `S` is a
/// `Sigma` and checks `a`/`b` against its components, instead of having to
/// invent `S` out of thin air (impossible in general for dependent `B`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Sort(Level),
    Bound(usize), // de Bruijn index
    Const(String),
    App(Box<Term>, Box<Term>),
    Lam(String, Box<Term>, Box<Term>),
    Pi(String, Box<Term>, Box<Term>),
    Let(String, Box<Term>, Box<Term>, Box<Term>),
    NatTy,
    Zero,
    Succ(Box<Term>),
    NatRec(Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    Eq(Box<Term>, Box<Term>, Box<Term>),
    Refl(Box<Term>, Box<Term>),
    EqRec(Box<Term>, Box<Term>, Box<Term>, Box<Term>, Box<Term>, Box<Term>),
    Empty,
    EmptyRec(Box<Term>, Box<Term>),
    Unit,
    Star,
    UnitRec(Box<Term>, Box<Term>, Box<Term>),
    Sigma(Box<Term>, Box<Term>),
    Pair(Box<Term>, Box<Term>, Box<Term>),
    Fst(Box<Term>),
    Snd(Box<Term>),
    Sum(Box<Term>, Box<Term>),
    Inl(Box<Term>, Box<Term>),
    Inr(Box<Term>, Box<Term>),
    SumRec(Box<Term>, Box<Term>, Box<Term>, Box<Term>),
}

#[derive(Clone, Debug)]
pub enum Decl {
    Axiom { ty: Term },
    Def { ty: Term, value: Term },
}

#[derive(Clone, Debug, Default)]
pub struct Env {
    decls: Vec<(String, Decl)>,
}

impl Env {
    pub fn new() -> Self {
        Env { decls: Vec::new() }
    }

    pub fn lookup(&self, name: &str) -> Option<&Decl> {
        self.decls
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, d)| d)
    }

    fn push(&mut self, name: String, decl: Decl) -> Result<(), String> {
        // Constants refer to global names, so redefining one would change the
        // meaning of declarations that have already been checked.
        if self.lookup(&name).is_some() {
            return Err(format!("duplicate declaration `{name}`"));
        }
        // Validate before mutation, against the old environment: this also
        // rejects self references, forward references, and open declarations.
        let mut fuel = 100_000;
        match &decl {
            Decl::Axiom { ty } => { sort_of(self, &Ctx::default(), ty, &mut fuel)?; }
            Decl::Def { ty, value } => check(self, &Ctx::default(), value, ty, &mut fuel)?,
        }
        self.decls.push((name, decl));
        Ok(())
    }

    pub fn push_axiom(&mut self, name: String, ty: Term) -> Result<(), String> {
        self.push(name, Decl::Axiom { ty })
    }

    pub fn push_def(&mut self, name: String, ty: Term, value: Term) -> Result<(), String> {
        self.push(name, Decl::Def { ty, value })
    }
}

#[derive(Clone, Debug)]
struct CtxEntry {
    ty: Term,
    val: Option<Term>,
}

#[derive(Clone, Debug, Default)]
pub struct Ctx {
    entries: Vec<CtxEntry>,
}

impl Ctx {
    // Only typing rules may append entries, after validating their premises.
    fn extended(&self, ty: Term, val: Option<Term>) -> Ctx {
        let mut entries = self.entries.clone();
        entries.push(CtxEntry { ty, val });
        Ctx { entries }
    }

    /// Look up de Bruijn index `i` (`Bound(0)` is the innermost binder).
    /// Entries are stored outermost-first, so index from the back:
    /// `Bound(i)` in a context of length `n` refers to `entries[n - 1 - i]`.
    ///
    /// Worked example: context `[p : Prop, h : p]` (so `entries[0]` is `p`,
    /// `entries[1]` is `h`). `Bound(0)` is `h` (`entries[2 - 1 - 0]`) and
    /// `Bound(1)` is `p` (`entries[2 - 1 - 1]`). An earlier version of this
    /// file indexed from the front (`entries[i]`), which silently returned
    /// the *wrong variable* whenever two or more binders were in scope;
    /// the `nested_binder_lookup` test pins the correct order.
    ///
    /// Returns `None` when `i` is out of range, which `infer` reports as an
    /// "unbound variable" error (a closed term must never mention one).
    fn bound_entry(&self, i: usize) -> Option<&CtxEntry> {
        i.checked_add(1)
            .and_then(|offset| self.entries.len().checked_sub(offset))
            .and_then(|j| self.entries.get(j))
    }
}

/// Shift de Bruijn indices at or above `cutoff` by `n` (negative allowed).
///
/// Shifting repairs indices when a term moves under more binders (`n > 0`)
/// or when an outer binder disappears (`n == -1`, used by [`subst_top`]).
/// Only *free* indices (those `>= cutoff`, i.e. bound outside the traversed
/// prefix) move; indices bound by binders inside `t` are preserved by
/// raising `cutoff` as each binder is crossed. Domains shift at the current
/// cutoff while bodies shift one higher, because the body lives under one
/// more binder — get this wrong and variables silently point at the wrong
/// binder, the classic de Bruijn bug this file's tests guard against.
pub fn shift(t: &Term, cutoff: usize, n: isize) -> Term {
    match t {
        Term::Sort(_) | Term::Const(_) | Term::NatTy | Term::Zero | Term::Empty
        | Term::Unit | Term::Star => t.clone(),
        Term::Bound(i) => {
            if *i >= cutoff {
                Term::Bound((*i as isize + n) as usize)
            } else {
                t.clone()
            }
        }
        Term::App(f, a) => Term::App(
            Box::new(shift(f, cutoff, n)),
            Box::new(shift(a, cutoff, n)),
        ),
        Term::Lam(x, d, b) => Term::Lam(
            x.clone(),
            Box::new(shift(d, cutoff, n)),
            Box::new(shift(b, cutoff + 1, n)),
        ),
        Term::Pi(x, d, b) => Term::Pi(
            x.clone(),
            Box::new(shift(d, cutoff, n)),
            Box::new(shift(b, cutoff + 1, n)),
        ),
        Term::Let(x, ty, v, b) => Term::Let(
            x.clone(),
            Box::new(shift(ty, cutoff, n)),
            Box::new(shift(v, cutoff, n)),
            Box::new(shift(b, cutoff + 1, n)),
        ),
        Term::Succ(p) => Term::Succ(Box::new(shift(p, cutoff, n))),
        Term::NatRec(m, z, s, k) => Term::NatRec(
            Box::new(shift(m, cutoff, n)),
            Box::new(shift(z, cutoff, n)),
            Box::new(shift(s, cutoff, n)),
            Box::new(shift(k, cutoff, n)),
        ),
        Term::Eq(a, x, y) => Term::Eq(
            Box::new(shift(a, cutoff, n)),
            Box::new(shift(x, cutoff, n)),
            Box::new(shift(y, cutoff, n)),
        ),
        Term::Refl(a, x) => Term::Refl(
            Box::new(shift(a, cutoff, n)),
            Box::new(shift(x, cutoff, n)),
        ),
        Term::EqRec(a, l, m, h, x, e) => Term::EqRec(
            Box::new(shift(a, cutoff, n)),
            Box::new(shift(l, cutoff, n)),
            Box::new(shift(m, cutoff, n)),
            Box::new(shift(h, cutoff, n)),
            Box::new(shift(x, cutoff, n)),
            Box::new(shift(e, cutoff, n)),
        ),
        Term::EmptyRec(m, h) => Term::EmptyRec(
            Box::new(shift(m, cutoff, n)),
            Box::new(shift(h, cutoff, n)),
        ),
        Term::UnitRec(m, h, u) => Term::UnitRec(
            Box::new(shift(m, cutoff, n)),
            Box::new(shift(h, cutoff, n)),
            Box::new(shift(u, cutoff, n)),
        ),
        Term::Sigma(a, b) => Term::Sigma(
            Box::new(shift(a, cutoff, n)),
            Box::new(shift(b, cutoff + 1, n)),
        ),
        Term::Pair(s, a, b) => Term::Pair(
            Box::new(shift(s, cutoff, n)),
            Box::new(shift(a, cutoff, n)),
            Box::new(shift(b, cutoff, n)),
        ),
        Term::Fst(p) => Term::Fst(Box::new(shift(p, cutoff, n))),
        Term::Snd(p) => Term::Snd(Box::new(shift(p, cutoff, n))),
        Term::Sum(a, b) => Term::Sum(
            Box::new(shift(a, cutoff, n)),
            Box::new(shift(b, cutoff, n)),
        ),
        Term::Inl(s, a) => Term::Inl(
            Box::new(shift(s, cutoff, n)),
            Box::new(shift(a, cutoff, n)),
        ),
        Term::Inr(s, b) => Term::Inr(
            Box::new(shift(s, cutoff, n)),
            Box::new(shift(b, cutoff, n)),
        ),
        Term::SumRec(m, l, r, s) => Term::SumRec(
            Box::new(shift(m, cutoff, n)),
            Box::new(shift(l, cutoff, n)),
            Box::new(shift(r, cutoff, n)),
            Box::new(shift(s, cutoff, n)),
        ),
    }
}

/// Substitute `s` for de Bruijn index `j` in `t`.
///
/// This is the standard capture-avoiding substitution (TAPL, chapter 6):
/// each crossed binder increments `j` (the target sits one level deeper)
/// and weakens `s` with `shift(s, 0, 1)` (it must stay meaningful under the
/// extra binder). At the replacement site `s` is used **unchanged** — the
/// weakening along the path already put it in exactly the right scope.
/// An earlier version of this file applied one more `shift(s, 0, j)` at the
/// site, which is the identity at depth 0 (so every top-level test passed)
/// but corrupts open terms substituted under binders; the `eqSymm` example
/// in `examples/logic.mk` is the regression test that caught it.
pub fn subst(t: &Term, j: usize, s: &Term) -> Term {
    match t {
        // `s` is weakened on each crossed binder by the recursive cases
        // below, so it is already correctly scoped here: no extra shift.
        Term::Bound(i) => {
            if *i == j {
                s.clone()
            } else {
                t.clone()
            }
        }
        Term::Lam(x, d, b) => Term::Lam(
            x.clone(),
            Box::new(subst(d, j, s)),
            Box::new(subst(b, j + 1, &shift(s, 0, 1))),
        ),
        Term::Pi(x, d, b) => Term::Pi(
            x.clone(),
            Box::new(subst(d, j, s)),
            Box::new(subst(b, j + 1, &shift(s, 0, 1))),
        ),
        Term::Let(x, ty, v, b) => Term::Let(
            x.clone(),
            Box::new(subst(ty, j, s)),
            Box::new(subst(v, j, s)),
            Box::new(subst(b, j + 1, &shift(s, 0, 1))),
        ),
        Term::Sigma(a, b) => Term::Sigma(
            Box::new(subst(a, j, s)),
            Box::new(subst(b, j + 1, &shift(s, 0, 1))),
        ),
        Term::App(f, a) => Term::App(
            Box::new(subst(f, j, s)),
            Box::new(subst(a, j, s)),
        ),
        Term::Sort(_) | Term::Const(_) | Term::NatTy | Term::Zero | Term::Empty
        | Term::Unit | Term::Star => t.clone(),
        Term::Succ(p) => Term::Succ(Box::new(subst(p, j, s))),
        Term::NatRec(m, z, k, n) => Term::NatRec(
            Box::new(subst(m, j, s)),
            Box::new(subst(z, j, s)),
            Box::new(subst(k, j, s)),
            Box::new(subst(n, j, s)),
        ),
        Term::Eq(a, x, y) => Term::Eq(
            Box::new(subst(a, j, s)),
            Box::new(subst(x, j, s)),
            Box::new(subst(y, j, s)),
        ),
        Term::Refl(a, x) => Term::Refl(
            Box::new(subst(a, j, s)),
            Box::new(subst(x, j, s)),
        ),
        Term::EqRec(a, l, m, h, x, e) => Term::EqRec(
            Box::new(subst(a, j, s)),
            Box::new(subst(l, j, s)),
            Box::new(subst(m, j, s)),
            Box::new(subst(h, j, s)),
            Box::new(subst(x, j, s)),
            Box::new(subst(e, j, s)),
        ),
        Term::EmptyRec(m, h) => Term::EmptyRec(
            Box::new(subst(m, j, s)),
            Box::new(subst(h, j, s)),
        ),
        Term::UnitRec(m, h, u) => Term::UnitRec(
            Box::new(subst(m, j, s)),
            Box::new(subst(h, j, s)),
            Box::new(subst(u, j, s)),
        ),
        Term::Pair(ty, a, b) => Term::Pair(
            Box::new(subst(ty, j, s)),
            Box::new(subst(a, j, s)),
            Box::new(subst(b, j, s)),
        ),
        Term::Fst(p) => Term::Fst(Box::new(subst(p, j, s))),
        Term::Snd(p) => Term::Snd(Box::new(subst(p, j, s))),
        Term::Sum(a, b) => Term::Sum(
            Box::new(subst(a, j, s)),
            Box::new(subst(b, j, s)),
        ),
        Term::Inl(ty, a) => Term::Inl(
            Box::new(subst(ty, j, s)),
            Box::new(subst(a, j, s)),
        ),
        Term::Inr(ty, b) => Term::Inr(
            Box::new(subst(ty, j, s)),
            Box::new(subst(b, j, s)),
        ),
        Term::SumRec(m, l, r, s2) => Term::SumRec(
            Box::new(subst(m, j, s)),
            Box::new(subst(l, j, s)),
            Box::new(subst(r, j, s)),
            Box::new(subst(s2, j, s)),
        ),
    }
}

/// Substitute the outermost binder: `([0 := s] t)` with index cleanup.
///
/// Used by every beta step (`App(Lam, arg)` becomes `subst_top(arg, body)`)
/// and by every dependent elimination whose result type mentions the target
/// (e.g. `Snd(p)` has type `B[Fst(p)/x]`). First `s` is lifted (it will be
/// used one binder deeper), then index 0 is replaced throughout `t`, then
/// everything shifts down by one because the eliminated binder is gone.
pub fn subst_top(s: &Term, t: &Term) -> Term {
    shift(&subst(t, 0, &shift(s, 0, 1)), 0, -1)
}

/// Weak head normal form: beta + delta + zeta + iota.
///
/// Reduces only the *outermost* redex, repeatedly, and stops at the first
/// term whose head is not reducible. The rules, in the order the `match`
/// tries them:
///
/// | head shape | rule | example |
/// |---|---|---|
/// | `App(f, a)` with `f → Lam` | beta | `(lam x. x) zero → zero` |
/// | `Const` of a `def` | delta | unfold the definition |
/// | `Bound(i)` with a let-value | zeta | let-bound variable lookup |
/// | `Let(_, _, v, b)` | zeta | `let x := v; b → b[v/x]` |
/// | `NatRec(m, z, s, zero/succ p)` | iota | primitive recursion computes |
/// | `EqRec(..., refl)` | iota | transport along reflexivity vanishes |
/// | `Fst/Snd(pair ..)` | iota | projections compute |
/// | `SumRec(..., inl/inr ..)` | iota | case analysis computes |
/// | `UnitRec(..., star)` | iota | unit elimination computes |
///
/// "Weak head" means arguments are never reduced unless the head demands
/// it, and reduction stops under binders: `Lam`/`Pi` bodies are returned
/// untouched. A term that stops with a variable, axiom, or stuck eliminator
/// (e.g. `natRec m z s n` for neutral `n`) at its head is called *neutral*;
/// neutral terms only compare structurally in [`defeq`].
///
/// Each loop iteration consumes fuel, and nested `whnf` calls (on function
/// heads and recursor targets) share the same counter, so one budget caps
/// the whole reduction tree.
pub fn whnf(env: &Env, ctx: &Ctx, t: &Term, fuel: &mut u64) -> Result<Term, String> {
    let mut cur = t.clone();
    loop {
        if *fuel == 0 {
            return Err("reduction fuel exhausted".to_string());
        }
        *fuel -= 1;
        match cur {
            Term::App(f, a) => {
                let fh = whnf(env, ctx, &f, fuel)?;
                match fh {
                    Term::Lam(_, _, b) => {
                        cur = subst_top(&a, &b);
                    }
                    _ => return Ok(Term::App(Box::new(fh), a)),
                }
            }
            Term::Const(n) => match env.lookup(&n) {
                Some(Decl::Def { value, .. }) => {
                    cur = value.clone();
                }
                _ => return Ok(Term::Const(n)),
            },
            Term::Bound(i) => match ctx.bound_entry(i).and_then(|e| e.val.clone()) {
                Some(v) => {
                    cur = shift(&v, 0, (i + 1) as isize);
                }
                None => return Ok(Term::Bound(i)),
            },
            Term::Let(_, _, v, b) => {
                cur = subst_top(&v, &b);
            }
            Term::NatRec(m, z, s, n) => {
                let nh = whnf(env, ctx, &n, fuel)?;
                match nh {
                    Term::Zero => {
                        cur = *z;
                    }
                    Term::Succ(p) => {
                        let rec = Term::NatRec(m.clone(), z.clone(), s.clone(), p.clone());
                        cur = Term::App(
                            Box::new(Term::App(s, p)),
                            Box::new(rec),
                        );
                    }
                    _ => return Ok(Term::NatRec(m, z, s, Box::new(nh))),
                }
            }
            Term::EqRec(a, l, m, h, x, e) => {
                let eh = whnf(env, ctx, &e, fuel)?;
                match eh {
                    Term::Refl(_, _) => {
                        cur = *h;
                    }
                    _ => {
                        return Ok(Term::EqRec(a, l, m, h, x, Box::new(eh)));
                    }
                }
            }
            Term::Fst(p) => {
                let ph = whnf(env, ctx, &p, fuel)?;
                match ph {
                    Term::Pair(_, a, _) => {
                        cur = *a;
                    }
                    _ => return Ok(Term::Fst(Box::new(ph))),
                }
            }
            Term::Snd(p) => {
                let ph = whnf(env, ctx, &p, fuel)?;
                match ph {
                    Term::Pair(_, _, b) => {
                        cur = *b;
                    }
                    _ => return Ok(Term::Snd(Box::new(ph))),
                }
            }
            Term::SumRec(m, l, r, s) => {
                let sh = whnf(env, ctx, &s, fuel)?;
                match sh {
                    Term::Inl(_, a) => {
                        cur = Term::App(l, a);
                    }
                    Term::Inr(_, b) => {
                        cur = Term::App(r, b);
                    }
                    _ => return Ok(Term::SumRec(m, l, r, Box::new(sh))),
                }
            }
            Term::UnitRec(m, h, u) => {
                let uh = whnf(env, ctx, &u, fuel)?;
                match uh {
                    Term::Star => {
                        cur = *h;
                    }
                    _ => return Ok(Term::UnitRec(m, h, Box::new(uh))),
                }
            }
            Term::EmptyRec(m, h) => {
                let hh = whnf(env, ctx, &h, fuel)?;
                return Ok(Term::EmptyRec(m, Box::new(hh)));
            }
            _ => return Ok(cur),
        }
    }
}

/// Definitional equality up to whnf, structural below binders.
///
/// The algorithm: if the terms are already syntactically equal, succeed
/// fast (this also makes reflexivity proofs cheap). Otherwise reduce both
/// sides with [`whnf`] and compare head constructors; under binders, extend
/// the context and compare bodies. Binder name hints are ignored throughout,
/// so alpha-equivalent terms are equal. `Const`s that survive `whnf` are
/// axioms or stuck builtins and compare by name only.
///
/// Two honest limitations, both documented rather than hidden: there is no
/// eta (a bare `f` is not equal to `lam x. f x` here, though Lean equates
/// them), and `let`-bound context values are unfolded by `whnf`, so the
/// structural `Let` case below only fires for neutral lets. Returns `Ok(true
/// / false)`; `Err` means fuel ran out, never "not equal".
pub fn defeq(env: &Env, ctx: &Ctx, a: &Term, b: &Term, fuel: &mut u64) -> Result<bool, String> {
    if a == b {
        return Ok(true);
    }
    if *fuel == 0 {
        return Err("definitional-equality fuel exhausted".to_string());
    }
    *fuel -= 1;
    let wa = whnf(env, ctx, a, fuel)?;
    let wb = whnf(env, ctx, b, fuel)?;
    if wa == wb {
        return Ok(true);
    }
    match (wa, wb) {
        (Term::Sort(i), Term::Sort(j)) => Ok(i == j),
        (Term::Bound(i), Term::Bound(j)) => Ok(i == j),
        (Term::Const(x), Term::Const(y)) => Ok(x == y),
        (Term::App(f1, a1), Term::App(f2, a2)) => {
            Ok(defeq(env, ctx, &f1, &f2, fuel)? && defeq(env, ctx, &a1, &a2, fuel)?)
        }
        (Term::Lam(_, t1, b1), Term::Lam(_, t2, b2))
        | (Term::Pi(_, t1, b1), Term::Pi(_, t2, b2)) => {
            if !defeq(env, ctx, &t1, &t2, fuel)? {
                return Ok(false);
            }
            let ctx1 = ctx.extended((*t1).clone(), None);
            defeq(env, &ctx1, &b1, &b2, fuel)
        }
        (Term::Let(_, t1, v1, b1), Term::Let(_, t2, v2, b2)) => {
            if !defeq(env, ctx, &t1, &t2, fuel)? || !defeq(env, ctx, &v1, &v2, fuel)? {
                return Ok(false);
            }
            let ctx1 = ctx.extended((*t1).clone(), Some((*v1).clone()));
            defeq(env, &ctx1, &b1, &b2, fuel)
        }
        (Term::Zero, Term::Zero)
        | (Term::Empty, Term::Empty)
        | (Term::Unit, Term::Unit)
        | (Term::Star, Term::Star)
        | (Term::NatTy, Term::NatTy) => Ok(true),
        (Term::Succ(x), Term::Succ(y)) => defeq(env, ctx, &x, &y, fuel),
        (Term::Fst(x), Term::Fst(y)) | (Term::Snd(x), Term::Snd(y)) => {
            defeq(env, ctx, &x, &y, fuel)
        }
        (Term::NatRec(m1, z1, s1, n1), Term::NatRec(m2, z2, s2, n2)) => Ok(defeq(env, ctx, &m1, &m2, fuel)?
            && defeq(env, ctx, &z1, &z2, fuel)?
            && defeq(env, ctx, &s1, &s2, fuel)?
            && defeq(env, ctx, &n1, &n2, fuel)?),
        (Term::Eq(a1, x1, y1), Term::Eq(a2, x2, y2)) => Ok(defeq(env, ctx, &a1, &a2, fuel)?
            && defeq(env, ctx, &x1, &x2, fuel)?
            && defeq(env, ctx, &y1, &y2, fuel)?),
        (Term::Refl(a1, x1), Term::Refl(a2, x2)) => {
            Ok(defeq(env, ctx, &a1, &a2, fuel)? && defeq(env, ctx, &x1, &x2, fuel)?)
        }
        (
            Term::EqRec(a1, l1, m1, h1, x1, e1),
            Term::EqRec(a2, l2, m2, h2, x2, e2),
        ) => Ok(defeq(env, ctx, &a1, &a2, fuel)?
            && defeq(env, ctx, &l1, &l2, fuel)?
            && defeq(env, ctx, &m1, &m2, fuel)?
            && defeq(env, ctx, &h1, &h2, fuel)?
            && defeq(env, ctx, &x1, &x2, fuel)?
            && defeq(env, ctx, &e1, &e2, fuel)?),
        (Term::EmptyRec(m1, h1), Term::EmptyRec(m2, h2))
        | (Term::Inl(m1, h1), Term::Inl(m2, h2))
        | (Term::Inr(m1, h1), Term::Inr(m2, h2)) => {
            Ok(defeq(env, ctx, &m1, &m2, fuel)? && defeq(env, ctx, &h1, &h2, fuel)?)
        }
        (Term::UnitRec(m1, h1, u1), Term::UnitRec(m2, h2, u2)) => {
            Ok(defeq(env, ctx, &m1, &m2, fuel)?
                && defeq(env, ctx, &h1, &h2, fuel)?
                && defeq(env, ctx, &u1, &u2, fuel)?)
        }
        (Term::Sigma(a1, b1), Term::Sigma(a2, b2)) => {
            if !defeq(env, ctx, &a1, &a2, fuel)? {
                return Ok(false);
            }
            let ctx1 = ctx.extended((*a1).clone(), None);
            defeq(env, &ctx1, &b1, &b2, fuel)
        }
        (Term::Sum(a1, b1), Term::Sum(a2, b2)) => {
            // Neither summand binds a variable; both live in the same scope.
            Ok(defeq(env, ctx, &a1, &a2, fuel)? && defeq(env, ctx, &b1, &b2, fuel)?)
        }
        (Term::Pair(s1, a1, b1), Term::Pair(s2, a2, b2)) => Ok(defeq(env, ctx, &s1, &s2, fuel)?
            && defeq(env, ctx, &a1, &a2, fuel)?
            && defeq(env, ctx, &b1, &b2, fuel)?),
        (Term::SumRec(m1, l1, r1, s1), Term::SumRec(m2, l2, r2, s2)) => {
            Ok(defeq(env, ctx, &m1, &m2, fuel)?
                && defeq(env, ctx, &l1, &l2, fuel)?
                && defeq(env, ctx, &r1, &r2, fuel)?
                && defeq(env, ctx, &s1, &s2, fuel)?)
        }
        _ => Ok(false),
    }
}

/// Infer the universe level of a type: `t : Sort k`.
///
/// Every declaration type and every domain annotation passes through here,
/// which is what keeps ill-formed types like `App(zero, zero)` out of the
/// system at the front door: if `t`'s own type does not reduce to a `Sort`,
/// `t` is not a type and is rejected with the offending term printed.
pub fn sort_of(env: &Env, ctx: &Ctx, t: &Term, fuel: &mut u64) -> Result<Level, String> {
    let ty = infer(env, ctx, t, fuel)?;
    match whnf(env, ctx, &ty, fuel)? {
        Term::Sort(k) => Ok(k),
        other => Err(format!("expected a type, got {}", pp(&other))),
    }
}

/// Shared shape check for non-dependent recursor motives: `m` must be a
/// `Pi` over `dom` returning some `Sort`. Used by `natRec` and `unitRec`,
/// whose motives have the simple form `target -> Sort _`. (`eqRec` and
/// `sumRec` need richer motive shapes and check them inline.)
fn check_motive_pi(
    env: &Env,
    ctx: &Ctx,
    m: &Term,
    dom: &Term,
    what: &str,
    fuel: &mut u64,
) -> Result<(), String> {
    let mty = whnf(env, ctx, &infer(env, ctx, m, fuel)?, fuel)?;
    match mty {
        Term::Pi(_, d, c) => {
            if !defeq(env, ctx, &d, dom, fuel)? {
                return Err(format!("{what} motive domain mismatch"));
            }
            let ctx1 = ctx.extended((*d).clone(), None);
            match whnf(env, &ctx1, &c, fuel)? {
                Term::Sort(_) => Ok(()),
                _ => Err(format!("{what} motive must return a Sort")),
            }
        }
        _ => Err(format!("{what} motive must be a Pi type into a Sort")),
    }
}

/// Type synthesis. Returns the type of a well-typed term.
#[allow(clippy::too_many_lines)]
pub fn infer(env: &Env, ctx: &Ctx, t: &Term, fuel: &mut u64) -> Result<Term, String> {
    match t {
        Term::Sort(l) => Ok(Term::Sort(level_successor(*l)?)),
        Term::Bound(i) => match ctx.bound_entry(*i) {
            Some(e) => Ok(shift(&e.ty, 0, (*i + 1) as isize)),
            None => Err(format!("unbound variable ${i}")),
        },
        Term::Const(n) => match env.lookup(n) {
            Some(Decl::Axiom { ty }) | Some(Decl::Def { ty, .. }) => Ok(ty.clone()),
            None => Err(format!("unknown constant `{n}`")),
        },
        // Pi formation. The domain is checked in the current context, the
        // codomain under one more binder. Impredicativity: a family landing
        // in `Prop` stays in `Prop` regardless of the domain's level, e.g.
        // `(pi (n : Nat) Empty) : Prop`. Otherwise the level is the maximum,
        // keeping the `Type` hierarchy predicative (no type contains itself).
        Term::Pi(_, a, b) => {
            let i = sort_of(env, ctx, a, fuel)?;
            let ctx1 = ctx.extended((**a).clone(), None);
            let j = sort_of(env, &ctx1, b, fuel)?;
            Ok(Term::Sort(if j == PROP { PROP } else { i.max(j) }))
        }
        Term::Lam(x, d, b) => {
            sort_of(env, ctx, d, fuel)?;
            let ctx1 = ctx.extended((**d).clone(), None);
            let bty = infer(env, &ctx1, b, fuel)?;
            Ok(Term::Pi(x.clone(), d.clone(), Box::new(bty)))
        }
        // Application. The head's type is reduced to weak-head form first:
        // a head that is *definitionally* a `Pi` (e.g. a projected or
        // unfolded definition) applies just as well as a syntactic one.
        // The result type substitutes the argument for the bound variable,
        // which is what makes dependent functions compute in their types.
        Term::App(f, a) => {
            let fty = whnf(env, ctx, &infer(env, ctx, f, fuel)?, fuel)?;
            match fty {
                Term::Pi(_, dom, cod) => {
                    check_known_type(env, ctx, a, &dom, fuel)?;
                    Ok(subst_top(a, &cod))
                }
                _ => Err(format!("application head is not a Pi type: {}", pp(&fty))),
            }
        }
        Term::Let(_, ty, v, b) => {
            sort_of(env, ctx, ty, fuel)?;
            check_known_type(env, ctx, v, ty, fuel)?;
            let ctx1 = ctx.extended((**ty).clone(), Some((**v).clone()));
            let bty = infer(env, &ctx1, b, fuel)?;
            Ok(subst_top(v, &bty))
        }
        Term::NatTy => Ok(Term::Sort(1)),
        Term::Zero => Ok(Term::NatTy),
        Term::Succ(n) => {
            check_known_type(env, ctx, n, &Term::NatTy, fuel)?;
            Ok(Term::NatTy)
        }
        // Primitive recursion on naturals. `motive : Nat -> Sort _` says what
        // is being proved/computed at each number; `z : motive zero` is the
        // base case; the step case takes `n` and the induction hypothesis
        // `motive n` and produces `motive (succ n)`; the whole expression
        // has type `motive n` for the target `n`. This one eliminator gives
        // both induction (motive into `Prop`) and recursion (into `Type`).
        Term::NatRec(m, z, s, n) => {
            check_known_type(env, ctx, n, &Term::NatTy, fuel)?;
            check_motive_pi(env, ctx, m, &Term::NatTy, "natRec", fuel)?;
            let mz = Term::App(m.clone(), Box::new(Term::Zero));
            check_known_type(env, ctx, z, &mz, fuel)?;
            // The expected step type, built by hand:
            // `(n : Nat) -> motive n -> motive (succ n)`. Index audit (the
            // part most likely to be wrong in any kernel): inside the inner
            // `Pi`, `Bound(0)` is the hypothesis `ih` and `Bound(1)` is `n`,
            // so `motive n` is `App(shift(m, 0, 1), Bound(0))` in the step
            // domain (one binder deep, `m` lifted once) and
            // `App(shift(m, 0, 2), Succ(Bound(1)))` in the codomain (two
            // binders deep, `m` lifted twice). Count the lifts or the types
            // silently refer to the wrong variables.
            let s_ty = Term::Pi(
                "n".to_string(),
                Box::new(Term::NatTy),
                Box::new(Term::Pi(
                    "ih".to_string(),
                    Box::new(Term::App(
                        Box::new(shift(m, 0, 1)),
                        Box::new(Term::Bound(0)),
                    )),
                    Box::new(Term::App(
                        Box::new(shift(m, 0, 2)),
                        Box::new(Term::Succ(Box::new(Term::Bound(1)))),
                    )),
                )),
            );
            check_known_type(env, ctx, s, &s_ty, fuel)?;
            Ok(Term::App(m.clone(), n.clone()))
        }
        Term::Eq(a, x, y) => {
            sort_of(env, ctx, a, fuel)?;
            check_known_type(env, ctx, x, a, fuel)?;
            check_known_type(env, ctx, y, a, fuel)?;
            Ok(Term::Sort(PROP))
        }
        Term::Refl(a, x) => {
            sort_of(env, ctx, a, fuel)?;
            check_known_type(env, ctx, x, a, fuel)?;
            Ok(Term::Eq(a.clone(), x.clone(), x.clone()))
        }
        // Path induction (the J rule): to prove `motive x e` for any `x` and
        // proof `e : Eq A lhs x`, it suffices to prove it for the reflexive
        // case, `h : motive lhs refl`. The motive must therefore abstract
        // over *both* the endpoint (`Pi (x : A) ...`) and the proof itself
        // (`Pi (e : Eq A lhs x) ...`) before returning a `Sort` — the nested
        // shape check below enforces exactly that, comparing the motive's
        // proof-domain against `Eq` up to defeq (not just syntactically, so
        // motives through definitions are accepted). `eqSymm` in
        // `examples/logic.mk` exercises this rule end to end.
        Term::EqRec(a, lhs, m, h, x, e) => {
            sort_of(env, ctx, a, fuel)?;
            check_known_type(env, ctx, lhs, a, fuel)?;
            let mty = whnf(env, ctx, &infer(env, ctx, m, fuel)?, fuel)?;
            match mty {
                Term::Pi(_, dom1, cod1) => {
                    if !defeq(env, ctx, &dom1, a, fuel)? {
                        return Err("eqRec motive domain must be A".to_string());
                    }
                    let ctx1 = ctx.extended((*dom1).clone(), None);
                    let cod1w = whnf(env, &ctx1, &cod1, fuel)?;
                    match cod1w {
                        Term::Pi(_, dom2, cod2) => {
                            let exp = Term::Eq(
                                Box::new(shift(a, 0, 1)),
                                Box::new(shift(lhs, 0, 1)),
                                Box::new(Term::Bound(0)),
                            );
                            if !defeq(env, &ctx1, &dom2, &exp, fuel)? {
                                return Err("eqRec motive must take `Eq A a x`".to_string());
                            }
                            let ctx2 = ctx1.extended((*dom2).clone(), None);
                            match whnf(env, &ctx2, &cod2, fuel)? {
                                Term::Sort(_) => {}
                                _ => {
                                    return Err(
                                        "eqRec motive must return a Sort".to_string()
                                    );
                                }
                            }
                        }
                        _ => {
                            return Err(
                                "eqRec motive must take the equality proof".to_string()
                            );
                        }
                    }
                }
                _ => return Err("eqRec motive must be a Pi type".to_string()),
            }
            let h_ty = Term::App(
                Box::new(Term::App(m.clone(), lhs.clone())),
                Box::new(Term::Refl(a.clone(), lhs.clone())),
            );
            check_known_type(env, ctx, h, &h_ty, fuel)?;
            check_known_type(env, ctx, x, a, fuel)?;
            let e_ty = Term::Eq(a.clone(), lhs.clone(), x.clone());
            check_known_type(env, ctx, e, &e_ty, fuel)?;
            Ok(Term::App(
                Box::new(Term::App(m.clone(), x.clone())),
                e.clone(),
            ))
        }
        Term::Empty => Ok(Term::Sort(PROP)),
        Term::EmptyRec(m, h) => {
            sort_of(env, ctx, m, fuel)?;
            check_known_type(env, ctx, h, &Term::Empty, fuel)?;
            Ok((**m).clone())
        }
        Term::Unit => Ok(Term::Sort(1)),
        Term::Star => Ok(Term::Unit),
        Term::UnitRec(m, h, u) => {
            check_motive_pi(env, ctx, m, &Term::Unit, "unitRec", fuel)?;
            let hz = Term::App(m.clone(), Box::new(Term::Star));
            check_known_type(env, ctx, h, &hz, fuel)?;
            check_known_type(env, ctx, u, &Term::Unit, fuel)?;
            Ok(Term::App(m.clone(), u.clone()))
        }
        Term::Sigma(a, b) => {
            let i = sort_of(env, ctx, a, fuel)?;
            let ctx1 = ctx.extended((**a).clone(), None);
            let j = sort_of(env, &ctx1, b, fuel)?;
            // Strong pairs expose their witness via fst. Unlike Pi, they
            // cannot hide a higher-universe domain in impredicative Prop.
            Ok(Term::Sort(i.max(j)))
        }
        Term::Pair(s, a, b) => {
            sort_of(env, ctx, s, fuel)?;
            let sw = whnf(env, ctx, s, fuel)?;
            match sw {
                Term::Sigma(dom, cod) => {
                    check_known_type(env, ctx, a, &dom, fuel)?;
                    let bty = subst_top(a, &cod);
                    check_known_type(env, ctx, b, &bty, fuel)?;
                    Ok((**s).clone())
                }
                _ => Err("pair annotation is not a Sigma type".to_string()),
            }
        }
        Term::Fst(p) => {
            let pty = whnf(env, ctx, &infer(env, ctx, p, fuel)?, fuel)?;
            match pty {
                Term::Sigma(dom, _) => Ok((*dom).clone()),
                _ => Err("fst of a non-Sigma value".to_string()),
            }
        }
        Term::Snd(p) => {
            let pty = whnf(env, ctx, &infer(env, ctx, p, fuel)?, fuel)?;
            match pty {
                Term::Sigma(_, cod) => Ok(subst_top(&Term::Fst(p.clone()), &cod)),
                _ => Err("snd of a non-Sigma value".to_string()),
            }
        }
        Term::Sum(a, b) => {
            let i = sort_of(env, ctx, a, fuel)?;
            let j = sort_of(env, ctx, b, fuel)?;
            Ok(Term::Sort(if i == PROP && j == PROP {
                PROP
            } else {
                i.max(j)
            }))
        }
        Term::Inl(s, a) => {
            sort_of(env, ctx, s, fuel)?;
            let sw = whnf(env, ctx, s, fuel)?;
            match sw {
                Term::Sum(dom, _) => {
                    check_known_type(env, ctx, a, &dom, fuel)?;
                    Ok((**s).clone())
                }
                _ => Err("inl annotation is not a Sum type".to_string()),
            }
        }
        Term::Inr(s, b) => {
            sort_of(env, ctx, s, fuel)?;
            let sw = whnf(env, ctx, s, fuel)?;
            match sw {
                Term::Sum(_, cod) => {
                    check_known_type(env, ctx, b, &cod, fuel)?;
                    Ok((**s).clone())
                }
                _ => Err("inr annotation is not a Sum type".to_string()),
            }
        }
        Term::SumRec(m, l, r, s) => {
            let mty = whnf(env, ctx, &infer(env, ctx, m, fuel)?, fuel)?;
            let dom = match mty {
                Term::Pi(_, d, c) => {
                    let ctx1 = ctx.extended((*d).clone(), None);
                    match whnf(env, &ctx1, &c, fuel)? {
                        Term::Sort(_) => *d,
                        _ => return Err("sumRec motive must return a Sort".to_string()),
                    }
                }
                _ => return Err("sumRec motive must be a Pi type".to_string()),
            };
            let dw = whnf(env, ctx, &dom, fuel)?;
            let (la, rb) = match dw {
                Term::Sum(a, b) => ((*a).clone(), (*b).clone()),
                _ => return Err("sumRec motive domain must be a Sum type".to_string()),
            };
            let m1 = shift(m, 0, 1);
            let dom1 = shift(&dom, 0, 1);
            let l_ty = Term::Pi(
                "a".to_string(),
                Box::new(la),
                Box::new(Term::App(
                    Box::new(m1.clone()),
                    Box::new(Term::Inl(Box::new(dom1.clone()), Box::new(Term::Bound(0)))),
                )),
            );
            check_known_type(env, ctx, l, &l_ty, fuel)?;
            let r_ty = Term::Pi(
                "b".to_string(),
                Box::new(rb),
                Box::new(Term::App(
                    Box::new(m1),
                    Box::new(Term::Inr(Box::new(dom1), Box::new(Term::Bound(0)))),
                )),
            );
            check_known_type(env, ctx, r, &r_ty, fuel)?;
            check_known_type(env, ctx, s, &dom, fuel)?;
            Ok(Term::App(m.clone(), s.clone()))
        }
    }
}

/// Check `t` against `expected` up to definitional equality.
///
/// This is where proofs meet propositions: `refl Nat (add one one)` checks
/// against `Eq Nat (add one one) two` not because the two sides are written
/// identically but because `whnf` computes `add one one` down to `two`
/// inside [`defeq`]. Every `def` body and every `check` declaration in a
/// `.mk` file ends here. The error prints both sides pretty-printed so a
/// failed proof tells you exactly what the checker computed versus what you
/// claimed.
pub fn check(env: &Env, ctx: &Ctx, t: &Term, expected: &Term, fuel: &mut u64) -> Result<(), String> {
    // Reduction may erase ill-typed arguments or let values. Conversion alone
    // cannot establish that a caller-supplied claim is a well-formed type.
    sort_of(env, ctx, expected, fuel)?;
    check_known_type(env, ctx, t, expected, fuel)
}

// Internal conversion check. Its expected type has already been validated
// or constructed by a typing rule from checked premises.
fn check_known_type(env: &Env, ctx: &Ctx, t: &Term, expected: &Term, fuel: &mut u64) -> Result<(), String> {
    let got = infer(env, ctx, t, fuel)?;
    if defeq(env, ctx, &got, expected, fuel)? {
        Ok(())
    } else {
        Err(format!(
            "type mismatch: inferred {} but expected {}",
            pp(&got),
            pp(expected)
        ))
    }
}

/// Closed-term checking with fresh fuel.
#[cfg_attr(not(test), allow(dead_code))]
pub fn check_closed(env: &Env, t: &Term, expected: &Term) -> Result<(), String> {
    let mut fuel = 100_000u64;
    check(env, &Ctx::default(), t, expected, &mut fuel)
}

pub fn pp(t: &Term) -> String {
    let mut names = Vec::new();
    pp_rec(t, &mut names)
}

fn pp_rec(t: &Term, names: &mut Vec<String>) -> String {
    match t {
        Term::Sort(0) => "Prop".to_string(),
        Term::Sort(n) => format!("(Sort {n})"),
        Term::Bound(i) => {
            if *i < names.len() {
                names[names.len() - 1 - i].clone()
            } else {
                format!("${i}")
            }
        }
        Term::Const(n) => n.clone(),
        Term::App(f, a) => format!("(app {} {})", pp_rec(f, names), pp_rec(a, names)),
        Term::Lam(x, d, b) => {
            let ds = pp_rec(d, names);
            names.push(x.clone());
            let bs = pp_rec(b, names);
            names.pop();
            format!("(lam ({x} : {ds}) {bs})")
        }
        Term::Pi(x, d, b) => {
            let ds = pp_rec(d, names);
            names.push(x.clone());
            let bs = pp_rec(b, names);
            names.pop();
            format!("(pi ({x} : {ds}) {bs})")
        }
        Term::Let(x, ty, v, b) => {
            let ts = pp_rec(ty, names);
            let vs = pp_rec(v, names);
            names.push(x.clone());
            let bs = pp_rec(b, names);
            names.pop();
            format!("(let ({x} : {ts} := {vs}) {bs})")
        }
        Term::NatTy => "Nat".to_string(),
        Term::Zero => "zero".to_string(),
        Term::Succ(n) => format!("(succ {})", pp_rec(n, names)),
        Term::NatRec(m, z, s, n) => format!(
            "(natRec {} {} {} {})",
            pp_rec(m, names),
            pp_rec(z, names),
            pp_rec(s, names),
            pp_rec(n, names)
        ),
        Term::Eq(a, x, y) => format!(
            "(Eq {} {} {})",
            pp_rec(a, names),
            pp_rec(x, names),
            pp_rec(y, names)
        ),
        Term::Refl(a, x) => format!("(refl {} {})", pp_rec(a, names), pp_rec(x, names)),
        Term::EqRec(a, l, m, h, x, e) => format!(
            "(eqRec {} {} {} {} {} {})",
            pp_rec(a, names),
            pp_rec(l, names),
            pp_rec(m, names),
            pp_rec(h, names),
            pp_rec(x, names),
            pp_rec(e, names)
        ),
        Term::Empty => "Empty".to_string(),
        Term::EmptyRec(m, h) => {
            format!("(emptyRec {} {})", pp_rec(m, names), pp_rec(h, names))
        }
        Term::Unit => "Unit".to_string(),
        Term::Star => "star".to_string(),
        Term::UnitRec(m, h, u) => format!(
            "(unitRec {} {} {})",
            pp_rec(m, names),
            pp_rec(h, names),
            pp_rec(u, names)
        ),
        Term::Sigma(a, b) => {
            let as_ = pp_rec(a, names);
            names.push("_".to_string());
            let bs = pp_rec(b, names);
            names.pop();
            format!("(Sigma (_ : {as_}) {bs})")
        }
        Term::Pair(s, a, b) => format!(
            "(pair {} {} {})",
            pp_rec(s, names),
            pp_rec(a, names),
            pp_rec(b, names)
        ),
        Term::Fst(p) => format!("(fst {})", pp_rec(p, names)),
        Term::Snd(p) => format!("(snd {})", pp_rec(p, names)),
        Term::Sum(a, b) => format!("(Sum {} {})", pp_rec(a, names), pp_rec(b, names)),
        Term::Inl(s, a) => format!("(inl {} {})", pp_rec(s, names), pp_rec(a, names)),
        Term::Inr(s, b) => format!("(inr {} {})", pp_rec(s, names), pp_rec(b, names)),
        Term::SumRec(m, l, r, s) => format!(
            "(sumRec {} {} {} {})",
            pp_rec(m, names),
            pp_rec(l, names),
            pp_rec(r, names),
            pp_rec(s, names)
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fuel() -> u64 {
        100_000
    }

    fn lam_id_nat() -> Term {
        Term::Lam(
            "n".to_string(),
            Box::new(Term::NatTy),
            Box::new(Term::Bound(0)),
        )
    }

    #[test]
    fn identity_types() {
        let env = Env::new();
        let mut f = fuel();
        let ty = infer(&env, &Ctx::default(), &lam_id_nat(), &mut f).unwrap();
        assert_eq!(
            ty,
            Term::Pi(
                "n".to_string(),
                Box::new(Term::NatTy),
                Box::new(Term::NatTy)
            )
        );
    }

    #[test]
    fn beta_defeq() {
        let env = Env::new();
        let mut f = fuel();
        let applied = Term::App(
            Box::new(lam_id_nat()),
            Box::new(Term::Succ(Box::new(Term::Zero))),
        );
        let one = Term::Succ(Box::new(Term::Zero));
        assert!(defeq(&env, &Ctx::default(), &applied, &one, &mut f).unwrap());
    }

    #[test]
    fn rejects_ill_typed_app() {
        let env = Env::new();
        let mut f = fuel();
        let bad = Term::App(Box::new(Term::Zero), Box::new(Term::Zero));
        assert!(infer(&env, &Ctx::default(), &bad, &mut f).is_err());
    }

    #[test]
    fn rejects_open_term_as_closed() {
        let env = Env::new();
        let mut f = fuel();
        assert!(infer(&env, &Ctx::default(), &Term::Bound(0), &mut f).is_err());
    }

    #[test]
    fn environment_rejects_invalid_declarations_atomically() {
        let mut env = Env::new();
        for ty in [Term::Zero, Term::Bound(0), Term::Const("bad".into())] {
            assert!(env.push_axiom("bad".into(), ty).is_err());
            assert!(env.lookup("bad").is_none());
        }
        for value in [Term::Zero, Term::Bound(0), Term::Const("bad".into())] {
            assert!(env.push_def("bad".into(), Term::Empty, value).is_err());
            assert!(env.lookup("bad").is_none());
        }
        env.push_def("bad".into(), Term::NatTy, Term::Zero).unwrap();
        check_closed(&env, &Term::Const("bad".into()), &Term::NatTy).unwrap();
    }

    #[test]
    fn check_validates_claim_before_conversion() {
        let erased_bad_claim = Term::Let(
            "unused".into(), Box::new(Term::NatTy), Box::new(Term::Star),
            Box::new(Term::NatTy),
        );
        assert!(check_closed(&Env::new(), &Term::Zero, &erased_bad_claim).is_err());
    }

    #[test]
    fn extreme_bound_indices_are_errors() {
        let env = Env::new();
        for ctx in [Ctx::default(), Ctx::default().extended(Term::NatTy, None)] {
            for i in [1, usize::MAX - 1, usize::MAX] {
                assert_eq!(infer(&env, &ctx, &Term::Bound(i), &mut fuel()).unwrap_err(),
                    format!("unbound variable ${i}"));
            }
        }
    }

    #[test]
    fn exhausted_conversion_fails_closed() {
        let env = Env::new();
        let ctx = Ctx::default();
        assert!(whnf(&env, &ctx, &Term::Zero, &mut 0).is_err());
        assert!(defeq(&env, &ctx, &Term::NatTy, &Term::Unit, &mut 0).is_err());
        assert!(check(&env, &ctx, &Term::Zero, &Term::NatTy, &mut 0).is_err());
    }

    #[test]
    fn succ_of_zero_is_nat_by_refl() {
        let env = Env::new();
        let one = Term::Succ(Box::new(Term::Zero));
        let proof = Term::Refl(Box::new(Term::NatTy), Box::new(one.clone()));
        let claim = Term::Eq(
            Box::new(Term::NatTy),
            Box::new(one.clone()),
            Box::new(one),
        );
        assert!(check_closed(&env, &proof, &claim).is_ok());
    }

    // Pins the context-index order: the inner domain and body both mention
    // the *outer* binder, so front-indexing the context (the original bug)
    // checks this against the wrong variable and fails.
    #[test]
    fn nested_binder_lookup() {
        // (pi (p : Prop) (pi (h : p) p)) : Prop. The inner domain and body
        // both mention the outer binder, pinning context-index order.
        let inner = Term::Pi(
            "h".to_string(),
            Box::new(Term::Bound(0)),
            Box::new(Term::Bound(1)),
        );
        let ty = Term::Pi(
            "p".to_string(),
            Box::new(Term::Sort(0)),
            Box::new(inner),
        );
        let mut f = fuel();
        let sort = infer(&Env::new(), &Ctx::default(), &ty, &mut f).unwrap();
        assert_eq!(sort, Term::Sort(0));
    }

    #[test]
    fn wrong_equality_rejected() {
        let env = Env::new();
        let proof = Term::Refl(
            Box::new(Term::NatTy),
            Box::new(Term::Zero),
        );
        let claim = Term::Eq(
            Box::new(Term::NatTy),
            Box::new(Term::Zero),
            Box::new(Term::Succ(Box::new(Term::Zero))),
        );
        assert!(check_closed(&env, &proof, &claim).is_err());
    }

    #[test]
    fn sum_conversion_preserves_local_scope() {
        let env = Env::new();
        let ctx = Ctx::default()
            .extended(Term::Sort(1), Some(Term::Unit))
            .extended(Term::Sort(1), Some(Term::NatTy));
        let sum = |right| Term::Sum(Box::new(Term::NatTy), Box::new(right));
        // Bound(0) unfolds to Nat, while Bound(1) unfolds to Unit.
        // Sum has no binder: adding one would move both lookups incorrectly.
        assert!(defeq(
            &env, &ctx, &sum(Term::Bound(0)), &sum(Term::NatTy), &mut fuel()
        ).unwrap());
        assert!(!defeq(
            &env, &ctx, &sum(Term::Bound(1)), &sum(Term::NatTy), &mut fuel()
        ).unwrap());
    }

    #[test]
    fn universe_successor_does_not_wrap() {
        let env = Env::new();
        let ctx = Ctx::default();
        let top = infer(&env, &ctx, &Term::Sort(u64::MAX - 1), &mut fuel()).unwrap();
        assert_eq!(top, Term::Sort(u64::MAX));
        let error = infer(&env, &ctx, &Term::Sort(u64::MAX), &mut fuel())
            .expect_err("the universe successor must not wrap to Prop");
        assert_eq!(error, "universe level overflow");
    }

    #[test]
    fn duplicate_insertion_preserves_environment() {
        for first_axiom in [false, true] {
            for second_axiom in [false, true] {
                let mut env = Env::new();
                if first_axiom {
                    env.push_axiom("P".into(), Term::Sort(0)).unwrap();
                } else {
                    env.push_def("P".into(), Term::Sort(0),
                        Term::Eq(Box::new(Term::NatTy), Box::new(Term::Zero), Box::new(Term::Zero)))
                        .unwrap();
                }
                let result = if second_axiom {
                    env.push_axiom("P".into(), Term::Sort(1))
                } else {
                    env.push_def("P".into(), Term::Sort(1), Term::NatTy)
                };
                assert_eq!(result.unwrap_err(), "duplicate declaration `P`");
                assert_eq!(env.decls.len(), 1);
                match env.lookup("P").unwrap() {
                    Decl::Axiom { ty } => {
                        assert!(first_axiom);
                        assert_eq!(*ty, Term::Sort(0));
                    }
                    Decl::Def { ty, value } => {
                        assert!(!first_axiom);
                        assert_eq!(*ty, Term::Sort(0));
                        assert!(matches!(value, Term::Eq(..)));
                    }
                }
            }
        }
    }
}
