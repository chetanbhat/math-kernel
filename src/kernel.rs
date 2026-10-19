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
//! `Ctx` is a persistent innermost-first stack (`head` is `Bound(0)`),
//! shared between parent and child scopes, so looking up `Bound(i)` walks
//! `i` parent links; see [`Ctx::bound_entry`]. A type stored in the context was elaborated
//! under a shorter prefix, so on lookup it is shifted up by `i + 1` to
//! account for the binders between its home prefix and the current end.
//!
//! # Fuel
//!
//! Reduction and nontrivial equality steps share a `&mut u64` fuel counter;
//! exhaustion is an error. This caps expensive conversion, not syntax depth,
//! substitution size, or native stack use. Recursive global defs are rejected
//! by environment insertion, independently of fuel.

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
    /// Compact `Nat` literal: `NatLit(k)` means `k` applications of `Succ`
    /// to `Zero`, without a `k`-deep heap spine. Surface decimal literals
    /// elaborate to this form (see `syntax::MAX_NAT_LITERAL`); `Succ` still
    /// exists for explicitly written successors. Conversion compares mixed
    /// `Succ`/`NatLit` numerals by value (see [`nat_value`]).
    NatLit(u64),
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

/// One context entry plus its parent scope. Contexts share their prefix:
/// extending clones one `Rc`, so deep-but-legal binder nesting costs O(1)
/// per level instead of re-cloning the whole prefix (which made 9000 nested
/// binders resident in ~7 GiB).
#[derive(Debug)]
struct CtxNode {
    entry: CtxEntry,
    parent: Option<std::rc::Rc<CtxNode>>,
}

#[derive(Clone, Debug, Default)]
pub struct Ctx {
    /// Innermost-first stack: `head` is `Bound(0)`. `len` is the number of
    /// entries, so `Bound(i)` is valid exactly when `i < len`.
    head: Option<std::rc::Rc<CtxNode>>,
    len: usize,
}

impl Ctx {
    // Kernel rules use validated entries. The syntax layer also builds a
    // temporary context for conversion-based proof search; its emitted term
    // is independently checked in the kernel's validated context.
    pub(crate) fn extended(&self, ty: Term, val: Option<Term>) -> Ctx {
        Ctx {
            head: Some(std::rc::Rc::new(CtxNode {
                entry: CtxEntry { ty, val },
                parent: self.head.clone(),
            })),
            len: self.len + 1,
        }
    }

    /// Look up de Bruijn index `i` (`Bound(0)` is the innermost binder,
    /// i.e. `head`; each step outward follows one `parent` link).
    ///
    /// Worked example: context `[p : Prop, h : p]` (pushed `p` first, then
    /// `h`). `Bound(0)` is `h` and `Bound(1)` is `p`. An earlier version of
    /// this file indexed a front-stored vector (`entries[i]`), which
    /// silently returned the *wrong variable* whenever two or more binders
    /// were in scope; the `nested_binder_lookup` test pins the correct order.
    ///
    /// Returns `None` when `i` is out of range, which `infer` reports as an
    /// "unbound variable" error (a closed term must never mention one).
    fn bound_entry(&self, i: usize) -> Option<&CtxEntry> {
        if i >= self.len {
            return None;
        }
        let mut node = self.head.as_deref()?;
        for _ in 0..i {
            node = node.parent.as_deref()?;
        }
        Some(&node.entry)
    }
}

/// One scope-aware traversal for all variable operations. Only Lam/Pi/Let
/// bodies and Sigma codomains add a binder; annotations and values do not.
fn map_vars(
    t: &Term,
    depth: usize,
    var: &impl Fn(usize, usize) -> Result<Term, String>,
) -> Result<Term, String> {
    let child = |t| map_vars(t, depth, var).map(Box::new);
    let body = |t| {
        let next = depth.checked_add(1).ok_or("variable index overflow")?;
        map_vars(t, next, var).map(Box::new)
    };
    Ok(match t {
        Term::Bound(i) => return var(*i, depth),
        Term::Sort(_) | Term::Const(_) | Term::NatTy | Term::Zero | Term::NatLit(_)
        | Term::Empty | Term::Unit | Term::Star => t.clone(),
        Term::App(f, a) => Term::App(child(f)?, child(a)?),
        Term::Lam(x, d, b) => Term::Lam(x.clone(), child(d)?, body(b)?),
        Term::Pi(x, d, b) => Term::Pi(x.clone(), child(d)?, body(b)?),
        Term::Let(x, ty, v, b) => Term::Let(x.clone(), child(ty)?, child(v)?, body(b)?),
        Term::Sigma(a, b) => Term::Sigma(child(a)?, body(b)?),
        Term::Succ(n) => Term::Succ(child(n)?),
        Term::NatRec(m, z, s, n) => Term::NatRec(child(m)?, child(z)?, child(s)?, child(n)?),
        Term::Eq(a, x, y) => Term::Eq(child(a)?, child(x)?, child(y)?),
        Term::Refl(a, x) => Term::Refl(child(a)?, child(x)?),
        Term::EqRec(a, l, m, h, x, e) =>
            Term::EqRec(child(a)?, child(l)?, child(m)?, child(h)?, child(x)?, child(e)?),
        Term::EmptyRec(m, h) => Term::EmptyRec(child(m)?, child(h)?),
        Term::UnitRec(m, h, u) => Term::UnitRec(child(m)?, child(h)?, child(u)?),
        Term::Pair(s, a, b) => Term::Pair(child(s)?, child(a)?, child(b)?),
        Term::Fst(p) => Term::Fst(child(p)?),
        Term::Snd(p) => Term::Snd(child(p)?),
        Term::Sum(a, b) => Term::Sum(child(a)?, child(b)?),
        Term::Inl(s, a) => Term::Inl(child(s)?, child(a)?),
        Term::Inr(s, b) => Term::Inr(child(s)?, child(b)?),
        Term::SumRec(m, l, r, s) => Term::SumRec(child(m)?, child(l)?, child(r)?, child(s)?),
    })
}

/// Shift free indices by `n`, rejecting overflow and capture of local binders.
pub fn shift(t: &Term, cutoff: usize, n: isize) -> Result<Term, String> {
    map_vars(t, cutoff, &|i, depth| {
        if i < depth { return Ok(Term::Bound(i)); }
        i.checked_add_signed(n).filter(|j| *j >= depth).map(Term::Bound)
            .ok_or_else(|| "variable index overflow".to_string())
    })
}

/// Lift an argument into the scope of `depth` additional binders.
fn lift(t: &Term, depth: usize) -> Result<Term, String> {
    let n = isize::try_from(depth).map_err(|_| "variable index overflow")?;
    shift(t, 0, n)
}

/// Iterative value of a closed `Nat` numeral: `Zero`, `Succ` spines, and the
/// compact `NatLit` form all count. Returns `None` for open terms, non-`Nat`
/// terms, and values exceeding `u64`.
///
/// This is iterative (no call-stack use) so that million-scale numerals are
/// cheap: typing checks them without recursing per `Succ`, and conversion
/// compares them by value instead of burning a unit of fuel per constructor.
pub fn nat_value(t: &Term) -> Option<u64> {
    let mut acc: u64 = 0;
    let mut cur = t;
    loop {
        match cur {
            Term::Zero => return Some(acc),
            Term::NatLit(k) => return acc.checked_add(*k),
            Term::Succ(p) => {
                acc = acc.checked_add(1)?;
                cur = p;
            }
            _ => return None,
        }
    }
}

/// Replace the outermost binder and remove it in one traversal.
/// At depth d: indices below d are local; d becomes the lifted argument;
/// indices above d lose one binder. No temporary up/down shifts are needed.
pub fn subst_top(s: &Term, t: &Term) -> Result<Term, String> {
    map_vars(t, 0, &|i, depth| match i.cmp(&depth) {
        std::cmp::Ordering::Less => Ok(Term::Bound(i)),
        std::cmp::Ordering::Equal => lift(s, depth),
        std::cmp::Ordering::Greater => Ok(Term::Bound(i - 1)),
    })
}

/// Weak head normal form: beta + delta + zeta + iota.
/// This low-level operation assumes checked inputs; it does not validate them.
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
                        cur = subst_top(&a, &b)?;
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
                    cur = lift(&v, i + 1)?;
                }
                None => return Ok(Term::Bound(i)),
            },
            Term::Let(_, _, v, b) => {
                cur = subst_top(&v, &b)?;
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
                    Term::NatLit(k) => {
                        if k == 0 {
                            cur = *z;
                        } else {
                            let pred = Box::new(Term::NatLit(k - 1));
                            let rec = Term::NatRec(
                                m.clone(),
                                z.clone(),
                                s.clone(),
                                pred.clone(),
                            );
                            cur = Term::App(
                                Box::new(Term::App(s, pred)),
                                Box::new(rec),
                            );
                        }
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
/// This compares already checked terms; it is not a proof-checking entry point.
///
/// The algorithm: if the terms are already syntactically equal, succeed
/// fast (this also makes reflexivity proofs cheap). Otherwise reduce both
/// sides with [`whnf`] and compare head constructors; under binders, extend
/// the context and compare bodies. Binder name hints are ignored throughout,
/// so alpha-equivalent terms are equal. `Const`s that survive `whnf` are
/// axioms or stuck builtins and compare by name only.
///
/// There is no eta: a bare `f` is not equal to `lam x. f x` here. Lets always
/// reduce in `whnf`; there is no neutral-let case. Returns `Ok(true/false)`;
/// `Err` means a resource/index limit was reached, never "not equal".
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
    // Numerals compare by value, mixing `Succ` spines and `NatLit`: a
    // structural walk would recurse per `Succ` and burn fuel per step, so a
    // false claim over a million-scale numeral would report fuel exhaustion
    // instead of the correct type mismatch.
    if let (Some(x), Some(y)) = (nat_value(&wa), nat_value(&wb)) {
        return Ok(x == y);
    }
    // One side a `Succ` spine, the other a compact literal: peel one layer
    // off both (a stuck `Succ` against zero is simply unequal). Each layer
    // burns fuel through the recursive call, so this still terminates.
    if let (Term::Succ(x), Term::NatLit(k)) = (&wa, &wb) {
        return if *k == 0 {
            Ok(false)
        } else {
            defeq(env, ctx, x, &Term::NatLit(*k - 1), fuel)
        };
    }
    if let (Term::NatLit(k), Term::Succ(y)) = (&wa, &wb) {
        return if *k == 0 {
            Ok(false)
        } else {
            defeq(env, ctx, &Term::NatLit(*k - 1), y, fuel)
        };
    }
    match (wa, wb) {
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
        other => Err(format!("expected a type, got {}", pp_short(&other))),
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
            Some(e) => lift(&e.ty, *i + 1),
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
                    subst_top(a, &cod)
                }
                _ => Err(format!("application head is not a Pi type: {}", pp_short(&fty))),
            }
        }
        Term::Let(_, ty, v, b) => {
            sort_of(env, ctx, ty, fuel)?;
            check_known_type(env, ctx, v, ty, fuel)?;
            let ctx1 = ctx.extended((**ty).clone(), Some((**v).clone()));
            let bty = infer(env, &ctx1, b, fuel)?;
            subst_top(v, &bty)
        }
        Term::NatTy => Ok(Term::Sort(1)),
        Term::Zero => Ok(Term::NatTy),
        Term::NatLit(_) => Ok(Term::NatTy),
        Term::Succ(n) => {
            // A closed numeral checks iteratively: recursing per `Succ`
            // overflows the stack on million-scale literals (the elaborator
            // only builds `Succ` spines for explicitly written `succ`
            // applications, but the same fast path covers them).
            if nat_value(t).is_some() {
                return Ok(Term::NatTy);
            }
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
            // so `motive n` is `App(lift(m, 1), Bound(0))` in the step
            // domain (one binder deep, `m` lifted once) and
            // `App(lift(m, 2), Succ(Bound(1)))` in the codomain (two
            // binders deep, `m` lifted twice). Count the lifts or the types
            // silently refer to the wrong variables.
            let s_ty = Term::Pi(
                "n".to_string(),
                Box::new(Term::NatTy),
                Box::new(Term::Pi(
                    "ih".to_string(),
                    Box::new(Term::App(
                        Box::new(lift(m, 1)?),
                        Box::new(Term::Bound(0)),
                    )),
                    Box::new(Term::App(
                        Box::new(lift(m, 2)?),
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
                                Box::new(lift(a, 1)?),
                                Box::new(lift(lhs, 1)?),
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
                    let bty = subst_top(a, &cod)?;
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
                Term::Sigma(_, cod) => subst_top(&Term::Fst(p.clone()), &cod),
                _ => Err("snd of a non-Sigma value".to_string()),
            }
        }
        Term::Sum(a, b) => {
            let i = sort_of(env, ctx, a, fuel)?;
            let j = sort_of(env, ctx, b, fuel)?;
            Ok(Term::Sort(i.max(j)))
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
            let m1 = lift(m, 1)?;
            let dom1 = lift(&dom, 1)?;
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
            pp_short(&got),
            pp_short(expected)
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

/// Maximum characters of a pretty-printed term inside an error message.
/// Mismatch errors over deep types would otherwise dump megabytes of `Pi`
/// spine to stderr; longer output is cut at a character boundary and suffixed
/// with `...`, identically in both ports.
pub const PP_LIMIT: usize = 2000;

/// [`pp`], bounded by [`PP_LIMIT`] for use in error messages.
pub fn pp_short(t: &Term) -> String {
    let s = pp(t);
    if s.chars().count() > PP_LIMIT {
        let mut out: String = s.chars().take(PP_LIMIT).collect();
        out.push_str("...");
        out
    } else {
        s
    }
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
        Term::NatLit(k) => k.to_string(),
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
#[path = "kernel_tests.rs"]
mod tests;
