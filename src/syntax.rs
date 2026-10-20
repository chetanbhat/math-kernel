//! Minimal S-expression surface syntax for the kernel.
//!
//! # Why this file exists
//!
//! The kernel speaks de Bruijn indices; humans (and this file's tests) speak
//! names. This module is the entire bridge: a tokenizer, a parenthesized
//! tree parser, and an elaborator turning named surface terms into kernel
//! `Term`s. It is deliberately *not* an elaborator in the Lean sense — no
//! unification, no implicit arguments, no type inference beyond what the
//! kernel does — so every type ascription the kernel needs must be written
//! out by hand in the `.mk` file.
//!
//! # File shape
//!
//! A file is a sequence of declarations, checked strictly in order so that
//! each declaration can only use earlier ones (there is no forward
//! reference, exactly like Lean's environment):
//!
//! ```text
//! (axiom NAME TYPE)      trusted assumption; TYPE must itself be a type
//! (def NAME TYPE BODY)   BODY is checked against TYPE, then stored unfolded
//! (check TERM TYPE)      anonymous obligation; checks TERM against TYPE
//! ```
//!
//! # Term grammar (prefix, builtins fully applied)
//!
//! ```text
//! Prop | (Sort N) | (Type N) | NAME | 0, 1, 2, ...    sorts, names, Nat literals
//! zero | (succ N) | Nat | (natRec M Z S N)
//! (app F A) | (lam (X : T) B) | (pi (X : T) B) | (let (X : T := V) B)
//! (Eq A X Y) | (refl A X) | (eqRec A L M H X E)
//! Empty | (emptyRec M H) | Unit | star | (unitRec M H U)
//! (Sigma (X : A) B) | (pair S A B) | (fst P) | (snd P)
//! (Sum A B) | (inl S A) | (inr S B) | (sumRec M L R S)
//! Prop aliases: Prop.True, Prop.False, (Prop.And A B), (Prop.Or A B),
//! (Prop.Imp A B), (Prop.Iff A B), (Prop.Not A),
//! (Prop.Forall (X : A) B), and (Prop.Exists (X : A) B)
//! Proof sugar: `rfl` for equality goals, `(intro BODY)` for Pi goals,
//! `(induction BASE STEP)`, `(cases ZERO_CASE SUCCESSOR_CASE)` for Nat,
//! `(strong_induction STEP)` via the previously declared checked Nat theorem,
//! `(by_cases P DECIDER TRUE_BRANCH FALSE_BRANCH)` over an explicit Sum decision,
//! `(by_contra NAME DECIDER CONTRADICTION_PROOF)` for decidable goals,
//! and local dependent `(induction NAT_FACT BASE STEP)` with an `ih` binder;
//! bounded `(auto)` search over local facts and earlier declarations;
//! local Nat cases may name the predecessor with `(as PREDECESSOR)`
//! after `(generalize LOCAL_FACT...)`,
//! `(casesEq EQUALITY_FACT BASE)` disambiguates equality elimination into
//! a goal that also matches an outer datatype-cases form,
//! `(cases UNIT_CASE)` for Unit, `(cases)` for Empty, and
//! `(cases LEFT_CASE RIGHT_CASE)` for Sum,
//! `(calc (step MID PROOF)... (done PROOF))`, relational `(calc (via TRANS)... )`,
//! bounded `(norm_num)` for closed Nat equality/order goals, typed or inferred `(have ...)`,
//! and bounded Nat-polynomial `(ring)` certificates,
//! `(specialize LOCAL_FUNCTION ARGUMENT... BODY)`,
//! and `(obtain (WITNESS : TYPE) (EVIDENCE : BODY) PAIR BODY)`,
//! `(change GOAL PROOF)`, `contradiction` from a local Empty fact or a
//! checked theorem whose premises can be discharged,
//! `(apply FUNCTION ARGUMENT...)`, or
//! `(apply LOCAL_OR_GLOBAL_FUNCTION)` with bounded premise search,
//! `(rewrite (Eq B FROM TO) EQUALITY_PROOF BODY)`, local `(rw-in FACT EQ BODY)`,
//! multi-step `(rw STEP...
//! BODY)` / `(rw-rhs STEP... BODY)` chains (a step may name a local equality
//! fact or give an explicit `((Eq B FROM TO) PROOF)` pair), and `(symm PROOF)`
//! for equality symmetry. `(simp H...)` applies named local equalities in order;
//! explicit `((Eq B FROM TO) PROOF)` hints can use applied global theorems.
//! It then tries local assumption search and kernel-checked reflexivity.
//! ```
//!
//! A list headed by anything else, e.g. `(add x y)`, is left-nested
//! application of its elaborated head. `;` starts a line comment. Bare
//! integers are `Nat` literals (`2` means `(succ (succ zero))`). The induction
//! introduction forms elaborate recursively from expected Pi types; Nat forms
//! elaborate to `lam` plus `natRec`. `rfl` elaborates to `refl` using the
//! endpoints of an expected `Eq` type.
//!
//! # Elaboration: names to de Bruijn indices
//!
//! `elab_term` carries a `scope: Vec<String>` stack of enclosing binder
//! names, outermost first. A name resolves to its position counted back
//! from the end: in `(lam (x : Nat) (lam (y : Nat) x))`, elaborating the
//! body `x` with `scope = ["x", "y"]` finds `x` one slot back, i.e.
//! `Bound(1)`. Unknown names become global `Const`s (resolved against the
//! environment later, during checking — so a typo surfaces as "unknown
//! constant", not as a silent new axiom).
//!
//! Binder blocks are `(X : TYPE)` — and only `(X : TYPE := VALUE)` for
//! `let`. There are no multi-binder shorthands: nest `lam`s instead.
//!
//! # Why some terms need type annotations
//!
//! Kernel synthesis never guesses. `pair` needs its `Sigma` type because a
//! dependent codomain cannot be reconstructed from the components;
//! `inl`/`inr` need their `Sum` type because one side is missing; `refl`
//! needs `A` because the equation's type is otherwise ambiguous. Writing
//! `(pair S a b)` instead of `(pair a b)` is the price of a tiny kernel,
//! and a real elaborator's unification is exactly the machinery this file
//! refuses to build.

use crate::kernel::{check, defeq, infer, level_successor, shift, subst_top, Ctx, Env, Term};
use std::cell::RefCell;
use std::rc::Rc;

/// Largest accepted `Nat` literal. Literals elaborate to the compact
/// `Term::NatLit` form, so values up to this cap check in O(1) stack and
/// easily cover the millions scale; larger magnitudes are rejected with
/// `nat literal too large` instead of building a stack-killing `Succ` spine.
pub const MAX_NAT_LITERAL: u64 = 10_000_000;

/// Largest accepted binder-nesting depth: the number of `lam`/`pi`/`let`/
/// `Sigma` binders enclosing a term. Deeper nesting is rejected with
/// `maximum nesting depth exceeded` instead of overflowing the stack during
/// elaboration or checking.
pub const MAX_BINDER_DEPTH: usize = 10_000;

/// Largest accepted raw parenthesization depth (list nesting in the source).
/// This must exceed `MAX_BINDER_DEPTH` severalfold, since one surface binder
/// nests at least two lists (e.g. `(lam (x : Nat) BODY)`), and explicitly
/// written `succ` chains nest one list per level. Same clean error as the
/// binder cap.
pub const MAX_SYNTAX_DEPTH: usize = 100_000;

#[derive(Clone, Debug, PartialEq)]
pub enum RawTerm {
    Atom(String),
    List(Vec<RawTerm>),
}

#[derive(Clone, Debug)]
pub enum RawDecl {
    Axiom {
        name: String,
        ty: RawTerm,
    },
    Def {
        name: String,
        ty: RawTerm,
        body: RawTerm,
    },
    Check {
        term: RawTerm,
        ty: RawTerm,
    },
}

pub fn tokenize(src: &str) -> Result<Vec<String>, String> {
    let mut toks = Vec::new();
    let mut chars = src.chars().peekable();
    while let Some(&c) = chars.peek() {
        if c == ';' {
            for c2 in chars.by_ref() {
                if c2 == '\n' {
                    break;
                }
            }
        } else if c.is_whitespace() {
            chars.next();
        } else if c == '(' || c == ')' {
            toks.push(c.to_string());
            chars.next();
        } else {
            let mut atom = String::new();
            while let Some(&d) = chars.peek() {
                if d.is_whitespace() || d == '(' || d == ')' || d == ';' {
                    break;
                }
                atom.push(d);
                chars.next();
            }
            toks.push(atom);
        }
    }
    Ok(toks)
}

struct Parser {
    toks: Vec<String>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.pos).map(String::as_str)
    }

    fn next(&mut self) -> Result<String, String> {
        let t = self.toks.get(self.pos).cloned();
        self.pos += 1;
        t.ok_or_else(|| "unexpected end of input".to_string())
    }

    fn parse_term(&mut self, depth: usize) -> Result<RawTerm, String> {
        if depth > MAX_SYNTAX_DEPTH {
            return Err("maximum nesting depth exceeded".to_string());
        }
        let t = self.next()?;
        if t == "(" {
            let mut items = Vec::new();
            loop {
                match self.peek() {
                    None => return Err("unclosed `(`".to_string()),
                    Some(")") => {
                        self.next()?;
                        break;
                    }
                    Some(_) => items.push(self.parse_term(depth + 1)?),
                }
            }
            Ok(RawTerm::List(items))
        } else if t == ")" {
            Err("unexpected `)`".to_string())
        } else {
            Ok(RawTerm::Atom(t))
        }
    }

    fn parse_decl(&mut self) -> Result<RawDecl, String> {
        match self.parse_term(0)? {
            RawTerm::List(items) => {
                let head = match items.first() {
                    Some(RawTerm::Atom(h)) => h.clone(),
                    _ => return Err("declaration must start with a keyword".to_string()),
                };
                match head.as_str() {
                    "axiom" => {
                        if items.len() != 3 {
                            return Err("usage: (axiom NAME TYPE)".to_string());
                        }
                        Ok(RawDecl::Axiom {
                            name: atom_name(&items[1])?,
                            ty: items[2].clone(),
                        })
                    }
                    "def" => {
                        if items.len() != 4 {
                            return Err("usage: (def NAME TYPE BODY)".to_string());
                        }
                        Ok(RawDecl::Def {
                            name: atom_name(&items[1])?,
                            ty: items[2].clone(),
                            body: items[3].clone(),
                        })
                    }
                    "check" => {
                        if items.len() != 3 {
                            return Err("usage: (check TERM TYPE)".to_string());
                        }
                        Ok(RawDecl::Check {
                            term: items[1].clone(),
                            ty: items[2].clone(),
                        })
                    }
                    _ => Err(format!("unknown declaration keyword `{head}`")),
                }
            }
            RawTerm::Atom(_) => Err("declaration must be a list".to_string()),
        }
    }
}

fn atom_name(r: &RawTerm) -> Result<String, String> {
    match r {
        RawTerm::Atom(n) => Ok(n.clone()),
        RawTerm::List(_) => Err("expected a name".to_string()),
    }
}

pub fn parse_file(src: &str) -> Result<Vec<RawDecl>, String> {
    let toks = tokenize(src)?;
    let mut p = Parser { toks, pos: 0 };
    let mut decls = Vec::new();
    while p.peek().is_some() {
        decls.push(p.parse_decl()?);
    }
    Ok(decls)
}

fn nat_literal(n: u64) -> Result<Term, String> {
    if n > MAX_NAT_LITERAL {
        return Err("nat literal too large".to_string());
    }
    Ok(Term::NatLit(n))
}

fn resolve(name: &str, scope: &[String]) -> Option<Term> {
    scope.iter().rev().position(|n| n == name).map(Term::Bound)
}

/// Elaborate one binder block: `(X : T)` or `(X : T := V)`.
///
/// The type is elaborated *before* pushing the name (it lives in the outer
/// scope), the value likewise, and only then is the name pushed for the body
/// — which the caller elaborates and finally pops. Pushing too early would
/// let the annotation refer to the variable being bound (scope leak);
/// forgetting to pop would let later siblings resolve to a dead binder.
/// Both mistakes produce terms that check against the wrong types.
fn elab_binder(
    raw: &RawTerm,
    scope: &mut Vec<String>,
    need_value: bool,
) -> Result<(String, Term, Option<Term>), String> {
    let items = match raw {
        RawTerm::List(items) => items,
        RawTerm::Atom(_) => return Err("expected a binder list".to_string()),
    };
    let name = match items.first() {
        Some(RawTerm::Atom(n)) => n.clone(),
        _ => return Err("binder needs a name".to_string()),
    };
    let (ty_raw, val_raw) = if items.len() == 3 && matches!(&items[1], RawTerm::Atom(s) if s == ":")
    {
        (Some(&items[2]), None)
    } else if items.len() == 5
        && matches!(&items[1], RawTerm::Atom(s) if s == ":")
        && matches!(&items[3], RawTerm::Atom(s) if s == ":=")
    {
        (Some(&items[2]), Some(&items[4..5]))
    } else {
        (None, None)
    };
    let _ = need_value;
    let ty_raw = ty_raw
        .ok_or_else(|| "binder must look like `(X : TYPE)` or `(X : TYPE := VALUE)`".to_string())?;
    let ty = elab_term(ty_raw, scope)?;
    let val = match val_raw {
        Some([v]) => Some(elab_term(v, scope)?),
        Some(_) => return Err("unreachable".to_string()),
        None => None,
    };
    if scope.len() >= MAX_BINDER_DEPTH {
        return Err("maximum nesting depth exceeded".to_string());
    }
    scope.push(name.clone());
    Ok((name, ty, val))
}

fn raw_contains_atom(raw: &RawTerm, name: &str) -> bool {
    match raw {
        RawTerm::Atom(atom) => atom == name,
        RawTerm::List(items) => items.iter().any(|item| raw_contains_atom(item, name)),
    }
}

fn raw_contains_free_atom(raw: &RawTerm, name: &str) -> bool {
    match raw {
        RawTerm::Atom(atom) => atom == name,
        RawTerm::List(items)
            if items.len() == 3
                && matches!(&items[0], RawTerm::Atom(h) if matches!(h.as_str(), "lam" | "pi" | "Sigma" | "Prop.Forall" | "Prop.Exists")) =>
        {
            let Some(RawTerm::List(binder)) = items.get(1) else {
                return items.iter().any(|x| raw_contains_free_atom(x, name));
            };
            if binder.len() < 3 {
                return items.iter().any(|x| raw_contains_free_atom(x, name));
            }
            let binder_name = match &binder[0] {
                RawTerm::Atom(n) => n,
                _ => return items.iter().any(|x| raw_contains_free_atom(x, name)),
            };
            raw_contains_free_atom(&binder[2], name)
                || (binder_name != name && raw_contains_free_atom(&items[2], name))
        }
        RawTerm::List(items)
            if items.len() == 3 && matches!(&items[0], RawTerm::Atom(h) if h == "let") =>
        {
            let Some(RawTerm::List(binder)) = items.get(1) else {
                return items.iter().any(|x| raw_contains_free_atom(x, name));
            };
            if binder.len() != 5 {
                return items.iter().any(|x| raw_contains_free_atom(x, name));
            }
            let binder_name = match &binder[0] {
                RawTerm::Atom(n) => n,
                _ => return items.iter().any(|x| raw_contains_free_atom(x, name)),
            };
            raw_contains_free_atom(&binder[2], name)
                || raw_contains_free_atom(&binder[4], name)
                || (binder_name != name && raw_contains_free_atom(&items[2], name))
        }
        RawTerm::List(items) => items.iter().any(|item| raw_contains_free_atom(item, name)),
    }
}

#[derive(Clone, Debug)]
struct LocalFact {
    name: String,
    ty: Term,
    depth: usize,
    raw_ty: Option<RawTerm>,
    environment: Option<Rc<RefCell<Env>>>,
    value: Option<Term>,
}

fn fresh_anonymous_name(raw: &RawTerm, scope: &[String]) -> String {
    let mut index = 0usize;
    loop {
        let candidate = format!("__mini_kernel_anon_{index}");
        if !scope.iter().any(|name| name == &candidate) && !raw_contains_atom(raw, &candidate) {
            return candidate;
        }
        index += 1;
    }
}

/// Elaborate a nondependent second component under Sigma's binder. The fresh
/// inaccessible name makes outer variables resolve one index farther out,
/// while guaranteeing that source text cannot accidentally depend on it.
fn elab_under_anonymous_binder(raw: &RawTerm, scope: &mut Vec<String>) -> Result<Term, String> {
    if scope.len() >= MAX_BINDER_DEPTH {
        return Err("maximum nesting depth exceeded".to_string());
    }
    let name = fresh_anonymous_name(raw, scope);
    scope.push(name);
    let result = elab_term(raw, scope);
    scope.pop();
    result
}

fn elab_nondependent_implication(
    domain: &RawTerm,
    codomain: &RawTerm,
    scope: &mut Vec<String>,
) -> Result<Term, String> {
    let domain = elab_term(domain, scope)?;
    let codomain = elab_under_anonymous_binder(codomain, scope)?;
    Ok(Term::Pi(
        "_imp".to_string(),
        Box::new(domain),
        Box::new(codomain),
    ))
}

/// Keep optional surface aliases out of the main recursive elaboration match.
/// This limits the stack frame used by deeply nested core syntax.
fn elab_prop_alias(
    head: &str,
    args: &[RawTerm],
    scope: &mut Vec<String>,
) -> Option<Result<Term, String>> {
    Some(match head {
        "Prop.Forall" | "Prop.Exists" => {
            if args.len() != 2 {
                return Some(Err(format!("usage: ({head} (X : A) B)")));
            }
            let (name, a, val) = match elab_binder(&args[0], scope, false) {
                Ok(binder) => binder,
                Err(error) => return Some(Err(error)),
            };
            if val.is_some() {
                scope.pop();
                return Some(Err(format!("{head} binder takes no value")));
            }
            let b = elab_term(&args[1], scope);
            scope.pop();
            match b {
                Ok(b) if head == "Prop.Forall" => Ok(Term::Pi(name, Box::new(a), Box::new(b))),
                Ok(b) => Ok(Term::Sigma(Box::new(a), Box::new(b))),
                Err(error) => Err(error),
            }
        }
        "Prop.And" => {
            if args.len() != 2 {
                return Some(Err("usage: (Prop.And A B)".to_string()));
            }
            let a = match elab_term(&args[0], scope) {
                Ok(a) => a,
                Err(error) => return Some(Err(error)),
            };
            elab_under_anonymous_binder(&args[1], scope)
                .map(|b| Term::Sigma(Box::new(a), Box::new(b)))
        }
        "Prop.Imp" => {
            if args.len() != 2 {
                return Some(Err("usage: (Prop.Imp A B)".to_string()));
            }
            elab_nondependent_implication(&args[0], &args[1], scope)
        }
        "Prop.Iff" => {
            if args.len() != 2 {
                return Some(Err("usage: (Prop.Iff A B)".to_string()));
            }
            let forward = match elab_nondependent_implication(&args[0], &args[1], scope) {
                Ok(term) => term,
                Err(error) => return Some(Err(error)),
            };
            let backward_raw = RawTerm::List(vec![
                RawTerm::Atom("Prop.Imp".to_string()),
                args[1].clone(),
                args[0].clone(),
            ]);
            let backward = elab_under_anonymous_binder(&backward_raw, scope);
            backward.map(|backward| Term::Sigma(Box::new(forward), Box::new(backward)))
        }
        "Prop.Or" => {
            if args.len() != 2 {
                return Some(Err("usage: (Prop.Or A B)".to_string()));
            }
            match (elab_term(&args[0], scope), elab_term(&args[1], scope)) {
                (Ok(a), Ok(b)) => Ok(Term::Sum(Box::new(a), Box::new(b))),
                (Err(error), _) | (_, Err(error)) => Err(error),
            }
        }
        "Prop.Not" => {
            if args.len() != 1 {
                return Some(Err("usage: (Prop.Not A)".to_string()));
            }
            elab_term(&args[0], scope)
                .map(|a| Term::Pi("_not".to_string(), Box::new(a), Box::new(Term::Empty)))
        }
        _ => return None,
    })
}

fn elab_list(items: &[RawTerm], scope: &mut Vec<String>) -> Result<Term, String> {
    if items.is_empty() {
        return Err("empty `( )` is not a term".to_string());
    }
    if let RawTerm::Atom(head) = &items[0] {
        let args = &items[1..];
        if let Some(result) = elab_prop_alias(head, args, scope) {
            return result;
        }
        let unary = |i: usize| {
            if args.len() != 1 {
                return Err(format!("`{head}` expects exactly one argument"));
            }
            args.get(i)
                .cloned()
                .ok_or_else(|| format!("`{head}` needs more arguments"))
        };
        match head.as_str() {
            "Type" => {
                if args.len() != 1 {
                    return Err("usage: (Type N)".to_string());
                }
                match &args[0] {
                    RawTerm::Atom(n) => n
                        .parse::<u64>()
                        .map_err(|_| "usage: (Type N)".to_string())
                        .and_then(|k| level_successor(k).map(Term::Sort)),
                    _ => Err("usage: (Type N)".to_string()),
                }
            }
            "Sort" => {
                if args.len() != 1 {
                    return Err("usage: (Sort N)".to_string());
                }
                match &args[0] {
                    RawTerm::Atom(n) => n
                        .parse::<u64>()
                        .map(Term::Sort)
                        .map_err(|_| "usage: (Sort N)".to_string()),
                    _ => Err("usage: (Sort N)".to_string()),
                }
            }
            "app" => {
                if args.is_empty() {
                    return Err("usage: (app F A ...)".to_string());
                }
                let mut f = elab_term(&args[0], scope)?;
                for a in &args[1..] {
                    let av = elab_term(a, scope)?;
                    f = Term::App(Box::new(f), Box::new(av));
                }
                Ok(f)
            }
            "lam" | "pi" => {
                if args.len() != 2 {
                    return Err(format!("usage: ({head} (X : T) BODY)"));
                }
                let (name, ty, val) = elab_binder(&args[0], scope, false)?;
                if val.is_some() {
                    return Err(format!("({head} binder takes no value"));
                }
                let body = elab_term(&args[1], scope)?;
                scope.pop();
                if head == "lam" {
                    Ok(Term::Lam(name, Box::new(ty), Box::new(body)))
                } else {
                    Ok(Term::Pi(name, Box::new(ty), Box::new(body)))
                }
            }
            "let" => {
                if args.len() != 2 {
                    return Err("usage: (let (X : T := V) BODY)".to_string());
                }
                let (name, ty, val) = elab_binder(&args[0], scope, true)?;
                let val = val.ok_or_else(|| "let binder needs `:= VALUE`".to_string())?;
                let body = elab_term(&args[1], scope)?;
                scope.pop();
                Ok(Term::Let(name, Box::new(ty), Box::new(val), Box::new(body)))
            }
            "succ" => Ok(Term::Succ(Box::new(elab_term(&unary(0)?, scope)?))),
            "natRec" => {
                if args.len() != 4 {
                    return Err("usage: (natRec M Z S N)".to_string());
                }
                Ok(Term::NatRec(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                    Box::new(elab_term(&args[2], scope)?),
                    Box::new(elab_term(&args[3], scope)?),
                ))
            }
            "Eq" => {
                if args.len() != 3 {
                    return Err("usage: (Eq A X Y)".to_string());
                }
                Ok(Term::Eq(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                    Box::new(elab_term(&args[2], scope)?),
                ))
            }
            "refl" => {
                if args.len() != 2 {
                    return Err("usage: (refl A X)".to_string());
                }
                Ok(Term::Refl(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                ))
            }
            "eqRec" => {
                if args.len() != 6 {
                    return Err("usage: (eqRec A L M H X E)".to_string());
                }
                Ok(Term::EqRec(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                    Box::new(elab_term(&args[2], scope)?),
                    Box::new(elab_term(&args[3], scope)?),
                    Box::new(elab_term(&args[4], scope)?),
                    Box::new(elab_term(&args[5], scope)?),
                ))
            }
            "emptyRec" => {
                if args.len() != 2 {
                    return Err("usage: (emptyRec M H)".to_string());
                }
                Ok(Term::EmptyRec(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                ))
            }
            "unitRec" => {
                if args.len() != 3 {
                    return Err("usage: (unitRec M H U)".to_string());
                }
                Ok(Term::UnitRec(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                    Box::new(elab_term(&args[2], scope)?),
                ))
            }
            "Sigma" => {
                if args.len() != 2 {
                    return Err("usage: (Sigma (X : A) B)".to_string());
                }
                let (name, a, val) = elab_binder(&args[0], scope, false)?;
                if val.is_some() {
                    return Err("Sigma binder takes no value".to_string());
                }
                let _ = name;
                let b = elab_term(&args[1], scope)?;
                scope.pop();
                Ok(Term::Sigma(Box::new(a), Box::new(b)))
            }
            "pair" => {
                if args.len() != 3 {
                    return Err("usage: (pair S A B)".to_string());
                }
                Ok(Term::Pair(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                    Box::new(elab_term(&args[2], scope)?),
                ))
            }
            "fst" => Ok(Term::Fst(Box::new(elab_term(&unary(0)?, scope)?))),
            "snd" => Ok(Term::Snd(Box::new(elab_term(&unary(0)?, scope)?))),
            "Sum" => {
                if args.len() != 2 {
                    return Err("usage: (Sum A B)".to_string());
                }
                Ok(Term::Sum(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                ))
            }
            "inl" => {
                if args.len() != 2 {
                    return Err("usage: (inl S A)".to_string());
                }
                Ok(Term::Inl(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                ))
            }
            "inr" => {
                if args.len() != 2 {
                    return Err("usage: (inr S B)".to_string());
                }
                Ok(Term::Inr(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                ))
            }
            "sumRec" => {
                if args.len() != 4 {
                    return Err("usage: (sumRec M L R S)".to_string());
                }
                Ok(Term::SumRec(
                    Box::new(elab_term(&args[0], scope)?),
                    Box::new(elab_term(&args[1], scope)?),
                    Box::new(elab_term(&args[2], scope)?),
                    Box::new(elab_term(&args[3], scope)?),
                ))
            }
            // General application: `(add x y)` is `App(App(add, x), y)`.
            // Note this arm also catches misspelled keywords (e.g. `(lamm
            // ...)`), which then fail later as unknown constants or arity
            // mismatches rather than here — the error still points at the
            // right declaration, just not at the misspelling itself.
            _ => {
                let mut f = elab_term(&items[0], scope)?;
                for a in &items[1..] {
                    let av = elab_term(a, scope)?;
                    f = Term::App(Box::new(f), Box::new(av));
                }
                Ok(f)
            }
        }
    } else {
        let mut f = elab_term(&items[0], scope)?;
        for a in &items[1..] {
            let av = elab_term(a, scope)?;
            f = Term::App(Box::new(f), Box::new(av));
        }
        Ok(f)
    }
}

pub fn elab_term(raw: &RawTerm, scope: &mut Vec<String>) -> Result<Term, String> {
    match raw {
        RawTerm::Atom(n) => {
            if let Some(b) = resolve(n, scope) {
                return Ok(b);
            }
            if let Ok(k) = n.parse::<u64>() {
                return nat_literal(k);
            }
            match n.as_str() {
                "Prop" => Ok(Term::Sort(0)),
                "Prop.True" => Ok(Term::Pi(
                    "_true".to_string(),
                    Box::new(Term::Empty),
                    Box::new(Term::Empty),
                )),
                "Prop.False" => Ok(Term::Empty),
                "Nat" => Ok(Term::NatTy),
                "zero" => Ok(Term::Zero),
                "Empty" => Ok(Term::Empty),
                "Unit" => Ok(Term::Unit),
                "star" => Ok(Term::Star),
                _ => Ok(Term::Const(n.clone())),
            }
        }
        RawTerm::List(items) => elab_list(items, scope),
    }
}

/// Elaborate a top-level natural-induction proof from the expected universal
/// type. The result is an ordinary lambda whose body is the kernel's `NatRec`;
/// the kernel still checks the base, step, motive, and target independently.
fn substitute_raw_name(
    raw: &RawTerm,
    name: &str,
    replacement: &RawTerm,
) -> Result<RawTerm, String> {
    match raw {
        RawTerm::Atom(atom) if atom == name => Ok(replacement.clone()),
        RawTerm::Atom(_) => Ok(raw.clone()),
        RawTerm::List(items)
            if items.len() == 3
                && matches!(&items[0], RawTerm::Atom(h) if matches!(h.as_str(), "lam" | "pi" | "Sigma" | "Prop.Forall" | "Prop.Exists")) =>
        {
            let binder = match &items[1] {
                RawTerm::List(xs) if xs.len() >= 3 => xs,
                _ => return Ok(raw.clone()),
            };
            let binder_name = match &binder[0] {
                RawTerm::Atom(n) => n,
                _ => return Ok(raw.clone()),
            };
            let mut new_binder = binder.clone();
            new_binder[2] = substitute_raw_name(&binder[2], name, replacement)?;
            let body = if binder_name == name {
                items[2].clone()
            } else {
                substitute_raw_name(&items[2], name, replacement)?
            };
            Ok(RawTerm::List(vec![
                items[0].clone(),
                RawTerm::List(new_binder),
                body,
            ]))
        }
        RawTerm::List(items)
            if items.len() == 3 && matches!(&items[0], RawTerm::Atom(h) if h == "let") =>
        {
            let binder = match &items[1] {
                RawTerm::List(xs) if xs.len() == 5 => xs,
                _ => return Ok(raw.clone()),
            };
            let binder_name = match &binder[0] {
                RawTerm::Atom(n) => n,
                _ => return Ok(raw.clone()),
            };
            let mut new_binder = binder.clone();
            new_binder[2] = substitute_raw_name(&binder[2], name, replacement)?;
            new_binder[4] = substitute_raw_name(&binder[4], name, replacement)?;
            let body = if binder_name == name {
                items[2].clone()
            } else {
                substitute_raw_name(&items[2], name, replacement)?
            };
            Ok(RawTerm::List(vec![
                items[0].clone(),
                RawTerm::List(new_binder),
                body,
            ]))
        }
        RawTerm::List(items) => Ok(RawTerm::List(
            items
                .iter()
                .map(|item| substitute_raw_name(item, name, replacement))
                .collect::<Result<Vec<_>, _>>()?,
        )),
    }
}

fn elab_induction_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let (head, args) = match raw {
        RawTerm::List(items) if !items.is_empty() => match &items[0] {
            RawTerm::Atom(head) => (head.as_str(), &items[1..]),
            _ => return None,
        },
        _ => return None,
    };
    if head != "induction" {
        return None;
    }
    Some((|| {
        if args.len() != 2 {
            return Err("usage: (induction BASE STEP)".to_string());
        }
        let (binder, motive_body) = match expected {
            RawTerm::List(items)
                if items.len() == 3
                    && matches!(&items[0], RawTerm::Atom(h) if h == "pi" || h == "Prop.Forall") =>
            {
                (&items[1], &items[2])
            }
            _ => {
                return Err(
                    "induction proof expects an outer `(pi (n : Nat) MOTIVE)` goal".to_string(),
                )
            }
        };
        let motive_raw = motive_body.clone();
        let (name, domain, value) = elab_binder(binder, scope, false)?;
        if value.is_some() {
            scope.pop();
            return Err("induction goal binder takes no value".to_string());
        }
        let motive_body = elab_term(motive_body, scope);
        scope.pop();
        let motive_body = motive_body?;
        let motive = Term::Lam(
            name.clone(),
            Box::new(domain.clone()),
            Box::new(motive_body),
        );
        let (binder_name, binder_domain) = match binder {
            RawTerm::List(xs) if xs.len() >= 3 => (xs[0].clone(), xs[2].clone()),
            _ => return Err("induction binder must look like `(NAME : Nat)`".into()),
        };
        let zero = RawTerm::Atom("zero".into());
        let base_goal = substitute_raw_name(&motive_raw, &name, &zero)?;
        let step_var = RawTerm::Atom(name.clone());
        let successor = RawTerm::List(vec![RawTerm::Atom("succ".into()), step_var.clone()]);
        let step_result = substitute_raw_name(&motive_raw, &name, &successor)?;
        let ih_binder = RawTerm::List(vec![
            RawTerm::Atom("ih".into()),
            RawTerm::Atom(":".into()),
            motive_raw,
        ]);
        let step_body = RawTerm::List(vec![RawTerm::Atom("pi".into()), ih_binder, step_result]);
        let step_goal = RawTerm::List(vec![
            RawTerm::Atom("pi".into()),
            RawTerm::List(vec![binder_name, RawTerm::Atom(":".into()), binder_domain]),
            step_body,
        ]);
        let base = shift(&elab_proof(&args[0], &base_goal, scope, facts)?, 0, 1)?;
        let step = shift(&elab_proof(&args[1], &step_goal, scope, facts)?, 0, 1)?;
        let motive = shift(&motive, 0, 1)?;
        let induction = Term::NatRec(
            Box::new(motive),
            Box::new(base),
            Box::new(step),
            Box::new(Term::Bound(0)),
        );
        Ok(Term::Lam(name, Box::new(domain), Box::new(induction)))
    })())
}

/// Use the previously checked `strongInduction` theorem for a universal Nat goal.
/// The surface step is checked at the theorem's stronger, all-smaller-numbers type.
fn elab_strong_induction_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(xs) if !xs.is_empty() && matches!(&xs[0], RawTerm::Atom(h) if h == "strong_induction") => xs,
        _ => return None,
    };
    Some((|| {
        if items.len() != 2 { return Err("usage: (strong_induction STEP)".into()); }
        let (binder, motive_body) = match expected {
            RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "pi" || h == "Prop.Forall") => (&xs[1], &xs[2]),
            _ => return Err("strong_induction expects a universal Nat goal".into()),
        };
        let (name, domain, value) = elab_binder(binder, scope, false)?;
        scope.pop();
        if value.is_some() || !matches!(binder, RawTerm::List(xs) if xs.len() >= 3 && matches!(&xs[2], RawTerm::Atom(h) if h == "Nat")) {
            return Err("strong_induction goal binder must have type Nat".into());
        }
        if domain != Term::NatTy { return Err("strong_induction goal binder must have type Nat".into()); }

        let family = RawTerm::List(vec![RawTerm::Atom("lam".into()), binder.clone(), motive_body.clone()]);
        let mut seed = RawTerm::List(vec![expected.clone(), items[1].clone()]);
        let smaller_name = fresh_anonymous_name(&seed, scope);
        seed = RawTerm::List(vec![seed, RawTerm::Atom(smaller_name.clone())]);
        let index_name = fresh_anonymous_name(&seed, scope);
        seed = RawTerm::List(vec![seed, RawTerm::Atom(index_name.clone())]);
        let bound_name = fresh_anonymous_name(&seed, scope);
        let strict_bound = RawTerm::List(vec![RawTerm::Atom("app".into()),
            RawTerm::List(vec![RawTerm::Atom("app".into()), RawTerm::Atom("Lt".into()), RawTerm::Atom(index_name.clone())]),
            RawTerm::Atom(name.clone())]);
        let smaller_goal = substitute_raw_name(motive_body, &name, &RawTerm::Atom(index_name.clone()))?;
        let smaller_type = RawTerm::List(vec![RawTerm::Atom("pi".into()),
            RawTerm::List(vec![RawTerm::Atom(index_name), RawTerm::Atom(":".into()), RawTerm::Atom("Nat".into())]),
            RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(bound_name), RawTerm::Atom(":".into()), strict_bound]),
                smaller_goal])]);
        let step_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()), binder.clone(),
            RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(smaller_name), RawTerm::Atom(":".into()), smaller_type]),
                motive_body.clone()])]);
        let family_term = elab_term(&family, scope)?;
        let step_term = elab_proof(&items[1], &step_goal, scope, facts)?;
        let env = facts.iter().rev().find_map(|fact| fact.environment.as_ref())
            .map(|env| env.borrow().clone()).unwrap_or_default();
        let ctx = proof_search_context(scope, facts);
        let mut fuel = 100_000;
        let family_type = infer(&env, &ctx, &family_term, &mut fuel)?;
        let prop_type = elab_term(&RawTerm::List(vec![RawTerm::Atom("pi".into()), binder.clone(), RawTerm::Atom("Prop".into())]), scope)?;
        let data_type = elab_term(&RawTerm::List(vec![RawTerm::Atom("pi".into()), binder.clone(), RawTerm::List(vec![RawTerm::Atom("Type".into()), RawTerm::Atom("0".into())])]), scope)?;
        let is_prop = defeq(&env, &ctx, &family_type, &prop_type, &mut fuel)?;
        let is_data = defeq(&env, &ctx, &family_type, &data_type, &mut fuel)?;
        let strong_name = if is_prop { "strongInductionProp" } else if is_data { "strongInduction" }
            else { return Err("strong_induction motive must return Prop or Type 0".into()); };
        let strong = elab_term(&RawTerm::Atom(strong_name.into()), scope)?;
        Ok(Term::App(Box::new(Term::App(Box::new(strong), Box::new(family_term))), Box::new(step_term)))
    })())
}

/// Eliminate an explicit constructive decision `Sum P (P -> Empty)`.
fn elab_by_cases_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(xs) if !xs.is_empty() && matches!(&xs[0], RawTerm::Atom(h) if h == "by_cases") => xs,
        _ => return None,
    };
    Some((|| {
        if items.len() != 5 { return Err("usage: (by_cases PROPOSITION DECIDER TRUE_BRANCH FALSE_BRANCH)".into()); }
        let proposition = &items[1];
        let proposition_type = elab_term(proposition, scope)?;
        let neg_name = fresh_anonymous_name(raw, scope);
        let not_proposition = RawTerm::List(vec![RawTerm::Atom("pi".into()),
            RawTerm::List(vec![RawTerm::Atom(neg_name).into(), RawTerm::Atom(":".into()), proposition.clone()]),
            RawTerm::Atom("Empty".into())]);
        let sum_type = Term::Sum(Box::new(proposition_type.clone()), Box::new(elab_term(&not_proposition, scope)?));
        let motive_name = fresh_anonymous_name(raw, scope);
        scope.push(motive_name.clone());
        let motive_body = elab_term(expected, scope);
        scope.pop();
        let motive = Term::Lam(motive_name, Box::new(sum_type), Box::new(motive_body?));
        let branch_name = fresh_anonymous_name(raw, scope);
        let left_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()),
            RawTerm::List(vec![RawTerm::Atom(branch_name.clone()), RawTerm::Atom(":".into()), proposition.clone()]), expected.clone()]);
        let right_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()),
            RawTerm::List(vec![RawTerm::Atom(branch_name), RawTerm::Atom(":".into()), not_proposition]), expected.clone()]);
        let left = elab_proof(&items[3], &left_goal, scope, facts)?;
        let right = elab_proof(&items[4], &right_goal, scope, facts)?;
        let decider = elab_term(&items[2], scope)?;
        Ok(Term::SumRec(Box::new(motive), Box::new(left), Box::new(right), Box::new(decider)))
    })())
}

/// Prove a decidable goal by contradiction, requiring an explicit decision
/// and a checked contradiction under the generated negative assumption.
fn elab_by_contra_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(xs) if !xs.is_empty() && matches!(&xs[0], RawTerm::Atom(h) if h == "by_contra") => xs,
        _ => return None,
    };
    Some((|| {
        if items.len() != 4 || !matches!(&items[1], RawTerm::Atom(_)) {
            return Err("usage: (by_contra NEGATION_NAME DECIDER CONTRADICTION_PROOF)".into());
        }
        let RawTerm::Atom(name) = &items[1] else { unreachable!() };
        if scope.contains(name) { return Err("by_contra binder may not shadow an existing name".into()); }
        let proposition_type = elab_term(expected, scope)?;
        let neg_name = fresh_anonymous_name(raw, scope);
        let not_proposition = RawTerm::List(vec![RawTerm::Atom("pi".into()),
            RawTerm::List(vec![RawTerm::Atom(neg_name), RawTerm::Atom(":".into()), expected.clone()]),
            RawTerm::Atom("Empty".into())]);
        let sum_type = Term::Sum(Box::new(proposition_type), Box::new(elab_term(&not_proposition, scope)?));
        let motive_name = fresh_anonymous_name(raw, scope);
        scope.push(motive_name.clone());
        let motive_body = elab_term(expected, scope);
        scope.pop();
        let motive = Term::Lam(motive_name, Box::new(sum_type), Box::new(motive_body?));
        let true_name = fresh_anonymous_name(raw, scope);
        let left_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()),
            RawTerm::List(vec![RawTerm::Atom(true_name), RawTerm::Atom(":".into()), expected.clone()]), expected.clone()]);
        let right_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()),
            RawTerm::List(vec![RawTerm::Atom(name.clone()), RawTerm::Atom(":".into()), not_proposition]), expected.clone()]);
        let left_raw = RawTerm::List(vec![RawTerm::Atom("intro".into()), RawTerm::Atom("assumption".into())]);
        let right_raw = RawTerm::List(vec![RawTerm::Atom("intro".into()),
            RawTerm::List(vec![RawTerm::Atom("absurd".into()), items[3].clone()])]);
        let left = elab_proof(&left_raw, &left_goal, scope, facts)?;
        let right = elab_proof(&right_raw, &right_goal, scope, facts)?;
        let decider = elab_term(&items[2], scope)?;
        Ok(Term::SumRec(Box::new(motive), Box::new(left), Box::new(right), Box::new(decider)))
    })())
}

/// Elaborate local dependent induction `(induction N BASE STEP)` through the
/// existing NatRec rule. BASE is checked at P zero; STEP gets both n and P n.
fn elab_local_induction_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(items) if (items.len() == 4 || items.len() == 5) && matches!(&items[0], RawTerm::Atom(h) if h == "induction") => items,
        _ => return None,
    };
    let fact_name = match &items[1] { RawTerm::Atom(name) => name, _ => return None };
    let fact = match facts.iter().rev().find(|fact| fact.name == *fact_name).cloned() {
        Some(fact) if matches!(fact.raw_ty, Some(RawTerm::Atom(ref ty)) if ty == "Nat") => fact,
        _ => return None,
    };
    let (generalized_names, base_raw, step_raw) = if items.len() == 5 {
        let names = match &items[2] {
            RawTerm::List(parts) if parts.len() >= 2 && matches!(&parts[0], RawTerm::Atom(h) if h == "generalize") => {
                parts[1..].iter().map(|part| match part { RawTerm::Atom(n) => Some(n.clone()), _ => None }).collect::<Option<Vec<_>>>()
            },
            _ => None,
        }?;
        (names, &items[3], &items[4])
    } else { (Vec::new(), &items[2], &items[3]) };
    let mut generalized_facts = Vec::new();
    for name in &generalized_names {
        generalized_facts.push(facts.iter().rev().find(|fact| fact.name == *name).cloned().filter(|fact| fact.raw_ty.is_some())?);
    }
    if generalized_facts.windows(2).any(|pair| pair[0].depth >= pair[1].depth) {
        return Some(Err("generalized local facts must be unique and listed in context order".into()));
    };
    Some((|| {
        if fact.depth == 0 || fact.depth > scope.len() || scope[fact.depth - 1] != fact.name
            || scope[fact.depth..].contains(&fact.name) {
            return Err(format!("induction Nat fact `{fact_name}` is shadowed or not local"));
        }
        for gfact in &generalized_facts {
            if gfact.depth == 0 || gfact.depth > scope.len() || scope[gfact.depth - 1] != gfact.name
                || scope[gfact.depth..].contains(&gfact.name) || gfact.name == *fact_name || gfact.depth <= fact.depth {
                return Err(format!("generalized fact `{}` is shadowed or not local", gfact.name));
            }
        }
        let seed = RawTerm::List(vec![expected.clone(), base_raw.clone(), step_raw.clone()]);
        let target_name = fresh_anonymous_name(&seed, scope);
        let mut motive_body_raw = substitute_raw_name(expected, fact_name, &RawTerm::Atom(target_name.clone()))?;
        for gfact in generalized_facts.iter().rev() {
            let fact_ty = substitute_raw_name(gfact.raw_ty.as_ref().unwrap(), fact_name, &RawTerm::Atom(target_name.clone()))?;
            motive_body_raw = RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(gfact.name.clone()), RawTerm::Atom(":".into()), fact_ty]), motive_body_raw]);
        }
        let motive_raw = motive_body_raw;
        scope.push(target_name.clone());
        let motive_body = elab_term(&motive_raw, scope);
        scope.pop();
        let motive = Term::Lam(target_name.clone(), Box::new(Term::NatTy), Box::new(motive_body?));
        let zero_goal = substitute_raw_name(&motive_raw, &target_name, &RawTerm::Atom("zero".into()))?;
        let index_name = fact_name.clone();
        let ih_name = "ih".to_string();
        let ih_goal = substitute_raw_name(&motive_raw, &target_name, &RawTerm::Atom(index_name.clone()))?;
        let successor = RawTerm::List(vec![RawTerm::Atom("succ".into()), RawTerm::Atom(index_name.clone())]);
        let successor_goal = substitute_raw_name(&motive_raw, &target_name, &successor)?;
        let step_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()),
            RawTerm::List(vec![RawTerm::Atom(index_name), RawTerm::Atom(":".into()), RawTerm::Atom("Nat".into())]),
            RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(ih_name), RawTerm::Atom(":".into()), ih_goal]), successor_goal])]);
        let base = elab_proof(base_raw, &zero_goal, scope, facts)?;
        let step = elab_proof(step_raw, &step_goal, scope, facts)?;
        let rec = Term::NatRec(Box::new(motive), Box::new(base), Box::new(step), Box::new(Term::Bound(scope.len() - fact.depth)));
        let mut result = rec;
        for gfact in generalized_facts {
            result = Term::App(Box::new(result), Box::new(Term::Bound(scope.len() - gfact.depth)));
        }
        Ok(result)
    })())
}

/// Elaborate `rfl` from an explicit expected equality. The kernel checks that
/// the two expected endpoints are convertible before accepting the `Refl`.
const NORM_NUM_MAX: u64 = 10_000;

fn raw_nat_value(raw: &RawTerm) -> Option<u64> {
    fn spine<'a>(raw: &'a RawTerm, args: &mut Vec<&'a RawTerm>) -> &'a RawTerm {
        if let RawTerm::List(xs) = raw {
            if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "app") {
                let head = spine(&xs[1], args);
                args.push(&xs[2]);
                return head;
            }
        }
        raw
    }
    fn operate(name: &str, a: u64, b: u64) -> Option<u64> {
        let result = match name {
            "add" => a.checked_add(b),
            "mul" => a.checked_mul(b),
            "sub" => Some(a.saturating_sub(b)),
            "pow" => (0..b).try_fold(1u64, |acc, _| acc.checked_mul(a)),
            _ => None,
        }?;
        (result <= NORM_NUM_MAX).then_some(result)
    }
    match raw {
        RawTerm::Atom(name) if name == "zero" => Some(0),
        RawTerm::Atom(name) => name.parse::<u64>().ok().filter(|n| *n <= NORM_NUM_MAX),
        RawTerm::List(xs) if xs.len() == 2 && matches!(&xs[0], RawTerm::Atom(h) if h == "succ") =>
            raw_nat_value(&xs[1])?.checked_add(1).filter(|n| *n <= NORM_NUM_MAX),
        RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "add" || h == "mul" || h == "sub" || h == "pow") =>
            operate(match &xs[0] { RawTerm::Atom(h) => h, _ => unreachable!() }, raw_nat_value(&xs[1])?, raw_nat_value(&xs[2])?),
        _ => {
            let mut args = Vec::new();
            let RawTerm::Atom(name) = spine(raw, &mut args) else { return None; };
            if args.len() == 1 && name == "succ" {
                raw_nat_value(args[0])?.checked_add(1).filter(|n| *n <= NORM_NUM_MAX)
            } else if args.len() == 2 {
                operate(name, raw_nat_value(args[0])?, raw_nat_value(args[1])?)
            } else { None }
        }
    }
}

fn raw_binary_args(raw: &RawTerm) -> Option<(&RawTerm, &RawTerm, &RawTerm)> {
    match raw {
        RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h != "app") => Some((&xs[0], &xs[1], &xs[2])),
        RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "app") => {
            match &xs[1] {
                RawTerm::List(inner) if inner.len() == 3 && matches!(&inner[0], RawTerm::Atom(h) if h == "app") => Some((&inner[1], &inner[2], &xs[2])),
                _ => None,
            }
        }
        _ => None,
    }
}

fn raw_nat_equality_args(raw: &RawTerm) -> Option<(&RawTerm, &RawTerm)> {
    if let RawTerm::List(xs) = raw {
        if xs.len() == 4 && xs[0] == RawTerm::Atom("Eq".into()) && xs[1] == RawTerm::Atom("Nat".into()) {
            return Some((&xs[2], &xs[3]));
        }
    }
    fn spine<'a>(raw: &'a RawTerm, args: &mut Vec<&'a RawTerm>) -> &'a RawTerm {
        if let RawTerm::List(xs) = raw {
            if xs.len() == 3 && xs[0] == RawTerm::Atom("app".into()) {
                let head = spine(&xs[1], args);
                args.push(&xs[2]);
                return head;
            }
        }
        raw
    }
    let mut args = Vec::new();
    let head = spine(raw, &mut args);
    if matches!(head, RawTerm::Atom(name) if name == "Eq") && args.len() == 3
        && matches!(args[0], RawTerm::Atom(name) if name == "Nat")
    {
        Some((args[1], args[2]))
    } else { None }
}

// The ring tactic is only a certificate generator.  It recursively normalizes
// Nat polynomials and emits equality proofs from the ordinary semiring
// theorem library; `elab_proof` and the kernel check every generated step.
type RingMonomial = Vec<RawTerm>;
type RingPolynomial = Vec<RingMonomial>;
const RING_LIST_LIMIT: usize = 512;

fn ring_raw_depth(root: &RawTerm) -> usize {
    let mut maximum = 0;
    let mut pending = vec![(root, 0usize)];
    while let Some((term, depth)) = pending.pop() {
        maximum = maximum.max(depth);
        if let RawTerm::List(items) = term {
            pending.extend(items.iter().map(|item| (item, depth + 1)));
        }
    }
    maximum
}

fn ring_key(raw: &RawTerm) -> String {
    match raw {
        RawTerm::Atom(name) => format!("A{}:{}", name.len(), name),
        RawTerm::List(items) => format!("L{}:{}", items.len(), items.iter().map(ring_key).collect::<String>()),
    }
}

fn ring_call(name: &str, args: Vec<RawTerm>) -> RawTerm {
    RawTerm::List(std::iter::once(RawTerm::Atom(name.into())).chain(args).collect())
}

fn ring_app(name: &str, args: Vec<RawTerm>) -> RawTerm {
    args.into_iter().fold(RawTerm::Atom(name.into()), |f, arg|
        RawTerm::List(vec![RawTerm::Atom("app".into()), f, arg]))
}

fn ring_add(a: RawTerm, b: RawTerm) -> RawTerm { ring_call("add", vec![a, b]) }
fn ring_mul(a: RawTerm, b: RawTerm) -> RawTerm { ring_call("mul", vec![a, b]) }
fn ring_op(kind: &str, a: RawTerm, b: RawTerm) -> RawTerm {
    if kind == "add" { ring_add(a, b) } else { ring_mul(a, b) }
}
fn ring_refl(t: RawTerm) -> RawTerm { ring_call("refl", vec![RawTerm::Atom("Nat".into()), t]) }
fn ring_trans(a: RawTerm, b: RawTerm, c: RawTerm, h: RawTerm, k: RawTerm) -> RawTerm {
    ring_call("eqTrans", vec![RawTerm::Atom("Nat".into()), a, b, c, h, k])
}
fn ring_symm(a: RawTerm, b: RawTerm, h: RawTerm) -> RawTerm {
    ring_call("eqSymm", vec![RawTerm::Atom("Nat".into()), a, b, h])
}
fn ring_lemma(name: &str, args: Vec<RawTerm>) -> RawTerm { ring_app(name, args) }

fn ring_product(m: &[RawTerm]) -> RawTerm {
    match m {
        [] => RawTerm::Atom("1".into()),
        [head] => head.clone(),
        [head, tail @ ..] => ring_mul(head.clone(), ring_product(tail)),
    }
}
fn ring_factor_list(fs: &[RingMonomial]) -> RawTerm {
    match fs {
        [] => RawTerm::Atom("1".into()),
        [head] => head[0].clone(),
        [head, tail @ ..] => ring_mul(head[0].clone(), ring_factor_list(tail)),
    }
}
fn ring_polynomial(p: &[RingMonomial]) -> RawTerm {
    match p {
        [] => RawTerm::Atom("zero".into()),
        [head] => ring_product(head),
        [head, tail @ ..] => ring_add(ring_product(head), ring_polynomial(tail)),
    }
}
fn ring_power(base: RawTerm, exponent: u64) -> RawTerm {
    if exponent == 0 { RawTerm::Atom("1".into()) }
    else { ring_mul(base.clone(), ring_power(base, exponent - 1)) }
}
fn ring_mono_key(m: &[RawTerm]) -> Vec<String> { m.iter().map(ring_key).collect() }

fn ring_middle_swap(a: RawTerm, b: RawTerm, c: RawTerm, kind: &str) -> RawTerm {
    let assoc = if kind == "add" { "addAssoc" } else { "mulAssoc" };
    let comm = if kind == "add" { "addComm" } else { "mulComm" };
    let congr = if kind == "add" { "addCongLeft" } else { "mulCongLeft" };
    let lhs = ring_op(kind, a.clone(), ring_op(kind, b.clone(), c.clone()));
    let mid = ring_op(kind, ring_op(kind, a.clone(), b.clone()), c.clone());
    let mid2 = ring_op(kind, ring_op(kind, b.clone(), a.clone()), c.clone());
    let rhs = ring_op(kind, b.clone(), ring_op(kind, a.clone(), c.clone()));
    let inner = ring_trans(mid.clone(), mid2.clone(), rhs.clone(),
        ring_lemma(congr, vec![ring_op(kind, a.clone(), b.clone()), ring_op(kind, b.clone(), a.clone()), c.clone(), ring_lemma(comm, vec![a.clone(), b.clone()])]),
        ring_lemma(assoc, vec![b.clone(), a.clone(), c.clone()]));
    ring_trans(lhs.clone(), mid.clone(), rhs.clone(), ring_symm(mid.clone(), lhs, ring_lemma(assoc, vec![a.clone(), b.clone(), c.clone()])), inner)
}

fn ring_insert(item: RingMonomial, items: &[RingMonomial], kind: &str, budget: &mut usize) -> Result<(RingPolynomial, RawTerm), String> {
    if items.len() >= RING_LIST_LIMIT { return Err("ring intermediate polynomial exceeds 512 terms".into()); }
    if *budget == 0 { return Err("ring certificate exceeds its normalization budget".into()); }
    *budget -= 1;
    let term = |xs: &[RingMonomial]| if kind == "add" { ring_polynomial(xs) } else { ring_factor_list(xs) };
    let iterm = if kind == "add" { ring_product(&item) } else { item[0].clone() };
    let before = ring_op(kind, iterm.clone(), term(items));
    if items.is_empty() {
        let proof = if kind == "add" { ring_refl(iterm) } else { ring_lemma("mulOneRight", vec![iterm]) };
        return Ok((vec![item], proof));
    }
    if ring_mono_key(&item) <= ring_mono_key(&items[0]) {
        let mut result = vec![item]; result.extend_from_slice(items);
        return Ok((result, ring_refl(before)));
    }
    let head = if kind == "add" { ring_product(&items[0]) } else { items[0][0].clone() };
    if items.len() == 1 {
        let mut result = items.to_vec(); result.push(item);
        let comm = if kind == "add" { "addComm" } else { "mulComm" };
        return Ok((result, ring_lemma(comm, vec![iterm, head])));
    }
    let tail = if kind == "add" { ring_polynomial(&items[1..]) } else { ring_factor_list(&items[1..]) };
    let (inserted, h) = ring_insert(item.clone(), &items[1..], kind, budget)?;
    let mid = ring_op(kind, head.clone(), ring_op(kind, iterm.clone(), tail.clone()));
    let result = std::iter::once(items[0].clone()).chain(inserted).collect::<Vec<_>>();
    let out = if kind == "add" { ring_polynomial(&result) } else { ring_factor_list(&result) };
    let swap = ring_middle_swap(iterm.clone(), head.clone(), tail.clone(), kind);
    let congr = if kind == "add" { "addCongRight" } else { "mulCongRight" };
    let congr = ring_lemma(congr, vec![ring_op(kind, iterm, tail), if kind == "add" { ring_polynomial(&result[1..]) } else { ring_factor_list(&result[1..]) }, head, h]);
    Ok((result, ring_trans(before, mid, out.clone(), swap, congr)))
}

fn ring_merge(left: &[RingMonomial], right: &[RingMonomial], kind: &str, budget: &mut usize) -> Result<(RingPolynomial, RawTerm), String> {
    if left.len() > RING_LIST_LIMIT || right.len() > RING_LIST_LIMIT { return Err("ring intermediate polynomial exceeds 512 terms".into()); }
    if *budget == 0 { return Err("ring certificate exceeds its normalization budget".into()); }
    *budget -= 1;
    let term = |p: &[RingMonomial]| if kind == "add" { ring_polynomial(p) } else { ring_factor_list(p) };
    let original = ring_op(kind, term(left), term(right));
    if left.is_empty() {
        let name = if kind == "add" { "addZeroLeft" } else { "mulOneLeft" };
        return Ok((right.to_vec(), ring_lemma(name, vec![term(right)])));
    }
    if right.is_empty() {
        let proof = if kind == "add" { ring_refl(term(left)) } else { ring_lemma("mulOneRight", vec![term(left)]) };
        return Ok((left.to_vec(), proof));
    }
    if left.len() == 1 { return ring_insert(left[0].clone(), right, kind, budget); }
    let head = if kind == "add" { ring_product(&left[0]) } else { left[0][0].clone() };
    let tail = if kind == "add" { ring_polynomial(&left[1..]) } else { ring_factor_list(&left[1..]) };
    let (merged, h) = ring_merge(&left[1..], right, kind, budget)?;
    let mid = ring_op(kind, head.clone(), ring_op(kind, tail.clone(), term(right)));
    let mid2 = ring_op(kind, head.clone(), term(&merged));
    let (result, k) = ring_insert(left[0].clone(), &merged, kind, budget)?;
    let out = term(&result);
    let assoc = if kind == "add" { "addAssoc" } else { "mulAssoc" };
    let congr = if kind == "add" { "addCongRight" } else { "mulCongRight" };
    let hterm = ring_lemma(congr, vec![ring_op(kind, tail, term(right)), term(&merged), head.clone(), h]);
    let kterm = k;
    Ok((result, ring_trans(original, mid.clone(), out.clone(), ring_lemma(assoc, vec![head, if kind == "add" { ring_polynomial(&left[1..]) } else { ring_factor_list(&left[1..]) }, term(right)]),
        ring_trans(mid, mid2, out, hterm, kterm))))
}

fn ring_multiply(left: &[RingMonomial], right: &[RingMonomial], budget: &mut usize) -> Result<(RingPolynomial, RawTerm), String> {
    if *budget == 0 { return Err("ring certificate exceeds its normalization budget".into()); }
    *budget -= 1;
    let original = ring_mul(ring_polynomial(left), ring_polynomial(right));
    if left.is_empty() { return Ok((vec![], ring_lemma("mulZeroLeft", vec![ring_polynomial(right)]))); }
    if right.is_empty() { return Ok((vec![], ring_refl(RawTerm::Atom("zero".into())))); }
    if left.len() == 1 && right.len() == 1 {
        let l = left[0].iter().map(|f| vec![f.clone()]).collect::<Vec<_>>();
        let r = right[0].iter().map(|f| vec![f.clone()]).collect::<Vec<_>>();
        let (factors, h) = ring_merge(&l, &r, "mul", budget)?;
        return Ok((vec![factors.iter().map(|f| f[0].clone()).collect()], h));
    }
    let (first, rest, right_side) = if left.len() > 1 { (&left[..1], &left[1..], false) } else { (&right[..1], &right[1..], true) };
    if !right_side {
        let (p, h) = ring_multiply(first, right, budget)?;
        let (q, k) = ring_multiply(rest, right, budget)?;
        let mid = ring_add(ring_mul(ring_polynomial(first), ring_polynomial(right)), ring_mul(ring_polynomial(rest), ring_polynomial(right)));
        let mid2 = ring_add(ring_polynomial(&p), ring_mul(ring_polynomial(rest), ring_polynomial(right)));
        let mid3 = ring_add(ring_polynomial(&p), ring_polynomial(&q));
        let (result, merge) = ring_merge(&p, &q, "add", budget)?;
        let out = ring_polynomial(&result);
        let proof = ring_trans(original, mid.clone(), out.clone(), ring_lemma("mulAddLeft", vec![ring_polynomial(first), ring_polynomial(rest), ring_polynomial(right)]),
            ring_trans(mid, mid2.clone(), out.clone(), ring_lemma("addCongLeft", vec![ring_mul(ring_polynomial(first), ring_polynomial(right)), ring_polynomial(&p), ring_mul(ring_polynomial(rest), ring_polynomial(right)), h]),
                ring_trans(mid2, mid3, out, ring_lemma("addCongRight", vec![ring_mul(ring_polynomial(rest), ring_polynomial(right)), ring_polynomial(&q), ring_polynomial(&p), k]), merge)));
        return Ok((result, proof));
    }
    let (p, h) = ring_multiply(left, first, budget)?;
    let (q, k) = ring_multiply(left, rest, budget)?;
    let mid = ring_add(ring_mul(ring_polynomial(left), ring_polynomial(first)), ring_mul(ring_polynomial(left), ring_polynomial(rest)));
    let mid2 = ring_add(ring_polynomial(&p), ring_mul(ring_polynomial(left), ring_polynomial(rest)));
    let mid3 = ring_add(ring_polynomial(&p), ring_polynomial(&q));
    let (result, merge) = ring_merge(&p, &q, "add", budget)?;
    let out = ring_polynomial(&result);
    let proof = ring_trans(original, mid.clone(), out.clone(), ring_lemma("mulAddRight", vec![ring_polynomial(left), ring_polynomial(first), ring_polynomial(rest)]),
        ring_trans(mid, mid2.clone(), out.clone(), ring_lemma("addCongLeft", vec![ring_mul(ring_polynomial(left), ring_polynomial(first)), ring_polynomial(&p), ring_mul(ring_polynomial(left), ring_polynomial(rest)), h]),
            ring_trans(mid2, mid3, out, ring_lemma("addCongRight", vec![ring_mul(ring_polynomial(left), ring_polynomial(rest)), ring_polynomial(&q), ring_polynomial(&p), k]), merge)));
    Ok((result, proof))
}

fn ring_normalize(raw: &RawTerm, budget: &mut usize) -> Result<(RingPolynomial, RawTerm), String> {
    if *budget == 0 { return Err("ring certificate exceeds its normalization budget".into()); }
    *budget -= 1;
    match raw {
        RawTerm::Atom(name) if name == "zero" || name == "0" => Ok((vec![], ring_refl(RawTerm::Atom("zero".into())))),
        RawTerm::Atom(name) if name == "1" => Ok((vec![vec![]], ring_refl(raw.clone()))),
        RawTerm::Atom(name) if name.parse::<u64>().is_ok() => {
            let n = name.parse::<u64>().unwrap();
            if n > 256 { return Err("ring certificate exceeds 256 numeral successors".into()); }
            if n == 0 { return Ok((vec![], ring_refl(RawTerm::Atom("zero".into())))); }
            let successor = ring_call("succ", vec![RawTerm::Atom((n - 1).to_string())]);
            ring_normalize(&successor, budget)
        }
        _ => {
            if let Some((head, x, y)) = raw_binary_args(raw) {
                let RawTerm::Atom(kind) = head else { return Ok((vec![vec![raw.clone()]], ring_refl(raw.clone()))); };
                if kind == "pow" || kind == "Pow" {
                    if let Some(exponent) = raw_nat_value(y).filter(|n| *n <= 64) {
                        let expanded = ring_power(x.clone(), exponent);
                        let (polynomial, proof) = ring_normalize(&expanded, budget)?;
                        let normal = ring_polynomial(&polynomial);
                        return Ok((polynomial, ring_trans(raw.clone(), expanded.clone(), normal,
                            ring_refl(expanded), proof)));
                    }
                    return Ok((vec![vec![raw.clone()]], ring_refl(raw.clone())));
                }
                if kind != "add" && kind != "mul" { return Ok((vec![vec![raw.clone()]], ring_refl(raw.clone()))); }
                let (p, h) = ring_normalize(x, budget)?;
                let (q, k) = ring_normalize(y, budget)?;
                let mid = ring_op(kind, ring_polynomial(&p), y.clone());
                let mid2 = ring_op(kind, ring_polynomial(&p), ring_polynomial(&q));
                let (result, norm) = if kind == "add" { ring_merge(&p, &q, "add", budget)? } else { ring_multiply(&p, &q, budget)? };
                let out = ring_polynomial(&result);
                let c1 = ring_lemma(if kind == "add" { "addCongLeft" } else { "mulCongLeft" }, vec![x.clone(), ring_polynomial(&p), y.clone(), h]);
                let c2 = ring_lemma(if kind == "add" { "addCongRight" } else { "mulCongRight" }, vec![y.clone(), ring_polynomial(&q), ring_polynomial(&p), k]);
                let proof = ring_trans(raw.clone(), mid.clone(), out.clone(), c1,
                    ring_trans(mid, mid2, out, c2, norm));
                return Ok((result, proof));
            }
            if let RawTerm::List(xs) = raw {
                if xs.len() == 2 && matches!(&xs[0], RawTerm::Atom(h) if h == "succ") {
                    let (p, h) = ring_normalize(&xs[1], budget)?;
                    let (result, k) = ring_merge(&p, &[vec![]], "add", budget)?;
                    let mid = ring_add(ring_polynomial(&p), RawTerm::Atom("1".into()));
                    let proof = ring_trans(raw.clone(), mid, ring_polynomial(&result),
                        ring_lemma("addCongLeft", vec![xs[1].clone(), ring_polynomial(&p), RawTerm::Atom("1".into()), h]), k);
                    return Ok((result, proof));
                }
            }
            Ok((vec![vec![raw.clone()]], ring_refl(raw.clone())))
        }
    }
}

fn elab_ring_proof(raw: &RawTerm, expected: &RawTerm, scope: &mut Vec<String>, facts: &mut Vec<LocalFact>) -> Option<Result<Term, String>> {
    if !matches!(raw, RawTerm::Atom(h) if h == "ring")
        && !matches!(raw, RawTerm::List(xs) if xs.len() == 1 && matches!(&xs[0], RawTerm::Atom(h) if h == "ring")) { return None; }
    Some((|| {
        let RawTerm::List(eq) = expected else { return Err("ring supports Nat equality goals".into()); };
        if eq.len() != 4 || !matches!(&eq[0], RawTerm::Atom(h) if h == "Eq") || !matches!(&eq[1], RawTerm::Atom(h) if h == "Nat") {
            return Err("ring supports Nat equality goals".into());
        }
        let mut budget = 20_000usize;
        if ring_raw_depth(&eq[2]).max(ring_raw_depth(&eq[3])) > RING_LIST_LIMIT {
            return Err("ring input exceeds 512 nested syntax levels".into());
        }
        let (left, lp) = ring_normalize(&eq[2], &mut budget)?;
        let (right, rp) = ring_normalize(&eq[3], &mut budget)?;
        if left != right { return Err("ring could not prove the polynomial identity".into()); }
        let normal = ring_polynomial(&left);
        let cert = ring_trans(eq[2].clone(), normal.clone(), eq[3].clone(), lp,
            ring_symm(eq[3].clone(), normal, rp));
        elab_proof(&cert, expected, scope, facts)
    })())
}

fn nat_literal_raw(value: u64) -> RawTerm { RawTerm::Atom(value.to_string()) }

/// Compose one visible Nat order fact with a closed arithmetic gap. Every
/// generated application is elaborated and checked by the ordinary kernel.
fn elab_omega_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let invoked = matches!(raw, RawTerm::Atom(h) if h == "omega")
        || matches!(raw, RawTerm::List(xs) if xs.len() == 1 && matches!(&xs[0], RawTerm::Atom(h) if h == "omega"));
    if !invoked { return None; }
    Some((|| {
        if !matches!(raw, RawTerm::Atom(_)) && !matches!(raw, RawTerm::List(xs) if xs.len() == 1) {
            return Err("usage: (omega)".into());
        }
        let atom = |name: &str| RawTerm::Atom(name.into());
        if let RawTerm::List(items) = expected {
            if items.len() == 4 && items[0] == atom("Eq") && items[1] == atom("Nat") {
                if items[2] == items[3] {
                    return elab_proof(&atom("rfl"), expected, &mut scope.clone(), &mut facts.clone());
                }
                let left = items[2].clone();
                let right = items[3].clone();
                let mut ab_name = "__omega_eq_ab".to_string();
                let mut ba_name = "__omega_eq_ba".to_string();
                while scope.contains(&ab_name) || raw_contains_atom(expected, &ab_name)
                    || facts.iter().any(|f| f.name == ab_name) { ab_name.push('_'); }
                while scope.contains(&ba_name) || raw_contains_atom(expected, &ba_name)
                    || facts.iter().any(|f| f.name == ba_name) || ba_name == ab_name { ba_name.push('_'); }
                let relation = |a: RawTerm, b: RawTerm| RawTerm::List(vec![atom("app"),
                    RawTerm::List(vec![atom("app"), atom("Le"), a]), b]);
                let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                let result = [atom("leAntisymm"), left.clone(), right.clone(), atom(&ab_name), atom(&ba_name)]
                    .into_iter().reduce(app).unwrap();
                let second = RawTerm::List(vec![atom("have"),
                    RawTerm::List(vec![atom(&ba_name), atom(":"), relation(right.clone(), left.clone())]),
                    atom("omega"), result]);
                let proof = RawTerm::List(vec![atom("have"),
                    RawTerm::List(vec![atom(&ab_name), atom(":"), relation(left, right)]),
                    atom("omega"), second]);
                return elab_proof(&proof, expected, &mut scope.clone(), &mut facts.clone());
            }
        }
        let order_endpoints = |ty: &RawTerm| -> Option<(RawTerm, RawTerm)> {
            let (head, left, right) = raw_binary_args(ty)?;
            match head {
                RawTerm::Atom(name) if name == "Le" => Some((left.clone(), right.clone())),
                RawTerm::Atom(name) if name == "Lt" => Some((
                    RawTerm::List(vec![atom("succ"), left.clone()]), right.clone())),
                _ => None,
            }
        };
        let (goal_head, _, _) = raw_binary_args(expected)
            .ok_or("omega supports Nat Le/Lt goals with one closed numeric gap")?;
        let (goal_left, goal_right) = order_endpoints(expected)
            .ok_or("omega supports Nat Le/Lt goals with one closed numeric gap")?;
        if matches!(goal_head, RawTerm::Atom(h) if h == "Lt") {
            let normalized_goal = RawTerm::List(vec![atom("app"),
                RawTerm::List(vec![atom("app"), atom("Le"), goal_left]), goal_right]);
            let proof = RawTerm::List(vec![atom("change"), normalized_goal, atom("omega")]);
            return elab_proof(&proof, expected, &mut scope.clone(), &mut facts.clone());
        }
        if goal_left == goal_right {
            let proof = RawTerm::List(vec![atom("app"), atom("leRefl"), goal_left]);
            return elab_proof(&proof, expected, &mut scope.clone(), &mut facts.clone());
        }
        // Edges are either visible hypotheses or closed numeric inequalities.
        // Numeric edges are materialized below as local `have` proofs.
        let mut edges: Vec<(RawTerm, RawTerm, Option<String>, Option<RawTerm>)> = Vec::new();
        let mut strict_add_facts = Vec::new();
        let mut strict_mul_facts = Vec::new();
        let mut positive_multipliers = Vec::new();
        let has_mul_lt_mono = facts.iter().any(|fact| fact.depth == 0 && fact.name == "mulLtMono");
        let has_mul_lt_right_mono = facts.iter().any(|fact| fact.depth == 0 && fact.name == "mulLtRightMono");
        let has_lt_add_left_mono = facts.iter().any(|fact| fact.depth == 0 && fact.name == "ltAddLeftMono");
        let has_lt_add_right_mono = facts.iter().any(|fact| fact.depth == 0 && fact.name == "ltAddRightMono");
        let has_lt_add_right_cancel = facts.iter().any(|fact| fact.depth == 0 && fact.name == "ltAddRightCancel");
        let has_lt_add_left_cancel = facts.iter().any(|fact| fact.depth == 0 && fact.name == "ltAddLeftCancel");
        let has_mul_lt_cancel = facts.iter().any(|fact| fact.depth == 0 && fact.name == "mulLtCancel");
        let has_mul_lt_right_cancel = facts.iter().any(|fact| fact.depth == 0 && fact.name == "mulLtRightCancel");
        let has_mul_le_cancel = facts.iter().any(|fact| fact.depth == 0 && fact.name == "mulLeCancel");
        let has_mul_le_right_cancel = facts.iter().any(|fact| fact.depth == 0 && fact.name == "mulLeRightCancel");
        let has_le_of_eq = facts.iter().any(|fact| fact.depth == 0 && fact.name == "leOfEq");
        for fact in facts.iter().rev() {
            if edges.len() >= 64 { break; }
            let visible = if fact.depth == 0 {
                !scope.iter().any(|name| name == &fact.name)
            } else {
                fact.depth <= scope.len()
                    && scope[fact.depth - 1] == fact.name
                    && !scope[fact.depth..].iter().any(|name| name == &fact.name)
                    && fact.raw_ty.as_ref().is_none_or(|ty|
                        !scope[fact.depth..].iter().any(|name| raw_contains_free_atom(ty, name)))
            };
            if !visible { continue; }
            let Some(fact_raw) = fact.raw_ty.as_ref() else { continue; };
            if has_le_of_eq {
                if let Some((left, right)) = raw_nat_equality_args(fact_raw) {
                    let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                    let forward = [left.clone(), right.clone(), atom(&fact.name)]
                        .into_iter().fold(atom("leOfEq"), app);
                    let symmetry = [atom("Nat"), left.clone(), right.clone(), atom(&fact.name)]
                        .into_iter().fold(atom("eqSymm"), app);
                    let reverse = [right.clone(), left.clone(), symmetry]
                        .into_iter().fold(atom("leOfEq"), app);
                    edges.push((left.clone(), right.clone(), None, Some(forward)));
                    edges.push((right.clone(), left.clone(), None, Some(reverse)));
                }
            }
            if let Some((RawTerm::Atom(head), left, right)) = raw_binary_args(fact_raw) {
                if head == "Lt" {
                    strict_add_facts.push((left.clone(), right.clone(), fact.name.clone()));
                    strict_mul_facts.push((left.clone(), right.clone(), fact.name.clone()));
                } else if head == "Le" {
                    if raw_nat_value(left) == Some(1) {
                        positive_multipliers.push((right.clone(), fact.name.clone()));
                    }
                }
            }
            let Some((fact_left, fact_right)) = order_endpoints(fact_raw) else { continue; };
            edges.push((fact_left, fact_right, Some(fact.name.clone()), None));
        }
        let base_edge_count = edges.len();
        fn add_subterms(term: &RawTerm, candidates: &mut Vec<RawTerm>) {
            if candidates.len() >= 130 { return; }
            if !candidates.contains(term) { candidates.push(term.clone()); }
            if let RawTerm::List(items) = term {
                for item in items { add_subterms(item, candidates); }
            }
        }
        let mut additive_candidates = Vec::new();
        add_subterms(&goal_left, &mut additive_candidates);
        add_subterms(&goal_right, &mut additive_candidates);
        for (from, to, _, _) in edges.iter().take(base_edge_count) {
            add_subterms(from, &mut additive_candidates);
            add_subterms(to, &mut additive_candidates);
        }
        let mut generated_nodes = additive_candidates.clone();
        // Cancel one common positive factor at a time. Newly derived bounds are
        // scanned too, which handles nested products while strictly reducing
        // the size of each cancellation edge.
        let mut cancellation_index = 0;
        while cancellation_index < edges.len() && edges.len() < 1024 {
            let (from, to, proof_name, proof_term) = edges[cancellation_index].clone();
            cancellation_index += 1;
            let (Some((RawTerm::Atom(from_op), a, c)), Some((RawTerm::Atom(to_op), b, d))) =
                (raw_binary_args(&from), raw_binary_args(&to)) else { continue; };
            if from_op != "mul" || to_op != "mul" { continue; }
            let (inner_from, inner_to, common, lemma) = if a == b && has_mul_le_cancel {
                (c.clone(), d.clone(), a.clone(), "mulLeCancel")
            } else if c == d && has_mul_le_right_cancel {
                (a.clone(), b.clone(), c.clone(), "mulLeRightCancel")
            } else { continue; };
            if !additive_candidates.contains(&inner_from) || !additive_candidates.contains(&inner_to) { continue; }
            let (positive_proof, generated_positive_name) = if let Some((_, name)) =
                positive_multipliers.iter().find(|(multiplier, _)| multiplier == &common)
            {
                (atom(name), None)
            } else if raw_nat_value(&common).is_some_and(|value| (1..=10_000).contains(&value)) {
                let mut name = "__omega_positive_numeric".to_string();
                while scope.contains(&name) || raw_contains_atom(expected, &name)
                    || facts.iter().any(|fact| fact.name == name) { name.push('_'); }
                (atom(&name), Some(name))
            } else { continue; };
            if edges.iter().any(|(edge_from, edge_to, _, _)| edge_from == &inner_from && edge_to == &inner_to) { continue; }
            let Some(source_proof) = proof_term.or_else(|| proof_name.map(|name| atom(&name))) else { continue; };
            let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
            let mut proof = [inner_from.clone(), inner_to.clone(), common.clone(), positive_proof, source_proof]
                .into_iter().fold(atom(lemma), app);
            if let Some(name) = generated_positive_name {
                let positive_type = RawTerm::List(vec![atom("app"),
                    RawTerm::List(vec![atom("app"), atom("Le"), atom("1")]), common]);
                proof = RawTerm::List(vec![atom("have"), RawTerm::List(vec![atom(&name), atom(":"), positive_type]),
                    atom("norm_num"), proof]);
            }
            edges.push((inner_from, inner_to, None, Some(proof)));
        }
        for (from, to, proof_name) in &strict_add_facts {
            if edges.len() >= 1024 { break; }
            for common in &additive_candidates {
                let add = |left: RawTerm, right: RawTerm| RawTerm::List(vec![atom("app"),
                    RawTerm::List(vec![atom("app"), atom("add"), left]), right]);
                for (left, lemma) in [(false, "ltAddRightMono"), (true, "ltAddLeftMono")] {
                    if (left && !has_lt_add_left_mono) || (!left && !has_lt_add_right_mono) { continue; }
                    let (derived_from, derived_to) = if left {
                        (RawTerm::List(vec![atom("succ"), add(common.clone(), from.clone())]), add(common.clone(), to.clone()))
                    } else {
                        (RawTerm::List(vec![atom("succ"), add(from.clone(), common.clone())]), add(to.clone(), common.clone()))
                    };
                    if !additive_candidates.contains(&derived_from) || !additive_candidates.contains(&derived_to) { continue; }
                    let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                    let proof = [from.clone(), to.clone(), common.clone(), atom(proof_name)]
                        .into_iter().fold(atom(lemma), app);
                    edges.push((derived_from, derived_to, None, Some(proof)));
                }
            }
        }
        for (from, to, proof_name) in &strict_add_facts {
            let (Some((RawTerm::Atom(from_op), a, c)), Some((RawTerm::Atom(to_op), b, d))) =
                (raw_binary_args(from), raw_binary_args(to)) else { continue; };
            if from_op != "add" || to_op != "add" { continue; }
            let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
            let (lemma, inner_from, inner_to, common) = if c == d && has_lt_add_right_cancel {
                ("ltAddRightCancel", a, b, c)
            } else if a == b && has_lt_add_left_cancel {
                ("ltAddLeftCancel", c, d, a)
            } else { continue; };
            if !additive_candidates.contains(&inner_from) || !additive_candidates.contains(&inner_to) { continue; }
            let proof = [inner_from.clone(), inner_to.clone(), common.clone(), atom(proof_name)].into_iter().fold(atom(lemma), app);
            edges.push((RawTerm::List(vec![atom("succ"), inner_from.clone()]), inner_to.clone(), None, Some(proof.clone())));
        }
        // A strict product cancellation produces another strict fact. Process
        // that fact too, so nested factors can be removed successively.
        let mut pending_strict_cancellations: Vec<_> = strict_mul_facts.iter()
            .map(|(from, to, proof_name)| (from.clone(), to.clone(), atom(proof_name)))
            .collect();
        let mut strict_cancel_index = 0;
        while strict_cancel_index < pending_strict_cancellations.len() && edges.len() < 1024 {
            let (from, to, strict_proof) = pending_strict_cancellations[strict_cancel_index].clone();
            strict_cancel_index += 1;
            let (Some((RawTerm::Atom(from_op), a, c)), Some((RawTerm::Atom(to_op), b, d))) =
                (raw_binary_args(&from), raw_binary_args(&to)) else { continue; };
            if from_op != "mul" || to_op != "mul" { continue; }
            let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
            let (lemma, inner_from, inner_to, common) = if a == b && has_mul_lt_cancel {
                ("mulLtCancel", c.clone(), d.clone(), a.clone())
            } else if c == d && has_mul_lt_right_cancel {
                ("mulLtRightCancel", a.clone(), b.clone(), c.clone())
            } else { continue; };
            if !additive_candidates.contains(&inner_from) || !additive_candidates.contains(&inner_to) { continue; }
            if pending_strict_cancellations.iter().any(|(seen_from, seen_to, _)|
                seen_from == &inner_from && seen_to == &inner_to) { continue; }
            let proof = [inner_from.clone(), inner_to.clone(), common, strict_proof].into_iter().fold(atom(lemma), app);
            edges.push((RawTerm::List(vec![atom("succ"), inner_from.clone()]), inner_to.clone(), None, Some(proof.clone())));
            pending_strict_cancellations.push((inner_from, inner_to, proof));
        }
        if has_mul_lt_mono || has_mul_lt_right_mono {
            for (from, to, strict_proof) in &strict_mul_facts {
                for (multiplier, positive_proof) in &positive_multipliers {
                    for (right_multiplier, lemma) in [(false, "mulLtMono"), (true, "mulLtRightMono")] {
                        if (right_multiplier && !has_mul_lt_right_mono) || (!right_multiplier && !has_mul_lt_mono) { continue; }
                        for application_syntax in [false, true] {
                            let multiply = |left: RawTerm, right: RawTerm| if application_syntax {
                                RawTerm::List(vec![atom("app"), RawTerm::List(vec![atom("app"), atom("mul"), left]), right])
                            } else { RawTerm::List(vec![atom("mul"), left, right]) };
                            let (derived_from, derived_to) = if right_multiplier {
                                (RawTerm::List(vec![atom("succ"), multiply(from.clone(), multiplier.clone())]), multiply(to.clone(), multiplier.clone()))
                            } else {
                                (RawTerm::List(vec![atom("succ"), multiply(multiplier.clone(), from.clone())]), multiply(multiplier.clone(), to.clone()))
                            };
                            let needed = usize::from(!generated_nodes.contains(&derived_from)) + usize::from(!generated_nodes.contains(&derived_to));
                            if generated_nodes.len() + needed > 130 { continue; }
                            if !generated_nodes.contains(&derived_from) { generated_nodes.push(derived_from.clone()); }
                            if !generated_nodes.contains(&derived_to) { generated_nodes.push(derived_to.clone()); }
                            let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                            let proof = [from.clone(), to.clone(), multiplier.clone(), atom(positive_proof), atom(strict_proof)]
                                .into_iter().fold(atom(lemma), app);
                            edges.push((derived_from, derived_to, None, Some(proof)));
                        }
                    }
                }
            }
        }
        loop {
            let source_count = edges.len();
            for operator in ["add", "mul"] {
                let lemma = if operator == "add" { "leAddMono" } else { "leMulMono" };
                for first_index in 0..source_count {
                    if edges.len() >= 1024 { break; }
                    let (a, b, first_name, first_term) = edges[first_index].clone();
                    let Some(first_proof) = first_term.or_else(|| first_name.map(|name| atom(&name))) else { continue; };
                    for second_index in 0..source_count {
                        if edges.len() >= 1024 { break; }
                        let (c, d, second_name, second_term) = edges[second_index].clone();
                        let Some(second_proof) = second_term.or_else(|| second_name.map(|name| atom(&name))) else { continue; };
                        for application_syntax in [false, true] {
                            let binary = |left: RawTerm, right: RawTerm| if application_syntax {
                                RawTerm::List(vec![atom("app"), RawTerm::List(vec![atom("app"), atom(operator), left]), right])
                            } else { RawTerm::List(vec![atom(operator), left, right]) };
                            let derived_left = binary(a.clone(), c.clone());
                            let derived_right = binary(b.clone(), d.clone());
                            if !additive_candidates.contains(&derived_left) || !additive_candidates.contains(&derived_right)
                                || edges.iter().any(|(from, to, _, _)| from == &derived_left && to == &derived_right) { continue; }
                            let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                            let proof = [a.clone(), b.clone(), c.clone(), d.clone(), first_proof.clone(), second_proof.clone()]
                                .into_iter().fold(atom(lemma), app);
                            edges.push((derived_left, derived_right, None, Some(proof)));
                        }
                    }
                }
            }
            if edges.len() == source_count || edges.len() >= 1024 { break; }
        }
        for operator in ["add", "mul"] {
            let lemma = if operator == "add" { "leAddMono" } else { "leMulMono" };
            let numeric_candidates: Vec<_> = additive_candidates.iter()
                .filter_map(|term| raw_nat_value(term).map(|value| (term.clone(), value))).collect();
            for edge_index in 0..base_edge_count {
                if edges.len() >= 1024 { break; }
                let (from, to, proof_name, _) = edges[edge_index].clone();
                let Some(proof_name) = proof_name else { continue; };
                for (numeric_left, left_value) in &numeric_candidates {
                    for (numeric_right, right_value) in &numeric_candidates {
                        if edges.len() >= 1024 { break; }
                        if left_value > right_value { continue; }
                        let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                        let mut gap_name = "__omega_component_gap".to_string();
                        while scope.contains(&gap_name) || raw_contains_atom(expected, &gap_name)
                            || facts.iter().any(|fact| fact.name == gap_name) { gap_name.push('_'); }
                        let gap_proof = atom(&gap_name);
                        let gap_type = RawTerm::List(vec![atom("app"),
                            RawTerm::List(vec![atom("app"), atom("Le"), numeric_left.clone()]), numeric_right.clone()]);
                        let candidates = [
                            (from.clone(), numeric_left.clone(), to.clone(), numeric_right.clone(),
                                vec![from.clone(), to.clone(), numeric_left.clone(), numeric_right.clone(), atom(&proof_name), gap_proof.clone()]),
                            (numeric_left.clone(), from.clone(), numeric_right.clone(), to.clone(),
                                vec![numeric_left.clone(), numeric_right.clone(), from.clone(), to.clone(), gap_proof, atom(&proof_name)]),
                        ];
                        for (left_first, left_second, right_first, right_second, proof_args) in candidates {
                            let derived_left = RawTerm::List(vec![atom("app"),
                                RawTerm::List(vec![atom("app"), atom(operator), left_first]), left_second]);
                            let derived_right = RawTerm::List(vec![atom("app"),
                                RawTerm::List(vec![atom("app"), atom(operator), right_first]), right_second]);
                            if !additive_candidates.contains(&derived_left) || !additive_candidates.contains(&derived_right) { continue; }
                            let proof = proof_args.into_iter().fold(atom(lemma), app);
                            let binder = RawTerm::List(vec![atom(&gap_name), atom(":"), gap_type.clone()]);
                            let proof = RawTerm::List(vec![atom("have"), binder, atom("norm_num"), proof]);
                            edges.push((derived_left, derived_right, None, Some(proof)));
                            if edges.len() >= 1024 { break; }
                        }
                    }
                }
            }
        }
        loop {
            let source_count = edges.len();
            for edge_index in 0..source_count {
                if edges.len() >= 1024 { break; }
                let (from, to, proof_name, proof_term) = edges[edge_index].clone();
                let Some(base_proof) = proof_term.or_else(|| proof_name.map(|name| atom(&name))) else { continue; };
                let (Some((RawTerm::Atom(from_op), from_left, common_from)),
                    Some((RawTerm::Atom(to_op), to_left, common_to))) =
                    (raw_binary_args(&from), raw_binary_args(&to)) else { continue; };
                if from_op == "add" && to_op == "add" && common_from == common_to
                    && additive_candidates.contains(from_left) && additive_candidates.contains(to_left)
                    && !edges.iter().any(|(edge_from, edge_to, _, _)| edge_from == from_left && edge_to == to_left) {
                    let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                    let proof = [from_left.clone(), to_left.clone(), common_from.clone(), base_proof.clone()]
                        .into_iter().fold(atom("leAddRightCancel"), app);
                    edges.push((from_left.clone(), to_left.clone(), None, Some(proof)));
                }
                if from_op == "add" && to_op == "add" && from_left == to_left && common_from != common_to
                    && additive_candidates.contains(common_from) && additive_candidates.contains(common_to)
                    && !edges.iter().any(|(edge_from, edge_to, _, _)| edge_from == common_from && edge_to == common_to) {
                    let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                    let proof = [common_from.clone(), common_to.clone(), from_left.clone(), base_proof]
                        .into_iter().fold(atom("leAddLeftCancel"), app);
                    edges.push((common_from.clone(), common_to.clone(), None, Some(proof)));
                }
            }
            if edges.len() == source_count || edges.len() >= 1024 { break; }
        }
        let successor_edge_limit = if generated_nodes.len() <= 130 { 1024 } else { 0 };
        let successor_source_count = edges.len();
        for edge_index in 0..successor_source_count {
            if edges.len() >= successor_edge_limit { break; }
            let (from, to, proof_name, _) = edges[edge_index].clone();
            let Some(proof_name) = proof_name else { continue; };
            let mut probe_from = from.clone();
            let mut probe_to = to.clone();
            let mut depth = 0;
            for layer in 1..=8 {
                probe_from = RawTerm::List(vec![atom("succ"), probe_from]);
                probe_to = RawTerm::List(vec![atom("succ"), probe_to]);
                if additive_candidates.contains(&probe_from) || additive_candidates.contains(&probe_to) { depth = layer; }
            }
            let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
            let mut previous_from = from;
            let mut previous_to = to;
            let mut previous_proof = atom(&proof_name);
            for _ in 0..depth {
                let lifted_from = RawTerm::List(vec![atom("succ"), previous_from.clone()]);
                let lifted_to = RawTerm::List(vec![atom("succ"), previous_to.clone()]);
                let needed = usize::from(!generated_nodes.contains(&lifted_from))
                    + usize::from(!generated_nodes.contains(&lifted_to));
                if generated_nodes.len() + needed > 130 { break; }
                let proof = [previous_from.clone(), previous_to.clone(), previous_proof]
                    .into_iter().fold(atom("leSucc"), app);
                edges.push((lifted_from.clone(), lifted_to.clone(), None, Some(proof.clone())));
                if !generated_nodes.contains(&lifted_from) { generated_nodes.push(lifted_from.clone()); }
                if !generated_nodes.contains(&lifted_to) { generated_nodes.push(lifted_to.clone()); }
                previous_from = lifted_from;
                previous_to = lifted_to;
                previous_proof = proof;
            }
        }
        let predecessor = |term: &RawTerm| match term {
            RawTerm::List(items) if items.len() == 2 && items[0] == atom("succ") => Some(items[1].clone()),
            _ => None,
        };
        let predecessor_source_count = edges.len();
        for edge_index in 0..predecessor_source_count {
            if edges.len() >= 1024 { break; }
            let (from, to, proof_name, _) = edges[edge_index].clone();
            let Some(proof_name) = proof_name else { continue; };
            let mut probe_from = from.clone();
            let mut probe_to = to.clone();
            let mut depth = 0;
            for layer in 1..=8 {
                let (Some(next_from), Some(next_to)) = (predecessor(&probe_from), predecessor(&probe_to)) else { break; };
                probe_from = next_from;
                probe_to = next_to;
                if additive_candidates.contains(&probe_from) && additive_candidates.contains(&probe_to) { depth = layer; }
            }
            let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
            let mut previous_from = from;
            let mut previous_to = to;
            let mut previous_proof = atom(&proof_name);
            for _ in 0..depth {
                let (Some(pred_from), Some(pred_to)) = (predecessor(&previous_from), predecessor(&previous_to)) else { break; };
                let needed = usize::from(!generated_nodes.contains(&pred_from))
                    + usize::from(!generated_nodes.contains(&pred_to));
                if generated_nodes.len() + needed > 130 { break; }
                let proof = [pred_from.clone(), pred_to.clone(), previous_proof]
                    .into_iter().fold(atom("lePred"), app);
                edges.push((pred_from.clone(), pred_to.clone(), None, Some(proof.clone())));
                if !generated_nodes.contains(&pred_from) { generated_nodes.push(pred_from.clone()); }
                if !generated_nodes.contains(&pred_to) { generated_nodes.push(pred_to.clone()); }
                previous_from = pred_from;
                previous_to = pred_to;
                previous_proof = proof;
            }
        }
        // Successor cancellation can expose a common summand that the earlier
        // additive-cancellation pass could not see. Close that interaction too.
        loop {
            let source_count = edges.len();
            for edge_index in 0..source_count {
                if edges.len() >= 1024 { break; }
                let (from, to, proof_name, proof_term) = edges[edge_index].clone();
                let Some(base_proof) = proof_term.or_else(|| proof_name.map(|name| atom(&name))) else { continue; };
                let (Some((RawTerm::Atom(from_op), from_left, from_right)),
                    Some((RawTerm::Atom(to_op), to_left, to_right))) =
                    (raw_binary_args(&from), raw_binary_args(&to)) else { continue; };
                if from_op == "add" && to_op == "add" && from_right == to_right
                    && additive_candidates.contains(from_left) && additive_candidates.contains(to_left)
                    && !edges.iter().any(|(edge_from, edge_to, _, _)| edge_from == from_left && edge_to == to_left) {
                    let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                    let proof = [from_left.clone(), to_left.clone(), from_right.clone(), base_proof.clone()]
                        .into_iter().fold(atom("leAddRightCancel"), app);
                    edges.push((from_left.clone(), to_left.clone(), None, Some(proof)));
                }
                if from_op == "add" && to_op == "add" && from_left == to_left
                    && additive_candidates.contains(from_right) && additive_candidates.contains(to_right)
                    && !edges.iter().any(|(edge_from, edge_to, _, _)| edge_from == from_right && edge_to == to_right) {
                    let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                    let proof = [from_right.clone(), to_right.clone(), from_left.clone(), base_proof]
                        .into_iter().fold(atom("leAddLeftCancel"), app);
                    edges.push((from_right.clone(), to_right.clone(), None, Some(proof)));
                }
            }
            if edges.len() == source_count || edges.len() >= 1024 { break; }
        }
        let mut zero_candidates: Vec<_> = additive_candidates.iter()
            .filter(|node| raw_nat_value(node) == Some(0)).cloned().collect();
        if zero_candidates.is_empty() { zero_candidates.push(atom("zero")); }
        if additive_candidates.len() + usize::from(!additive_candidates.contains(&zero_candidates[0])) <= 130 {
            for from in zero_candidates {
                for to in &additive_candidates {
                    if edges.len() >= 1024 { break; }
                    let proof = RawTerm::List(vec![atom("app"), atom("zeroLe"), to.clone()]);
                    edges.push((from.clone(), to.clone(), None, Some(proof)));
                }
            }
        }
        let monotonicity_start = edges.len();
        loop {
            let source_count = edges.len();
            for edge_index in 0..source_count {
                if edges.len() >= 1024 { break; }
                let (from, to, proof_name, proof_term) = edges[edge_index].clone();
                let Some(fact_proof) = proof_term.or_else(|| proof_name.map(|name| atom(&name))) else { continue; };
                for candidate in &additive_candidates {
                    if edges.len() >= 1024 { break; }
                    let Some((RawTerm::Atom(operator), left, right)) = raw_binary_args(candidate) else { continue; };
                    let (lemma, proof_args) = if operator == "add" && left == &from {
                        ("leAddLeftMono", vec![from.clone(), to.clone(), right.clone()])
                    } else if operator == "mul" && left == &from {
                        ("leMulRightMono", vec![from.clone(), to.clone(), right.clone()])
                    } else if operator == "mul" && right == &from {
                        ("leMulLeftMono", vec![from.clone(), to.clone(), left.clone()])
                    } else { continue; };
                    let application_syntax = matches!(candidate, RawTerm::List(items) if items.first() == Some(&atom("app")));
                    let (next_left, next_right) = if left == &from { (to.clone(), right.clone()) } else { (left.clone(), to.clone()) };
                    let derived_right = if application_syntax {
                        RawTerm::List(vec![atom("app"), RawTerm::List(vec![atom("app"), atom(operator), next_left]), next_right])
                    } else { RawTerm::List(vec![atom(operator), next_left, next_right]) };
                    if edges.iter().any(|(edge_from, edge_to, _, _)| edge_from == candidate && edge_to == &derived_right) { continue; }
                    let needed = usize::from(!generated_nodes.contains(&derived_right));
                    if generated_nodes.len() + needed > 130 { continue; }
                    if !generated_nodes.contains(&derived_right) { generated_nodes.push(derived_right.clone()); }
                    let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                    let mut proof_args = proof_args;
                    proof_args.push(fact_proof.clone());
                    let proof = proof_args.into_iter().fold(atom(lemma), app);
                    edges.push((candidate.clone(), derived_right, None, Some(proof)));
                }
            }
            if edges.len() == source_count || edges.len() >= 1024 { break; }
        }
        let monotonicity_end = edges.len();
        for edge_index in monotonicity_start..monotonicity_end {
            if edges.len() >= 1024 { break; }
            let (from, to, _, proof_term) = edges[edge_index].clone();
            let Some(mut proof) = proof_term else { continue; };
            let mut probe_from = from.clone();
            let mut probe_to = to.clone();
            let mut depth = 0;
            for layer in 1..=8 {
                probe_from = RawTerm::List(vec![atom("succ"), probe_from]);
                probe_to = RawTerm::List(vec![atom("succ"), probe_to]);
                if additive_candidates.contains(&probe_from) || additive_candidates.contains(&probe_to) { depth = layer; }
            }
            let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
            let mut previous_from = from;
            let mut previous_to = to;
            for _ in 0..depth {
                let lifted_from = RawTerm::List(vec![atom("succ"), previous_from.clone()]);
                let lifted_to = RawTerm::List(vec![atom("succ"), previous_to.clone()]);
                let needed = usize::from(!generated_nodes.contains(&lifted_from)) + usize::from(!generated_nodes.contains(&lifted_to));
                if generated_nodes.len() + needed > 130 { break; }
                proof = [previous_from.clone(), previous_to.clone(), proof]
                    .into_iter().fold(atom("leSucc"), app);
                edges.push((lifted_from.clone(), lifted_to.clone(), None, Some(proof.clone())));
                if !generated_nodes.contains(&lifted_from) { generated_nodes.push(lifted_from.clone()); }
                if !generated_nodes.contains(&lifted_to) { generated_nodes.push(lifted_to.clone()); }
                previous_from = lifted_from;
                previous_to = lifted_to;
            }
        }
        for from in &additive_candidates {
            for to in &additive_candidates {
                let Some((RawTerm::Atom(head), left, right)) = raw_binary_args(to) else { continue; };
                if head != "add" || edges.len() >= 1024 { continue; }
                let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                let proof = if left == from {
                    app(app(atom("leAddRight"), from.clone()), right.clone())
                } else if right == from {
                    app(app(atom("leAddComm"), from.clone()), left.clone())
                } else { continue; };
                edges.push((from.clone(), to.clone(), None, Some(proof)));
            }
        }
        if facts.iter().any(|fact| fact.depth == 0 && fact.name == "leAddRight") {
            let bridge_sources: Vec<_> = edges.iter().filter_map(|(from, _, _, _)| match from {
                RawTerm::List(items) if items.len() == 2 && items[0] == atom("succ") => Some(items[1].clone()),
                _ => None,
            }).collect();
            for source in bridge_sources {
                if edges.len() >= 1024 { break; }
                let target = RawTerm::List(vec![atom("succ"), source.clone()]);
                let needed = usize::from(!generated_nodes.contains(&source)) + usize::from(!generated_nodes.contains(&target));
                if generated_nodes.len() + needed > 130 { continue; }
                if !generated_nodes.contains(&source) { generated_nodes.push(source.clone()); }
                if !generated_nodes.contains(&target) { generated_nodes.push(target.clone()); }
                let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                let proof = app(app(atom("leAddRight"), source.clone()), atom("1"));
                edges.push((source, target, None, Some(proof)));
            }
        }
        let mut nodes = vec![goal_left.clone(), goal_right.clone()];
        for (from, to, _, _) in &edges {
            if !nodes.contains(from) { nodes.push(from.clone()); }
            if !nodes.contains(to) { nodes.push(to.clone()); }
        }
        // Add every useful closed numeric comparison between graph vertices.
        // The vertex and edge caps keep elaboration predictable for large contexts.
        if nodes.len() <= 130 {
            let constants: Vec<_> = nodes.iter().map(raw_nat_value).collect();
            for i in 0..nodes.len() {
                for j in 0..nodes.len() {
                    if edges.len() >= 4096 { break; }
                    if constants[i].zip(constants[j]).is_some_and(|(a, b)| a <= b) {
                        edges.push((nodes[i].clone(), nodes[j].clone(), None, None));
                    }
                }
            }
        }
        let start = nodes.iter().position(|node| node == &goal_left).unwrap();
        let finish = nodes.iter().position(|node| node == &goal_right).unwrap();
        let mut previous: Vec<Option<(usize, usize)>> = vec![None; nodes.len()];
        let mut visited = vec![false; nodes.len()];
        let mut queue = vec![start];
        visited[start] = true;
        let mut cursor = 0;
        while cursor < queue.len() && !visited[finish] {
            let current = queue[cursor];
            cursor += 1;
            for (edge_index, (from, to, _, _)) in edges.iter().enumerate() {
                if from != &nodes[current] { continue; }
                let Some(next) = nodes.iter().position(|node| node == to) else { continue; };
                if !visited[next] {
                    visited[next] = true;
                    previous[next] = Some((current, edge_index));
                    queue.push(next);
                }
            }
        }
        if visited[finish] && finish != start {
            let mut path = Vec::new();
            let mut current = finish;
            while current != start {
                let Some((prior, edge_index)) = previous[current] else { break; };
                path.push(edge_index);
                current = prior;
            }
            path.reverse();
            if !path.is_empty() {
                let mut local_names = Vec::new();
                let mut edge_proofs = Vec::new();
                for (index, edge_index) in path.iter().enumerate() {
                    let (_, _, name, term) = &edges[*edge_index];
                    if let Some(name) = name {
                        edge_proofs.push(atom(name));
                        local_names.push(None);
                    } else if let Some(term) = term {
                        edge_proofs.push(term.clone());
                        local_names.push(None);
                    } else {
                        let mut local = format!("__omega_gap_{index}");
                        while scope.contains(&local) || raw_contains_atom(expected, &local) || facts.iter().any(|f| f.name == local) { local.push('_'); }
                        edge_proofs.push(atom(&local));
                        local_names.push(Some(local));
                    }
                }
                let final_to = edges[*path.last().unwrap()].1.clone();
                let mut proof = edge_proofs[path.len() - 1].clone();
                for path_index in (0..path.len() - 1).rev() {
                    let edge_index = path[path_index];
                    let (from, mid, _, _) = &edges[edge_index];
                    let app = |f: RawTerm, arg: RawTerm| RawTerm::List(vec![atom("app"), f, arg]);
                    let apply = |f: RawTerm, args: Vec<RawTerm>| args.into_iter().fold(f, app);
                    proof = apply(atom("leTrans"), vec![from.clone(), mid.clone(), final_to.clone(), edge_proofs[path_index].clone(), proof]);
                }
                // Introduce numeric edges as checked local facts before composing.
                for (index, edge_index) in path.iter().enumerate().rev() {
                    if let Some(local) = &local_names[index] {
                        let (from, to, _, _) = &edges[*edge_index];
                        let gap_type = RawTerm::List(vec![atom("app"), RawTerm::List(vec![atom("app"), atom("Le"), from.clone()]), to.clone()]);
                        proof = RawTerm::List(vec![atom("have"), RawTerm::List(vec![atom(local), atom(":"), gap_type]), atom("norm_num"), proof]);
                    }
                }
                if let Ok(term) = elab_proof(&proof, expected, &mut scope.clone(), &mut facts.clone()) {
                    return Ok(term);
                }
            }
        }
        for fact in facts.iter().rev().take(64) {
            let Some(fact_raw) = fact.raw_ty.as_ref() else { continue; };
            let Some((fact_left, fact_right)) = order_endpoints(fact_raw) else { continue; };
            let mut candidates: Vec<(RawTerm, RawTerm, RawTerm, bool)> = Vec::new();
            if fact_left == goal_left {
                candidates.push((fact_right.clone(), fact_right.clone(), goal_right.clone(), true));
            }
            if fact_right == goal_right {
                candidates.push((fact_left.clone(), goal_left.clone(), fact_left.clone(), false));
            }
            for (midpoint, gap_left, gap_right, fact_first) in candidates {
                let (Some(left_value), Some(right_value)) = (raw_nat_value(&gap_left), raw_nat_value(&gap_right)) else { continue; };
                if left_value > right_value { continue; }
                let fact_proof = atom(&fact.name);
                let gap_name = fresh_anonymous_name(expected, scope);
                let gap_type = RawTerm::List(vec![atom("app"),
                    RawTerm::List(vec![atom("app"), atom("Le"), gap_left]), gap_right]);
                let gap_local = atom(&gap_name);
                let (first_proof, second_proof) = if fact_first {
                    (fact_proof, gap_local)
                } else {
                    (gap_local, fact_proof)
                };
                let body = RawTerm::List(vec![atom("apply"), atom("leTrans"),
                    goal_left.clone(), midpoint, goal_right.clone(), first_proof, second_proof]);
                let proof = RawTerm::List(vec![atom("have"),
                    RawTerm::List(vec![atom(&gap_name), atom(":"), gap_type]),
                    atom("norm_num"), body]);
                if let Ok(term) = elab_proof(&proof, expected, &mut scope.clone(), &mut facts.clone()) {
                    return Ok(term);
                }
            }
        }
        Err("omega could not compose a visible Nat order fact with a closed numeric gap".into())
    })())
}

/// Construct small, closed Nat certificates. The generated reflexivity and
/// existential witness terms are still checked by the ordinary kernel.
fn elab_norm_num_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let invoked = matches!(raw, RawTerm::Atom(h) if h == "norm_num")
        || matches!(raw, RawTerm::List(xs) if !xs.is_empty() && matches!(&xs[0], RawTerm::Atom(h) if h == "norm_num"));
    if !invoked { return None; }
    Some((|| {
        if !matches!(raw, RawTerm::Atom(_)) && !matches!(raw, RawTerm::List(xs) if xs.len() == 1) {
            return Err("usage: (norm_num)".into());
        }
        let normalized_expected = match expected {
            RawTerm::List(xs) if xs.len() == 2 && matches!(&xs[0], RawTerm::Atom(h) if h == "Prop.Not") =>
                RawTerm::List(vec![RawTerm::Atom("pi".into()),
                    RawTerm::List(vec![RawTerm::Atom("_not".into()), RawTerm::Atom(":".into()), xs[1].clone()]),
                    RawTerm::Atom("Empty".into())]),
            _ => expected.clone(),
        };
        if matches!(expected, RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "Prop.And")) {
            let atom = |name: &str| RawTerm::Atom(name.into());
            let child = atom("norm_num");
            let proof = RawTerm::List(vec![atom("split"), child.clone(), child]);
            return elab_proof(&proof, expected, scope, facts);
        }
        if let RawTerm::List(xs) = expected {
            if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "Prop.Exists") {
                if let RawTerm::List(binder) = &xs[1] {
                    if binder.len() == 3 && matches!(&binder[1], RawTerm::Atom(h) if h == ":")
                        && matches!(&binder[2], RawTerm::Atom(h) if h == "Nat") {
                        let mut candidates = Vec::new();
                        if let (RawTerm::Atom(name), RawTerm::List(body)) = (&binder[0], &xs[2]) {
                            if body.len() == 4 && matches!(&body[0], RawTerm::Atom(h) if h == "Eq")
                                && matches!(&body[1], RawTerm::Atom(h) if h == "Nat") {
                                if matches!(&body[2], RawTerm::Atom(variable) if variable == name)
                                    && raw_nat_value(&body[3]).is_some() {
                                    candidates.push(body[3].clone());
                                }
                                if matches!(&body[3], RawTerm::Atom(variable) if variable == name)
                                    && raw_nat_value(&body[2]).is_some() {
                                    candidates.push(body[2].clone());
                                }
                            }
                        }
                        candidates.extend((0..=32u64).map(nat_literal_raw));
                        for witness in candidates {
                            let proof = RawTerm::List(vec![RawTerm::Atom("exists".into()), witness, RawTerm::Atom("norm_num".into())]);
                            if let Ok(term) = elab_proof(&proof, expected, &mut scope.clone(), &mut facts.clone()) {
                                return Ok(term);
                            }
                        }
                        return Err("norm_num found no Nat witness from 0 through 32".into());
                    }
                }
            }
        }
        if matches!(expected, RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "Prop.Or")) {
            let atom = |name: &str| RawTerm::Atom(name.into());
            for side in ["left", "right"] {
                let proof = RawTerm::List(vec![atom(side), atom("norm_num")]);
                if let Ok(proof) = elab_proof(&proof, expected, &mut scope.clone(), &mut facts.clone()) {
                    return Ok(proof);
                }
            }
            return Err("norm_num could not prove either disjunct".into());
        }
        if let RawTerm::List(xs) = expected {
            if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "Prop.Imp") {
                let name = fresh_anonymous_name(expected, scope);
                let pi = RawTerm::List(vec![RawTerm::Atom("pi".into()),
                    RawTerm::List(vec![RawTerm::Atom(name), RawTerm::Atom(":".into()), xs[1].clone()]),
                    xs[2].clone()]);
                let proof = RawTerm::List(vec![RawTerm::Atom("intro".into()), RawTerm::Atom("norm_num".into())]);
                return elab_proof(&proof, &pi, &mut scope.clone(), &mut facts.clone());
            }
            if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "Prop.Iff") {
                let atom = |name: &str| RawTerm::Atom(name.into());
                let implication = |left: &RawTerm, right: &RawTerm| RawTerm::List(vec![atom("Prop.Imp"), left.clone(), right.clone()]);
                let conjunction = RawTerm::List(vec![atom("Prop.And"), implication(&xs[1], &xs[2]), implication(&xs[2], &xs[1])]);
                let branch = || atom("norm_num");
                let split = RawTerm::List(vec![atom("split"), branch(), branch()]);
                let proof = RawTerm::List(vec![atom("change"), conjunction, split]);
                return elab_proof(&proof, expected, scope, facts);
            }
        }
        if let RawTerm::List(xs) = &normalized_expected {
            if xs.len() == 4 && matches!(&xs[0], RawTerm::Atom(h) if h == "Eq")
                && matches!(&xs[1], RawTerm::Atom(h) if h == "Nat") {
                let left = raw_nat_value(&xs[2]).ok_or("norm_num supports closed Nat expressions up to 10000")?;
                let right = raw_nat_value(&xs[3]).ok_or("norm_num supports closed Nat expressions up to 10000")?;
                if left != right { return Err(format!("norm_num found unequal Nat values {left} and {right}")); }
                return elab_proof(&RawTerm::Atom("rfl".into()), expected, scope, facts);
            }
            // A closed disequality is certified by repeatedly cancelling
            // successor constructors, ending in the checked zero/successor
            // disjointness theorems. Every generated step is kernel checked.
            if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "pi")
                && matches!(&xs[2], RawTerm::Atom(h) if h == "Empty")
            {
                if let RawTerm::List(binder) = &xs[1] {
                    if binder.len() == 3 && matches!(&binder[1], RawTerm::Atom(h) if h == ":") {
                        if let RawTerm::List(eq) = &binder[2] {
                            if eq.len() == 4 && matches!(&eq[0], RawTerm::Atom(h) if h == "Eq")
                                && matches!(&eq[1], RawTerm::Atom(h) if h == "Nat")
                            {
                                let left = raw_nat_value(&eq[2]).ok_or("norm_num supports closed Nat expressions up to 10000")?;
                                let right = raw_nat_value(&eq[3]).ok_or("norm_num supports closed Nat expressions up to 10000")?;
                                if left == right { return Err(format!("norm_num found equal Nat values {left} and {right}")); }
                                let cancellations = left.min(right);
                                if cancellations > 256 { return Err("norm_num disequality certificate exceeds 256 successor cancellations".into()); }
                                let atom = |name: &str| RawTerm::Atom(name.into());
                                let app = |f: RawTerm, a: RawTerm| RawTerm::List(vec![atom("app"), f, a]);
                                let app2 = |f: RawTerm, a: RawTerm, b: RawTerm| app(app(f, a), b);
                                let mut smaller_left = left;
                                let mut smaller_right = right;
                                let mut evidence = binder[0].clone();
                                for _ in 0..cancellations {
                                    evidence = RawTerm::List(vec![atom("app"),
                                        RawTerm::List(vec![atom("app"),
                                            RawTerm::List(vec![atom("app"), atom("succInjective"), nat_literal_raw(smaller_left - 1)]),
                                            nat_literal_raw(smaller_right - 1)]), evidence]);
                                    smaller_left -= 1;
                                    smaller_right -= 1;
                                }
                                evidence = if smaller_left == 0 {
                                    app2(atom("zeroNotSucc"), nat_literal_raw(smaller_right - 1), evidence)
                                } else {
                                    app2(atom("succNotZero"), nat_literal_raw(smaller_left - 1), evidence)
                                };
                                let proof = RawTerm::List(vec![atom("lam"), RawTerm::List(binder.clone()), evidence]);
                                return elab_proof(&proof, expected, scope, facts);
                            }
                        }
                    }
                }
            }
        }
        let Some((relation, lhs_raw, rhs_raw)) = raw_binary_args(expected) else {
            return Err("norm_num supports Nat equality, Le, Lt, and Divides goals".into());
        };
        let RawTerm::Atom(relation) = relation else { return Err("norm_num supports Nat equality, Le, Lt, and Divides goals".into()); };
        let lhs = raw_nat_value(lhs_raw).ok_or("norm_num supports closed Nat expressions up to 10000")?;
        let rhs = raw_nat_value(rhs_raw).ok_or("norm_num supports closed Nat expressions up to 10000")?;
        if relation == "Divides" {
            let quotient = if lhs == 0 {
                if rhs != 0 { return Err(format!("norm_num found that {lhs} does not divide {rhs}")); }
                0
            } else {
                if rhs % lhs != 0 { return Err(format!("norm_num found that {lhs} does not divide {rhs}")); }
                rhs / lhs
            };
            let product = RawTerm::List(vec![RawTerm::Atom("app".into()),
                RawTerm::List(vec![RawTerm::Atom("app".into()), RawTerm::Atom("mul".into()), nat_literal_raw(lhs)]),
                nat_literal_raw(quotient)]);
            let equality_proof = RawTerm::List(vec![RawTerm::Atom("refl".into()), RawTerm::Atom("Nat".into()), product]);
            let certificate = RawTerm::List(vec![RawTerm::Atom("pair".into()), expected.clone(), nat_literal_raw(quotient), equality_proof]);
            return elab_proof(&certificate, expected, scope, facts);
        }
        let start = match relation.as_str() {
            "Le" if lhs <= rhs => lhs,
            "Lt" if lhs < rhs => lhs.checked_add(1).ok_or("norm_num arithmetic overflow")?,
            "Le" | "Lt" => return Err(format!("norm_num found the order goal false for {lhs} and {rhs}")),
            _ => return Err("norm_num supports Nat equality, Le, Lt, and Divides goals".into()),
        };
        let witness = rhs - start;
        let proof = RawTerm::List(vec![RawTerm::Atom("app".into()),
            RawTerm::List(vec![RawTerm::Atom("app".into()), RawTerm::Atom("leAddRight".into()), nat_literal_raw(start)]),
            nat_literal_raw(witness)]);
        elab_proof(&proof, expected, scope, facts)
    })())
}

fn elab_rfl_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    _facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    if !matches!(raw, RawTerm::Atom(name) if name == "rfl") {
        return None;
    }
    Some((|| {
        let items = match expected {
            RawTerm::List(items)
                if items.len() == 4 && matches!(&items[0], RawTerm::Atom(head) if head == "Eq") =>
            {
                items
            }
            _ => return Err("rfl proof expects an equality goal `(Eq A lhs rhs)`".to_string()),
        };
        let ty = elab_term(&items[1], scope)?;
        let lhs = elab_term(&items[2], scope)?;
        Ok(Term::Refl(Box::new(ty), Box::new(lhs)))
    })())
}

/// Elaborate Sum elimination from an expected universal goal over `Sum` or
/// `Prop.Or`, checking branch proofs against the substituted motive.
fn elab_sum_cases_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(items)
            if !items.is_empty() && matches!(&items[0], RawTerm::Atom(head) if head == "cases") =>
        {
            &items[1..]
        }
        _ => return None,
    };
    let (binder, motive_body) = match expected {
        RawTerm::List(items)
            if items.len() == 3
                && matches!(&items[0], RawTerm::Atom(h) if h == "pi" || h == "Prop.Forall") =>
        {
            (&items[1], &items[2])
        }
        _ if matches!(expected, RawTerm::Atom(name) if name == "Nat") => return Some(Err("cases proof expects an outer `(pi (n : Nat) MOTIVE)` goal".to_string())),
        _ => return None,
    };
    let binder_items = match binder {
        RawTerm::List(items) if items.len() >= 3 => items,
        _ => return None,
    };
    let domain_raw = if binder_items.len() >= 3 {
        &binder_items[2]
    } else {
        return None;
    };
    if !matches!(domain_raw, RawTerm::List(items) if items.len() == 3 && matches!(&items[0], RawTerm::Atom(h) if h == "Sum" || h == "Prop.Or"))
    {
        return None;
    }
    Some((|| {
        if args.len() != 2 {
            return Err("usage: (cases LEFT_CASE RIGHT_CASE)".to_string());
        }
        let target_name = match &binder_items[0] {
            RawTerm::Atom(n) => n,
            _ => return Err("cases binder must have a name".into()),
        };
        if raw_contains_free_atom(domain_raw, target_name) {
            return Err("cases scrutinee binder occurs in its Sum domain".into());
        }
        let (_sum_head, left_domain, right_domain) = match domain_raw {
            RawTerm::List(xs) if xs.len() == 3 => (&xs[0], &xs[1], &xs[2]),
            _ => return Err("cases expects a Sum domain".into()),
        };
        let motive_raw = motive_body.clone();
        let (name, domain, value) = elab_binder(binder, scope, false)?;
        if value.is_some() {
            scope.pop();
            return Err("cases goal binder takes no value".to_string());
        }
        let motive_body = elab_term(motive_body, scope);
        scope.pop();
        let motive_body = motive_body?;
        let motive = shift(
            &Term::Lam(
                name.clone(),
                Box::new(domain.clone()),
                Box::new(motive_body),
            ),
            0,
            1,
        )?;
        let case_var = RawTerm::Atom(name.clone());
        let left_injection = RawTerm::List(vec![
            RawTerm::Atom("inl".into()),
            domain_raw.clone(),
            case_var.clone(),
        ]);
        let right_injection = RawTerm::List(vec![
            RawTerm::Atom("inr".into()),
            domain_raw.clone(),
            case_var,
        ]);
        let left_result = substitute_raw_name(&motive_raw, &name, &left_injection)?;
        let right_result = substitute_raw_name(&motive_raw, &name, &right_injection)?;
        let left_goal = RawTerm::List(vec![
            RawTerm::Atom("pi".into()),
            RawTerm::List(vec![
                RawTerm::Atom(name.clone()),
                RawTerm::Atom(":".into()),
                left_domain.clone(),
            ]),
            left_result,
        ]);
        let right_goal = RawTerm::List(vec![
            RawTerm::Atom("pi".into()),
            RawTerm::List(vec![
                RawTerm::Atom(name.clone()),
                RawTerm::Atom(":".into()),
                right_domain.clone(),
            ]),
            right_result,
        ]);
        let left = shift(&elab_proof(&args[0], &left_goal, scope, facts)?, 0, 1)?;
        let right = shift(&elab_proof(&args[1], &right_goal, scope, facts)?, 0, 1)?;
        let cases = Term::SumRec(
            Box::new(motive),
            Box::new(left),
            Box::new(right),
            Box::new(Term::Bound(0)),
        );
        Ok(Term::Lam(name, Box::new(domain), Box::new(cases)))
    })())
}

/// Eliminate a local Sum fact, substituting each constructor into the goal.
fn elab_sum_fact_cases_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(items) if (items.len() == 4 || items.len() == 5) && matches!(&items[0], RawTerm::Atom(h) if h == "cases") => items,
        _ => return None,
    };
    let fact_name = match &items[1] { RawTerm::Atom(name) => name, _ => return None };
    let fact = match facts.iter().rev().find(|fact| fact.name == *fact_name).cloned() {
        Some(fact) => fact,
        None => return Some(Err(format!("cases expects a local Sum fact `{fact_name}`"))),
    };
    if !matches!(fact.raw_ty, Some(RawTerm::List(ref parts)) if parts.len() == 3 && matches!(&parts[0], RawTerm::Atom(h) if h == "Sum" || h == "Prop.Or")) {
        return None;
    }
    let (generalized_names, left_raw, right_raw) = if items.len() == 5 {
        let names = match &items[2] {
            RawTerm::List(parts) if parts.len() >= 2 && matches!(&parts[0], RawTerm::Atom(h) if h == "generalize") =>
                parts[1..].iter().map(|part| match part { RawTerm::Atom(n) => Some(n.clone()), _ => None }).collect::<Option<Vec<_>>>(),
            _ => None,
        }?;
        (names, &items[3], &items[4])
    } else { (Vec::new(), &items[2], &items[3]) };
    let mut generalized_facts = Vec::new();
    for name in &generalized_names {
        generalized_facts.push(facts.iter().rev().find(|fact| fact.name == *name).cloned().filter(|fact| fact.raw_ty.is_some())?);
    }
    if generalized_facts.windows(2).any(|pair| pair[0].depth >= pair[1].depth) {
        return Some(Err("generalized local facts must be unique and listed in context order".into()));
    }
    Some((|| {
        if fact.depth == 0 || fact.depth > scope.len() || scope[fact.depth - 1] != fact.name
            || scope[fact.depth..].contains(&fact.name) {
            return Err(format!("cases Sum fact `{fact_name}` is shadowed or not local"));
        }
        for gfact in &generalized_facts {
            if gfact.depth == 0 || gfact.depth > scope.len() || scope[gfact.depth - 1] != gfact.name
                || scope[gfact.depth..].contains(&gfact.name) || gfact.name == *fact_name || gfact.depth <= fact.depth {
                return Err(format!("generalized fact `{}` is shadowed or not local", gfact.name));
            }
        }
        let raw_ty = fact.raw_ty.as_ref().ok_or_else(|| "cases Sum fact needs an explicit type".to_string())?;
        let (left_ty, right_ty) = match raw_ty {
            RawTerm::List(parts) if parts.len() == 3 => (&parts[1], &parts[2]),
            _ => unreachable!(),
        };
        let left = elab_term(left_ty, scope)?;
        let right = elab_term(right_ty, scope)?;
        let seed = RawTerm::List(vec![expected.clone(), raw_ty.clone(), left_raw.clone(), right_raw.clone()]);
        let motive_name = fresh_anonymous_name(&seed, scope);
        let mut motive_raw = substitute_raw_name(expected, fact_name, &RawTerm::Atom(motive_name.clone()))?;
        for gfact in generalized_facts.iter().rev() {
            let fact_ty = substitute_raw_name(gfact.raw_ty.as_ref().unwrap(), fact_name, &RawTerm::Atom(motive_name.clone()))?;
            motive_raw = RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(gfact.name.clone()), RawTerm::Atom(":".into()), fact_ty]), motive_raw]);
        }
        scope.push(motive_name.clone());
        let motive_body = elab_term(&motive_raw, scope);
        scope.pop();
        let motive = Term::Lam(motive_name.clone(), Box::new(Term::Sum(Box::new(left.clone()), Box::new(right.clone()))), Box::new(motive_body?));
        let branch_name = fresh_anonymous_name(&seed, scope);
        let left_value = RawTerm::List(vec![RawTerm::Atom("inl".into()), raw_ty.clone(), RawTerm::Atom(branch_name.clone())]);
        let right_value = RawTerm::List(vec![RawTerm::Atom("inr".into()), raw_ty.clone(), RawTerm::Atom(branch_name.clone())]);
        let left_result = substitute_raw_name(&motive_raw, &motive_name, &left_value)?;
        let right_result = substitute_raw_name(&motive_raw, &motive_name, &right_value)?;
        let left_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()), RawTerm::List(vec![RawTerm::Atom(branch_name.clone()), RawTerm::Atom(":".into()), left_ty.clone()]), left_result]);
        let right_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()), RawTerm::List(vec![RawTerm::Atom(branch_name), RawTerm::Atom(":".into()), right_ty.clone()]), right_result]);
        let left_branch = elab_proof(left_raw, &left_goal, scope, facts)?;
        let right_branch = elab_proof(right_raw, &right_goal, scope, facts)?;
        let proof = Term::Bound(scope.len() - fact.depth);
        let mut result = Term::SumRec(Box::new(motive), Box::new(left_branch), Box::new(right_branch), Box::new(proof));
        for gfact in generalized_facts {
            result = Term::App(Box::new(result), Box::new(Term::Bound(scope.len() - gfact.depth)));
        }
        Ok(result)
    })())
}

/// Eliminate a local Nat fact by dependent cases; the successor branch does
/// not receive the induction hypothesis, matching ordinary Nat case analysis.
fn elab_nat_fact_cases_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(items) if (items.len() == 4 || items.len() == 5 || items.len() == 6) && matches!(&items[0], RawTerm::Atom(h) if h == "cases") => items,
        _ => return None,
    };
    let fact_name = match &items[1] { RawTerm::Atom(name) => name, _ => return None };
    let fact = match facts.iter().rev().find(|fact| fact.name == *fact_name).cloned() {
        Some(fact) if matches!(fact.raw_ty, Some(RawTerm::Atom(ref ty)) if ty == "Nat") => fact,
        _ => return None,
    };
    let (generalized_names, explicit_branch_name, zero_raw, successor_raw) = if items.len() >= 5 {
        let names = match &items[2] {
            RawTerm::List(parts) if parts.len() >= 2 && matches!(&parts[0], RawTerm::Atom(h) if h == "generalize") =>
                parts[1..].iter().map(|part| match part { RawTerm::Atom(n) => Some(n.clone()), _ => None }).collect::<Option<Vec<_>>>(),
            _ => None,
        }?;
        if items.len() == 6 {
            let branch_name = match &items[3] {
                RawTerm::List(parts) if parts.len() == 2 && matches!(&parts[0], RawTerm::Atom(h) if h == "as") =>
                    match &parts[1] { RawTerm::Atom(name) => Some(name.clone()), _ => None },
                _ => None,
            }?;
            (names, Some(branch_name), &items[4], &items[5])
        } else { (names, None, &items[3], &items[4]) }
    } else { (Vec::new(), None, &items[2], &items[3]) };
    let mut generalized_facts = Vec::new();
    for name in &generalized_names {
        generalized_facts.push(facts.iter().rev().find(|fact| fact.name == *name).cloned().filter(|fact| fact.raw_ty.is_some())?);
    }
    if generalized_facts.windows(2).any(|pair| pair[0].depth >= pair[1].depth) {
        return Some(Err("generalized local facts must be unique and listed in context order".into()));
    }
    Some((|| {
        if fact.depth == 0 || fact.depth > scope.len() || scope[fact.depth - 1] != fact.name
            || scope[fact.depth..].contains(&fact.name) {
            return Err(format!("cases Nat fact `{fact_name}` is shadowed or not local"));
        }
        for gfact in &generalized_facts {
            if gfact.depth == 0 || gfact.depth > scope.len() || scope[gfact.depth - 1] != gfact.name
                || scope[gfact.depth..].contains(&gfact.name) || gfact.name == *fact_name || gfact.depth <= fact.depth {
                return Err(format!("generalized fact `{}` is shadowed or not local", gfact.name));
            }
        }
        let seed = RawTerm::List(vec![expected.clone(), zero_raw.clone(), successor_raw.clone()]);
        let target_name = fresh_anonymous_name(&seed, scope);
        let mut motive_raw = substitute_raw_name(expected, fact_name, &RawTerm::Atom(target_name.clone()))?;
        for gfact in generalized_facts.iter().rev() {
            let fact_ty = substitute_raw_name(gfact.raw_ty.as_ref().unwrap(), fact_name, &RawTerm::Atom(target_name.clone()))?;
            motive_raw = RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(gfact.name.clone()), RawTerm::Atom(":".into()), fact_ty]), motive_raw]);
        }
        scope.push(target_name.clone());
        let motive_body = elab_term(&motive_raw, scope);
        scope.pop();
        let motive = Term::Lam(target_name.clone(), Box::new(Term::NatTy), Box::new(motive_body?));
        let zero_goal = substitute_raw_name(&motive_raw, &target_name, &RawTerm::Atom("zero".into()))?;
        let branch_name = match explicit_branch_name {
            Some(name) if scope.iter().any(|existing| existing == &name) =>
                return Err(format!("Nat successor branch binder `{name}` shadows an existing name")),
            Some(name) => name,
            None => fresh_anonymous_name(&seed, scope),
        };
        let successor = RawTerm::List(vec![RawTerm::Atom("succ".into()), RawTerm::Atom(branch_name.clone())]);
        let successor_result = substitute_raw_name(&motive_raw, &target_name, &successor)?;
        let successor_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()), RawTerm::List(vec![RawTerm::Atom(branch_name.clone()), RawTerm::Atom(":".into()), RawTerm::Atom("Nat".into())]), successor_result]);
        let base = elab_proof(zero_raw, &zero_goal, scope, facts)?;
        let successor_case = elab_proof(successor_raw, &successor_goal, scope, facts)?;
        let lifted_motive = shift(&motive, 0, 1)?;
        let ih_type = Term::App(Box::new(lifted_motive), Box::new(Term::Bound(0)));
        let successor_body = Term::App(Box::new(shift(&successor_case, 0, 2)?), Box::new(Term::Bound(1)));
        let step = Term::Lam("_case".into(), Box::new(Term::NatTy), Box::new(Term::Lam("_ignored_ih".into(), Box::new(ih_type), Box::new(successor_body))));
        let mut result = Term::NatRec(Box::new(motive), Box::new(base), Box::new(step), Box::new(Term::Bound(scope.len() - fact.depth)));
        for gfact in generalized_facts {
            result = Term::App(Box::new(result), Box::new(Term::Bound(scope.len() - gfact.depth)));
        }
        Ok(result)
    })())
}

/// Eliminate the single constructor of Unit from a universal goal.
fn elab_unit_cases_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(items)
            if !items.is_empty() && matches!(&items[0], RawTerm::Atom(head) if head == "cases") =>
        {
            &items[1..]
        }
        _ => return None,
    };
    let (binder, motive_raw) = match expected {
        RawTerm::List(items)
            if items.len() == 3
                && matches!(&items[0], RawTerm::Atom(head) if head == "pi" || head == "Prop.Forall") =>
        {
            (&items[1], &items[2])
        }
        _ => return None,
    };
    let binder_items = match binder {
        RawTerm::List(items) if items.len() == 3 => items,
        _ => return None,
    };
    if !matches!(&binder_items[2], RawTerm::Atom(head) if head == "Unit") {
        return None;
    }
    Some((|| {
        if args.len() != 1 {
            return Err("usage: (cases UNIT_CASE)".into());
        }
        let (name, domain, value) = elab_binder(binder, scope, false)?;
        if value.is_some() {
            scope.pop();
            return Err("cases goal binder takes no value".into());
        }
        let motive_body = elab_term(motive_raw, scope);
        scope.pop();
        let motive = shift(
            &Term::Lam(name.clone(), Box::new(domain.clone()), Box::new(motive_body?)),
            0,
            1,
        )?;
        let case_goal = substitute_raw_name(motive_raw, &name, &RawTerm::Atom("star".into()))?;
        let case = shift(&elab_proof(&args[0], &case_goal, scope, facts)?, 0, 1)?;
        let elimination = Term::UnitRec(Box::new(motive), Box::new(case), Box::new(Term::Bound(0)));
        Ok(Term::Lam(name, Box::new(domain), Box::new(elimination)))
    })())
}

/// Eliminate a local Unit fact through UnitRec, including dependent goals.
fn elab_unit_fact_cases_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(items) if (items.len() == 3 || items.len() == 4) && matches!(&items[0], RawTerm::Atom(h) if h == "cases") => items,
        _ => return None,
    };
    let fact_name = match &items[1] { RawTerm::Atom(name) => name, _ => return None };
    let fact = match facts.iter().rev().find(|fact| fact.name == *fact_name).cloned() {
        Some(fact) => fact,
        None => return None,
    };
    if !matches!(fact.raw_ty, Some(RawTerm::Atom(ref ty)) if ty == "Unit") { return None; }
    let (generalized_names, base_raw) = if items.len() == 4 {
        let names = match &items[2] {
            RawTerm::List(parts) if parts.len() >= 2 && matches!(&parts[0], RawTerm::Atom(h) if h == "generalize") =>
                parts[1..].iter().map(|part| match part { RawTerm::Atom(n) => Some(n.clone()), _ => None }).collect::<Option<Vec<_>>>(),
            _ => None,
        }?;
        (names, &items[3])
    } else { (Vec::new(), &items[2]) };
    let mut generalized_facts = Vec::new();
    for name in &generalized_names {
        generalized_facts.push(facts.iter().rev().find(|fact| fact.name == *name).cloned().filter(|fact| fact.raw_ty.is_some())?);
    }
    if generalized_facts.windows(2).any(|pair| pair[0].depth >= pair[1].depth) {
        return Some(Err("generalized local facts must be unique and listed in context order".into()));
    }
    Some((|| {
        if fact.depth == 0 || fact.depth > scope.len() || scope[fact.depth - 1] != fact.name
            || scope[fact.depth..].contains(&fact.name) {
            return Err(format!("cases Unit fact `{fact_name}` is shadowed or not local"));
        }
        for gfact in &generalized_facts {
            if gfact.depth == 0 || gfact.depth > scope.len() || scope[gfact.depth - 1] != gfact.name
                || scope[gfact.depth..].contains(&gfact.name) || gfact.name == *fact_name || gfact.depth <= fact.depth {
                return Err(format!("generalized fact `{}` is shadowed or not local", gfact.name));
            }
        }
        let mut seed_items = vec![expected.clone(), base_raw.clone()];
        seed_items.extend(generalized_facts.iter().filter_map(|fact| fact.raw_ty.clone()));
        let seed = RawTerm::List(seed_items);
        let target_name = fresh_anonymous_name(&seed, scope);
        let mut motive_raw = substitute_raw_name(expected, fact_name, &RawTerm::Atom(target_name.clone()))?;
        for gfact in generalized_facts.iter().rev() {
            let fact_ty = substitute_raw_name(gfact.raw_ty.as_ref().unwrap(), fact_name, &RawTerm::Atom(target_name.clone()))?;
            motive_raw = RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(gfact.name.clone()), RawTerm::Atom(":".into()), fact_ty]), motive_raw]);
        }
        scope.push(target_name.clone());
        let motive_body = elab_term(&motive_raw, scope);
        scope.pop();
        let motive = Term::Lam(target_name.clone(), Box::new(Term::Unit), Box::new(motive_body?));
        let mut base_goal = substitute_raw_name(expected, fact_name, &RawTerm::Atom("star".into()))?;
        for gfact in generalized_facts.iter().rev() {
            let fact_ty = substitute_raw_name(gfact.raw_ty.as_ref().unwrap(), fact_name, &RawTerm::Atom("star".into()))?;
            base_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(gfact.name.clone()), RawTerm::Atom(":".into()), fact_ty]), base_goal]);
        }
        let base = elab_proof(base_raw, &base_goal, scope, facts)?;
        let mut result = Term::UnitRec(Box::new(motive), Box::new(base), Box::new(Term::Bound(scope.len() - fact.depth)));
        for gfact in generalized_facts {
            result = Term::App(Box::new(result), Box::new(Term::Bound(scope.len() - gfact.depth)));
        }
        Ok(result)
    })())
}

/// Eliminate Empty from a universal goal with no branches.
fn elab_empty_cases_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
) -> Option<Result<Term, String>> {
    let has_cases_head = matches!(raw, RawTerm::List(items) if !items.is_empty() && matches!(&items[0], RawTerm::Atom(head) if head == "cases"));
    if !has_cases_head {
        return None;
    }
    let (binder, motive_raw) = match expected {
        RawTerm::List(items)
            if items.len() == 3
                && matches!(&items[0], RawTerm::Atom(head) if head == "pi" || head == "Prop.Forall") =>
        {
            (&items[1], &items[2])
        }
        _ => return None,
    };
    let binder_items = match binder {
        RawTerm::List(items) if items.len() == 3 => items,
        _ => return None,
    };
    if !matches!(&binder_items[2], RawTerm::Atom(head) if head == "Empty") {
        return None;
    }
    Some((|| {
        if !matches!(raw, RawTerm::List(items) if items.len() == 1) {
            return Err("usage: (cases) for an Empty goal".into());
        }
        let (name, domain, value) = elab_binder(binder, scope, false)?;
        if value.is_some() {
            scope.pop();
            return Err("cases goal binder takes no value".into());
        }
        let motive_body = elab_term(motive_raw, scope);
        scope.pop();
        let elimination = Term::EmptyRec(Box::new(motive_body?), Box::new(Term::Bound(0)));
        Ok(Term::Lam(name, Box::new(domain), Box::new(elimination)))
    })())
}

/// Eliminate a local equality by path induction, checking the refl branch at
/// the goal with both endpoints and the proof substituted.
fn elab_equality_cases_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let (head, args) = match raw {
        RawTerm::List(items) if !items.is_empty() => match &items[0] {
            RawTerm::Atom(head) if head == "cases" || head == "casesEq" => (head.as_str(), &items[1..]),
            _ => return None,
        },
        _ => return None,
    };
    if (args.len() != 2 && args.len() != 3) || !matches!(args[0], RawTerm::Atom(_)) {
        return None;
    }
    let datatype_goal = matches!(expected, RawTerm::List(items)
        if items.len() == 3
            && matches!(&items[0], RawTerm::Atom(h) if h == "pi" || h == "Prop.Forall")
            && matches!(&items[1], RawTerm::List(binder) if binder.len() >= 3 && (
                matches!(&binder[2], RawTerm::Atom(t) if t == "Nat" || t == "Unit" || t == "Empty")
                || matches!(&binder[2], RawTerm::List(sum) if sum.len() == 3 && matches!(&sum[0], RawTerm::Atom(s) if s == "Sum" || s == "Prop.Or"))
            )));
    if head == "cases" && datatype_goal { return None; }
    if matches!(&args[0], RawTerm::Atom(name) if name == "zero" || name == "succ" || name == "inl" || name == "inr") {
        return None;
    }
    let (generalized_names, base_raw) = if args.len() == 3 {
        let names = match &args[1] {
            RawTerm::List(parts) if parts.len() >= 2 && matches!(&parts[0], RawTerm::Atom(h) if h == "generalize") =>
                parts[1..].iter().map(|part| match part { RawTerm::Atom(n) => Some(n.clone()), _ => None }).collect::<Option<Vec<_>>>(),
            _ => None,
        }?;
        (names, &args[2])
    } else { (Vec::new(), &args[1]) };
    let fact_name = match &args[0] { RawTerm::Atom(name) => name, _ => unreachable!() };
    let fact = match facts.iter().rev().find(|fact| fact.name == *fact_name).cloned() {
        Some(fact) => fact,
        None if head == "cases" && datatype_goal => return None,
        None => return Some(Err(format!("cases equality `{fact_name}` is not a local fact"))),
    };
    if !matches!(fact.raw_ty, Some(RawTerm::List(ref items)) if items.len() == 4 && matches!(&items[0], RawTerm::Atom(head) if head == "Eq")) {
        return None;
    }
    let mut generalized_facts = Vec::new();
    for name in &generalized_names {
        generalized_facts.push(facts.iter().rev().find(|fact| fact.name == *name).cloned().filter(|fact| fact.raw_ty.is_some())?);
    }
    if generalized_facts.windows(2).any(|pair| pair[0].depth >= pair[1].depth) {
        return Some(Err("generalized local facts must be unique and listed in context order".into()));
    }
    Some((|| {
        if fact.depth == 0 || fact.depth > scope.len()
            || scope[fact.depth - 1] != fact.name
            || scope[fact.depth..].iter().any(|name| name == &fact.name)
        {
            return Err(format!("cases equality `{fact_name}` is shadowed or not local"));
        }
        let equality_raw = fact.raw_ty.as_ref()
            .ok_or_else(|| format!("cases equality `{fact_name}` needs an explicit type"))?;
        if scope[fact.depth..].iter().any(|name| raw_contains_free_atom(equality_raw, name)) {
            return Err(format!("cases equality `{fact_name}` is shadowed; use an unshadowed binder"));
        }
        for gfact in &generalized_facts {
            if gfact.depth == 0 || gfact.depth > scope.len() || scope[gfact.depth - 1] != gfact.name
                || scope[gfact.depth..].contains(&gfact.name) || gfact.name == *fact_name || gfact.depth <= fact.depth {
                return Err(format!("generalized fact `{}` is shadowed or not local", gfact.name));
            }
        }
        let (ty_raw, lhs_raw, rhs_raw) = match equality_raw {
            RawTerm::List(items) if items.len() == 4 && matches!(&items[0], RawTerm::Atom(head) if head == "Eq") =>
                (&items[1], &items[2], &items[3]),
            _ => return Err(format!("cases expects an equality fact, got `{fact_name}`")),
        };
        let ty = elab_term(ty_raw, scope)?;
        let lhs = elab_term(lhs_raw, scope)?;
        let target = elab_term(rhs_raw, scope)?;
        let mut seed_items = vec![expected.clone(), equality_raw.clone(), base_raw.clone()];
        seed_items.extend(generalized_facts.iter().filter_map(|fact| fact.raw_ty.clone()));
        let seed = RawTerm::List(seed_items);
        let target_name = fresh_anonymous_name(&seed, scope);
        let target_raw = RawTerm::Atom(target_name.clone());
        let (mut motive_raw, _) = replace_rewrite_raw(expected, rhs_raw, &target_raw, scope)?;
        let proof_name = {
            scope.push(target_name.clone());
            let name = fresh_anonymous_name(&seed, scope);
            scope.pop();
            name
        };
        motive_raw = substitute_raw_name(&motive_raw, fact_name, &RawTerm::Atom(proof_name.clone()))?;
        for gfact in generalized_facts.iter().rev() {
            let mut fact_ty = replace_rewrite_raw(gfact.raw_ty.as_ref().unwrap(), rhs_raw, &target_raw, scope)?.0;
            fact_ty = substitute_raw_name(&fact_ty, fact_name, &RawTerm::Atom(proof_name.clone()))?;
            motive_raw = RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(gfact.name.clone()), RawTerm::Atom(":".into()), fact_ty]), motive_raw]);
        }
        let refl_raw = RawTerm::List(vec![
            RawTerm::Atom("refl".into()),
            ty_raw.clone(),
            lhs_raw.clone(),
        ]);
        let mut base_goal = substitute_raw_name(expected, fact_name, &refl_raw)?;
        base_goal = replace_rewrite_raw(&base_goal, rhs_raw, lhs_raw, scope)?.0;
        for gfact in generalized_facts.iter().rev() {
            let mut fact_ty = substitute_raw_name(gfact.raw_ty.as_ref().unwrap(), fact_name, &refl_raw)?;
            fact_ty = replace_rewrite_raw(&fact_ty, rhs_raw, lhs_raw, scope)?.0;
            base_goal = RawTerm::List(vec![RawTerm::Atom("pi".into()),
                RawTerm::List(vec![RawTerm::Atom(gfact.name.clone()), RawTerm::Atom(":".into()), fact_ty]), base_goal]);
        }

        scope.push(target_name.clone());
        scope.push(proof_name.clone());
        let motive_body = elab_term(&motive_raw, scope);
        scope.pop();
        scope.pop();
        let motive_body = motive_body?;
        let equality_domain = Term::Eq(
            Box::new(shift(&ty, 0, 1)?),
            Box::new(shift(&lhs, 0, 1)?),
            Box::new(Term::Bound(0)),
        );
        let motive = Term::Lam(
            target_name,
            Box::new(ty),
            Box::new(Term::Lam(proof_name, Box::new(equality_domain), Box::new(motive_body))),
        );
        let base = elab_proof(base_raw, &base_goal, scope, facts)?;
        let delta = scope.len() - fact.depth;
        let proof = Term::Bound(delta);
        let mut result = Term::EqRec(
            Box::new(elab_term(ty_raw, scope)?),
            Box::new(lhs),
            Box::new(motive),
            Box::new(base),
            Box::new(target),
            Box::new(proof),
        );
        for gfact in generalized_facts {
            result = Term::App(Box::new(result), Box::new(Term::Bound(scope.len() - gfact.depth)));
        }
        Ok(result)
    })())
}

/// Elaborate a Nat case split from its expected universal type. `SUCCESSOR`
/// proves `P (succ n)`; the generated NatRec step receives and ignores the
/// induction hypothesis, so the ordinary kernel checks the branch result.
fn elab_nat_cases_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let (head, args) = match raw {
        RawTerm::List(items) if !items.is_empty() => match &items[0] {
            RawTerm::Atom(head) => (head.as_str(), &items[1..]),
            _ => return None,
        },
        _ => return None,
    };
    if head != "cases" {
        return None;
    }
    let (binder, motive_body) = match expected {
        RawTerm::List(items)
            if items.len() == 3
                && matches!(&items[0], RawTerm::Atom(h) if h == "pi" || h == "Prop.Forall") =>
        {
            (&items[1], &items[2])
        }
        _ => return None,
    };
    if !matches!(binder, RawTerm::List(xs) if xs.len() >= 3 && matches!(&xs[2], RawTerm::Atom(name) if name == "Nat")) {
        return None;
    }
    Some((|| {
        if args.len() != 2 {
            return Err("usage: (cases ZERO_CASE SUCCESSOR_CASE)".to_string());
        }
        let motive_raw = motive_body.clone();
        let (name, domain, value) = elab_binder(binder, scope, false)?;
        if value.is_some() {
            scope.pop();
            return Err("cases goal binder takes no value".to_string());
        }
        let motive_body = elab_term(motive_body, scope);
        scope.pop();
        let motive_body = motive_body?;
        let motive = Term::Lam(
            name.clone(),
            Box::new(domain.clone()),
            Box::new(motive_body),
        );
        let zero_goal = substitute_raw_name(&motive_raw, &name, &RawTerm::Atom("zero".into()))?;
        let successor_var = RawTerm::Atom(name.clone());
        let successor_term = RawTerm::List(vec![RawTerm::Atom("succ".into()), successor_var]);
        let successor_result = substitute_raw_name(&motive_raw, &name, &successor_term)?;
        let domain_raw = match binder {
            RawTerm::List(xs) if xs.len() >= 3 => xs[2].clone(),
            _ => return Err("cases binder must look like `(NAME : Nat)`".into()),
        };
        let successor_goal = RawTerm::List(vec![
            RawTerm::Atom("pi".into()),
            RawTerm::List(vec![
                RawTerm::Atom(name.clone()),
                RawTerm::Atom(":".into()),
                domain_raw,
            ]),
            successor_result,
        ]);
        let zero_case = shift(&elab_proof(&args[0], &zero_goal, scope, facts)?, 0, 1)?;
        let successor_case = elab_proof(&args[1], &successor_goal, scope, facts)?;
        let motive = shift(&motive, 0, 1)?;
        let lifted_motive = shift(&motive, 0, 1)?;
        let ih_type = Term::App(Box::new(lifted_motive), Box::new(Term::Bound(0)));
        let lifted_successor_case = shift(&successor_case, 0, 3)?;
        let successor_body = Term::App(Box::new(lifted_successor_case), Box::new(Term::Bound(1)));
        let step = Term::Lam(
            "_case".to_string(),
            Box::new(Term::NatTy),
            Box::new(Term::Lam(
                "_ignored_ih".to_string(),
                Box::new(ih_type),
                Box::new(successor_body),
            )),
        );
        let cases = Term::NatRec(
            Box::new(motive),
            Box::new(zero_case),
            Box::new(step),
            Box::new(Term::Bound(0)),
        );
        Ok(Term::Lam(name, Box::new(domain), Box::new(cases)))
    })())
}

fn elab_intro_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let (requested_name, body) = match raw {
        RawTerm::List(items)
            if (items.len() == 2 || items.len() == 3)
                && matches!(&items[0], RawTerm::Atom(head) if head == "intro") =>
        {
            if items.len() == 3 {
                let name = match &items[1] {
                    RawTerm::Atom(name) => name.clone(),
                    _ => return Some(Err("intro binder name must be an identifier".to_string())),
                };
                (Some(name), &items[2])
            } else {
                (None, &items[1])
            }
        }
        RawTerm::List(items)
            if !items.is_empty() && matches!(&items[0], RawTerm::Atom(head) if head == "intro") =>
        {
            return Some(Err("usage: (intro [NAME] BODY)".to_string()));
        }
        _ => return None,
    };
    Some((|| {
        let (binder, body_type) = match expected {
            RawTerm::List(items)
                if items.len() == 3
                    && matches!(&items[0], RawTerm::Atom(head) if head == "pi" || head == "Prop.Forall") =>
            {
                (&items[1], &items[2])
            }
            _ => return Err("intro expects a universal Pi goal".to_string()),
        };
        let mut binder = binder.clone();
        let mut body_type = body_type.clone();
        if let Some(requested_name) = requested_name {
            let parts = match &mut binder {
                RawTerm::List(parts) if parts.len() >= 3 => parts,
                _ => return Err("intro expected a named Pi binder".to_string()),
            };
            if let RawTerm::Atom(original_name) = &parts[0] {
                if original_name != "_" && original_name != &requested_name {
                    body_type = substitute_raw_name(&body_type, original_name, &RawTerm::Atom(requested_name.clone()))?;
                }
            }
            parts[0] = RawTerm::Atom(requested_name);
        }
        let (name, domain, value) = elab_binder(&binder, scope, false)?;
        if value.is_some() {
            scope.pop();
            return Err("intro goal binder takes no value".to_string());
        }
        let fact_depth = facts.len();
        facts.push(LocalFact {
            name: name.clone(),
            ty: shift(&domain, 0, 1)?,
            depth: scope.len(),
            raw_ty: match &binder {
                RawTerm::List(items) if items.len() >= 3 => Some(items[2].clone()),
                _ => None,
            },
            environment: None,
            value: None,
        });
        let body_term = elab_proof(body, &body_type, scope, facts);
        facts.truncate(fact_depth);
        scope.pop();
        Ok(Term::Lam(name, Box::new(domain), Box::new(body_term?)))
    })())
}

/// Elaborate symmetry using the kernel's existing identity eliminator. The
/// generated EqRec motive is checked by the ordinary kernel, including all
/// de Bruijn shifts under its two binders.
fn elab_symm_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let body = match raw {
        RawTerm::List(items)
            if items.len() == 2 && matches!(&items[0], RawTerm::Atom(head) if head == "symm") =>
        {
            &items[1]
        }
        RawTerm::List(items)
            if !items.is_empty() && matches!(&items[0], RawTerm::Atom(head) if head == "symm") =>
        {
            return Some(Err("usage: (symm PROOF)".to_string()));
        }
        _ => return None,
    };
    Some((|| {
        let items = match expected {
            RawTerm::List(items)
                if items.len() == 4 && matches!(&items[0], RawTerm::Atom(head) if head == "Eq") =>
            {
                items
            }
            _ => return Err("symm proof expects an equality goal `(Eq A lhs rhs)`".to_string()),
        };
        let ty = elab_term(&items[1], scope)?;
        let lhs = elab_term(&items[2], scope)?;
        let rhs = elab_term(&items[3], scope)?;
        let proof_type = RawTerm::List(vec![
            RawTerm::Atom("Eq".into()),
            items[1].clone(),
            items[3].clone(),
            items[2].clone(),
        ]);
        let proof = elab_proof(body, &proof_type, scope, facts)?;
        let shifted_ty_1 = shift(&ty, 0, 1)?;
        let shifted_ty_2 = shift(&ty, 0, 2)?;
        let shifted_rhs_1 = shift(&rhs, 0, 1)?;
        let shifted_rhs_2 = shift(&rhs, 0, 2)?;
        let inner_domain = Term::Eq(
            Box::new(shifted_ty_1),
            Box::new(shifted_rhs_1),
            Box::new(Term::Bound(0)),
        );
        let motive_result = Term::Eq(
            Box::new(shifted_ty_2),
            Box::new(Term::Bound(1)),
            Box::new(shifted_rhs_2),
        );
        let motive = Term::Lam(
            "_symm_target".into(),
            Box::new(shift(&ty, 0, 1)?),
            Box::new(Term::Lam(
                "_symm_eq".into(),
                Box::new(inner_domain),
                Box::new(motive_result),
            )),
        );
        Ok(Term::EqRec(
            Box::new(ty.clone()),
            Box::new(rhs.clone()),
            Box::new(motive),
            Box::new(Term::Refl(Box::new(ty), Box::new(rhs))),
            Box::new(lhs),
            Box::new(proof),
        ))
    })())
}

/// Elaborate transitivity from an explicit midpoint using identity elimination.
fn elab_trans_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(items)
            if !items.is_empty() && matches!(&items[0], RawTerm::Atom(head) if head == "trans") =>
        {
            &items[1..]
        }
        _ => return None,
    };
    Some((|| {
        if args.len() != 3 {
            return Err("usage: (trans MIDPOINT LEFT_PROOF RIGHT_PROOF)".to_string());
        }
        let goal = match expected {
            RawTerm::List(items)
                if items.len() == 4 && matches!(&items[0], RawTerm::Atom(head) if head == "Eq") =>
            {
                items
            }
            _ => return Err("trans proof expects an equality goal `(Eq A lhs rhs)`".to_string()),
        };
        let ty = elab_term(&goal[1], scope)?;
        let lhs = elab_term(&goal[2], scope)?;
        let rhs = elab_term(&goal[3], scope)?;
        let midpoint = elab_term(&args[0], scope)?;
        let left_type = RawTerm::List(vec![
            RawTerm::Atom("Eq".into()),
            goal[1].clone(),
            goal[2].clone(),
            args[0].clone(),
        ]);
        let right_type = RawTerm::List(vec![
            RawTerm::Atom("Eq".into()),
            goal[1].clone(),
            args[0].clone(),
            goal[3].clone(),
        ]);
        let left = elab_proof(&args[1], &left_type, scope, facts)?;
        let right = elab_proof(&args[2], &right_type, scope, facts)?;

        let a1 = shift(&ty, 0, 1)?;
        let a2 = shift(&ty, 0, 2)?;
        let a3 = shift(&ty, 0, 3)?;
        let lhs1 = shift(&lhs, 0, 1)?;
        let lhs3 = shift(&lhs, 0, 3)?;
        let rhs2 = shift(&rhs, 0, 2)?;
        let rhs3 = shift(&rhs, 0, 3)?;
        let eq_binder_domain = Term::Eq(Box::new(a1), Box::new(lhs1), Box::new(Term::Bound(0)));
        let third_domain = Term::Eq(Box::new(a2), Box::new(Term::Bound(1)), Box::new(rhs2));
        let result = Term::Eq(Box::new(a3), Box::new(lhs3), Box::new(rhs3));
        let trans_motive = Term::Lam(
            "_trans_target".into(),
            Box::new(shift(&ty, 0, 1)?),
            Box::new(Term::Lam(
                "_trans_left".into(),
                Box::new(eq_binder_domain),
                Box::new(Term::Pi(
                    "_trans_right".into(),
                    Box::new(third_domain),
                    Box::new(result),
                )),
            )),
        );
        let base_domain = Term::Eq(
            Box::new(ty.clone()),
            Box::new(lhs.clone()),
            Box::new(rhs.clone()),
        );
        let base = Term::Lam(
            "_trans_base".into(),
            Box::new(base_domain),
            Box::new(Term::Bound(0)),
        );
        let transported = Term::EqRec(
            Box::new(ty),
            Box::new(lhs),
            Box::new(trans_motive),
            Box::new(base),
            Box::new(midpoint),
            Box::new(left),
        );
        Ok(Term::App(Box::new(transported), Box::new(right)))
    })())
}

/// Lower equality chains or `(calc (via TRANS) (step MID PROOF)... (done PROOF))`
/// relational chains to terms checked by the ordinary kernel.
fn elab_calc_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(items)
            if !items.is_empty() && matches!(&items[0], RawTerm::Atom(h) if h == "calc") =>
        {
            items
        }
        _ => return None,
    };
    Some((|| {
        let (via, first_step) = if items.get(1).is_some_and(|item| matches!(item, RawTerm::List(xs) if xs.len() == 2 && matches!(&xs[0], RawTerm::Atom(h) if h == "via"))) {
            let RawTerm::List(via_items) = &items[1] else { unreachable!() };
            (Some(via_items[1].clone()), 2)
        } else { (None, 1) };
        let relation_parts = if via.is_some() {
            match expected {
                RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "app") => {
                    match &xs[1] {
                        RawTerm::List(inner) if inner.len() == 3 && matches!(&inner[0], RawTerm::Atom(h) if h == "app") => Some((inner[1].clone(), inner[2].clone(), xs[2].clone())),
                        _ => None,
                    }
                }
                RawTerm::List(xs) if xs.len() == 3 => Some((xs[0].clone(), xs[1].clone(), xs[2].clone())),
                _ => None,
            }
        } else { None };
        if via.is_some() && relation_parts.is_none() {
            return Err("relational calc expects a binary relation goal `(REL lhs rhs)`".into());
        }
        if via.is_none() && !matches!(expected, RawTerm::List(xs) if xs.len() == 4 && matches!(&xs[0], RawTerm::Atom(h) if h == "Eq")) {
            return Err("calc proof expects an equality goal `(Eq A lhs rhs)`".into());
        }
        if items.len() < first_step + 2 {
            return Err("usage: (calc (step MIDPOINT PROOF)... (done PROOF))".into());
        }
        let done = match items.last().unwrap() {
            RawTerm::List(xs)
                if xs.len() == 2 && matches!(&xs[0], RawTerm::Atom(h) if h == "done") =>
            {
                xs[1].clone()
            }
            _ => return Err("calc must end with `(done PROOF)`".into()),
        };
        fn build_relation(steps: &[RawTerm], done: &RawTerm, trans: &RawTerm, from: &RawTerm, to: &RawTerm) -> Result<RawTerm, String> {
            let xs = match &steps[0] {
                RawTerm::List(xs)
                    if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "step") =>
                {
                    xs
                }
                _ => return Err("calc steps use `(step MIDPOINT PROOF)`".into()),
            };
            let mid = xs[1].clone();
            let tail = if steps.len() == 1 { done.clone() } else { build_relation(&steps[1..], done, trans, &mid, to)? };
            let app = |f: RawTerm, x: RawTerm| RawTerm::List(vec![RawTerm::Atom("app".into()), f, x]);
            let composed = app(app(app(app(app(trans.clone(), from.clone()), mid.clone()), to.clone()), xs[2].clone()), tail);
            Ok(composed)
        }
        let steps = &items[first_step..items.len() - 1];
        if steps.is_empty() { return Err("calc requires at least one `(step MIDPOINT PROOF)`".into()); }
        if let Some(trans) = via {
            let (_, lhs, rhs) = relation_parts.unwrap();
            let chain = build_relation(steps, &done, &trans, &lhs, &rhs)?;
            elab_proof(&chain, expected, scope, facts)
        } else {
            fn build(steps: &[RawTerm], done: &RawTerm) -> Result<RawTerm, String> {
                let xs = match &steps[0] {
                    RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "step") => xs,
                    _ => return Err("calc steps use `(step MIDPOINT PROOF)`".into()),
                };
                let tail = if steps.len() == 1 { done.clone() } else { build(&steps[1..], done)? };
                Ok(RawTerm::List(vec![RawTerm::Atom("trans".into()), xs[1].clone(), xs[2].clone(), tail]))
            }
            elab_proof(&build(steps, &done)?, expected, scope, facts)
        }
    })())
}

/// Introduce a checked local fact, with an optional kernel-synthesized type.
fn elab_have_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(xs)
            if !xs.is_empty() && matches!(&xs[0], RawTerm::Atom(h) if h == "have") =>
        {
            &xs[1..]
        }
        _ => return None,
    };
    Some((|| {
        let (name, ty, raw_ty, proof, body_raw) = match (args.len(), &args[0]) {
            (3, RawTerm::List(xs)) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(_))
                && matches!(&xs[1], RawTerm::Atom(op) if op == ":") => {
                let RawTerm::Atom(name) = &xs[0] else { unreachable!() };
                if scope.iter().any(|existing| existing == name) { return Err("have binder may not shadow an existing name".into()); }
                let ty = elab_term(&xs[2], scope)?;
                let proof = elab_proof(&args[1], &xs[2], scope, facts)?;
                (name.clone(), ty, Some(xs[2].clone()), proof, &args[2])
            }
            (2, RawTerm::List(xs)) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(_))
                && matches!(&xs[1], RawTerm::Atom(op) if op == ":=") => {
                let RawTerm::Atom(name) = &xs[0] else { unreachable!() };
                if scope.iter().any(|existing| existing == name) { return Err("have binder may not shadow an existing name".into()); }
                let proof = elab_term(&xs[2], scope)?;
                let env = facts.iter().rev().find_map(|fact| fact.environment.as_ref())
                    .map(|env| env.borrow().clone()).unwrap_or_default();
                let ctx = proof_search_context(scope, facts);
                let mut fuel = 100_000;
                let ty = infer(&env, &ctx, &proof, &mut fuel)?;
                (name.clone(), ty, None, proof, &args[1])
            }
            _ => return Err("usage: (have (NAME : TYPE) PROOF BODY) or (have (NAME := TERM) BODY)".into()),
        };
        let result = (|| {
            scope.push(name.clone());
            let fact_depth = facts.len();
            let fact_ty = shift(&ty, 0, 1)?;
            facts.push(LocalFact {
                name: name.clone(),
                ty: fact_ty,
                depth: scope.len(),
                raw_ty,
                environment: None,
                value: Some(proof.clone()),
            });
            let body_result = elab_proof(body_raw, expected, scope, facts);
            facts.truncate(fact_depth);
            scope.pop();
            let body = body_result?;
            Ok(Term::Let(
                name,
                Box::new(ty),
                Box::new(proof),
                Box::new(body),
            ))
        })();
        result
    })())
}

/// Apply explicit arguments to a local function fact and bind the checked
/// result under a fresh name for the continuation.
fn elab_specialize_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(items) if !items.is_empty() && matches!(&items[0], RawTerm::Atom(h) if h == "specialize") => items,
        _ => return None,
    };
    Some((|| {
        if items.len() < 4 || !matches!(&items[1], RawTerm::Atom(_)) {
            return Err("usage: (specialize LOCAL_FUNCTION ARGUMENT... BODY)".into());
        }
        let RawTerm::Atom(name) = &items[1] else { unreachable!() };
        let visible = facts.iter().rev().any(|fact| fact.name == *name && fact.depth > 0
            && fact.depth <= scope.len() && scope[fact.depth - 1] == fact.name
            && !scope[fact.depth..].iter().any(|active| active == &fact.name));
        if !visible { return Err(format!("specialize target `{name}` is not a visible local fact")); }
        let fresh = fresh_anonymous_name(raw, scope);
        let application = RawTerm::List(std::iter::once(RawTerm::Atom("app".into()))
            .chain(std::iter::once(RawTerm::Atom(name.clone())))
            .chain(items[2..items.len() - 1].iter().cloned()).collect());
        let binder = RawTerm::List(vec![RawTerm::Atom(fresh.clone()), RawTerm::Atom(":=".into()), application]);
        let body = substitute_raw_name(items.last().unwrap(), name, &RawTerm::Atom(fresh))?;
        let expanded = RawTerm::List(vec![RawTerm::Atom("have".into()), binder, body]);
        elab_have_proof(&expanded, expected, scope, facts)
            .ok_or_else(|| "internal specialize expansion error".to_string())?
    })())
}

/// Destructure an explicitly typed dependent pair through its existing projections.
/// `(obtain (W : A) (H : B) PAIR BODY)` checks PAIR at `Sigma (W : A) B`.
fn elab_obtain_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(xs)
            if !xs.is_empty() && matches!(&xs[0], RawTerm::Atom(h) if h == "obtain") =>
        {
            &xs[1..]
        }
        _ => return None,
    };
    Some((|| {
        if args.len() < 4 {
            return Err("usage: (obtain (WITNESS : TYPE) (EVIDENCE : BODY) PAIR BODY)".into());
        }
        if args.len() > 4 {
            let binders = &args[..args.len() - 2];
            let mut nested_type = match binders.last().unwrap() {
                RawTerm::List(parts) if parts.len() == 3 && matches!(&parts[1], RawTerm::Atom(colon) if colon == ":") => parts[2].clone(),
                _ => return Err("obtain evidence binder must be `(NAME : BODY)`".into()),
            };
            for binder in binders[1..binders.len() - 1].iter().rev() {
                nested_type = RawTerm::List(vec![RawTerm::Atom("Sigma".into()), binder.clone(), nested_type]);
            }
            let seed = RawTerm::List(vec![raw.clone(), expected.clone()]);
            let rest_name = fresh_anonymous_name(&seed, scope);
            let rest_binder = RawTerm::List(vec![RawTerm::Atom(rest_name.clone()), RawTerm::Atom(":".into()), nested_type]);
            let inner = RawTerm::List(std::iter::once(RawTerm::Atom("obtain".into()))
                .chain(args[1..args.len() - 2].iter().cloned())
                .chain([RawTerm::Atom(rest_name), args.last().unwrap().clone()]).collect());
            let expanded = RawTerm::List(vec![RawTerm::Atom("obtain".into()), args[0].clone(), rest_binder,
                args[args.len() - 2].clone(), inner]);
            return elab_obtain_proof(&expanded, expected, scope, facts)
                .ok_or_else(|| "internal nested obtain expansion error".to_string())?;
        }
        if args.len() != 4 {
            return Err("usage: (obtain (WITNESS : TYPE) (EVIDENCE : BODY) PAIR BODY)".into());
        }
        let (witness_name, witness_ty_raw) = match &args[0] {
            RawTerm::List(xs)
                if xs.len() == 3 && matches!(&xs[1], RawTerm::Atom(c) if c == ":") =>
            {
                (
                    match &xs[0] {
                        RawTerm::Atom(n) => n.clone(),
                        _ => return Err("obtain witness binder needs a name".into()),
                    },
                    xs[2].clone(),
                )
            }
            _ => return Err("obtain witness binder must be `(NAME : TYPE)`".into()),
        };
        let (evidence_name, evidence_ty_raw) = match &args[1] {
            RawTerm::List(xs)
                if xs.len() == 3 && matches!(&xs[1], RawTerm::Atom(c) if c == ":") =>
            {
                (
                    match &xs[0] {
                        RawTerm::Atom(n) => n.clone(),
                        _ => return Err("obtain evidence binder needs a name".into()),
                    },
                    xs[2].clone(),
                )
            }
            _ => return Err("obtain evidence binder must be `(NAME : BODY)`".into()),
        };
        if witness_name == evidence_name
            || scope.contains(&witness_name)
            || scope.contains(&evidence_name)
        {
            return Err("obtain binders must be distinct and must not shadow active names".into());
        }
        if raw_contains_atom(expected, &witness_name) || raw_contains_atom(expected, &evidence_name)
        {
            return Err("obtain binders must not shadow names used by the outer goal".into());
        }
        let sigma_raw = RawTerm::List(vec![
            RawTerm::Atom("Sigma".into()),
            args[0].clone(),
            evidence_ty_raw.clone(),
        ]);
        let sigma_ty = elab_term(&sigma_raw, scope)?;
        let pair = elab_proof(&args[2], &sigma_raw, scope, facts)?;
        let witness_ty = elab_term(&witness_ty_raw, scope)?;
        let pair_name = fresh_anonymous_name(raw, scope);
        scope.push(pair_name.clone());
        scope.push(witness_name.clone());
        let evidence_ty = elab_term(&evidence_ty_raw, scope);
        scope.pop();
        scope.pop();
        let evidence_ty = evidence_ty?;
        scope.push(pair_name.clone());
        scope.push(witness_name.clone());
        scope.push(evidence_name.clone());
        let fact_count = facts.len();
        facts.push(LocalFact {
            name: pair_name.clone(),
            ty: shift(&sigma_ty, 0, 1)?,
            depth: scope.len() - 2,
            raw_ty: Some(sigma_raw.clone()),
            environment: None,
            value: Some(pair.clone()),
        });
        facts.push(LocalFact {
            name: witness_name.clone(),
            ty: shift(&witness_ty, 0, 2)?,
            depth: scope.len() - 1,
            raw_ty: Some(witness_ty_raw.clone()),
            environment: None,
            value: Some(Term::Fst(Box::new(Term::Bound(0)))),
        });
        facts.push(LocalFact {
            name: evidence_name.clone(),
            ty: shift(&evidence_ty, 0, 1)?,
            depth: scope.len(),
            raw_ty: Some(evidence_ty_raw.clone()),
            environment: None,
            value: Some(Term::Snd(Box::new(Term::Bound(1)))),
        });
        let body_result = elab_proof(&args[3], expected, scope, facts);
        facts.truncate(fact_count);
        scope.pop();
        scope.pop();
        scope.pop();
        let body = body_result?;
        let evidence_let = Term::Let(
            evidence_name,
            Box::new(evidence_ty),
            Box::new(Term::Snd(Box::new(Term::Bound(1)))),
            Box::new(body),
        );
        let witness_let = Term::Let(
            witness_name,
            Box::new(shift(&witness_ty, 0, 1)?),
            Box::new(Term::Fst(Box::new(Term::Bound(0)))),
            Box::new(evidence_let),
        );
        Ok(Term::Let(
            pair_name,
            Box::new(sigma_ty),
            Box::new(pair),
            Box::new(witness_let),
        ))
    })())
}

/// Check a proof at a stated goal and return it at the outer, convertible goal.
/// The generated Let makes both checks explicit to the ordinary kernel.
fn elab_change_proof(
    raw: &RawTerm,
    _expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(xs)
            if !xs.is_empty() && matches!(&xs[0], RawTerm::Atom(h) if h == "change") =>
        {
            &xs[1..]
        }
        _ => return None,
    };
    Some((|| {
        if args.len() != 2 {
            return Err("usage: (change GOAL PROOF)".into());
        }
        let goal_ty = elab_term(&args[0], scope)?;
        let proof = elab_proof(&args[1], &args[0], scope, facts)?;
        Ok(Term::Let(
            "_change_goal".into(),
            Box::new(goal_ty),
            Box::new(proof),
            Box::new(Term::Bound(0)),
        ))
    })())
}

fn apply_defeq(env: &Env, ctx: &Ctx, left: &Term, right: &Term, fuel: &mut u64) -> bool {
    defeq(env, ctx, left, right, fuel).unwrap_or(false)
}

/// Recreate the checked proof context for elaborator-side conversion search.
/// Each fact type is stored lifted once at its binder depth; removing that
/// lift recovers the type stored by the kernel immediately before insertion.
fn proof_search_context(scope: &[String], facts: &[LocalFact]) -> Ctx {
    let mut ctx = Ctx::default();
    for (index, name) in scope.iter().enumerate() {
        let depth = index + 1;
        let Some(fact) = facts.iter().rev().find(|fact| fact.depth == depth && fact.name == *name) else {
            return Ctx::default();
        };
        let Ok(ty) = shift(&fact.ty, 0, -1) else { return Ctx::default(); };
        ctx = ctx.extended(ty, fact.value.clone());
    }
    ctx
}

fn auto_apply_from(
    function: Term,
    function_ty: Term,
    target_ty: &Term,
    env: &Env,
    scope: &[String],
    facts: &[LocalFact],
    used_globals: &mut Vec<String>,
    steps: usize,
    budget: &mut usize,
) -> Option<Term> {
    let ctx = proof_search_context(scope, facts);
    let mut conversion_fuel = 100_000;
    if apply_defeq(env, &ctx, &function_ty, target_ty, &mut conversion_fuel) { return Some(function); }
    if steps >= 256 || *budget == 0 { return None; }
    let Term::Pi(_, domain, codomain) = function_ty else { return None; };
    for direct_pass in [true, false] {
      for fact in facts.iter().rev() {
        let (fact_ty, argument) = if fact.depth == 0 {
            if scope.iter().any(|n| n == &fact.name) { continue; }
            (fact.ty.clone(), Term::Const(fact.name.clone()))
        } else {
            if fact.depth > scope.len() || scope[fact.depth - 1] != fact.name
                || scope[fact.depth..].iter().any(|n| n == &fact.name) { continue; }
            let delta = scope.len() - fact.depth;
            let Ok(ty) = shift(&fact.ty, 0, delta as isize) else { continue; };
            (ty, Term::Bound(delta))
        };
        let mut conversion_fuel = 100_000;
        let fact_matches = apply_defeq(env, &ctx, &fact_ty, &domain, &mut conversion_fuel);
        if fact_matches != direct_pass { continue; }
        if *budget == 0 { return None; }
        *budget -= 1;
        let proof = if direct_pass {
            Some(argument)
        } else if matches!(&fact_ty, Term::Pi(_, _, _))
            && !used_globals.iter().any(|n| n == &fact.name) {
            used_globals.push(fact.name.clone());
            let branch_budget = (*budget).min(24);
            let mut remaining = branch_budget;
            let result = infer_apply_arguments(argument.clone(), &fact_ty, &domain, env, scope, facts,
                used_globals, steps + 1, &mut remaining)
                .or_else(|| auto_apply_from(argument, fact_ty, &domain, env, scope, facts, used_globals, steps + 1, &mut remaining));
            *budget -= branch_budget - remaining;
            used_globals.pop();
            result
        } else { None };
        let Some(proof) = proof else { continue; };
        let Ok(next_ty) = subst_top(&proof, &codomain) else { continue; };
        let next_function = Term::App(Box::new(function.clone()), Box::new(proof));
        if let Some(result) = auto_apply_from(
            next_function, next_ty, target_ty, env, scope, facts, used_globals, steps + 1, budget,
        ) { return Some(result); }
      }
    }
    None
}

/// Infer a theorem's leading Pi arguments when its result is a first-order
/// pattern in equality/application structure. The emitted applications remain
/// ordinary terms and are checked by the kernel.
fn infer_apply_arguments(
    function: Term, function_ty: &Term, target_ty: &Term,
    env: &Env, scope: &[String], facts: &[LocalFact], used_globals: &mut Vec<String>,
    initial_steps: usize, budget: &mut usize,
) -> Option<Term> {
    let ctx = proof_search_context(scope, facts);
    fn match_pattern(pattern: &Term, target: &Term, holes: &mut [(String, Option<Term>)],
        env: &Env, ctx: &Ctx, depth: usize) -> bool {
        if let Term::Const(name) = pattern {
            if let Some((_, slot)) = holes.iter_mut().find(|(hole, _)| hole == name) {
                let Ok(delta) = isize::try_from(depth) else { return false; };
                let Ok(value) = shift(target, 0, -delta) else { return false; };
                return match slot { Some(previous) => *previous == value, None => { *slot = Some(value); true } };
            }
        }
        let mut conversion_fuel = 100_000;
        if apply_defeq(env, ctx, pattern, target, &mut conversion_fuel) { return true; }
        let mut traversal_fuel = 0usize;
        let fuel = &mut traversal_fuel;
        let same_depth = |a: &Term, b: &Term, holes: &mut [(String, Option<Term>)], _fuel: &mut usize| match_pattern(a, b, holes, env, ctx, depth);
        match (pattern, target) {
            (Term::App(f, a), Term::App(g, b)) => same_depth(f, g, holes, fuel) && same_depth(a, b, holes, fuel),
            (Term::NatRec(m, z, s, n), Term::NatRec(m2, z2, s2, n2)) => same_depth(m, m2, holes, fuel)
                && same_depth(z, z2, holes, fuel) && same_depth(s, s2, holes, fuel) && same_depth(n, n2, holes, fuel),
            (Term::Eq(a, l, r), Term::Eq(b, m, n)) => same_depth(a, b, holes, fuel) && same_depth(l, m, holes, fuel) && same_depth(r, n, holes, fuel),
            (Term::Refl(a, x), Term::Refl(b, y)) => same_depth(a, b, holes, fuel) && same_depth(x, y, holes, fuel),
            (Term::EqRec(a, l, m, h, x, e), Term::EqRec(a2, l2, m2, h2, x2, e2)) =>
                same_depth(a, a2, holes, fuel) && same_depth(l, l2, holes, fuel)
                && same_depth(m, m2, holes, fuel) && same_depth(h, h2, holes, fuel)
                && same_depth(x, x2, holes, fuel) && same_depth(e, e2, holes, fuel),
            (Term::EmptyRec(m, h), Term::EmptyRec(m2, h2)) => same_depth(m, m2, holes, fuel) && same_depth(h, h2, holes, fuel),
            (Term::UnitRec(m, h, u), Term::UnitRec(m2, h2, u2)) => same_depth(m, m2, holes, fuel)
                && same_depth(h, h2, holes, fuel) && same_depth(u, u2, holes, fuel),
            (Term::Pair(s, a, b), Term::Pair(s2, a2, b2)) => same_depth(s, s2, holes, fuel)
                && same_depth(a, a2, holes, fuel) && same_depth(b, b2, holes, fuel),
            (Term::Succ(a), Term::Succ(b)) => same_depth(a, b, holes, fuel),
            (Term::Fst(a), Term::Fst(b)) | (Term::Snd(a), Term::Snd(b)) => same_depth(a, b, holes, fuel),
            (Term::Sigma(a, b), Term::Sigma(c, d)) => same_depth(a, c, holes, fuel) && match_pattern(b, d, holes, env, ctx, depth + 1),
            (Term::Sum(a, b), Term::Sum(c, d)) => same_depth(a, c, holes, fuel) && same_depth(b, d, holes, fuel),
            (Term::Inl(s, a), Term::Inl(t, b)) | (Term::Inr(s, a), Term::Inr(t, b)) => same_depth(s, t, holes, fuel) && same_depth(a, b, holes, fuel),
            (Term::SumRec(m, l, r, s), Term::SumRec(m2, l2, r2, s2)) => same_depth(m, m2, holes, fuel)
                && same_depth(l, l2, holes, fuel) && same_depth(r, r2, holes, fuel) && same_depth(s, s2, holes, fuel),
            (Term::Pi(_, a, b), Term::Pi(_, c, d)) | (Term::Lam(_, a, b), Term::Lam(_, c, d)) =>
                same_depth(a, c, holes, fuel) && match_pattern(b, d, holes, env, ctx, depth + 1),
            (Term::Let(_, a, v, b), Term::Let(_, c, w, d)) => same_depth(a, c, holes, fuel)
                && same_depth(v, w, holes, fuel) && match_pattern(b, d, holes, env, ctx, depth + 1),
            _ => pattern == target,
        }
    }
    let mut arity = 0;
    let mut probe = function_ty;
    while let Term::Pi(_, _, codomain) = probe { arity += 1; probe = codomain; }
    for inferred_count in (1..=arity).rev() {
        if *budget == 0 { return None; }
        let mut ty = function_ty.clone();
        let mut holes = Vec::new();
        for index in 0..arity {
            let Term::Pi(_, _, codomain) = ty else { break; };
            let marker = if index < inferred_count {
                let name = format!("$mini_apply_hole_{index}");
                holes.push((name.clone(), None));
                name
            } else { format!("$mini_apply_rigid_{index}") };
            ty = subst_top(&Term::Const(marker), &codomain).ok()?;
        }
        if !match_pattern(&ty, target_ty, &mut holes, env, &ctx, 0)
            || holes.iter().any(|(_, v)| v.is_none()) { continue; }
        let mut result = function.clone();
        let mut current_ty = function_ty.clone();
        let mut valid = true;
        for (_, value) in holes {
            let Term::Pi(_, _, codomain) = current_ty.clone() else { valid = false; break; };
            let Some(argument) = value else { valid = false; break; };
            let Ok(next_ty) = subst_top(&argument, &codomain) else { valid = false; break; };
            current_ty = next_ty;
            result = Term::App(Box::new(result), Box::new(argument));
        }
        if !valid { continue; }
        if let Some(applied) = auto_apply_from(result, current_ty, target_ty, env, scope, facts, used_globals, initial_steps + inferred_count, budget) {
            return Some(applied);
        }
    }
    None
}

/// Apply a theorem explicitly, or solve its Pi premises from local facts.
fn elab_apply_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(xs)
            if !xs.is_empty() && matches!(&xs[0], RawTerm::Atom(h) if h == "apply") =>
        {
            &xs[1..]
        }
        _ => return None,
    };
    Some((|| {
        if args.is_empty() {
            return Err("usage: (apply FUNCTION [ARGUMENT...])".into());
        }
        if args.len() == 1 {
            let name = match &args[0] {
                RawTerm::Atom(name) => name,
                _ => return Err("automatic apply currently requires a local theorem name".into()),
            };
            let find_fact = || -> Option<(usize, Term)> {
                facts.iter().rev().find_map(|fact| {
                    if fact.name != *name {
                        return None;
                    }
                    if fact.depth == 0 {
                        if scope.iter().any(|local| local == name) { return None; }
                        return Some((usize::MAX, fact.ty.clone()));
                    }
                    if fact.depth > scope.len()
                        || scope[fact.depth - 1] != fact.name
                        || scope[fact.depth..].iter().any(|n| n == &fact.name) { return None; }
                    let delta = scope.len() - fact.depth;
                    let ty = shift(&fact.ty, 0, delta as isize).ok()?;
                    Some((delta, ty))
                })
            };
            let (function_index, function_ty) = find_fact()
                .filter(|(_, ty)| matches!(ty, Term::Pi(_, _, _)))
                .ok_or_else(|| format!("no local function `{name}` has a Pi type"))?;
            let function = if function_index == usize::MAX { Term::Const(name.clone()) }
                else { Term::Bound(function_index) };
            let target_ty = elab_term(expected, scope)?;
            let env = facts.iter().rev().find_map(|fact| fact.environment.as_ref())
                .map(|env| env.borrow().clone()).unwrap_or_default();
            let mut budget = 4096;
            let mut used_globals = vec![name.clone()];
            return infer_apply_arguments(function.clone(), &function_ty, &target_ty, &env, scope, facts,
                &mut used_globals, 0, &mut budget)
                .or_else(|| auto_apply_from(function, function_ty, &target_ty, &env, scope, facts, &mut used_globals, 0, &mut budget))
                .ok_or_else(|| "automatic apply could not match all premises and the goal".into());
        }
        let mut application = args[0].clone();
        for argument in &args[1..] {
            application = RawTerm::List(vec![
                RawTerm::Atom("app".into()),
                application,
                argument.clone(),
            ]);
        }
        elab_term(&application, scope)
    })())
}

/// Mirror the core replacement on the surface goal used to elaborate BODY.
/// Binder traversal checks resolved terms and skips shadowing names that could
/// capture a free name from the replacement.
fn replace_rewrite_raw(
    raw: &RawTerm,
    from_raw: &RawTerm,
    to_raw: &RawTerm,
    scope: &mut Vec<String>,
) -> Result<(RawTerm, bool), String> {
    if raw == from_raw {
        return Ok((to_raw.clone(), true));
    }
    let RawTerm::List(items) = raw else {
        return Ok((raw.clone(), false));
    };
    let head = match items.first() {
        Some(RawTerm::Atom(h)) => h.as_str(),
        _ => "",
    };
    let binder_form =
        matches!(head, "lam" | "pi" | "Sigma" | "Prop.Forall" | "Prop.Exists") && items.len() == 3;
    if binder_form {
        let binder = match &items[1] {
            RawTerm::List(xs) if xs.len() == 3 => xs,
            _ => return Ok((raw.clone(), false)),
        };
        let name = match &binder[0] {
            RawTerm::Atom(name) => name,
            _ => return Ok((raw.clone(), false)),
        };
        let capture = raw_contains_atom(from_raw, name) || raw_contains_atom(to_raw, name);
        let (new_domain, domain_found) = replace_rewrite_raw(&binder[2], from_raw, to_raw, scope)?;
        let new_binder = RawTerm::List(vec![binder[0].clone(), binder[1].clone(), new_domain]);
        let (name, _, value) = elab_binder(&new_binder, scope, false)?;
        if value.is_some() {
            scope.pop();
            return Ok((raw.clone(), false));
        }
        let result = if capture {
            Ok((items[2].clone(), false))
        } else {
            replace_rewrite_raw(&items[2], from_raw, to_raw, scope)
        };
        scope.pop();
        let (new_body, body_found) = result?;
        let _ = name;
        return Ok((
            RawTerm::List(vec![items[0].clone(), new_binder, new_body]),
            domain_found || body_found,
        ));
    }
    if head == "let" {
        return Ok((raw.clone(), false));
    }
    let mut found = false;
    let mut replaced = Vec::with_capacity(items.len());
    for item in items {
        let (item, hit) = replace_rewrite_raw(item, from_raw, to_raw, scope)?;
        found |= hit;
        replaced.push(item);
    }
    Ok((RawTerm::List(replaced), found))
}

/// Rewrite occurrences in the left endpoint using an explicitly typed step.
/// Rewrite a selected equality endpoint using an explicitly typed equality.
fn elab_rw_chain_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let (items, right_side) = match raw {
        RawTerm::List(items)
            if !items.is_empty()
                && matches!(&items[0], RawTerm::Atom(h) if h == "rw" || h == "rw-rhs") =>
        {
            (items, matches!(&items[0], RawTerm::Atom(h) if h == "rw-rhs"))
        }
        _ => return None,
    };
    Some((|| {
        if items.len() < 3 {
            let direction = if right_side { "rw-rhs" } else { "rw" };
            return Err(format!("usage: ({direction} ((Eq B FROM TO) EQUALITY_PROOF)... BODY)"));
        }
        let mut expanded = items.last().unwrap().clone();
        for step in items[1..items.len() - 1].iter().rev() {
            let (step_ty, proof) = match step {
                RawTerm::List(pair) if pair.len() == 2 => (pair[0].clone(), pair[1].clone()),
                RawTerm::Atom(name) => {
                    let fact = facts.iter().rev().find(|fact| fact.name == *name)
                        .ok_or_else(|| format!("rw equality `{name}` is not a local fact"))?;
                    let raw_ty = fact.raw_ty.as_ref()
                        .ok_or_else(|| format!("rw equality `{name}` needs an explicit type"))?;
                    if fact.depth > scope.len()
                        || scope[fact.depth..].iter().any(|new_name| raw_contains_free_atom(raw_ty, new_name))
                    {
                        return Err(format!("rw equality `{name}` is shadowed; use an explicit typed step"));
                    }
                    (raw_ty.clone(), RawTerm::Atom(name.clone()))
                }
                _ => return Err("rw steps must be an equality name or `((Eq B FROM TO) EQUALITY_PROOF)`".into()),
            };
            if !matches!(&step_ty, RawTerm::List(eq) if eq.len() == 4 && matches!(&eq[0], RawTerm::Atom(h) if h == "Eq")) {
                return Err("rw step needs an equality type `(Eq B FROM TO)`".into());
            }
            expanded = RawTerm::List(vec![
                RawTerm::Atom(if right_side { "rewrite-rhs" } else { "rewrite" }.into()),
                step_ty,
                proof,
                expanded,
            ]);
        }
        elab_proof(&expanded, expected, scope, facts)
    })())
}

/// `(simp H...)` applies named local equalities left-to-right. Bare `(simp)`
/// also uses visible local equalities whose left side occurs in the goal,
/// then tries local assumption search and kernel-checked reflexivity.
fn elab_simp_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(items)
            if !items.is_empty() && matches!(&items[0], RawTerm::Atom(h) if h == "simp") =>
        {
            items
        }
        _ => return None,
    };
    Some((|| {
        let expand = |closing: &str| {
            if items.len() == 1 { RawTerm::Atom(closing.into()) }
            else {
                let mut chain = vec![RawTerm::Atom("rw".into())];
                chain.extend(items[1..].iter().cloned());
                chain.push(RawTerm::Atom(closing.into()));
                RawTerm::List(chain)
            }
        };
        let mut assumption_scope = scope.clone();
        let mut assumption_facts = facts.clone();
        if let Ok(proof) = elab_proof(&expand("assumption"), expected, &mut assumption_scope, &mut assumption_facts) {
            return Ok(proof);
        }
        let mut refl_scope = scope.clone();
        let mut refl_facts = facts.clone();
        if let Ok(proof) = elab_proof(&expand("rfl"), expected, &mut refl_scope, &mut refl_facts) {
            return Ok(proof);
        }
        let mut contradiction_scope = scope.clone();
        let mut contradiction_facts = facts.clone();
        if let Ok(proof) = elab_proof(&expand("contradiction"), expected, &mut contradiction_scope, &mut contradiction_facts) {
            return Ok(proof);
        }
        if let Ok(proof) = elab_proof(&expand("auto"), expected, &mut scope.clone(), &mut facts.clone()) {
            return Ok(proof);
        }
        {
            let mut goal = expected.clone();
            let mut steps = items[1..].to_vec();
            let mut used_names = Vec::new();
            let mut can_extend = true;
            for step in &items[1..] {
                let RawTerm::Atom(name) = step else { can_extend = false; break; };
                let Some(fact) = facts.iter().rev().find(|fact| &fact.name == name) else { can_extend = false; break; };
                let Some(RawTerm::List(eq)) = &fact.raw_ty else { can_extend = false; break; };
                if eq.len() != 4 || !matches!(&eq[0], RawTerm::Atom(h) if h == "Eq") { can_extend = false; break; }
                used_names.push(name.clone());
                if let Some(next) = simp_rewrite_goal(&goal, eq, scope)? { goal = next; }
            }
            if can_extend {
            let mut rewrite_budget = 4096usize;
            for _ in 0..facts.len() {
            let mut changed = false;
            for fact in facts.iter().rev() {
                if rewrite_budget == 0 { break; }
                rewrite_budget -= 1;
                if used_names.contains(&fact.name) { continue; }
                if fact.depth == 0 {
                    if scope.iter().any(|name| name == &fact.name) { continue; }
                } else if fact.depth > scope.len() || scope[fact.depth - 1] != fact.name
                    || scope[fact.depth..].iter().any(|name| name == &fact.name)
                    || fact.raw_ty.as_ref().is_some_and(|ty| scope[fact.depth..].iter().any(|name| raw_contains_free_atom(ty, name))) { continue; }
                let Some(RawTerm::List(eq)) = &fact.raw_ty else { continue; };
                if eq.len() != 4 || !matches!(&eq[0], RawTerm::Atom(h) if h == "Eq") { continue; }
                if let Some(rewritten) = simp_rewrite_goal(&goal, eq, scope)? {
                    goal = rewritten;
                    steps.push(RawTerm::Atom(fact.name.clone()));
                    used_names.push(fact.name.clone());
                    changed = true;
                } else {
                    let reversed = vec![eq[0].clone(), eq[1].clone(), eq[3].clone(), eq[2].clone()];
                    if let Some(rewritten) = simp_rewrite_goal(&goal, &reversed, scope)? {
                        goal = rewritten;
                        steps.push(RawTerm::List(vec![
                            RawTerm::List(reversed),
                            RawTerm::List(vec![RawTerm::Atom("symm".into()), RawTerm::Atom(fact.name.clone())]),
                        ]));
                        used_names.push(fact.name.clone());
                        changed = true;
                    }
                }
            }
            if !changed || rewrite_budget == 0 { break; }
            }
            }
            if !steps.is_empty() {
                let mut chain = vec![RawTerm::Atom("rw".into())];
                chain.extend(steps.clone());
                chain.push(RawTerm::Atom("assumption".into()));
                if let Ok(proof) = elab_proof(&RawTerm::List(chain), expected, &mut scope.clone(), &mut facts.clone()) {
                    return Ok(proof);
                }
                for closing in ["rfl", "contradiction", "auto"] {
                    let mut chain = vec![RawTerm::Atom("rw".into())];
                    chain.extend(steps.clone());
                    chain.push(RawTerm::Atom(closing.into()));
                    if let Ok(proof) = elab_proof(&RawTerm::List(chain), expected, &mut scope.clone(), &mut facts.clone()) {
                        return Ok(proof);
                    }
                }
            }
        }
        match elab_proof(&expand("rfl"), expected, &mut scope.clone(), &mut facts.clone()) {
            ok @ Ok(_) => ok,
            Err(rfl_error) => elab_proof(&expand("contradiction"), expected, &mut scope.clone(), &mut facts.clone())
                .or_else(|_| elab_proof(&expand("auto"), expected, &mut scope.clone(), &mut facts.clone()))
                .or(Err(rfl_error)),
        }
    })())
}

fn simp_rewrite_goal(goal: &RawTerm, equality: &[RawTerm], scope: &[String]) -> Result<Option<RawTerm>, String> {
    let equality_goal = matches!(goal, RawTerm::List(xs) if xs.len() == 4 && matches!(&xs[0], RawTerm::Atom(h) if h == "Eq"));
    let mut local_scope = scope.to_vec();
    let (rewritten, found) = if equality_goal {
        let mut parts = match goal { RawTerm::List(xs) => xs.clone(), _ => unreachable!() };
        let (lhs, found) = replace_rewrite_raw(&parts[2], &equality[2], &equality[3], &mut local_scope)?;
        if found { parts[2] = lhs; }
        (RawTerm::List(parts), found)
    } else {
        replace_rewrite_raw(goal, &equality[2], &equality[3], &mut local_scope)?
    };
    Ok(found.then_some(rewritten))
}

fn elab_rewrite_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let (args, right_side) = match raw {
        RawTerm::List(xs)
            if !xs.is_empty()
                && matches!(&xs[0], RawTerm::Atom(h) if h == "rewrite" || h == "rewrite-rhs") =>
        {
            (
                &xs[1..],
                matches!(&xs[0], RawTerm::Atom(h) if h == "rewrite-rhs"),
            )
        }
        _ => return None,
    };
    Some((|| {
        if args.len() != 3 {
            return Err("usage: (rewrite (Eq B FROM TO) EQUALITY_PROOF BODY)".into());
        }
        let step = match &args[0] {
            RawTerm::List(xs)
                if xs.len() == 4 && matches!(&xs[0], RawTerm::Atom(h) if h == "Eq") =>
            {
                xs
            }
            _ => return Err("rewrite expects an explicit `(Eq B FROM TO)` step".into()),
        };
        let step_ty = elab_term(&step[1], scope)?;
        let from_raw = &step[2];
        let to_raw = &step[3];
        let from = elab_term(from_raw, scope)?;
        let to = elab_term(to_raw, scope)?;
        elab_proof(&args[1], &args[0], scope, facts)?;
        let equality_goal = matches!(expected, RawTerm::List(xs) if xs.len() == 4 && matches!(&xs[0], RawTerm::Atom(h) if h == "Eq"));
        let selected = equality_goal.then_some(if right_side { 3 } else { 2 });
        let source = selected
            .map(|i| match expected {
                RawTerm::List(xs) => xs[i].clone(),
                _ => unreachable!(),
            })
            .unwrap_or_else(|| expected.clone());
        let (rewritten_raw, found) = replace_rewrite_raw(&source, from_raw, to_raw, scope)?;
        if !found {
            return Err("rewrite FROM does not occur in the goal".into());
        }
        let body_goal = if let Some(index) = selected {
            let RawTerm::List(items) = expected else {
                unreachable!()
            };
            let mut goal_items = items.clone();
            goal_items[index] = rewritten_raw;
            RawTerm::List(goal_items)
        } else {
            rewritten_raw
        };
        let body = elab_proof(&args[2], &body_goal, scope, facts)?;
        let symm_raw = RawTerm::List(vec![RawTerm::Atom("symm".into()), args[1].clone()]);
        let symm_goal = RawTerm::List(vec![
            RawTerm::Atom("Eq".into()),
            step[1].clone(),
            to_raw.clone(),
            from_raw.clone(),
        ]);
        let reversed = elab_symm_proof(&symm_raw, &symm_goal, scope, facts)
            .ok_or("internal rewrite symmetry error")??;
        let a1 = shift(&step_ty, 0, 1)?;
        let seed = RawTerm::List(vec![expected.clone(), from_raw.clone(), to_raw.clone()]);
        let target_name = fresh_anonymous_name(&seed, scope);
        let target_raw = RawTerm::Atom(target_name.clone());
        let motive_source = selected
            .map(|i| match expected {
                RawTerm::List(xs) => xs[i].clone(),
                _ => unreachable!(),
            })
            .unwrap_or_else(|| expected.clone());
        let (motive_part, motive_found) = {
            scope.push(target_name.clone());
            let proof_name = fresh_anonymous_name(&seed, scope);
            scope.push(proof_name);
            let result = replace_rewrite_raw(&motive_source, from_raw, &target_raw, scope);
            scope.pop();
            scope.pop();
            result?
        };
        if !motive_found {
            return Err("rewrite FROM does not occur in the goal".into());
        }
        let motive_raw = if let Some(index) = selected {
            let RawTerm::List(items) = expected else {
                unreachable!()
            };
            let mut goal_items = items.clone();
            goal_items[index] = motive_part;
            RawTerm::List(goal_items)
        } else {
            motive_part
        };
        let motive_type = {
            scope.push(target_name.clone());
            let proof_name = fresh_anonymous_name(&seed, scope);
            scope.push(proof_name);
            let result = elab_term(&motive_raw, scope);
            scope.pop();
            scope.pop();
            result?
        };
        let motive = Term::Lam(
            target_name,
            Box::new(a1),
            Box::new(Term::Lam(
                "_rewrite_eq".into(),
                Box::new(Term::Eq(
                    Box::new(shift(&step_ty, 0, 1)?),
                    Box::new(shift(&to, 0, 1)?),
                    Box::new(Term::Bound(0)),
                )),
                Box::new(motive_type),
            )),
        );
        Ok(Term::EqRec(
            Box::new(step_ty),
            Box::new(to),
            Box::new(motive),
            Box::new(body),
            Box::new(from),
            Box::new(reversed),
        ))
    })())
}

/// Rewrite a visible local proposition and shadow it with the transported
/// proof, encoded as an ordinary checked `Let`.
fn elab_rw_in_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(items) if !items.is_empty() && matches!(&items[0], RawTerm::Atom(h) if h == "rw-in") => items,
        _ => return None,
    };
    Some((|| {
        if items.len() != 4 || !matches!(&items[1], RawTerm::Atom(_)) || !matches!(&items[2], RawTerm::Atom(_)) {
            return Err("usage: (rw-in LOCAL_FACT EQUALITY_FACT BODY)".into());
        }
        let (RawTerm::Atom(target_name), RawTerm::Atom(eq_name)) = (&items[1], &items[2]) else { unreachable!() };
        if raw_contains_free_atom(expected, target_name) {
            return Err("rw-in cannot rewrite a fact used in the outer goal".into());
        }
        let target = facts.iter().rev().find(|fact| fact.name == *target_name && fact.depth > 0
            && fact.depth <= scope.len() && scope[fact.depth - 1] == fact.name
            && !scope[fact.depth..].iter().any(|name| name == &fact.name)
            && fact.raw_ty.as_ref().is_none_or(|ty| scope[fact.depth..].iter().all(|name| !raw_contains_free_atom(ty, name))))
            .ok_or_else(|| format!("rw-in target `{target_name}` is not a visible local fact"))?;
        let target_ty = target.raw_ty.as_ref().ok_or_else(|| "rw-in target needs a surface type".to_string())?;
        let equality = facts.iter().rev().find(|fact| fact.name == *eq_name
            && (fact.depth == 0 && !scope.iter().any(|name| name == &fact.name)
                || fact.depth > 0 && fact.depth <= scope.len() && scope[fact.depth - 1] == fact.name
                    && !scope[fact.depth..].iter().any(|name| name == &fact.name)
                    && fact.raw_ty.as_ref().is_none_or(|ty| scope[fact.depth..].iter().all(|name| !raw_contains_free_atom(ty, name)))))
            .ok_or_else(|| format!("rw-in equality `{eq_name}` is not visible"))?;
        let eq_ty = equality.raw_ty.as_ref().ok_or_else(|| "rw-in equality needs a surface type".to_string())?;
        let RawTerm::List(eq) = eq_ty else { return Err("rw-in equality must have type `(Eq A FROM TO)`".into()); };
        if eq.len() != 4 || !matches!(&eq[0], RawTerm::Atom(h) if h == "Eq") {
            return Err("rw-in equality must have type `(Eq A FROM TO)`".into());
        }
        let mut rewrite_scope = scope.clone();
        let (new_raw_ty, step_ty, equality_proof) = match replace_rewrite_raw(target_ty, &eq[2], &eq[3], &mut rewrite_scope)? {
            (new_ty, true) => (
                new_ty,
                RawTerm::List(vec![eq[0].clone(), eq[1].clone(), eq[3].clone(), eq[2].clone()]),
                RawTerm::List(vec![RawTerm::Atom("symm".into()), RawTerm::Atom(eq_name.clone())]),
            ),
            (_, false) => {
                let (new_ty, found) = replace_rewrite_raw(target_ty, &eq[3], &eq[2], &mut scope.clone())?;
                if !found { return Err("neither equality endpoint occurs in the local fact type".into()); }
                (new_ty, eq_ty.clone(), RawTerm::Atom(eq_name.clone()))
            }
        };
        if raw_contains_free_atom(&new_raw_ty, target_name) {
            return Err("rw-in would capture the rewritten fact name".into());
        }
        let rewrite = RawTerm::List(vec![RawTerm::Atom("rewrite".into()), step_ty, equality_proof, RawTerm::Atom(target_name.clone())]);
        let proof = elab_proof(&rewrite, &new_raw_ty, &mut scope.clone(), &mut facts.clone())?;
        let new_ty = elab_term(&new_raw_ty, scope)?;
        let mut body_scope = scope.clone();
        body_scope.push(target_name.clone());
        let mut body_facts = facts.clone();
        body_facts.push(LocalFact {
            name: target_name.clone(),
            ty: shift(&new_ty, 0, 1)?,
            depth: body_scope.len(),
            raw_ty: Some(new_raw_ty),
            environment: None,
            value: Some(proof.clone()),
        });
        let body = elab_proof(&items[3], expected, &mut body_scope, &mut body_facts)?;
        Ok(Term::Let(target_name.clone(), Box::new(new_ty), Box::new(proof), Box::new(body)))
    })())
}

/// Repeatedly transport a local fact through applicable visible equalities,
/// lowering each selected rewrite to the checked `rw-in`/`Let` expansion.
fn elab_simp_in_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let items = match raw {
        RawTerm::List(items) if !items.is_empty() && matches!(&items[0], RawTerm::Atom(h) if h == "simp-in") => items,
        _ => return None,
    };
    Some((|| {
        if items.len() != 3 || !matches!(&items[1], RawTerm::Atom(_)) {
            return Err("usage: (simp-in LOCAL_FACT BODY)".into());
        }
        let RawTerm::Atom(target_name) = &items[1] else { unreachable!() };
        let target = facts.iter().rev().find(|fact| fact.name == *target_name && fact.depth > 0
            && fact.depth <= scope.len() && scope[fact.depth - 1] == fact.name
            && !scope[fact.depth..].iter().any(|name| name == &fact.name)
            && fact.raw_ty.as_ref().is_some_and(|ty| scope[fact.depth..].iter().all(|name| !raw_contains_free_atom(ty, name))))
            .ok_or_else(|| format!("simp-in target `{target_name}` is not a visible typed local fact"))?;
        let mut goal = target.raw_ty.as_ref().unwrap().clone();
        let mut steps = Vec::new();
        let mut used_names = Vec::new();
        let mut budget = 4096usize;
        for _ in 0..facts.len() {
            let mut changed = false;
            for fact in facts.iter().rev() {
                if budget == 0 { break; }
                budget -= 1;
                if fact.name == *target_name || used_names.contains(&fact.name) { continue; }
                if fact.depth == 0 {
                    if scope.iter().any(|name| name == &fact.name) { continue; }
                } else if fact.depth > scope.len() || scope[fact.depth - 1] != fact.name
                    || scope[fact.depth..].iter().any(|name| name == &fact.name)
                    || fact.raw_ty.as_ref().is_some_and(|ty| scope[fact.depth..].iter().any(|name| raw_contains_free_atom(ty, name))) { continue; }
                let Some(RawTerm::List(eq)) = &fact.raw_ty else { continue; };
                if eq.len() != 4 || !matches!(&eq[0], RawTerm::Atom(head) if head == "Eq") { continue; }
                let (forward, found) = replace_rewrite_raw(&goal, &eq[2], &eq[3], &mut scope.clone())?;
                let rewritten = if found { Some(forward) } else {
                    let (backward, found) = replace_rewrite_raw(&goal, &eq[3], &eq[2], &mut scope.clone())?;
                    found.then_some(backward)
                };
                if let Some(rewritten) = rewritten {
                    goal = rewritten;
                    steps.push(fact.name.clone());
                    used_names.push(fact.name.clone());
                    changed = true;
                }
            }
            if !changed || budget == 0 { break; }
        }
        let mut expanded = items[2].clone();
        for equality in steps.iter().rev() {
            expanded = RawTerm::List(vec![RawTerm::Atom("rw-in".into()), RawTerm::Atom(target_name.clone()), RawTerm::Atom(equality.clone()), expanded]);
        }
        elab_proof(&expanded, expected, &mut scope.clone(), &mut facts.clone())
    })())
}

/// Rewrite every safely visible local fact with the other local equalities,
/// then simplify the goal using the updated context. Each hypothesis rewrite
/// is expanded through `simp-in`/`rw-in` and checked by the ordinary kernel.
fn elab_simp_all_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    if !matches!(raw, RawTerm::List(xs) if xs.len() == 1 && matches!(&xs[0], RawTerm::Atom(h) if h == "simp_all")) {
        return None;
    }
    Some((|| {
        let mut expanded = RawTerm::List(vec![RawTerm::Atom("simp".into())]);
        let mut count = 0usize;
        for fact in facts.iter() {
            if count >= 128 { break; }
            if fact.depth == 0 || fact.depth > scope.len()
                || scope[fact.depth - 1] != fact.name
                || scope[fact.depth..].iter().any(|name| name == &fact.name)
                || raw_contains_free_atom(expected, &fact.name)
                || fact.raw_ty.as_ref().is_none_or(|ty| matches!(ty,
                    RawTerm::List(xs) if xs.len() == 4 && matches!(&xs[0], RawTerm::Atom(h) if h == "Eq"))) { continue; }
            expanded = RawTerm::List(vec![RawTerm::Atom("simp-in".into()),
                RawTerm::Atom(fact.name.clone()), expanded]);
            count += 1;
        }
        elab_proof(&expanded, expected, &mut scope.clone(), &mut facts.clone())
    })())
}

/// Elaborate conjunction introduction from the encoded `Sigma` pair.
fn elab_split_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(items)
            if !items.is_empty() && matches!(&items[0], RawTerm::Atom(head) if head == "split") =>
        {
            &items[1..]
        }
        _ => return None,
    };
    Some((|| {
        if args.len() != 2 {
            return Err("usage: (split LEFT_PROOF RIGHT_PROOF)".to_string());
        }
        let parts = match expected {
            RawTerm::List(items)
                if items.len() == 3
                    && matches!(&items[0], RawTerm::Atom(head) if head == "Prop.And") =>
            {
                items
            }
            _ => return Err("split proof expects a `(Prop.And LEFT RIGHT)` goal".to_string()),
        };
        let sigma_ty = elab_term(expected, scope)?;
        let left = elab_proof(&args[0], &parts[1], scope, facts)?;
        let right = elab_proof(&args[1], &parts[2], scope, facts)?;
        Ok(Term::Pair(
            Box::new(sigma_ty),
            Box::new(left),
            Box::new(right),
        ))
    })())
}

/// Construct a dependent pair from the expected Sigma goal without requiring
/// the user to repeat its annotation: `(constructor WITNESS EVIDENCE)`.
fn elab_sigma_constructor_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(items)
            if !items.is_empty()
                && matches!(&items[0], RawTerm::Atom(head) if head == "constructor") =>
        {
            &items[1..]
        }
        _ => return None,
    };
    Some((|| {
        if args.len() != 2 {
            return Err("usage: (constructor WITNESS EVIDENCE)".into());
        }
        if matches!(expected, RawTerm::List(items) if items.len() == 3 && matches!(&items[0], RawTerm::Atom(head) if head == "Prop.And")) {
            let split = RawTerm::List(vec![RawTerm::Atom("split".into()), args[0].clone(), args[1].clone()]);
            return elab_split_proof(&split, expected, scope, facts)
                .ok_or_else(|| "internal conjunction constructor dispatch error".to_string())?;
        }
        let items = match expected {
            RawTerm::List(items)
                if items.len() == 3 && matches!(&items[0], RawTerm::Atom(head) if head == "Sigma") => items,
            _ => return Err("constructor expects a conjunction or Sigma goal".into()),
        };
        let binder = match &items[1] {
            RawTerm::List(binder) if binder.len() == 3 => binder,
            _ => return Err("Sigma goal binder must be `(NAME : TYPE)`".into()),
        };
        let name = match &binder[0] {
            RawTerm::Atom(name) => name,
            _ => return Err("Sigma goal binder needs a name".into()),
        };
        let proof_goal = substitute_raw_name(&items[2], name, &args[0])?;
        let sigma_ty = elab_term(expected, scope)?;
        let witness = elab_term(&args[0], scope)?;
        let proof = elab_proof(&args[1], &proof_goal, scope, facts)?;
        Ok(Term::Pair(Box::new(sigma_ty), Box::new(witness), Box::new(proof)))
    })())
}

/// Elaborate existential introduction into the existing dependent Sigma pair.
fn elab_exists_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let args = match raw {
        RawTerm::List(items)
            if !items.is_empty()
                && matches!(&items[0], RawTerm::Atom(head) if head == "exists") =>
        {
            &items[1..]
        }
        _ => return None,
    };
    Some((|| {
        if args.len() != 2 {
            return Err("usage: (exists WITNESS PROOF)".to_string());
        }
        let body_raw = match expected {
            RawTerm::List(items)
                if items.len() == 3
                    && matches!(&items[0], RawTerm::Atom(head) if head == "Prop.Exists") =>
            {
                let binder = match &items[1] {
                    RawTerm::List(binder) if binder.len() == 3 => binder,
                    _ => return Err("exists goal binder must be `(NAME : TYPE)`".into()),
                };
                let name = match &binder[0] {
                    RawTerm::Atom(name) => name,
                    _ => return Err("exists goal binder needs a name".into()),
                };
                substitute_raw_name(&items[2], name, &args[0])?
            }
            _ => return Err("exists proof expects a `(Prop.Exists (x : A) BODY)` goal".to_string()),
        };
        let sigma_ty = elab_term(expected, scope)?;
        let witness = elab_term(&args[0], scope)?;
        let proof = elab_proof(&args[1], &body_raw, scope, facts)?;
        Ok(Term::Pair(
            Box::new(sigma_ty),
            Box::new(witness),
            Box::new(proof),
        ))
    })())
}

/// Elaborate either disjunction introduction into the existing Sum injections.
fn elab_or_intro_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let (side, proof) = match raw {
        RawTerm::List(items) if items.len() == 2 => match &items[0] {
            RawTerm::Atom(head) if head == "left" => (true, &items[1]),
            RawTerm::Atom(head) if head == "right" => (false, &items[1]),
            _ => return None,
        },
        RawTerm::List(items) if !items.is_empty() => match &items[0] {
            RawTerm::Atom(head) if head == "left" || head == "right" => {
                return Some(Err("usage: (left PROOF) or (right PROOF)".to_string()));
            }
            _ => return None,
        },
        _ => return None,
    };
    Some((|| {
        let parts = match expected {
            RawTerm::List(items)
                if items.len() == 3
                    && matches!(&items[0], RawTerm::Atom(head) if head == "Prop.Or" || head == "Sum") =>
            {
                items
            }
            _ => {
                return Err(
                    "left/right proof expects a `(Prop.Or LEFT RIGHT)` or `(Sum LEFT RIGHT)` goal"
                        .to_string(),
                )
            }
        };
        let sum_ty = elab_term(expected, scope)?;
        let branch_ty = if side { &parts[1] } else { &parts[2] };
        let value = elab_proof(proof, branch_ty, scope, facts)?;
        Ok(if side {
            Term::Inl(Box::new(sum_ty), Box::new(value))
        } else {
            Term::Inr(Box::new(sum_ty), Box::new(value))
        })
    })())
}

/// Elaborate empty elimination from any expected goal via the existing EmptyRec.
fn elab_absurd_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    let proof = match raw {
        RawTerm::List(items)
            if items.len() == 2 && matches!(&items[0], RawTerm::Atom(head) if head == "absurd") =>
        {
            &items[1]
        }
        RawTerm::List(items)
            if !items.is_empty()
                && matches!(&items[0], RawTerm::Atom(head) if head == "absurd") =>
        {
            return Some(Err("usage: (absurd EMPTY_PROOF)".to_string()));
        }
        _ => return None,
    };
    Some((|| {
        let target = elab_term(expected, scope)?;
        let empty_proof = elab_proof(proof, &RawTerm::Atom("Empty".into()), scope, facts)?;
        Ok(Term::EmptyRec(Box::new(target), Box::new(empty_proof)))
    })())
}

fn elab_assumption_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &[String],
    facts: &[LocalFact],
) -> Option<Result<Term, String>> {
    if !matches!(raw, RawTerm::Atom(name) if name == "assumption") {
        return None;
    }
    Some((|| {
        let expected_ty = elab_term(expected, &mut scope.to_vec())?;
        let env = facts.iter().rev().find_map(|fact| fact.environment.as_ref())
            .map(|env| env.borrow().clone()).unwrap_or_default();
        let ctx = proof_search_context(scope, facts);
        for fact in facts.iter().rev() {
            if fact.depth == 0
                || fact.depth > scope.len()
                || scope[fact.depth - 1] != fact.name
                || scope[fact.depth..].iter().any(|name| name == &fact.name)
            {
                continue;
            }
            let shift_by = scope.len() - fact.depth;
            let candidate_ty = shift(&fact.ty, 0, shift_by as isize)?;
            let mut conversion_fuel = 100_000;
            if defeq(&env, &ctx, &candidate_ty, &expected_ty, &mut conversion_fuel).unwrap_or(false) {
                return Ok(Term::Bound(shift_by));
            }
        }
        Err("no local assumption has the expected type".into())
    })())
}

/// Close any goal from a local proof of Empty using the existing eliminator.
fn elab_contradiction_proof(
    raw: &RawTerm, expected: &RawTerm, scope: &[String], facts: &[LocalFact],
) -> Option<Result<Term, String>> {
    if !matches!(raw, RawTerm::Atom(name) if name == "contradiction") { return None; }
    Some((|| {
        let target = elab_term(expected, &mut scope.to_vec())?;
        let env = facts.iter().rev().find_map(|fact| fact.environment.as_ref())
            .map(|env| env.borrow().clone()).unwrap_or_default();
        let ctx = proof_search_context(scope, facts);
        for fact in facts.iter().rev() {
            if fact.depth == 0 || fact.depth > scope.len()
                || scope[fact.depth - 1] != fact.name
                || scope[fact.depth..].iter().any(|name| name == &fact.name) { continue; }
            let shift_by = scope.len() - fact.depth;
            let candidate_ty = shift(&fact.ty, 0, shift_by as isize)?;
            let mut conversion_fuel = 100_000;
            if defeq(&env, &ctx, &candidate_ty, &Term::Empty, &mut conversion_fuel).unwrap_or(false) {
                return Ok(Term::EmptyRec(Box::new(target), Box::new(Term::Bound(shift_by))));
            }
        }
        for fact in facts.iter().rev() {
            let (function_ty, function) = if fact.depth == 0 {
                if scope.iter().any(|name| name == &fact.name) { continue; }
                (fact.ty.clone(), Term::Const(fact.name.clone()))
            } else {
                if fact.depth > scope.len() || scope[fact.depth - 1] != fact.name
                    || scope[fact.depth..].iter().any(|name| name == &fact.name) { continue; }
                let shift_by = scope.len() - fact.depth;
                let Ok(ty) = shift(&fact.ty, 0, shift_by as isize) else { continue; };
                (ty, Term::Bound(shift_by))
            };
            if !matches!(function_ty, Term::Pi(_, _, _)) { continue; }
            let mut used_globals = vec![fact.name.clone()];
            let mut budget = 4096;
            if let Some(proof) = auto_apply_from(
                function, function_ty, &Term::Empty, &env, scope, facts,
                &mut used_globals, 0, &mut budget,
            ) {
                return Ok(Term::EmptyRec(Box::new(target), Box::new(proof)));
            }
        }
        Err("no local contradiction proves Empty".into())
    })())
}

/// Bounded theorem search over visible local facts and earlier declarations.
/// Search only constructs candidates; the enclosing checker validates the
/// returned term against the original goal.
fn elab_auto_proof(
    raw: &RawTerm, expected: &RawTerm, scope: &mut Vec<String>, facts: &mut Vec<LocalFact>,
) -> Option<Result<Term, String>> {
    if !matches!(raw, RawTerm::Atom(name) if name == "auto")
        && !matches!(raw, RawTerm::List(xs) if xs.len() == 1 && matches!(&xs[0], RawTerm::Atom(name) if name == "auto")) {
        return None;
    }
    Some((|| {
        fn conclusion_head(ty: &Term) -> Option<&str> {
            match ty {
                Term::Pi(_, _, body) => conclusion_head(body),
                Term::App(function, _) => conclusion_head(function),
                Term::Const(name) => Some(name),
                Term::Eq(_, _, _) => Some("Eq"),
                _ => None,
            }
        }
        let target = elab_term(expected, scope)?;
        let target_head = conclusion_head(&target).map(str::to_owned);
        let env = facts.iter().rev().find_map(|fact| fact.environment.as_ref())
            .map(|env| env.borrow().clone()).unwrap_or_default();
        let ctx = proof_search_context(scope, facts);
        let try_candidate = |candidate: &RawTerm| -> Option<Term> {
            let mut local_scope = scope.clone();
            let mut local_facts = facts.clone();
            let proof = elab_proof(candidate, expected, &mut local_scope, &mut local_facts).ok()?;
            check(&env, &ctx, &proof, &target, &mut 100_000).ok()?;
            Some(proof)
        };
        if matches!(expected, RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "pi" || h == "Prop.Forall")) {
            let candidate = RawTerm::List(vec![RawTerm::Atom("intro".into()), RawTerm::Atom("auto".into())]);
            if let Some(proof) = try_candidate(&candidate) { return Ok(proof); }
        }
        if matches!(expected, RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "Sum" || h == "Prop.Or")) {
            for branch in ["left", "right"] {
                let candidate = RawTerm::List(vec![RawTerm::Atom(branch.into()), RawTerm::Atom("auto".into())]);
                if let Some(proof) = try_candidate(&candidate) { return Ok(proof); }
            }
        }
        if matches!(expected, RawTerm::List(xs) if xs.len() == 3 && matches!(&xs[0], RawTerm::Atom(h) if h == "Sigma" || h == "Prop.And")) {
            let candidate = RawTerm::List(vec![RawTerm::Atom("constructor".into()), RawTerm::Atom("auto".into()), RawTerm::Atom("auto".into())]);
            if let Some(proof) = try_candidate(&candidate) { return Ok(proof); }
        }
        if matches!(expected, RawTerm::Atom(name) if name == "Unit") {
            if let Some(proof) = try_candidate(&RawTerm::Atom("star".into())) { return Ok(proof); }
        }
        for primitive in ["rfl", "assumption", "contradiction"] {
            if let Some(proof) = try_candidate(&RawTerm::Atom(primitive.into())) { return Ok(proof); }
        }
        for (exact_count, fact) in facts.iter().rev().enumerate() {
            if exact_count >= 4096 { break; }
            let (proof, proof_ty) = if fact.depth == 0 {
                if scope.iter().any(|name| name == &fact.name) { continue; }
                (Term::Const(fact.name.clone()), fact.ty.clone())
            } else {
                if fact.depth > scope.len() || scope[fact.depth - 1] != fact.name
                    || scope[fact.depth..].iter().any(|name| name == &fact.name) { continue; }
                let shift_by = scope.len() - fact.depth;
                let Ok(ty) = shift(&fact.ty, 0, shift_by as isize) else { continue; };
                (Term::Bound(shift_by), ty)
            };
            let mut fuel = 100_000;
            if defeq(&env, &ctx, &proof_ty, &target, &mut fuel).unwrap_or(false) { return Ok(proof); }
        }
        let mut tried = 0usize;
        for fact in facts.iter().rev() {
            if tried >= 64 { break; }
            if target_head.as_deref().zip(conclusion_head(&fact.ty)).is_some_and(|(target, candidate)| target != candidate) { continue; }
            tried += 1;
            let candidate = RawTerm::List(vec![RawTerm::Atom("apply".into()), RawTerm::Atom(fact.name.clone())]);
            if let Some(proof) = try_candidate(&candidate) { return Ok(proof); }
        }
        Err("auto could not find a proof within its bounded search".into())
    })())
}

fn elab_proof(
    raw: &RawTerm,
    expected: &RawTerm,
    scope: &mut Vec<String>,
    facts: &mut Vec<LocalFact>,
) -> Result<Term, String> {
    if let RawTerm::List(xs) = raw {
        if matches!(xs.first(), Some(RawTerm::Atom(head)) if head == "exact") {
            if xs.len() != 2 {
                return Err("usage: (exact TERM)".into());
            }
            return elab_term(&xs[1], scope);
        }
    }
    if let Some(result) = elab_simp_all_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_simp_in_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_rw_in_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_contradiction_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_auto_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_assumption_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_intro_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_sum_fact_cases_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_nat_fact_cases_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_equality_cases_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_sum_cases_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_unit_cases_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_unit_fact_cases_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_empty_cases_proof(raw, expected, scope) {
        return result;
    }
    if let Some(result) = elab_local_induction_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_strong_induction_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_by_cases_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_by_contra_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_induction_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_nat_cases_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_omega_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_norm_num_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_ring_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_rfl_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_symm_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_trans_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_calc_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_specialize_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_have_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_obtain_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_change_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_simp_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_rw_chain_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_apply_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_rewrite_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_split_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_sigma_constructor_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_or_intro_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_exists_proof(raw, expected, scope, facts) {
        return result;
    }
    if let Some(result) = elab_absurd_proof(raw, expected, scope, facts) {
        return result;
    }
    elab_term(raw, scope)
}

/// Elaborate a whole source file, checking each declaration in order.
/// Returns the environment plus one log line per declaration.
///
/// Order matters: each declaration is fully checked before it enters the
/// environment, so later declarations can use earlier ones but never the
/// reverse — the same acyclicity Lean's environment enforces. Each
/// declaration gets fresh fuel, so one declaration's reduction budget can
/// never starve (or subsidize) another's. The first failure aborts with its
/// 1-based declaration number, which is what the CLI prints.
pub fn elaborate_source(src: &str) -> Result<(Env, Vec<String>), String> {
    let decls = parse_file(src)?;
    let environment = Rc::new(RefCell::new(Env::new()));
    let mut log = Vec::new();
    let mut global_facts = Vec::new();
    for (i, d) in decls.iter().enumerate() {
        let tag = i + 1;
        match d {
            RawDecl::Axiom { name, ty } => {
                let raw_ty = ty.clone();
                let ty = elab_term(ty, &mut Vec::new()).map_err(|e| ctx_err(tag, e))?;
                environment.borrow_mut().push_axiom(name.clone(), ty.clone())
                    .map_err(|e| ctx_err(tag, e))?;
                global_facts.push(LocalFact { name: name.clone(), ty, depth: 0, raw_ty: Some(raw_ty), environment: Some(environment.clone()), value: None });
                log.push(format!("{tag}: ok axiom {name}"));
            }
            RawDecl::Def { name, ty, body } => {
                let expected_raw = ty;
                let ty = elab_term(ty, &mut Vec::new()).map_err(|e| ctx_err(tag, e))?;
                let body = elab_proof(body, expected_raw, &mut Vec::new(), &mut global_facts.clone())
                    .map_err(|e| ctx_err(tag, e))?;
                environment.borrow_mut().push_def(name.clone(), ty.clone(), body)
                    .map_err(|e| ctx_err(tag, e))?;
                global_facts.push(LocalFact { name: name.clone(), ty, depth: 0, raw_ty: Some(expected_raw.clone()), environment: Some(environment.clone()), value: None });
                log.push(format!("{tag}: ok def {name}"));
            }
            RawDecl::Check { term, ty } => {
                let term = elab_proof(term, ty, &mut Vec::new(), &mut global_facts.clone())
                    .map_err(|e| ctx_err(tag, e))?;
                let ty = elab_term(ty, &mut Vec::new()).map_err(|e| ctx_err(tag, e))?;
                let mut fuel = 100_000u64;
                check(&environment.borrow(), &Ctx::default(), &term, &ty, &mut fuel).map_err(|e| ctx_err(tag, e))?;
                log.push(format!("{tag}: ok check"));
            }
        }
    }
    let final_env = environment.borrow().clone();
    Ok((final_env, log))
}

fn ctx_err(tag: usize, e: String) -> String {
    format!("declaration {tag}: {e}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adversarial_soundness_corpus() {
        elaborate_source(include_str!("../tests/soundness/accept.mk")).unwrap();
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/soundness/reject");
        let mut count = 0;
        for entry in std::fs::read_dir(root).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().and_then(|x| x.to_str()) != Some("mk") {
                continue;
            }
            let source = std::fs::read_to_string(&path).unwrap();
            assert!(
                elaborate_source(&source).is_err(),
                "accepted {}",
                path.display()
            );
            count += 1;
        }
        assert!(count >= 28, "missing soundness fixtures");
    }

    #[test]
    fn examples_pass() {
        for src in [
            include_str!("../examples/logic.mk"),
            include_str!("../examples/logic-sugar.mk"),
            include_str!("../examples/nat.mk"),
            include_str!("../examples/prime-factorization.mk"),
        ] {
            elaborate_source(src).expect("example file should elaborate");
        }
    }

    #[test]
    fn ring_tactic_builds_kernel_checked_semiring_certificates() {
        let source = format!("{}\n{}", include_str!("../examples/prime-factorization.mk"),
            r#"(def ringTacticExpansion
  (pi (a : Nat) (pi (b : Nat) (Eq Nat (add a b) (add b a))))
  (intro (intro (ring))))
(def ringTacticDistribution
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat)
    (Eq Nat (mul (add a b) (add c d))
      (add (add (mul a c) (mul a d)) (add (mul b c) (mul b d))))))))
  (intro (intro (intro (intro (ring))))))
(def ringTacticNumeral
  (pi (a : Nat) (Eq Nat (mul 2 a) (add a a)))
  (intro (ring)))
(def ringTacticPower
  (pi (a : Nat) (Eq Nat (Pow a 2) (mul a a)))
  (intro (ring)))
(def ringTacticPower32
  (pi (a : Nat) (Eq Nat (Pow a 32) (mul (Pow a 16) (Pow a 16))))
  (intro (ring)))
(def ringTacticPower64
  (pi (a : Nat) (Eq Nat (Pow a 64) (mul (Pow a 32) (Pow a 32))))
  (intro (ring)))"#);
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(move || elaborate_source(&source).map(|_| ()))
            .expect("ring certificate thread")
            .join()
            .expect("ring certificate thread")
            .expect("ring output is an ordinary checked equality certificate");
        let false_identity = format!("{}\n(check (ring) (Eq Nat (add 1 1) 3))", include_str!("../examples/prime-factorization.mk"));
        assert!(elaborate_source(&false_identity).unwrap_err().contains("ring could not prove"));
        let unsupported_power = format!("{}\n(def ringPowerBound (pi (a : Nat) (Eq Nat (Pow a 65) (mul a a))) (intro (ring)))", include_str!("../examples/prime-factorization.mk"));
        assert!(elaborate_source(&unsupported_power).unwrap_err().contains("ring could not prove"));
    }

    #[test]
    fn induction_proof_sugar_expands_to_natrec() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        let bad_ih = elaborate_source("(check (intro (induction n rfl (intro (intro assumption)))) (pi (n : Nat) (Eq Nat n n)))").unwrap_err();
        assert!(bad_ih.contains("no local assumption") || bad_ih.contains("expected"), "{bad_ih}");
        let declarations = parse_file(
            "(check (induction (refl Nat zero) (lam (k : Nat) (lam (ih : (Eq Nat k k)) (refl Nat (succ k))))) (pi (n : Nat) (Eq Nat n n)))",
        )
        .unwrap();
        let RawDecl::Check { term, ty } = &declarations[0] else {
            panic!("expected check declaration")
        };
        let actual = elab_induction_proof(term, ty, &mut Vec::new(), &mut Vec::new())
            .unwrap()
            .unwrap();
        let direct_source = "(check (lam (n : Nat) (natRec (lam (n : Nat) (Eq Nat n n)) (refl Nat zero) (lam (k : Nat) (lam (ih : (Eq Nat k k)) (refl Nat (succ k)))) n)) (pi (n : Nat) (Eq Nat n n)))";
        let direct_declarations = parse_file(direct_source).unwrap();
        let RawDecl::Check { term, .. } = &direct_declarations[0] else {
            panic!("expected direct check declaration")
        };
        let direct = elab_term(term, &mut Vec::new()).unwrap();
        assert_eq!(actual, direct);
    }

    #[test]
    fn local_induction_expands_to_checked_natrec() {
        let decls = parse_file("(check (induction n rfl (intro (intro (apply succCong n n ih)))) (Eq Nat n n))").unwrap();
        let RawDecl::Check { term, ty } = &decls[0] else { panic!("expected check") };
        let mut scope = vec!["n".to_string()];
        let mut facts = vec![LocalFact { name: "n".into(), ty: Term::NatTy, depth: 1, raw_ty: Some(RawTerm::Atom("Nat".into())), environment: None, value: None }];
        let actual = elab_local_induction_proof(term, ty, &mut scope, &mut facts).unwrap().unwrap();
        let direct = parse_file("(check (natRec (lam (__mini_kernel_anon_0 : Nat) (Eq Nat __mini_kernel_anon_0 __mini_kernel_anon_0)) (refl Nat zero) (lam (n : Nat) (lam (ih : (Eq Nat n n)) (app (app (app succCong n) n) ih))) n) (Eq Nat n n))").unwrap();
        let RawDecl::Check { term, .. } = &direct[0] else { panic!("expected direct check") };
        assert_eq!(actual, elab_term(term, &mut scope).unwrap());
    }

    #[test]
    fn nat_cases_can_name_the_successor_predecessor() {
        let valid = "(check (intro (intro (cases n (generalize h) (as pred) (intro (refl Nat zero)) (intro (intro (refl Nat (succ pred))))))) (pi (n : Nat) (pi (h : (Eq Nat n n)) (Eq Nat n n))))";
        elaborate_source(valid).unwrap();
        let shadowed = "(check (intro (intro (cases n (generalize h) (as n) (intro (refl Nat zero)) (intro (intro (refl Nat (succ n))))))) (pi (n : Nat) (pi (h : (Eq Nat n n)) (Eq Nat n n))))";
        let error = elaborate_source(shadowed).unwrap_err();
        assert!(error.contains("shadows an existing name"), "{error}");
    }

    #[test]
    fn induction_branch_proofs_are_checked_against_the_motive() {
        let error = elaborate_source("(check (induction (refl Nat zero) (intro (intro (refl Nat n)))) (pi (n : Nat) (Eq Nat n n)))").unwrap_err();
        assert!(
            error.contains("expected") || error.contains("inferred"),
            "{error}"
        );
        let shadowed = RawTerm::List(vec![
            RawTerm::Atom("pi".into()),
            RawTerm::List(vec![
                RawTerm::Atom("n".into()),
                RawTerm::Atom(":".into()),
                RawTerm::Atom("Nat".into()),
            ]),
            RawTerm::List(vec![
                RawTerm::Atom("Eq".into()),
                RawTerm::Atom("Nat".into()),
                RawTerm::Atom("n".into()),
                RawTerm::Atom("x".into()),
            ]),
        ]);
        assert_eq!(
            substitute_raw_name(&shadowed, "n", &RawTerm::Atom("zero".into())).unwrap(),
            shadowed
        );
    }

    #[test]
    fn induction_proof_sugar_requires_universal_expected_type() {
        let error =
            elaborate_source("(check (induction zero (lam (n : Nat) (lam (ih : Nat) ih))) Nat)")
                .unwrap_err();
        assert!(error.contains("expects an outer"), "{error}");
    }

    #[test]
    fn cases_proof_sugar_expands_to_natrec() {
        elaborate_source("(check (intro (cases n rfl (intro rfl))) (pi (n : Nat) (Eq Nat n n)))").unwrap();
        let declarations = parse_file(
            "(check (cases (refl Nat zero) (lam (k : Nat) (refl Nat (succ k)))) (pi (n : Nat) (Eq Nat n n)))",
        )
        .unwrap();
        let RawDecl::Check { term, ty } = &declarations[0] else {
            panic!("expected check declaration")
        };
        let actual = elab_nat_cases_proof(term, ty, &mut Vec::new(), &mut Vec::new())
            .unwrap()
            .unwrap();
        let direct_declarations = parse_file(
            "(check (lam (n : Nat) (natRec (lam (n : Nat) (Eq Nat n n)) (refl Nat zero) (lam (_case : Nat) (lam (_ignored_ih : (app (lam (n : Nat) (Eq Nat n n)) _case)) ((lam (k : Nat) (refl Nat (succ k))) _case))) n)) (pi (n : Nat) (Eq Nat n n)))",
        )
        .unwrap();
        let RawDecl::Check { term, .. } = &direct_declarations[0] else {
            panic!("expected direct check declaration")
        };
        assert_eq!(actual, elab_term(term, &mut Vec::new()).unwrap());
    }

    #[test]
    fn nat_cases_branch_proofs_are_checked_against_the_motive() {
        let error = elaborate_source(
            "(check (cases rfl (intro (refl Nat n))) (pi (n : Nat) (Eq Nat n n)))",
        )
        .unwrap_err();
        assert!(
            error.contains("expected") || error.contains("inferred"),
            "{error}"
        );
    }

    #[test]
    fn rfl_proof_sugar_uses_expected_equality() {
        let declarations = parse_file("(check rfl (Eq Nat zero zero))").unwrap();
        let RawDecl::Check { term, ty } = &declarations[0] else {
            panic!("expected check declaration")
        };
        let actual = elab_rfl_proof(term, ty, &mut Vec::new(), &mut Vec::new())
            .unwrap()
            .unwrap();
        let direct_declarations = parse_file("(check (refl Nat zero) (Eq Nat zero zero))").unwrap();
        let RawDecl::Check { term, .. } = &direct_declarations[0] else {
            panic!("expected direct check declaration")
        };
        assert_eq!(actual, elab_term(term, &mut Vec::new()).unwrap());
    }

    #[test]
    fn rfl_proof_sugar_requires_equality_expected_type() {
        let error = elaborate_source("(check rfl Nat)").unwrap_err();
        assert!(error.contains("expects an equality goal"), "{error}");
    }

    #[test]
    fn exact_proof_form_elaborates_a_term_for_kernel_checking() {
        elaborate_source("(check (exact (refl Nat 4)) (Eq Nat 4 4))").unwrap();
        assert!(elaborate_source("(check (exact zero) (Eq Nat 0 0))").is_err());
        assert!(elaborate_source("(check (exact zero extra) Nat)").is_err());
    }

    #[test]
    fn intro_proof_sugar_expands_against_pi_goal() {
        elaborate_source("(check (intro assumption) (pi (h : Nat) Nat))").unwrap();
        assert!(
            elaborate_source("(check (intro assumption) (pi (h : Nat) (Eq Nat h h)))").is_err()
        );
        elaborate_source("(check (intro (intro (intro assumption))) (pi (P : Prop) (pi (hp : P) (pi (n : Nat) P))))").unwrap();
        let declarations = parse_file("(check (intro rfl) (pi (n : Nat) (Eq Nat n n)))").unwrap();
        let RawDecl::Check { term, ty } = &declarations[0] else {
            panic!("expected check declaration")
        };
        let actual = elab_proof(term, ty, &mut Vec::new(), &mut Vec::new()).unwrap();
        let direct_declarations =
            parse_file("(check (lam (n : Nat) (refl Nat n)) (pi (n : Nat) (Eq Nat n n)))").unwrap();
        let RawDecl::Check { term, .. } = &direct_declarations[0] else {
            panic!("expected direct check declaration")
        };
        assert_eq!(actual, elab_term(term, &mut Vec::new()).unwrap());
    }

    #[test]
    fn contradiction_sugar_uses_checked_emptyrec_and_refutation_lemmas() {
        elaborate_source("(def EmptyAlias Prop Empty) (check (intro contradiction) (pi (h : EmptyAlias) Nat))").unwrap();
        assert!(elaborate_source("(check contradiction Nat)").unwrap_err().contains("no local contradiction"));
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
    }

    #[test]
    fn exists_proof_sugar_checks_dependent_pair() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        let error = elaborate_source("(check (exists zero zero) Nat)").unwrap_err();
        assert!(error.contains("expects a `(Prop.Exists"), "{error}");
    }

    #[test]
    fn constructor_proof_sugar_infers_dependent_sigma_goal() {
        elaborate_source("(check (constructor 2 rfl) (Sigma (n : Nat) (Eq Nat n n)))").unwrap();
        elaborate_source("(check (constructor (lam (e : Empty) e) (lam (e : Empty) e)) (Prop.And Prop.True Prop.True))").unwrap();
        assert!(elaborate_source("(check (constructor 2 rfl) (Eq Nat 2 2))").is_err());
    }

    #[test]
    fn absurd_proof_sugar_checks_emptyrec() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        let error = elaborate_source("(check (absurd zero) Nat)").unwrap_err();
        assert!(error.contains("inferred Nat"), "{error}");
    }

    #[test]
    fn sum_cases_proof_sugar_checks_sumrec() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        let error = elaborate_source("(check (cases zero zero) Nat)").unwrap_err();
        assert!(error.contains("cases proof expects an outer"), "{error}");
        assert!(elaborate_source("(check (cases (intro rfl) (intro rfl)) (pi (s : (Sum Nat Nat)) (Eq (Sum Nat Nat) s s)))").is_ok());
        assert!(elaborate_source(
            "(check (cases (intro rfl) (intro rfl)) (pi (s : (Sum Nat Nat)) Nat))"
        )
        .is_err());
    }

    #[test]
    fn disjunction_intro_sugar_checks_sum_injections() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        let error = elaborate_source("(check (left zero) Prop)").unwrap_err();
        assert!(error.contains("left/right proof expects"), "{error}");
    }

    #[test]
    fn split_proof_sugar_checks_prop_and_pair() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        let error = elaborate_source("(check (split zero zero) Prop)").unwrap_err();
        assert!(
            error.contains("expects a `(Prop.And LEFT RIGHT)` goal"),
            "{error}"
        );
    }

    #[test]
    fn transitivity_proof_sugar_checks_via_eqrec() {
        let source = include_str!("../examples/nat.mk");
        elaborate_source(source).unwrap();
        let error = elaborate_source("(check (trans zero rfl rfl) Nat)").unwrap_err();
        assert!(error.contains("expects an equality goal"), "{error}");
    }

    #[test]
    fn calc_proof_sugar_lowers_to_checked_transitivity() {
        elaborate_source("(check (calc (step 4 rfl) (step 4 rfl) (done rfl)) (Eq Nat 4 4))")
            .unwrap();
        let error = elaborate_source("(check (calc (step 4 rfl) (done rfl)) Nat)").unwrap_err();
        assert!(
            error.contains("calc proof expects an equality goal"),
            "{error}"
        );
    }

    #[test]
    fn relational_calc_requires_every_step_to_match_its_midpoint() {
        let source = include_str!("../examples/nat.mk");
        elaborate_source(source).unwrap();
        let invalid = format!(
            "{source}\n(check (calc (via leTrans) (step 4 (app (app leAddRight 1) 2)) (done (app (app leAddRight 3) 3))) (app (app Le 1) 6))"
        );
        let error = elaborate_source(&invalid).unwrap_err();
        assert!(error.contains("type mismatch"), "{error}");
    }

    #[test]
    fn norm_num_rejects_false_closed_goals() {
        let source = include_str!("../examples/nat.mk");
        elaborate_source(source).unwrap();
        let false_goal = format!("{source}\n(check (norm_num) (app (app Le 9) 3))");
        let error = elaborate_source(&false_goal).unwrap_err();
        assert!(error.contains("order goal false"), "{error}");
        let unsupported = format!("{source}\n(check (norm_num) (Eq Nat 1 2))");
        let error = elaborate_source(&unsupported).unwrap_err();
        assert!(error.contains("unequal Nat values"), "{error}");
        let over_bound = format!("{source}\n(check (norm_num) (Eq Nat 10001 10001))");
        let error = elaborate_source(&over_bound).unwrap_err();
        assert!(error.contains("closed Nat expressions up to 10000"), "{error}");
        let nondivisor = format!("{source}\n(check (norm_num) (app (app Divides 5) 12))");
        let error = elaborate_source(&nondivisor).unwrap_err();
        assert!(error.contains("does not divide"), "{error}");
        let equal_disequality = format!("{source}\n(check (norm_num) (pi (h : (Eq Nat 3 3)) Empty))");
        let error = elaborate_source(&equal_disequality).unwrap_err();
        assert!(error.contains("found equal Nat values"), "{error}");
        let false_conjunction = format!("{source}\n(check (norm_num) (Prop.And (Eq Nat 1 1) (Eq Nat 2 3)))");
        assert!(elaborate_source(&false_conjunction).is_err());
        let false_disjunction = format!("{source}\n(check (norm_num) (Prop.Or (Eq Nat 1 2) (Prop.Not (Eq Nat 3 3))))");
        let error = elaborate_source(&false_disjunction).unwrap_err();
        assert!(error.contains("could not prove either disjunct"), "{error}");
        let false_implication = format!("{source}\n(check (norm_num) (Prop.Imp (Eq Nat 1 1) (Eq Nat 2 3)))");
        assert!(elaborate_source(&false_implication).is_err());
        let false_iff = format!("{source}\n(check (norm_num) (Prop.Iff (Eq Nat 1 1) (Eq Nat 2 3)))");
        assert!(elaborate_source(&false_iff).is_err());
        let auto_false = "(check (auto) (Eq Nat 2 3))";
        let error = elaborate_source(&auto_false).unwrap_err();
        assert!(error.contains("auto could not find a proof"), "{error}");
    }

    #[test]
    fn omega_composes_local_order_facts_with_checked_numeric_gaps() {
        let source = include_str!("../examples/nat.mk");
        elaborate_source(source).unwrap();
        let false_goal = format!("{source}\n(check (intro (intro omega)) (pi (n : Nat) (pi (h : (app (app Le n) 4)) (app (app Le 5) n))))");
        assert!(elaborate_source(&false_goal).is_err());
        let false_strict_goal = format!("{source}\n(check (intro (intro omega)) (pi (n : Nat) (pi (h : (app (app Lt n) 4)) (app (app Lt 5) n))))");
        assert!(elaborate_source(&false_strict_goal).is_err());
        let false_equality = format!("{source}\n(check (intro (intro omega)) (pi (a : Nat) (pi (h : (app (app Le a) 4)) (Eq Nat a 4))))");
        assert!(elaborate_source(&false_equality).is_err());
        let false_unrelated_equality_order = format!("{source}\n(check (intro (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (Eq Nat a b)) (app (app Le a) c))))))");
        assert!(elaborate_source(&false_unrelated_equality_order).is_err());
        let false_multiplication = format!("{source}\n(check (intro (intro (intro (intro omega)))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (app (app Le b) c)) (app (app Le (app (app mul c) a)) (app (app mul b) a))))))");
        assert!(elaborate_source(&false_multiplication).is_err());
        let false_additive_reverse = format!("{source}\n(check (intro (intro omega)) (pi (a : Nat) (pi (k : Nat) (app (app Le (app (app add a) k)) a))))");
        assert!(elaborate_source(&false_additive_reverse).is_err());
        let false_additive_cancellation_reverse = format!("{source}\n(check (intro (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (app (app Le (app (app add a) c)) (app (app add b) c))) (app (app Le b) a))))))");
        assert!(elaborate_source(&false_additive_cancellation_reverse).is_err());
        let false_nested_additive_cancellation_reverse = format!("{source}\n(check (intro (intro (intro (intro (intro omega)))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat) (pi (h : (app (app Le (app (app add (app (app add a) c)) d)) (app (app add (app (app add b) c)) d))) (app (app Le b) a)))))))");
        assert!(elaborate_source(&false_nested_additive_cancellation_reverse).is_err());
        let false_successor_additive_cancellation_reverse = format!("{source}\n(check (intro (intro (intro (intro omega)))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (app (app Le (succ (app (app add a) c))) (succ (app (app add b) c))) (app (app Le b) a))))))");
        assert!(elaborate_source(&false_successor_additive_cancellation_reverse).is_err());
        let false_left_additive_cancellation_reverse = format!("{source}\n(check (intro (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (app (app Le (app (app add c) a)) (app (app add c) b))) (app (app Le b) a))))))");
        assert!(elaborate_source(&false_left_additive_cancellation_reverse).is_err());
        let false_componentwise_addition = format!("{source}\n(check (intro (intro (intro (intro (intro (intro omega))))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat) (pi (hab : (app (app Le a) b)) (pi (hcd : (app (app Le c) d) (app (app Le (app (app add b) d)) (app (app add a) c))))))))))");
        assert!(elaborate_source(&false_componentwise_addition).is_err());
        let false_componentwise_multiplication = format!("{source}\n(check (intro (intro (intro (intro (intro (intro omega))))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat) (pi (hab : (app (app Le a) b)) (pi (hcd : (app (app Le c) d)) (app (app Le (app (app mul b) d)) (app (app mul a) c))))))))))");
        assert!(elaborate_source(&false_componentwise_multiplication).is_err());
        let false_mixed_addition = format!("{source}\n(check (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (hab : (app (app Le a) b)) (app (app Le (app (app add b) 5)) (app (app add a) 2)))))");
        assert!(elaborate_source(&false_mixed_addition).is_err());
        let false_mixed_multiplication = format!("{source}\n(check (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (hab : (app (app Le a) b)) (app (app Le (app (app mul b) 5)) (app (app mul a) 2)))))");
        assert!(elaborate_source(&false_mixed_multiplication).is_err());
        let false_strict_addition = format!("{source}\n(check (intro (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (app (app Lt a) b)) (app (app Lt (app (app add b) c)) (app (app add a) c))))))");
        assert!(elaborate_source(&false_strict_addition).is_err());
        let false_strict_left_addition = format!("{source}\n(check (intro (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (app (app Lt a) b)) (app (app Lt (app (app add c) b)) (app (app add c) a))))))");
        assert!(elaborate_source(&false_strict_left_addition).is_err());
        let false_strict_additive_cancellation_reverse = format!("{source}\n(check (intro (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (app (app Lt (app (app add a) c)) (app (app add b) c))) (app (app Lt b) a))))))");
        assert!(elaborate_source(&false_strict_additive_cancellation_reverse).is_err());
        let false_strict_left_additive_cancellation_reverse = format!("{source}\n(check (intro (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (app (app Lt (app (app add c) a)) (app (app add c) b))) (app (app Lt b) a))))))");
        assert!(elaborate_source(&false_strict_left_additive_cancellation_reverse).is_err());
        let prime_arithmetic = include_str!("../examples/prime-factorization.mk");
        let false_strict_multiplication = format!("{prime_arithmetic}\n(check (intro (intro (intro (intro (intro omega))))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (positive : (Le 1 c)) (pi (h : (Lt a b)) (Lt (mul c b) (mul c a)))))))");
        assert!(elaborate_source(&false_strict_multiplication).is_err());
        let false_left_strict_multiplication_cancellation = format!("{prime_arithmetic}\n(check (intro (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (Lt (mul c a) (mul c b))) (Lt b a))))))");
        assert!(elaborate_source(&false_left_strict_multiplication_cancellation).is_err());
        let false_right_strict_multiplication_cancellation = format!("{prime_arithmetic}\n(check (intro (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (h : (Lt (mul a c) (mul b c))) (Lt b a))))))");
        assert!(elaborate_source(&false_right_strict_multiplication_cancellation).is_err());
        let false_left_non_strict_multiplication_cancellation = format!("{prime_arithmetic}\n(check (intro (intro (intro (intro (intro omega)))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (positive : (Le 1 c)) (pi (h : (Le (mul c a) (mul c b))) (Le b a)))))))");
        assert!(elaborate_source(&false_left_non_strict_multiplication_cancellation).is_err());
        let false_right_non_strict_multiplication_cancellation = format!("{prime_arithmetic}\n(check (intro (intro (intro (intro (intro omega)))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (positive : (Le 1 c)) (pi (h : (Le (mul a c) (mul b c))) (Le b a)))))))");
        assert!(elaborate_source(&false_right_non_strict_multiplication_cancellation).is_err());
        let false_mixed_product = format!("{prime_arithmetic}\n(check (intro (intro (intro (intro (intro (intro (intro omega))))))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat) (pi (hab : (Le a b)) (pi (hcd : (Lt c d)) (pi (positive : (Le 1 b)) (Lt (mul b d) (mul a c)))))))))");
        assert!(elaborate_source(&false_mixed_product).is_err());
        let false_strict_product = format!("{prime_arithmetic}\n(check (intro (intro (intro (intro (intro (intro (intro (intro omega)))))))) (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat) (pi (hab : (Lt a b)) (pi (hcd : (Lt c d)) (pi (positiveB : (Le 1 b)) (pi (positiveC : (Le 1 c)) (Lt (mul b d) (mul a c))))))))))");
        assert!(elaborate_source(&false_strict_product).is_err());
        let false_commuted_additive_reverse = format!("{source}\n(check (intro (intro omega)) (pi (a : Nat) (pi (b : Nat) (app (app Le (app (app add b) a)) a))))");
        assert!(elaborate_source(&false_commuted_additive_reverse).is_err());
        let false_zero_reverse = format!("{source}\n(check omega (app (app Le 1) 0))");
        assert!(elaborate_source(&false_zero_reverse).is_err());
        let false_successor_reverse = format!("{source}\n(check (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (h : (app (app Le a) b)) (app (app Le (succ b)) (succ a)))))");
        assert!(elaborate_source(&false_successor_reverse).is_err());
        let false_predecessor_reverse = format!("{source}\n(check (intro (intro (intro omega))) (pi (a : Nat) (pi (b : Nat) (pi (h : (app (app Le (succ a)) (succ b))) (app (app Le b) a)))))");
        assert!(elaborate_source(&false_predecessor_reverse).is_err());
    }

    #[test]
    fn strong_induction_step_is_checked_at_all_smaller_numbers_type() {
        let source = include_str!("../examples/nat.mk");
        elaborate_source(source).unwrap();
        let invalid = format!(
            "{source}\n(check (strong_induction (intro (intro zero))) (pi (n : Nat) (app (app Le n) n)))"
        );
        let error = elaborate_source(&invalid).unwrap_err();
        assert!(error.contains("type mismatch"), "{error}");
    }

    #[test]
    fn by_cases_checks_the_decider_and_both_branches() {
        let source = include_str!("../examples/nat.mk");
        elaborate_source(source).unwrap();
        let invalid_decider = format!(
            "{source}\n(check (by_cases (Eq Nat 2 3) zero (intro (left assumption)) (intro (right assumption))) (Prop.Or (Eq Nat 2 3) (Prop.Not (Eq Nat 2 3))))"
        );
        let error = elaborate_source(&invalid_decider).unwrap_err();
        assert!(error.contains("type mismatch"), "{error}");
        let invalid_branch = format!(
            "{source}\n(check (by_cases (Eq Nat 2 3) (app (app eqDec 2) 3) (intro zero) (intro (right assumption))) (Prop.Or (Eq Nat 2 3) (Prop.Not (Eq Nat 2 3))))"
        );
        let error = elaborate_source(&invalid_branch).unwrap_err();
        assert!(error.contains("type mismatch"), "{error}");
    }

    #[test]
    fn by_contra_requires_a_decision_and_a_checked_refutation() {
        let source = include_str!("../examples/nat.mk");
        elaborate_source(source).unwrap();
        let invalid_decision = format!(
            "{source}\n(check (by_contra h zero (app h (refl Nat 2))) (Eq Nat 2 2))"
        );
        let error = elaborate_source(&invalid_decision).unwrap_err();
        assert!(error.contains("type mismatch"), "{error}");
        let invalid_refutation = format!(
            "{source}\n(check (by_contra h (app (app eqDec 2) 3) zero) (Eq Nat 2 3))"
        );
        let error = elaborate_source(&invalid_refutation).unwrap_err();
        assert!(error.contains("type mismatch"), "{error}");
    }

    #[test]
    fn have_proof_sugar_checks_local_fact_and_restores_scope() {
        elaborate_source("(check (have (h : (Eq Nat 4 4)) rfl h) (Eq Nat 4 4))").unwrap();
        elaborate_source("(check (have (h : (Eq Nat 4 4)) rfl assumption) (Eq Nat 4 4))").unwrap();
        elaborate_source("(check (have (h := (refl Nat 4)) assumption) (Eq Nat 4 4))").unwrap();
        assert!(elaborate_source("(check (have (h := (app zero zero)) assumption) Nat)").is_err());
        assert!(
            elaborate_source("(check (have (h : Nat) zero assumption) (Eq Nat zero zero))")
                .is_err()
        );
        let mut scope = Vec::new();
        let raw = parse_file("(check (have (h : Nat) rfl h) Nat)").unwrap();
        let RawDecl::Check { term, ty } = &raw[0] else {
            panic!("expected check")
        };
        assert!(elab_proof(term, ty, &mut scope, &mut Vec::new()).is_err());
        assert!(scope.is_empty());
        let shadow = elaborate_source(
            "(check (intro (have (h : (Eq Nat zero zero)) rfl rfl)) (pi (h : Nat) (Eq Nat h h)))",
        )
        .unwrap_err();
        assert!(shadow.contains("have binder may not shadow"), "{shadow}");
    }

    #[test]
    fn specialize_applies_local_functions_into_checked_have_terms() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        let missing = elaborate_source("(check (specialize missing 0 assumption) Nat)").unwrap_err();
        assert!(missing.contains("specialize target `missing` is not a visible local fact"), "{missing}");
        let wrong_argument = elaborate_source("(check (intro (specialize h zero assumption)) (pi (h : (pi (p : Prop) Prop)) Prop))").unwrap_err();
        assert!(!wrong_argument.is_empty());
    }

    #[test]
    fn proof_search_conversion_reduces_local_have_values() {
        elaborate_source("(check (have (n : Nat) 0 (have (h : (Eq Nat n 0)) rfl assumption)) (Eq Nat 0 0))").unwrap();
        elaborate_source("(def useZeroEquality (pi (h : (Eq Nat 0 0)) Nat) (lam (h : (Eq Nat 0 0)) 0)) (check (have (n : Nat) 0 (have (h : (Eq Nat n 0)) rfl (apply useZeroEquality))) Nat)").unwrap();
    }

    #[test]
    fn obtain_proof_sugar_eliminates_dependent_pairs() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        elaborate_source("(check (intro (obtain (x : Nat) (h : (Eq Nat x x)) p h)) (pi (p : (Sigma (n : Nat) (Eq Nat n n))) (Eq Nat (fst p) (fst p))))").unwrap();
        let error =
            elaborate_source("(check (obtain (x : Nat) (h : Nat) zero h) Nat)").unwrap_err();
        assert!(
            error.contains("expected") || error.contains("inferred"),
            "{error}"
        );
    }

    #[test]
    fn change_proof_sugar_checks_both_goal_types() {
        elaborate_source("(check (change (Sigma (ignored : Prop.True) Prop.True) (pair (Prop.And Prop.True Prop.True) (lam (e : Empty) e) (lam (e : Empty) e))) (Prop.And Prop.True Prop.True))").unwrap();
        let mismatch =
            elaborate_source("(check (change (Eq Nat zero zero) zero) Nat)").unwrap_err();
        assert!(
            mismatch.contains("expected") || mismatch.contains("inferred"),
            "{mismatch}"
        );
        let not_convertible =
            elaborate_source("(check (change Nat zero) (Eq Nat zero zero))").unwrap_err();
        assert!(
            not_convertible.contains("expected") || not_convertible.contains("inferred"),
            "{not_convertible}"
        );
    }

    #[test]
    fn apply_proof_sugar_builds_checked_explicit_application() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        elaborate_source("(check (apply (lam (x : Nat) x) zero) Nat)").unwrap();
        let bad = elaborate_source("(check (apply (lam (x : Nat) x) zero) (Eq Nat zero zero))")
            .unwrap_err();
        assert!(
            bad.contains("expected") || bad.contains("inferred"),
            "{bad}"
        );
        let missing = elaborate_source("(check (apply zero) Nat)").unwrap_err();
        assert!(missing.contains("no local function"), "{missing}");
        elaborate_source("(def reflNat (pi (n : Nat) (Eq Nat n n)) (lam (n : Nat) (refl Nat n))) (check (apply reflNat) (Eq Nat 4 4))").unwrap();
        assert!(elaborate_source("(def reflNat (pi (n : Nat) (Eq Nat n n)) (lam (n : Nat) (refl Nat n))) (check (apply reflNat) (Eq Nat 4 5))").is_err());
        elaborate_source("(def needsEvidence (pi (n : Nat) (pi (h : (Eq Nat n n)) (Eq Nat n n))) (lam (n : Nat) (lam (h : (Eq Nat n n)) h))) (def evidenceFour (Eq Nat 4 4) (refl Nat 4)) (check (apply needsEvidence) (Eq Nat 4 4))").unwrap();
    }

    #[test]
    fn rewrite_proof_sugar_transports_the_left_endpoint() {
        elaborate_source("(check (intro (intro (intro (intro (rewrite (Eq Nat x y) h rfl))))) (pi (f : (pi (n : Nat) Nat)) (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (Eq Nat (app f x) (app f y)))))))").unwrap();
        let error = elaborate_source("(check (rewrite (Eq Nat 1 1) rfl rfl) (Eq Nat zero zero))")
            .unwrap_err();
        assert!(error.contains("rewrite FROM does not occur"), "{error}");
        assert!(
            elaborate_source("(check (rewrite (Eq Nat zero 1) rfl rfl) (Eq Nat zero zero))")
                .is_err()
        );
        let absent =
            elaborate_source("(check (rewrite (Eq Nat zero zero) rfl zero) Nat)").unwrap_err();
        assert!(absent.contains("does not occur in the goal"), "{absent}");
        let capture = "(check (intro (intro (intro (rewrite (Eq Nat x y) h rfl)))) (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (Eq (pi (y : Nat) Nat) (lam (y : Nat) x) (lam (y : Nat) x)))))";
        assert!(
            elaborate_source(capture).is_err(),
            "rewrite must reject a capturing replacement"
        );
    }

    #[test]
    fn rewrite_matches_nested_terms_and_rejects_absent_nested_terms() {
        let source = include_str!("../examples/nat.mk");
        let absent = format!(
            "{source}\n(check (rewrite (Eq Nat (app (app add 0) 1) (app (app add 1) 0)) (app (app addComm 0) 1) rfl) (Eq Nat 8 8))"
        );
        let error = elaborate_source(&absent).unwrap_err();
        assert!(error.contains("rewrite FROM does not occur"), "{error}");
    }

    #[test]
    fn rewrite_proof_sugar_transports_the_right_endpoint() {
        elaborate_source("(check (intro (intro (intro (intro (rewrite-rhs (Eq Nat x y) h rfl))))) (pi (f : (pi (n : Nat) Nat)) (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (Eq Nat (app f y) (app f x)))))))").unwrap();
    }

    #[test]
    fn rw_in_rewrites_local_facts_through_checked_transport() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        let missing = elaborate_source("(check (rw-in missing equality assumption) Nat)").unwrap_err();
        assert!(missing.contains("target `missing` is not a visible local fact"), "{missing}");
        let shadowed = elaborate_source(r#"(check
          (intro (intro (intro (intro (intro (intro (rw-in hp he assumption)))))))
          (pi (P : (pi (n : Nat) Prop))
            (pi (z : Nat) (pi (hp : (app P z)) (pi (x : Nat)
              (pi (he : (Eq Nat 0 1)) (pi (z : Nat) Nat)))))))"#).unwrap_err();
        assert!(shadowed.contains("target `hp` is not a visible local fact"), "{shadowed}");
    }

    #[test]
    fn rw_chain_lowers_to_checked_rewrite_steps() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        elaborate_source("(check (intro (intro (intro (rw h rfl)))) (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (Eq Nat x y)))))").unwrap();
        elaborate_source("(check (intro (intro (intro (rw-rhs h h)))) (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (Eq Nat x x)))))").unwrap();
        let shadowed = elaborate_source("(check (intro (intro (intro (intro (rw h rfl))))) (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (pi (x : Nat) (Eq Nat x y))))))").unwrap_err();
        assert!(shadowed.contains("is shadowed"), "{shadowed}");
        let malformed = elaborate_source("(check (rw nope rfl) (Eq Nat zero zero))")
            .unwrap_err();
        assert!(malformed.contains("not a local fact"), "{malformed}");
        let malformed_rhs =
            elaborate_source("(check (rw-rhs nope rfl) (Eq Nat zero zero))").unwrap_err();
        assert!(malformed_rhs.contains("not a local fact"), "{malformed_rhs}");
    }

    #[test]
    fn simp_uses_checked_rewrites_and_reflexivity() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        elaborate_source("(check (simp) (Eq Nat (succ 1) 2))").unwrap();
        elaborate_source("(check (simp_all) (Eq Nat 1 1))").unwrap();
        assert!(elaborate_source("(check (simp_all) (Eq Nat 0 1))").is_err());
        elaborate_source("(check (intro (intro (intro (intro (intro (simp h)))))) (pi (P : (pi (n : Nat) Prop)) (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (pi (hy : (app P y)) (app P x)))))))").unwrap();
        elaborate_source("(check (intro (intro (simp))) (pi (P : Prop) (pi (h : P) P)))").unwrap();
        let no_fact = elaborate_source("(check (simp missing) (Eq Nat zero zero))").unwrap_err();
        assert!(no_fact.contains("not a local fact"), "{no_fact}");
        let wrong_goal = elaborate_source("(check (simp) Nat)").unwrap_err();
        assert!(wrong_goal.contains("rfl proof expects an equality goal"), "{wrong_goal}");
    }

    #[test]
    fn unit_cases_lowers_to_checked_unitrec() {
        elaborate_source("(check (cases (refl Unit star)) (pi (u : Unit) (Eq Unit u star)))").unwrap();
        elaborate_source("(check (intro (cases u rfl)) (pi (u : Unit) (Eq Unit u star)))").unwrap();
        let wrong_arity = elaborate_source("(check (cases rfl rfl) (pi (u : Unit) (Eq Unit u star)))").unwrap_err();
        assert!(wrong_arity.contains("usage: (cases UNIT_CASE)"), "{wrong_arity}");
    }

    #[test]
    fn empty_cases_lowers_to_checked_emptyrec() {
        elaborate_source("(check (cases) (pi (e : Empty) Nat))").unwrap();
        let wrong_arity = elaborate_source("(check (cases rfl) (pi (e : Empty) Nat))").unwrap_err();
        assert!(wrong_arity.contains("usage: (cases) for an Empty goal"), "{wrong_arity}");
    }

    #[test]
    fn equality_cases_lowers_to_checked_eqrec() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        elaborate_source("(check (intro (intro (intro (cases h zero)))) (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) Nat))))").unwrap();
        elaborate_source("(check (intro (intro (intro (casesEq h (intro zero))))) (pi (x : Nat) (pi (y : Nat) (pi (h : (Eq Nat x y)) (pi (n : Nat) Nat)))))").unwrap();
        let absent = elaborate_source("(check (cases missing rfl) (Eq Nat zero zero))").unwrap_err();
        assert!(absent.contains("not a local fact"), "{absent}");
    }

    #[test]
    fn sum_fact_cases_lowers_to_checked_sumrec() {
        elaborate_source(include_str!("../examples/logic-sugar.mk")).unwrap();
        assert!(elaborate_source("(check (intro (cases s (intro zero) (intro zero))) (pi (s : (Sum Nat Nat)) Nat))").is_ok());
        assert!(elaborate_source("(check (intro (cases s (intro rfl) (intro rfl))) (pi (s : (Sum Nat Nat)) (Eq (Sum Nat Nat) s s)))").is_ok());
        assert!(elaborate_source("(check (intro (cases n zero (intro zero))) (pi (n : Nat) Nat))").is_ok());
    }

    #[test]
    fn symmetry_proof_sugar_checks_via_eqrec() {
        elaborate_source("(check (symm rfl) (Eq Nat zero zero))").unwrap();
        let error = elaborate_source("(check (symm rfl) Nat)").unwrap_err();
        assert!(error.contains("expects an equality goal"), "{error}");
    }

    #[test]
    fn intro_proof_sugar_requires_pi_expected_type() {
        let error = elaborate_source("(check (intro zero) Nat)").unwrap_err();
        assert!(
            error.contains("intro expects a universal Pi goal"),
            "{error}"
        );
    }

    #[test]
    fn rejects_bad_check() {
        let bad = "(check zero (pi (n : Nat) Nat))";
        assert!(elaborate_source(bad).is_err());
    }

    #[test]
    fn rejects_unknown_const() {
        let bad = "(check nosuchthing Nat)";
        assert!(elaborate_source(bad).is_err());
    }

    #[test]
    fn rejects_global_redefinitions() {
        let cases = [
            (
                "(def P Prop (Eq Nat zero zero)) (def h P (refl Nat zero)) \
              (def P Prop Empty) (check h Empty)",
                3,
                "P",
            ),
            ("(axiom X Prop) (axiom X (Type 0))", 2, "X"),
            ("(axiom X Prop) (def X Prop Empty)", 2, "X"),
            ("(def X Prop Empty) (axiom X Prop)", 2, "X"),
            ("(def x Nat zero) (def x Nat x)", 2, "x"),
        ];
        for (src, tag, name) in cases {
            let error = elaborate_source(src).expect_err("global names must not be redefined");
            assert_eq!(
                error,
                format!("declaration {tag}: duplicate declaration `{name}`")
            );
        }
        // Local shadowing has lexical scope and remains valid.
        elaborate_source(
            "(def x Nat zero) \
            (check (lam (x : Unit) x) (pi (x : Unit) Unit)) (check x Nat)",
        )
        .unwrap();
    }

    #[test]
    fn rejects_universe_overflow() {
        for src in [
            "(check (Sort 18446744073709551615) Prop)",
            "(check (Type 18446744073709551615) (Type 0))",
            "(check (Type 18446744073709551614) Prop)",
        ] {
            let error = elaborate_source(src).expect_err("universe arithmetic must not overflow");
            assert_eq!(error, "declaration 1: universe level overflow");
        }
        elaborate_source("(check (Sort 18446744073709551613) (Sort 18446744073709551614))")
            .expect("the term and its claimed type both have representable successors");
    }

    #[test]
    fn nat_literals_work() {
        let ok = "(check 2 Nat)";
        assert!(elaborate_source(ok).is_ok());
    }

    #[test]
    fn proposition_sugar_elaborates_to_core_with_correct_binder_shifts() {
        let declarations = parse_file("(check (Prop.And P P) Prop)").unwrap();
        let RawDecl::Check { term, .. } = &declarations[0] else {
            panic!()
        };
        let mut scope = vec!["P".to_string(), "h".to_string()];
        let elaborated = elab_term(term, &mut scope).unwrap();
        assert_eq!(scope, ["P", "h"]);
        assert_eq!(
            elaborated,
            Term::Sigma(Box::new(Term::Bound(1)), Box::new(Term::Bound(2)))
        );

        let collision = parse_file("(check (Prop.And P __mini_kernel_anon_0) Prop)").unwrap();
        let RawDecl::Check { term, .. } = &collision[0] else {
            panic!()
        };
        let mut scope = vec!["P".to_string()];
        assert_eq!(
            elab_term(term, &mut scope).unwrap(),
            Term::Sigma(
                Box::new(Term::Bound(0)),
                Box::new(Term::Const("__mini_kernel_anon_0".to_string()))
            )
        );

        let iff = parse_file("(check (Prop.Iff P Q) Prop)").unwrap();
        let RawDecl::Check { term, .. } = &iff[0] else {
            panic!()
        };
        let mut scope = vec!["P".to_string(), "Q".to_string()];
        assert_eq!(
            elab_term(term, &mut scope).unwrap(),
            Term::Sigma(
                Box::new(Term::Pi(
                    "_imp".to_string(),
                    Box::new(Term::Bound(1)),
                    Box::new(Term::Bound(1)),
                )),
                Box::new(Term::Pi(
                    "_imp".to_string(),
                    Box::new(Term::Bound(1)),
                    Box::new(Term::Bound(3)),
                )),
            )
        );

        let elaborate = |source: &str, scope: &mut Vec<String>| {
            let declarations = parse_file(&format!("(check {source} Prop)")).unwrap();
            let RawDecl::Check { term, .. } = &declarations[0] else {
                panic!()
            };
            elab_term(term, scope).unwrap()
        };
        assert_eq!(
            elaborate("Prop.True", &mut vec![]),
            Term::Pi("_true".into(), Box::new(Term::Empty), Box::new(Term::Empty))
        );
        assert_eq!(elaborate("Prop.False", &mut vec![]), Term::Empty);
        assert_eq!(
            elaborate("(Prop.And P Q)", &mut vec!["P".into(), "Q".into()]),
            Term::Sigma(Box::new(Term::Bound(1)), Box::new(Term::Bound(1)))
        );
        assert_eq!(
            elaborate("(Prop.Imp P Q)", &mut vec!["P".into(), "Q".into()]),
            Term::Pi(
                "_imp".into(),
                Box::new(Term::Bound(1)),
                Box::new(Term::Bound(1))
            )
        );
        assert_eq!(
            elaborate("(Prop.Or P Q)", &mut vec!["P".into(), "Q".into()]),
            Term::Sum(Box::new(Term::Bound(1)), Box::new(Term::Bound(0)))
        );
        assert_eq!(
            elaborate("(Prop.Not P)", &mut vec!["P".into()]),
            Term::Pi(
                "_not".into(),
                Box::new(Term::Bound(0)),
                Box::new(Term::Empty)
            )
        );
        let forall = elaborate("(Prop.Forall (x : Nat) (Eq Nat x x))", &mut vec![]);
        let expected_quantified = Term::Pi(
            "x".into(),
            Box::new(Term::NatTy),
            Box::new(Term::Eq(
                Box::new(Term::NatTy),
                Box::new(Term::Bound(0)),
                Box::new(Term::Bound(0)),
            )),
        );
        assert_eq!(forall, expected_quantified);
        let exists = elaborate("(Prop.Exists (x : Nat) (Eq Nat x x))", &mut vec![]);
        assert_eq!(
            exists,
            Term::Sigma(
                Box::new(Term::NatTy),
                Box::new(Term::Eq(
                    Box::new(Term::NatTy),
                    Box::new(Term::Bound(0)),
                    Box::new(Term::Bound(0))
                ))
            )
        );
    }

    /// Deep-term tests bring their own stack: Rust test threads are 2 MiB.
    fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(256 * 1024 * 1024)
            .spawn(f)
            .expect("checker thread")
            .join()
            .expect("checker thread")
    }

    /// A well-typed `n`-deep identity: nested `lam`s over `Nat` returning
    /// `zero`, checked against the matching nested `pi` type.
    fn nested_lams(n: usize) -> String {
        let mut term = "zero".to_string();
        let mut ty = "Nat".to_string();
        for i in (0..n).rev() {
            term = format!("(lam (x{i} : Nat) {term})");
            ty = format!("(pi (x{i} : Nat) {ty})");
        }
        format!("(check {term} {ty})")
    }

    #[test]
    fn nat_literal_cap_boundary() {
        assert!(elaborate_source("(check 10000000 Nat)").is_ok());
        assert!(elaborate_source("(check 2000000 Nat)").is_ok());
        let err = elaborate_source("(check 10000001 Nat)").unwrap_err();
        assert_eq!(err, "declaration 1: nat literal too large");
    }

    #[test]
    fn binder_nesting_cap_boundary() {
        on_big_stack(|| {
            // Just under the cap checks successfully ...
            assert!(elaborate_source(&nested_lams(MAX_BINDER_DEPTH - 1)).is_ok());
            // ... and one binder past it fails cleanly instead of crashing.
            let err = elaborate_source(&nested_lams(MAX_BINDER_DEPTH + 1)).unwrap_err();
            assert_eq!(err, "declaration 1: maximum nesting depth exceeded");
        });
    }

    #[test]
    fn syntax_nesting_cap_is_clean() {
        on_big_stack(|| {
            // Explicit `succ` nesting past the raw-syntax cap fails cleanly.
            let mut term = "zero".to_string();
            for _ in 0..MAX_SYNTAX_DEPTH + 1000 {
                term = format!("(succ {term})");
            }
            let err = elaborate_source(&format!("(check {term} Nat)")).unwrap_err();
            // Raw-syntax errors surface before per-declaration tagging, like
            // the pre-existing `unclosed \`(\`` error.
            assert_eq!(err, "maximum nesting depth exceeded");
        });
    }

    #[test]
    fn rejects_composite_prime_certificate() {
        let src = concat!(
            include_str!("../examples/prime-factorization.mk"),
            include_str!("../tests/fixtures/prime-four.mk"),
        );
        let error = elaborate_source(src)
            .expect_err("four is composite, so its prime certificate must fail");
        assert!(error.contains("type mismatch"), "{error}");
    }

    #[test]
    fn rejects_wrong_factorization_product() {
        let src = concat!(
            include_str!("../examples/prime-factorization.mk"),
            "\n(check (refl Nat (Prod 3 twelveFactors)) (Eq Nat (Prod 3 twelveFactors) 13))\n",
        );
        let error = elaborate_source(src).expect_err("2 * 2 * 3 is twelve, not thirteen");
        assert!(error.contains("type mismatch"), "{error}");
    }
}
