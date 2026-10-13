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

#[test]
fn variable_arithmetic_fails_closed() {
    for (index, cutoff, delta) in [
        (usize::MAX, 0, 1), (0, 0, -1), (1, 1, -1),
    ] {
        assert_eq!(shift(&Term::Bound(index), cutoff, delta).unwrap_err(),
            "variable index overflow");
    }
    let body = Term::Lam("z".into(), Box::new(Term::NatTy), Box::new(Term::Bound(1)));
    assert!(shift(&body, usize::MAX, 1).is_err());
    assert!(subst_top(&Term::Bound(usize::MAX), &body).is_err());
    // Unsigned indices above isize::MAX remain representable; no signed cast.
    assert_eq!(shift(&Term::Bound(isize::MAX as usize), 0, 1).unwrap(),
        Term::Bound(isize::MAX as usize + 1));
    assert_eq!(shift(&Term::Bound(0), 1, -1).unwrap(), Term::Bound(0));
}

/// Run `f` on a large-stack thread: Rust test threads are 2 MiB, so any
/// deep-term test must bring its own stack.
fn on_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(f)
        .expect("checker thread")
        .join()
        .expect("checker thread")
}

#[test]
fn numerals_compare_by_value() {
    assert_eq!(nat_value(&Term::NatLit(3)), Some(3));
    assert_eq!(nat_value(&Term::Zero), Some(0));
    let spine = Term::Succ(Box::new(Term::Succ(Box::new(Term::Zero))));
    assert_eq!(nat_value(&spine), Some(2));
    assert_eq!(nat_value(&Term::NatTy), None);
    assert_eq!(nat_value(&Term::Bound(0)), None);
    let env = Env::new();
    // Mixed `Succ`/`NatLit` numerals are definitionally equal by value ...
    let mixed = Term::Succ(Box::new(Term::NatLit(2)));
    assert!(defeq(&env, &Ctx::default(), &mixed, &Term::NatLit(3), &mut fuel()).unwrap());
    // ... and unequal ones are `false`, not a fuel error.
    assert!(!defeq(&env, &Ctx::default(), &mixed, &Term::NatLit(4), &mut fuel()).unwrap());
    // A closed numeral checks as `Nat` without recursing per `Succ`.
    assert_eq!(
        infer(&env, &Ctx::default(), &mixed, &mut fuel()).unwrap(),
        Term::NatTy
    );
    assert_eq!(
        infer(&env, &Ctx::default(), &Term::NatLit(1_000_000), &mut fuel()).unwrap(),
        Term::NatTy
    );
}

#[test]
fn natrec_computes_over_compact_literals() {
    // Successor step: `natRec` over `NatLit(2)` must be convertible with
    // `(succ (succ zero))`, pinning the `whnf` iota rule for compact
    // literals end to end (weak-head reduction stops one layer out, so the
    // assertion goes through conversion, which unfolds both layers).
    let motive = Term::Lam("u".into(), Box::new(Term::NatTy), Box::new(Term::NatTy));
    let step = Term::Lam(
        "n".into(),
        Box::new(Term::NatTy),
        Box::new(Term::Lam(
            "ih".into(),
            Box::new(Term::NatTy),
            Box::new(Term::Succ(Box::new(Term::Bound(0)))),
        )),
    );
    let target = Term::NatRec(
        Box::new(motive),
        Box::new(Term::Zero),
        Box::new(step),
        Box::new(Term::NatLit(2)),
    );
    let two = Term::Succ(Box::new(Term::Succ(Box::new(Term::Zero))));
    let mut f = fuel();
    assert!(defeq(&Env::new(), &Ctx::default(), &target, &two, &mut f).unwrap());
}

#[test]
fn false_claims_over_big_literals_report_mismatch() {
    // A wrong equation between million-scale numerals is a type mismatch,
    // not a fuel error: conversion compares numerals by value.
    let big = Term::NatLit(1_000_000);
    let proof = Term::Refl(Box::new(Term::NatTy), Box::new(big.clone()));
    let claim = Term::Eq(
        Box::new(Term::NatTy),
        Box::new(big),
        Box::new(Term::NatLit(1_000_001)),
    );
    assert_eq!(
        check_closed(&Env::new(), &proof, &claim).unwrap_err(),
        "type mismatch: inferred (Eq Nat 1000000 1000000) but expected (Eq Nat 1000000 1000001)"
    );
}

#[test]
fn mismatch_errors_truncate_deep_types() {
    // A 600-deep `Pi` type would print ~15k characters unbounded; the error
    // must stay within twice the per-side limit plus framing, ending in `...`.
    let mut ty = Term::NatTy;
    for i in 0..600 {
        ty = Term::Pi(format!("x{i}"), Box::new(Term::NatTy), Box::new(ty));
    }
    // Checking and pretty-printing 600 nested binders needs more than the
    // 2 MiB test-thread stack.
    let err = on_big_stack(move || check_closed(&Env::new(), &Term::Zero, &ty).unwrap_err());
    assert!(err.starts_with("type mismatch: inferred "), "{err}");
    assert!(err.ends_with("..."), "{err}");
    assert!(err.len() <= 2 * (PP_LIMIT + 3) + 64, "{}", err.len());
}

#[test]
fn variable_operations_agree_with_name_resolution() {
    use crate::syntax::{elab_term, parse_file, RawDecl};
    fn named(source: &str, scope: &[&str]) -> Term {
        let declarations = parse_file(&format!("(check {source} Nat)")).unwrap();
        let RawDecl::Check { term, .. } = &declarations[0] else { panic!() };
        elab_term(term, &mut scope.iter().map(|s| s.to_string()).collect()).unwrap()
    }
    for template in include_str!("../tests/substitution.txt").lines()
        .filter(|s| !s.is_empty() && !s.starts_with(';'))
    {
        // Exercise every constructor at several depths, including let values
        // and domains outside the new binder, and references past the target.
        for source in [template.to_string(), format!(
            "(lam (y : __x) (let (w : __x := __x) (app {template} __a)))")]
        {
            let term = named(&source, &["__a", "__b", "__x"]);
            assert_eq!(shift(&term, 0, 2).unwrap(),
                named(&source, &["__a", "__b", "__x", "unused1", "unused2"]));
            for replacement in ["zero", "__a", "(lam (k : __a) (app __b k))"] {
                let arg = named(replacement, &["__a", "__b"]);
                let expected = named(&source.replace("__x", replacement), &["__a", "__b"]);
                assert_eq!(subst_top(&arg, &term).unwrap(), expected,
                    "substitute {replacement} in {source}");
            }
        }
    }
}
