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
fn sigma_universe_and_dependent_pair_rules() {
    let env = Env::new();
    let context = Ctx::default();

    // Pi is impredicative over Prop, but Sigma remains predicative.
    let pi_nat_empty = Term::Pi(
        "n".into(),
        Box::new(Term::NatTy),
        Box::new(Term::Empty),
    );
    let sigma_nat_empty = Term::Sigma(
        Box::new(Term::NatTy),
        Box::new(Term::Empty),
    );
    let mut remaining = fuel();
    assert_eq!(infer(&env, &context, &pi_nat_empty, &mut remaining).unwrap(), Term::Sort(0));
    let mut remaining = fuel();
    assert_eq!(infer(&env, &context, &sigma_nat_empty, &mut remaining).unwrap(), Term::Sort(1));

    // The second component is checked at the first witness substituted into
    // the dependent codomain, and projections retain that dependency.
    let sigma_eq = Term::Sigma(
        Box::new(Term::NatTy),
        Box::new(Term::Eq(
            Box::new(Term::NatTy),
            Box::new(Term::Bound(0)),
            Box::new(Term::Bound(0)),
        )),
    );
    let pair = Term::Pair(
        Box::new(sigma_eq.clone()),
        Box::new(Term::Zero),
        Box::new(Term::Refl(Box::new(Term::NatTy), Box::new(Term::Zero))),
    );
    let mut remaining = fuel();
    assert_eq!(infer(&env, &context, &pair, &mut remaining).unwrap(), sigma_eq);
    let mut remaining = fuel();
    assert_eq!(infer(&env, &context, &Term::Fst(Box::new(pair.clone())), &mut remaining).unwrap(), Term::NatTy);
    let projected_equality = Term::Eq(
        Box::new(Term::NatTy),
        Box::new(Term::Zero),
        Box::new(Term::Zero),
    );
    let mut remaining = fuel();
    let snd_ty = infer(&env, &context, &Term::Snd(Box::new(pair.clone())), &mut remaining).unwrap();
    let mut remaining = fuel();
    assert!(defeq(&env, &context, &snd_ty, &projected_equality, &mut remaining).unwrap());

    let malformed = Term::Pair(
        Box::new(sigma_eq),
        Box::new(Term::Zero),
        Box::new(Term::Star),
    );
    let mut remaining = fuel();
    assert!(infer(&env, &context, &malformed, &mut remaining).is_err());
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
fn application_accepts_convertible_domain_and_result_types() {
    let env = Env::new();
    let convertible_nat = Term::App(
        Box::new(Term::Lam(
            "A".into(),
            Box::new(Term::Sort(1)),
            Box::new(Term::Bound(0)),
        )),
        Box::new(Term::NatTy),
    );
    let identity = Term::Lam(
        "n".into(),
        Box::new(convertible_nat),
        Box::new(Term::Bound(0)),
    );
    let applied = Term::App(Box::new(identity), Box::new(Term::Zero));

    let mut remaining = fuel();
    let inferred = infer(&env, &Ctx::default(), &applied, &mut remaining).unwrap();
    let mut remaining = fuel();
    assert!(defeq(
        &env,
        &Ctx::default(),
        &inferred,
        &Term::NatTy,
        &mut remaining,
    )
    .unwrap());
    check_closed(&env, &applied, &Term::NatTy).unwrap();
}

#[test]
fn global_definitions_unfold_during_application_checking() {
    let mut env = Env::new();
    let alias = Term::Const("NatAlias".into());
    let identity = Term::Lam("n".into(), Box::new(alias.clone()), Box::new(Term::Bound(0)));
    let identity_type = Term::Pi(
        "n".into(),
        Box::new(alias.clone()),
        Box::new(alias.clone()),
    );
    env.push_def("NatAlias".into(), Term::Sort(1), Term::NatTy).unwrap();
    env.push_def("idNatAlias".into(), identity_type, identity).unwrap();

    let application = Term::App(
        Box::new(Term::Const("idNatAlias".into())),
        Box::new(Term::Zero),
    );
    check_closed(&env, &application, &alias).unwrap();
}

#[test]
fn defeq_shared_fuel_model_fixtures() {
    let env = Env::new();
    let context = Ctx::default();

    // The syntax-equality fast path succeeds even when no fuel is available.
    let mut remaining = 0;
    assert!(defeq(&env, &context, &Term::Zero, &Term::Zero, &mut remaining).unwrap());
    assert_eq!(remaining, 0);

    // Comparator debit, beta WHNF, and right WHNF share exactly five units.
    let applied = Term::App(Box::new(lam_id_nat()), Box::new(Term::Zero));
    let mut remaining = 5;
    assert!(defeq(&env, &context, &applied, &Term::Zero, &mut remaining).unwrap());
    assert_eq!(remaining, 0);

    // Binder hints are ignored after WHNF and recursive calls share the rest.
    let left = Term::Lam("x".into(), Box::new(Term::NatTy), Box::new(Term::Bound(0)));
    let right = Term::Lam("y".into(), Box::new(Term::NatTy), Box::new(Term::Bound(0)));
    let mut remaining = 4;
    assert!(defeq(&env, &context, &left, &right, &mut remaining).unwrap());
    assert_eq!(remaining, 1);

    // Compact literals and successor spines compare by value after both WHNFs.
    let mut remaining = 3;
    assert!(defeq(
        &env,
        &context,
        &Term::Succ(Box::new(Term::Zero)),
        &Term::NatLit(1),
        &mut remaining,
    )
    .unwrap());
    assert_eq!(remaining, 0);

    let mut remaining = 3;
    assert!(!defeq(&env, &context, &Term::Zero, &Term::NatLit(1), &mut remaining).unwrap());
    assert_eq!(remaining, 0);

    // A false first Sum field short-circuits before the second field's
    // deliberately fuel-expensive nested application comparison.
    let expensive_left = Term::App(
        Box::new(Term::App(Box::new(Term::Zero), Box::new(Term::Zero))),
        Box::new(Term::Zero),
    );
    let expensive_right = Term::App(
        Box::new(Term::App(Box::new(Term::Zero), Box::new(Term::Unit))),
        Box::new(Term::Zero),
    );
    let mut too_little = 3;
    assert!(defeq(&env, &context, &expensive_left, &expensive_right, &mut too_little).is_err());
    let left = Term::Sum(Box::new(Term::NatTy), Box::new(expensive_left));
    let right = Term::Sum(Box::new(Term::Unit), Box::new(expensive_right));
    let mut remaining = 6;
    assert!(!defeq(&env, &context, &left, &right, &mut remaining).unwrap());
    assert_eq!(remaining, 0);

    // Two non-syntactic equal fields consume one shared budget in order.
    let pair_left = Term::Sum(
        Box::new(Term::NatLit(1)),
        Box::new(Term::NatLit(1)),
    );
    let pair_right = Term::Sum(
        Box::new(Term::Succ(Box::new(Term::Zero))),
        Box::new(Term::Succ(Box::new(Term::Zero))),
    );
    let mut remaining = 9;
    assert!(defeq(&env, &context, &pair_left, &pair_right, &mut remaining).unwrap());
    assert_eq!(remaining, 0);
    let mut remaining = 8;
    assert!(defeq(&env, &context, &pair_left, &pair_right, &mut remaining).is_err());

    // The dependent NatRec step-type comparison audited in Lean succeeds at
    // exactly its modeled 16-unit budget, including the two motive lifts.
    let motive = Term::Lam(
        "n".into(),
        Box::new(Term::NatTy),
        Box::new(Term::Eq(
            Box::new(Term::NatTy),
            Box::new(Term::Bound(0)),
            Box::new(Term::Bound(0)),
        )),
    );
    let eq_n = Term::Eq(
        Box::new(Term::NatTy),
        Box::new(Term::Bound(0)),
        Box::new(Term::Bound(0)),
    );
    let eq_succ_n = Term::Eq(
        Box::new(Term::NatTy),
        Box::new(Term::Succ(Box::new(Term::Bound(1)))),
        Box::new(Term::Succ(Box::new(Term::Bound(1)))),
    );
    let left_step_type = Term::Pi(
        "n".into(),
        Box::new(Term::NatTy),
        Box::new(Term::Pi("ih".into(), Box::new(eq_n), Box::new(eq_succ_n))),
    );
    let motive_at_one = shift(&motive, 0, 1).unwrap();
    let motive_at_two = shift(&motive, 0, 2).unwrap();
    let right_step_type = Term::Pi(
        "n".into(),
        Box::new(Term::NatTy),
        Box::new(Term::Pi(
            "ih".into(),
            Box::new(Term::App(Box::new(motive_at_one), Box::new(Term::Bound(0)))),
            Box::new(Term::App(
                Box::new(motive_at_two),
                Box::new(Term::Succ(Box::new(Term::Bound(1)))),
            )),
        )),
    );
    let mut remaining = 16;
    assert!(defeq(&env, &context, &left_step_type, &right_step_type, &mut remaining).unwrap());
    assert_eq!(remaining, 0);
    let mut remaining = 15;
    assert!(defeq(&env, &context, &left_step_type, &right_step_type, &mut remaining).is_err());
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
fn environment_rejects_local_indices_even_when_they_alias_globals() {
    let mut env = Env::new();
    // In the resolved Lean context, Bound(0) would name T and appear to have
    // type Type(0). Environment validation must still reject it: Rust checks
    // declaration syntax with an empty local context before resolving names.
    env.push_axiom("T".into(), Term::Sort(1)).unwrap();
    assert!(env.push_axiom("bad_axiom".into(), Term::Bound(0)).is_err());
    assert!(env.lookup("bad_axiom").is_none());
    assert!(env
        .push_def("bad_def".into(), Term::Const("T".into()), Term::Bound(0))
        .is_err());
    assert!(env.lookup("bad_def").is_none());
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
fn sum_universe_uses_max_not_impredicative_pi_level() {
    let env = Env::new();
    let sum = Term::Sum(Box::new(Term::Unit), Box::new(Term::Empty));
    assert_eq!(infer(&env, &Ctx::default(), &sum, &mut fuel()).unwrap(), Term::Sort(1));
}

#[test]
fn exact_sum_injections_infer_their_annotations() {
    let env = Env::new();
    let left = Term::Inl(
        Box::new(Term::Sum(Box::new(Term::Unit), Box::new(Term::Empty))),
        Box::new(Term::Star),
    );
    let right = Term::Inr(
        Box::new(Term::Sum(Box::new(Term::Unit), Box::new(Term::NatTy))),
        Box::new(Term::Zero),
    );
    assert_eq!(infer(&env, &Ctx::default(), &left, &mut fuel()).unwrap(),
        Term::Sum(Box::new(Term::Unit), Box::new(Term::Empty)));
    assert_eq!(infer(&env, &Ctx::default(), &right, &mut fuel()).unwrap(),
        Term::Sum(Box::new(Term::Unit), Box::new(Term::NatTy)));
}

#[test]
fn exact_sumrec_checks_both_dependent_branches_and_target() {
    let env = Env::new();
    let sum = Term::Sum(Box::new(Term::NatTy), Box::new(Term::NatTy));
    let motive = Term::Lam("n".into(), Box::new(sum.clone()),
        Box::new(Term::Sort(1)));
    let left = Term::Lam("a".into(), Box::new(Term::NatTy),
        Box::new(Term::NatTy));
    let right = Term::Lam("b".into(), Box::new(Term::NatTy),
        Box::new(Term::NatTy));
    let target = Term::Inl(Box::new(sum.clone()), Box::new(Term::Zero));
    let recursor = Term::SumRec(Box::new(motive.clone()), Box::new(left),
        Box::new(right), Box::new(target.clone()));
    assert_eq!(infer(&env, &Ctx::default(), &recursor, &mut fuel()).unwrap(),
        Term::App(Box::new(motive), Box::new(target)));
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
    assert_eq!(lift(&Term::Bound(0), isize::MAX as usize).unwrap(),
        Term::Bound(isize::MAX as usize));
    assert_eq!(lift(&Term::Bound(0), isize::MAX as usize + 1).unwrap_err(),
        "variable index overflow");
    assert_eq!(shift(&Term::Bound(0), 1, -1).unwrap(), Term::Bound(0));
    let nested_outer = Term::Lam("x".into(), Box::new(Term::NatTy), Box::new(Term::Bound(2)));
    assert_eq!(shift(&nested_outer, 0, -1).unwrap(),
        Term::Lam("x".into(), Box::new(Term::NatTy), Box::new(Term::Bound(1))));
    let capture = Term::Lam("x".into(), Box::new(Term::NatTy), Box::new(Term::Bound(1)));
    assert_eq!(shift(&capture, 0, -1).unwrap_err(), "variable index overflow");
    assert_eq!(subst_top(&Term::Zero, &capture).unwrap(),
        Term::Lam("x".into(), Box::new(Term::NatTy), Box::new(Term::Zero)));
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
fn whnf_root_reduction_cases_match_the_model() {
    let env = Env::new();
    let context = Ctx::default();
    let evaluate = |term: Term| {
        let mut remaining = fuel();
        whnf(&env, &context, &term, &mut remaining).unwrap()
    };
    let opaque = |name: &str| Term::Const(name.to_string());

    // Function-head normalization and post-beta continuation share one
    // counter: app, lambda head, then the resulting zero.
    let applied = Term::App(Box::new(lam_id_nat()), Box::new(Term::Zero));
    let mut exact_fuel = 3;
    assert_eq!(whnf(&env, &context, &applied, &mut exact_fuel).unwrap(), Term::Zero);
    assert_eq!(exact_fuel, 0);
    let mut short_fuel = 2;
    assert_eq!(whnf(&env, &context, &applied, &mut short_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_fuel, 0);

    // NatRec zero follows the three modeled evaluator visits: recursor,
    // zero target, and base. The Lean evaluator theorem has the same boundary.
    let nat_rec_zero = Term::NatRec(
        Box::new(Term::Const("m".into())),
        Box::new(Term::NatLit(9)),
        Box::new(Term::Const("step".into())),
        Box::new(Term::Zero),
    );
    let mut exact_natrec_fuel = 3;
    assert_eq!(whnf(&env, &context, &nat_rec_zero, &mut exact_natrec_fuel).unwrap(), Term::NatLit(9));
    assert_eq!(exact_natrec_fuel, 0);
    let mut short_natrec_fuel = 2;
    assert_eq!(whnf(&env, &context, &nat_rec_zero, &mut short_natrec_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_natrec_fuel, 0);

    assert_eq!(evaluate(Term::App(Box::new(lam_id_nat()), Box::new(Term::Zero))), Term::Zero);
    let let_zeta = Term::Let("x".into(), Box::new(Term::NatTy), Box::new(Term::Zero), Box::new(Term::Bound(0)));
    let mut exact_let_fuel = 2;
    assert_eq!(whnf(&env, &context, &let_zeta, &mut exact_let_fuel).unwrap(), Term::Zero);
    assert_eq!(exact_let_fuel, 0);
    let mut short_let_fuel = 1;
    assert_eq!(whnf(&env, &context, &let_zeta, &mut short_let_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_let_fuel, 0);
    assert_eq!(evaluate(let_zeta), Term::Zero);
    let mut delta_env = Env::new();
    delta_env.push_def("whnf_delta_zero".into(), Term::NatTy, Term::Zero).unwrap();
    let global_delta = Term::Const("whnf_delta_zero".into());
    let mut exact_delta_fuel = 2;
    assert_eq!(whnf(&delta_env, &context, &global_delta, &mut exact_delta_fuel).unwrap(), Term::Zero);
    assert_eq!(exact_delta_fuel, 0);
    let mut short_delta_fuel = 1;
    assert_eq!(whnf(&delta_env, &context, &global_delta, &mut short_delta_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_delta_fuel, 0);
    assert_eq!(evaluate(Term::Let(
        "x".into(), Box::new(Term::NatTy), Box::new(Term::Succ(Box::new(Term::Zero))),
        Box::new(Term::Bound(0)))), Term::Succ(Box::new(Term::Zero)));
    let eqrec_refl = Term::EqRec(
        Box::new(Term::NatTy), Box::new(Term::Zero), Box::new(opaque("m")),
        Box::new(Term::NatLit(7)), Box::new(Term::Zero),
        Box::new(Term::Refl(Box::new(Term::NatTy), Box::new(Term::Zero))));
    let mut exact_eqrec_fuel = 3;
    assert_eq!(whnf(&env, &context, &eqrec_refl, &mut exact_eqrec_fuel).unwrap(), Term::NatLit(7));
    assert_eq!(exact_eqrec_fuel, 0);
    let mut short_eqrec_fuel = 2;
    assert_eq!(whnf(&env, &context, &eqrec_refl, &mut short_eqrec_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_eqrec_fuel, 0);
    assert_eq!(evaluate(eqrec_refl), Term::NatLit(7));
    let eqrec_neutral = Term::EqRec(
        Box::new(Term::NatTy), Box::new(Term::Zero), Box::new(opaque("m")),
        Box::new(Term::NatLit(7)), Box::new(Term::Zero), Box::new(opaque("h")));
    let mut exact_eqrec_neutral_fuel = 2;
    assert_eq!(whnf(&env, &context, &eqrec_neutral, &mut exact_eqrec_neutral_fuel).unwrap(), eqrec_neutral);
    assert_eq!(exact_eqrec_neutral_fuel, 0);
    let mut short_eqrec_neutral_fuel = 1;
    assert_eq!(whnf(&env, &context, &eqrec_neutral, &mut short_eqrec_neutral_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_eqrec_neutral_fuel, 0);
    assert_eq!(evaluate(eqrec_neutral.clone()), eqrec_neutral);
    let pair = Term::Pair(Box::new(opaque("S")), Box::new(Term::Zero), Box::new(Term::Star));
    let fst_pair = Term::Fst(Box::new(pair.clone()));
    let mut exact_fst_fuel = 3;
    assert_eq!(whnf(&env, &context, &fst_pair, &mut exact_fst_fuel).unwrap(), Term::Zero);
    assert_eq!(exact_fst_fuel, 0);
    let mut short_fst_fuel = 2;
    assert_eq!(whnf(&env, &context, &fst_pair, &mut short_fst_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_fst_fuel, 0);
    assert_eq!(evaluate(fst_pair), Term::Zero);
    let snd_pair = Term::Snd(Box::new(pair));
    let mut exact_snd_fuel = 3;
    assert_eq!(whnf(&env, &context, &snd_pair, &mut exact_snd_fuel).unwrap(), Term::Star);
    assert_eq!(exact_snd_fuel, 0);
    let mut short_snd_fuel = 2;
    assert_eq!(whnf(&env, &context, &snd_pair, &mut short_snd_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_snd_fuel, 0);
    assert_eq!(evaluate(snd_pair), Term::Star);
    let fst_neutral = Term::Fst(Box::new(opaque("p")));
    let mut exact_fst_neutral_fuel = 2;
    assert_eq!(whnf(&env, &context, &fst_neutral, &mut exact_fst_neutral_fuel).unwrap(), fst_neutral);
    assert_eq!(exact_fst_neutral_fuel, 0);
    let mut short_fst_neutral_fuel = 1;
    assert_eq!(whnf(&env, &context, &fst_neutral, &mut short_fst_neutral_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_fst_neutral_fuel, 0);
    let snd_neutral = Term::Snd(Box::new(opaque("p")));
    let mut exact_snd_neutral_fuel = 2;
    assert_eq!(whnf(&env, &context, &snd_neutral, &mut exact_snd_neutral_fuel).unwrap(), snd_neutral);
    assert_eq!(exact_snd_neutral_fuel, 0);
    let mut short_snd_neutral_fuel = 1;
    assert_eq!(whnf(&env, &context, &snd_neutral, &mut short_snd_neutral_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_snd_neutral_fuel, 0);
    assert_eq!(evaluate(fst_neutral.clone()), fst_neutral);
    assert_eq!(evaluate(snd_neutral.clone()), snd_neutral);
    let sum_left = Term::SumRec(
        Box::new(opaque("m")), Box::new(opaque("left")), Box::new(opaque("right")),
        Box::new(Term::Inl(Box::new(opaque("Sum")), Box::new(Term::Zero))));
    let expected_sum_left = Term::App(Box::new(opaque("left")), Box::new(Term::Zero));
    let mut exact_sum_left_fuel = 4;
    assert_eq!(whnf(&env, &context, &sum_left, &mut exact_sum_left_fuel).unwrap(), expected_sum_left);
    assert_eq!(exact_sum_left_fuel, 0);
    let mut short_sum_left_fuel = 3;
    assert_eq!(whnf(&env, &context, &sum_left, &mut short_sum_left_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_sum_left_fuel, 0);
    assert_eq!(evaluate(sum_left), expected_sum_left);
    let sum_right = Term::SumRec(
        Box::new(opaque("m")), Box::new(opaque("left")), Box::new(opaque("right")),
        Box::new(Term::Inr(Box::new(opaque("Sum")), Box::new(Term::Star))));
    let expected_sum_right = Term::App(Box::new(opaque("right")), Box::new(Term::Star));
    let mut exact_sum_right_fuel = 4;
    assert_eq!(whnf(&env, &context, &sum_right, &mut exact_sum_right_fuel).unwrap(), expected_sum_right);
    assert_eq!(exact_sum_right_fuel, 0);
    let mut short_sum_right_fuel = 3;
    assert_eq!(whnf(&env, &context, &sum_right, &mut short_sum_right_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_sum_right_fuel, 0);
    assert_eq!(evaluate(sum_right), expected_sum_right);
    let sum_neutral = Term::SumRec(
        Box::new(opaque("m")), Box::new(opaque("left")), Box::new(opaque("right")),
        Box::new(opaque("sum")));
    let mut exact_sum_neutral_fuel = 2;
    assert_eq!(whnf(&env, &context, &sum_neutral, &mut exact_sum_neutral_fuel).unwrap(), sum_neutral);
    assert_eq!(exact_sum_neutral_fuel, 0);
    let mut short_sum_neutral_fuel = 1;
    assert_eq!(whnf(&env, &context, &sum_neutral, &mut short_sum_neutral_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_sum_neutral_fuel, 0);
    assert_eq!(evaluate(sum_neutral.clone()), sum_neutral);
    let unit_rec_star = Term::UnitRec(
        Box::new(opaque("m")), Box::new(Term::NatLit(7)), Box::new(Term::Star));
    let mut exact_unitrec_fuel = 3;
    assert_eq!(whnf(&env, &context, &unit_rec_star, &mut exact_unitrec_fuel).unwrap(), Term::NatLit(7));
    assert_eq!(exact_unitrec_fuel, 0);
    let mut short_unitrec_fuel = 2;
    assert_eq!(whnf(&env, &context, &unit_rec_star, &mut short_unitrec_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_unitrec_fuel, 0);
    assert_eq!(evaluate(unit_rec_star), Term::NatLit(7));

    let motive = Box::new(opaque("m"));
    let base = Box::new(Term::NatLit(9));
    let step = Box::new(opaque("step"));
    assert_eq!(evaluate(Term::NatRec(motive.clone(), base.clone(), step.clone(), Box::new(Term::Zero))), Term::NatLit(9));
    assert_eq!(evaluate(Term::NatRec(motive.clone(), base.clone(), step.clone(), Box::new(Term::NatLit(0)))), Term::NatLit(9));
    let expected_succ = Term::App(Box::new(Term::App(step.clone(), Box::new(Term::Zero))),
        Box::new(Term::NatRec(motive.clone(), base.clone(), step.clone(), Box::new(Term::Zero))));
    let natrec_succ = Term::NatRec(motive.clone(), base.clone(), step.clone(), Box::new(Term::Succ(Box::new(Term::Zero))));
    let mut exact_natrec_succ_fuel = 5;
    assert_eq!(whnf(&env, &context, &natrec_succ, &mut exact_natrec_succ_fuel).unwrap(), expected_succ);
    assert_eq!(exact_natrec_succ_fuel, 0);
    let mut short_natrec_succ_fuel = 4;
    assert_eq!(whnf(&env, &context, &natrec_succ, &mut short_natrec_succ_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_natrec_succ_fuel, 0);
    assert_eq!(evaluate(natrec_succ), expected_succ);
    let unary_predecessor = Term::NatLit(1);
    let expected_unary_nonzero = Term::App(
        Box::new(Term::App(step.clone(), Box::new(unary_predecessor.clone()))),
        Box::new(Term::NatRec(motive.clone(), base.clone(), step.clone(), Box::new(unary_predecessor.clone()))));
    let natrec_unary_nonzero = Term::NatRec(motive.clone(), base.clone(), step.clone(),
        Box::new(Term::Succ(Box::new(unary_predecessor))));
    let mut exact_unary_nonzero_fuel = 5;
    assert_eq!(whnf(&env, &context, &natrec_unary_nonzero, &mut exact_unary_nonzero_fuel).unwrap(), expected_unary_nonzero);
    assert_eq!(exact_unary_nonzero_fuel, 0);
    let mut short_unary_nonzero_fuel = 4;
    assert_eq!(whnf(&env, &context, &natrec_unary_nonzero, &mut short_unary_nonzero_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_unary_nonzero_fuel, 0);
    assert_eq!(evaluate(natrec_unary_nonzero), expected_unary_nonzero);
    let expected_literal_succ = Term::App(Box::new(Term::App(step.clone(), Box::new(Term::NatLit(0)))),
        Box::new(Term::NatRec(motive.clone(), base.clone(), step.clone(), Box::new(Term::NatLit(0)))));
    let natrec_literal_succ = Term::NatRec(motive.clone(), base.clone(), step.clone(), Box::new(Term::NatLit(1)));
    let mut exact_literal_fuel = 5;
    assert_eq!(whnf(&env, &context, &natrec_literal_succ, &mut exact_literal_fuel).unwrap(), expected_literal_succ);
    assert_eq!(exact_literal_fuel, 0);
    let mut short_literal_fuel = 4;
    assert_eq!(whnf(&env, &context, &natrec_literal_succ, &mut short_literal_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_literal_fuel, 0);
    assert_eq!(evaluate(natrec_literal_succ), expected_literal_succ);
    let natrec_neutral = Term::NatRec(motive.clone(), base.clone(), step.clone(), Box::new(opaque("n")));
    let mut exact_natrec_neutral_fuel = 2;
    assert_eq!(whnf(&env, &context, &natrec_neutral, &mut exact_natrec_neutral_fuel).unwrap(), natrec_neutral);
    assert_eq!(exact_natrec_neutral_fuel, 0);
    let mut short_natrec_neutral_fuel = 1;
    assert_eq!(whnf(&env, &context, &natrec_neutral, &mut short_natrec_neutral_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_natrec_neutral_fuel, 0);
    assert_eq!(evaluate(natrec_neutral.clone()), natrec_neutral);
    let empty_rec_neutral = Term::EmptyRec(Box::new(opaque("m")), Box::new(opaque("p")));
    let mut exact_emptyrec_fuel = 2;
    assert_eq!(whnf(&env, &context, &empty_rec_neutral, &mut exact_emptyrec_fuel).unwrap(), empty_rec_neutral);
    assert_eq!(exact_emptyrec_fuel, 0);
    let mut short_emptyrec_fuel = 1;
    assert_eq!(whnf(&env, &context, &empty_rec_neutral, &mut short_emptyrec_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_emptyrec_fuel, 0);
    assert_eq!(evaluate(empty_rec_neutral), Term::EmptyRec(Box::new(opaque("m")), Box::new(opaque("p"))));

    let unit_rec_neutral = Term::UnitRec(Box::new(opaque("m")), Box::new(opaque("p")), Box::new(opaque("u")));
    let mut exact_unit_neutral_fuel = 2;
    assert_eq!(whnf(&env, &context, &unit_rec_neutral, &mut exact_unit_neutral_fuel).unwrap(), unit_rec_neutral);
    assert_eq!(exact_unit_neutral_fuel, 0);
    let mut short_unit_neutral_fuel = 1;
    assert_eq!(whnf(&env, &context, &unit_rec_neutral, &mut short_unit_neutral_fuel).unwrap_err(), "reduction fuel exhausted");
    assert_eq!(short_unit_neutral_fuel, 0);
    assert_eq!(evaluate(unit_rec_neutral.clone()), unit_rec_neutral);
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
fn pp_prints_ts_shaped_terms() {
    // The pretty-printer speaks surface shapes: calls apply, binders use
    // arrows, and lam/pi stay distinct through the escape forms.
    assert_eq!(pp(&lam_id_nat()), "lam((n: Nat) => n)");
    assert_eq!(
        pp(&Term::Pi("n".to_string(), Box::new(Term::NatTy), Box::new(Term::NatTy))),
        "pi((n: Nat) => Nat)"
    );
    assert_eq!(
        pp(&Term::App(
            Box::new(Term::App(Box::new(Term::Const("f".to_string())), Box::new(Term::Zero))),
            Box::new(Term::Zero)
        )),
        "f(zero)(zero)"
    );
    assert_eq!(
        pp(&Term::Let(
            "x".to_string(),
            Box::new(Term::NatTy),
            Box::new(Term::Zero),
            Box::new(Term::Bound(0))
        )),
        "let x: Nat = zero; x"
    );
    assert_eq!(
        pp(&Term::Sigma(Box::new(Term::NatTy), Box::new(Term::Bound(0)))),
        "Sigma((_: Nat) => _)"
    );
    assert_eq!(pp(&Term::Bound(5)), "$5");
}

#[test]
fn variable_operations_agree_with_name_resolution() {
    use crate::syntax::{elab_term, RawDecl};
    fn named(source: &str, scope: &[&str]) -> Term {
        let declarations = crate::ts_syntax::parse_file(&format!("check({source}): Nat;")).unwrap();
        let RawDecl::Check { term, .. } = &declarations[0] else { panic!() };
        elab_term(term, &mut scope.iter().map(|s| s.to_string()).collect()).unwrap()
    }
    for template in include_str!("../tests/substitution.txt").lines()
        .filter(|s| !s.is_empty() && !s.starts_with("//"))
    {
        // Exercise every constructor at several depths, including let values
        // and domains outside the new binder, and references past the target.
        for source in [template.to_string(), format!(
            "(y: __x) => let w: __x = __x; app({template}, __a)")]
        {
            let term = named(&source, &["__a", "__b", "__x"]);
            let original_scope = ["__a", "__b", "__x"];
            for cutoff in 0..=2 {
                for amount in 1..=2 {
                    let mut shifted_scope: Vec<String> = original_scope[..original_scope.len() - cutoff]
                        .iter().map(|s| (*s).to_string()).collect();
                    shifted_scope.extend((0..amount).map(|i| format!("unused{i}")));
                    shifted_scope.extend(original_scope[original_scope.len() - cutoff..]
                        .iter().map(|s| (*s).to_string()));
                    let shifted_scope: Vec<&str> = shifted_scope.iter().map(String::as_str).collect();
                    assert_eq!(shift(&term, cutoff, amount as isize).unwrap(),
                        named(&source, &shifted_scope),
                        "shift by {amount} at cutoff {cutoff} in {source}");
                }
            }
            for replacement in ["zero", "__a", "lam((k: __a) => app(__b, k))"] {
                let arg = named(replacement, &["__a", "__b"]);
                let expected = named(&source.replace("__x", replacement), &["__a", "__b"]);
                assert_eq!(subst_top(&arg, &term).unwrap(), expected,
                    "substitute {replacement} in {source}");
            }
        }
    }
}
