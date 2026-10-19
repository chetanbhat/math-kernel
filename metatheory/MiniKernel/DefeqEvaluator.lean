import MiniKernel.WhnfEvaluator

/-!
A total Lean model of Rust's definitional comparison on index-safe inputs. It
models successful and fuel-exhausted runs, and carries remaining shared fuel
so sequential recursive calls follow Rust's mutable-fuel behavior. Rust API
errors caused by machine-index arithmetic are outside this comparison model.
-/

namespace MiniKernel.PortCorrespondence

structure RustDefeqFuelResult (fuel : Nat) where
  equal : Bool
  remaining : Fin (fuel + 1)

namespace RustDefeqFuelResult

def weakenTo {fuel targetFuel : Nat} (result : RustDefeqFuelResult fuel)
    (hbound : fuel ≤ targetFuel) : RustDefeqFuelResult targetFuel :=
  ⟨result.equal, ⟨result.remaining.val, by omega⟩⟩

end RustDefeqFuelResult

/-- Rust's iterative numeral recognizer, including the `u64` overflow bound.
The unbounded mathematical interpretation remains `rustNatValue`. -/
def rustNatValueU64 (term : RustTerm) : Option Nat := do
  let value ← rustNatValue term
  if value ≤ 18446744073709551615 then some value else none

/-- Every term accepted by the bounded numeral recognizer is scoped at any
depth. The recognizer accepts only zero, compact literals, and their successors. -/
theorem rustNatValueU64_scoped
    {contextDepth : Nat} {term : RustTerm} {value : Nat}
    (hvalue : rustNatValueU64 term = some value) :
    MiniKernel.Scoped contextDepth (erase term) := by
  induction term generalizing value with
  | zero => simp [rustNatValueU64, rustNatValue, erase, MiniKernel.Scoped] at hvalue ⊢
  | natLit number => simp [rustNatValueU64, rustNatValue, erase, MiniKernel.Scoped] at hvalue ⊢
  | succ predecessor ih =>
      unfold rustNatValueU64 at hvalue
      cases hnat : rustNatValue predecessor with
      | none => simp [rustNatValue, hnat] at hvalue
      | some number =>
          by_cases hbound : number + 1 ≤ 18446744073709551615
          · simp [rustNatValue, hnat, hbound] at hvalue
            cases hvalue
            have hpredBound : number ≤ 18446744073709551615 := by omega
            have hpredValue : rustNatValueU64 predecessor = some number := by
              simp [rustNatValueU64, hnat, hpredBound]
            change MiniKernel.Scoped contextDepth (.succ (erase predecessor))
            simp only [MiniKernel.Scoped]
            exact ih hpredValue
          · simp [rustNatValue, hnat, hbound] at hvalue
  | _ => simp [rustNatValueU64, rustNatValue] at hvalue

/-- Runtime local definitions do not change a term accepted by the bounded
numeral recognizer, since its syntax contains no variables. -/
theorem instantiateRuntimeTerm_erase_of_rustNatValueU64
    (context : RustRuntimeContext) {term : RustTerm} {value : Nat}
    (hvalue : rustNatValueU64 term = some value) :
    instantiateRuntimeTerm context (erase term) = erase term := by
  induction term generalizing value with
  | zero =>
      exact instantiateRuntimeTerm_of_scoped_zero context _ (by simp [erase, MiniKernel.Scoped])
  | natLit _ =>
      exact instantiateRuntimeTerm_of_scoped_zero context _ (by simp [erase, MiniKernel.Scoped])
  | succ predecessor ih =>
      unfold rustNatValueU64 at hvalue
      cases hnat : rustNatValue predecessor with
      | none => simp [rustNatValue, hnat] at hvalue
      | some number =>
          by_cases hbound : Nat.succ number ≤ 18446744073709551615
          · simp [rustNatValue, hnat, hbound] at hvalue
            cases hvalue
            have hpredBound : number ≤ 18446744073709551615 := by omega
            have hpredValue : rustNatValueU64 predecessor = some number := by
              simp [rustNatValueU64, hnat, hpredBound]
            rw [instantiateRuntimeTerm, erase, instantiateRuntimeTermAux_succ]
            exact congrArg MiniKernel.Term.succ (ih hpredValue)
          · simp [rustNatValue, hnat, hbound] at hvalue
  | _ => simp [rustNatValueU64, rustNatValue] at hvalue

/-- Values accepted by Rust's bounded numeral fast path denote the matching
canonical Lean numeral. The machine bound affects acceptance, not meaning. -/
theorem rustNatValueU64_toConv {term : RustTerm} {value : Nat}
    (hvalue : rustNatValueU64 term = some value) :
    MiniKernel.DependentPi.Conv (erase term)
      (MiniKernel.DependentPi.unaryNumeral value) := by
  unfold rustNatValueU64 at hvalue
  cases hnat : rustNatValue term with
  | none => simp [hnat] at hvalue
  | some number =>
      by_cases hbound : number ≤ 18446744073709551615
      · simp [hnat, hbound] at hvalue
        cases hvalue
        exact rustNatValue_toConv hnat
      · simp [hnat, hbound] at hvalue

/-- Equal values accepted by the bounded numeric fast path are convertible,
provided the compared terms are scoped. -/
theorem rustNatValueU64_sameValue_scopedConv
    {contextDepth : Nat} {left right : RustTerm} {value : Nat}
    (hleftValue : rustNatValueU64 left = some value)
    (hrightValue : rustNatValueU64 right = some value)
    (hleftScoped : MiniKernel.Scoped contextDepth (erase left))
    (hrightScoped : MiniKernel.Scoped contextDepth (erase right)) :
    MiniKernel.DependentPi.ScopedConv contextDepth (erase left) (erase right) := by
  have hleftConv := rustNatValueU64_toConv hleftValue
  have hrightConv := rustNatValueU64_toConv hrightValue
  exact ⟨MiniKernel.DependentPi.Conv.trans hleftConv
      (MiniKernel.DependentPi.Conv.symm hrightConv), hleftScoped, hrightScoped⟩

mutual

/-- Run the ordered recursive field comparisons with one shared fuel budget.
An empty field list succeeds without consuming fuel, just like sequential
short-circuit conjunction after all fields have matched. -/
def rustDefeqFields (context : RustRuntimeContext) (environment : RustEnvironment) :
    (fuel : Nat) → List (RustTerm × RustTerm) → Option (RustDefeqFuelResult fuel)
  | fuel, [] => some ⟨true, ⟨fuel, by omega⟩⟩
  | fuel, (left, right) :: rest =>
      match rustDefeqFuel context environment fuel left right with
      | none => none
      | some firstResult =>
          if firstResult.equal then
            match rustDefeqFields context environment firstResult.remaining.val rest with
            | none => none
            | some restResult =>
                some (RustDefeqFuelResult.weakenTo restResult (by
                  have hfirst := firstResult.remaining.isLt
                  have hrest := restResult.remaining.isLt
                  omega))
          else
            some firstResult
termination_by fuel fields => (fuel, 1, fields.length)
decreasing_by
  · exact Prod.Lex.right fuel (Prod.Lex.left 0 (rest.length + 1) (by omega))
  · have hfirst := firstResult.remaining.isLt
    by_cases hlt : firstResult.remaining.val < fuel
    · simp only [List.length_cons]
      exact Prod.Lex.left (1, rest.length) (1, rest.length + 1) hlt
    · have heq : firstResult.remaining.val = fuel := by omega
      rw [heq]
      simp only [List.length_cons]
      exact Prod.Lex.right fuel (Prod.Lex.right 1 (by simp))

/-- Fuelled counterpart of Rust `defeq`. Exact syntax succeeds before the
fuel check. Otherwise it spends one unit, runs both WHNFs sequentially, applies
the numeral fast paths, then compares matching constructors recursively. -/
def rustDefeqFuel (context : RustRuntimeContext) (environment : RustEnvironment) :
    (fuel : Nat) → RustTerm → RustTerm → Option (RustDefeqFuelResult fuel)
  | fuel, left, right =>
      if left == right then
        some ⟨true, ⟨fuel, by omega⟩⟩
      else
        match fuel with
        | 0 => none
        | fuel + 1 =>
            match rustWhnfFuel context environment fuel left with
            | none => none
            | some leftResult =>
                match rustWhnfFuel context environment leftResult.remaining.val right with
                | none => none
                | some rightResult =>
                    let remaining := rightResult.remaining.val
                    if leftResult.term == rightResult.term then
                      some ⟨true, ⟨remaining, by
                        have hleft := leftResult.remaining.isLt
                        have hright := rightResult.remaining.isLt
                        omega⟩⟩
                    else
                      match rustNatValueU64 leftResult.term, rustNatValueU64 rightResult.term with
                      | some leftValue, some rightValue =>
                          some ⟨leftValue == rightValue, ⟨remaining, by
                            have hleft := leftResult.remaining.isLt
                            have hright := rightResult.remaining.isLt
                            omega⟩⟩
                      | _, _ =>
                          match leftResult.term, rightResult.term with
                          | .succ predecessor, .natLit number =>
                              if number == 0 then
                                some ⟨false, ⟨remaining, by
                                  have hleft := leftResult.remaining.isLt
                                  have hright := rightResult.remaining.isLt
                                  omega⟩⟩
                              else
                                match rustDefeqFuel context environment remaining predecessor
                                    (.natLit (number - 1)) with
                                | none => none
                                | some result =>
                                    some (RustDefeqFuelResult.weakenTo result (by
                                      have hleft := leftResult.remaining.isLt
                                      have hright := rightResult.remaining.isLt
                                      omega))
                          | .natLit number, .succ predecessor =>
                              if number == 0 then
                                some ⟨false, ⟨remaining, by
                                  have hleft := leftResult.remaining.isLt
                                  have hright := rightResult.remaining.isLt
                                  omega⟩⟩
                              else
                                match rustDefeqFuel context environment remaining
                                    (.natLit (number - 1)) predecessor with
                                | none => none
                                | some result =>
                                    some (RustDefeqFuelResult.weakenTo result (by
                                      have hleft := leftResult.remaining.isLt
                                      have hright := rightResult.remaining.isLt
                                      omega))
                          | .app f1 a1, .app f2 a2 =>
                              match rustDefeqFields context environment remaining
                                  [(f1, f2), (a1, a2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .lam _ domain1 body1, .lam _ domain2 body2
                          | .pi _ domain1 body1, .pi _ domain2 body2 =>
                              match rustDefeqFuel context environment remaining domain1 domain2 with
                              | none => none
                              | some domainResult =>
                                  if domainResult.equal then
                                    match rustDefeqFuel
                                      ({ ty := domain1, value := none } :: context) environment
                                      domainResult.remaining.val body1 body2 with
                                    | none => none
                                    | some bodyResult =>
                                        some (RustDefeqFuelResult.weakenTo bodyResult (by
                                          have hleft := leftResult.remaining.isLt
                                          have hright := rightResult.remaining.isLt
                                          have hdomain := domainResult.remaining.isLt
                                          have hbody := bodyResult.remaining.isLt
                                          omega))
                                  else
                                    some (RustDefeqFuelResult.weakenTo domainResult (by
                                      have hleft := leftResult.remaining.isLt
                                      have hright := rightResult.remaining.isLt
                                      omega))
                          | .succ number1, .succ number2
                          | .fst number1, .fst number2
                          | .snd number1, .snd number2 =>
                              match rustDefeqFuel context environment remaining number1 number2 with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .sigma domain1 codomain1, .sigma domain2 codomain2 =>
                              match rustDefeqFuel context environment remaining domain1 domain2 with
                              | none => none
                              | some domainResult =>
                                  if domainResult.equal then
                                    match rustDefeqFuel
                                      ({ ty := domain1, value := none } :: context) environment
                                      domainResult.remaining.val codomain1 codomain2 with
                                    | none => none
                                    | some codomainResult =>
                                        some (RustDefeqFuelResult.weakenTo codomainResult (by
                                          have hleft := leftResult.remaining.isLt
                                          have hright := rightResult.remaining.isLt
                                          have hdomain := domainResult.remaining.isLt
                                          have hcodomain := codomainResult.remaining.isLt
                                          omega))
                                  else
                                    some (RustDefeqFuelResult.weakenTo domainResult (by
                                      have hleft := leftResult.remaining.isLt
                                      have hright := rightResult.remaining.isLt
                                      omega))
                          | .natRec m1 z1 s1 n1, .natRec m2 z2 s2 n2 =>
                              match rustDefeqFields context environment remaining [(m1,m2),(z1,z2),(s1,s2),(n1,n2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .eq a1 x1 y1, .eq a2 x2 y2 =>
                              match rustDefeqFields context environment remaining [(a1,a2),(x1,x2),(y1,y2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .refl a1 x1, .refl a2 x2 =>
                              match rustDefeqFields context environment remaining [(a1,a2),(x1,x2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .eqRec a1 l1 m1 h1 x1 e1, .eqRec a2 l2 m2 h2 x2 e2 =>
                              match rustDefeqFields context environment remaining [(a1,a2),(l1,l2),(m1,m2),(h1,h2),(x1,x2),(e1,e2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .emptyRec m1 h1, .emptyRec m2 h2 =>
                              match rustDefeqFields context environment remaining [(m1,m2),(h1,h2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .unitRec m1 h1 u1, .unitRec m2 h2 u2 =>
                              match rustDefeqFields context environment remaining [(m1,m2),(h1,h2),(u1,u2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .sum a1 b1, .sum a2 b2 =>
                              match rustDefeqFields context environment remaining [(a1,a2),(b1,b2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .pair s1 a1 b1, .pair s2 a2 b2 =>
                              match rustDefeqFields context environment remaining [(s1,s2),(a1,a2),(b1,b2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .inl s1 a1, .inl s2 a2
                          | .inr s1 a1, .inr s2 a2 =>
                              match rustDefeqFields context environment remaining [(s1,s2),(a1,a2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | .sumRec m1 l1 r1 s1, .sumRec m2 l2 r2 s2 =>
                              match rustDefeqFields context environment remaining [(m1,m2),(l1,l2),(r1,r2),(s1,s2)] with
                              | none => none
                              | some result =>
                                  some (RustDefeqFuelResult.weakenTo result (by
                                    have hleft := leftResult.remaining.isLt
                                    have hright := rightResult.remaining.isLt
                                    omega))
                          | _, _ => some ⟨false, ⟨remaining, by
                              have hleft := leftResult.remaining.isLt
                              have hright := rightResult.remaining.isLt
                              omega⟩⟩
termination_by fuel _ _ => (fuel, 0, 0)
decreasing_by
  all_goals
    simp_wf
    omega

end

/-- Transfer soundness from an exact branch result to any successful result
record for the same deterministic evaluator call. -/
theorem rustDefeqFuel_actualResult_of_soundStep
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {fuel : Nat} {left right : RustTerm}
    {expected actual : RustDefeqFuelResult fuel}
    {contextDepth : Nat}
    (heval : rustDefeqFuel context environment fuel left right = some actual)
    (hstep : rustDefeqFuel context environment fuel left right = some expected ∧
      MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)))
    (hexpected : expected.equal = true) :
    actual.equal = true ∧
      MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hrecord := Option.some.inj (heval.symm.trans hstep.1)
  exact ⟨by rw [hrecord]; exact hexpected, hstep.2⟩

/-- The modeled numeric branch returns true when both successful WHNFs are
recognized as the same bounded numeral value. This connects comparator
control flow to the scoped-conversion lemma above. -/
theorem rustDefeqFuel_numericFastPath
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {fuel : Nat} {left right : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {value : Nat}
    (hsyntax : left ≠ right)
    (hnormalSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context environment fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context environment leftResult.remaining.val right =
      some rightResult)
    (hleftValue : rustNatValueU64 leftResult.term = some value)
    (hrightValue : rustNatValueU64 rightResult.term = some value) :
    rustDefeqFuel context environment (fuel + 1) left right =
      some ⟨true, ⟨rightResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        omega⟩⟩ := by
  rw [rustDefeqFuel.eq_2]
  simp [beq_iff_eq, hsyntax, hnormalSyntax, hleftWhnf, hrightWhnf,
    hleftValue, hrightValue]

/-- On scoped terms, the modeled numeric branch both returns true and proves
scoped conversion of its inputs. -/
theorem rustDefeqFuel_numericFastPath_sound
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {fuel : Nat} {left right : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {value : Nat}
    (hsyntax : left ≠ right)
    (hleftWhnf : rustWhnfFuel context environment fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context environment leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = left)
    (hrightShape : rightResult.term = right)
    (hleftValue : rustNatValueU64 left = some value)
    (hrightValue : rustNatValueU64 right = some value)
    (hleftScoped : MiniKernel.Scoped context.length (erase left))
    (hrightScoped : MiniKernel.Scoped context.length (erase right)) :
    (rustDefeqFuel context environment (fuel + 1) left right =
      some ⟨true, ⟨rightResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv context.length (erase left) (erase right) := by
  have hnormalSyntax : leftResult.term ≠ rightResult.term := by
    simpa [hleftShape, hrightShape] using hsyntax
  have hleftResultValue : rustNatValueU64 leftResult.term = some value := by
    simpa [hleftShape] using hleftValue
  have hrightResultValue : rustNatValueU64 rightResult.term = some value := by
    simpa [hrightShape] using hrightValue
  exact ⟨rustDefeqFuel_numericFastPath context environment hsyntax hnormalSyntax
    hleftWhnf hrightWhnf hleftResultValue hrightResultValue,
    rustNatValueU64_sameValue_scopedConv hleftValue hrightValue hleftScoped hrightScoped⟩

/-- The numeric branch remains sound when WHNF changes its inputs: the two
evaluator traces connect the sources to recognized numeral results, which are
convertible by value even after runtime local definitions are applied. -/
theorem rustDefeqFuel_numericFastPath_normalized_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {value : Nat}
    (hsyntax : left ≠ right)
    (hnormalSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftValue : rustNatValueU64 leftResult.term = some value)
    (hrightValue : rustNatValueU64 rightResult.term = some value)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftResultScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (erase leftResult.term))
    (hrightResultScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (erase rightResult.term)) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨rightResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left leftResult.term :=
    rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right rightResult.term :=
    rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftSourceConv := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightSourceConv := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hmiddleConv := rustNatValueU64_sameValue_scopedConv
    hleftValue hrightValue hleftResultScoped hrightResultScoped
  have hmiddleInstConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase leftResult.term))
      (instantiateRuntimeTerm context (erase rightResult.term)) := by
    rw [instantiateRuntimeTerm_erase_of_rustNatValueU64 context hleftValue,
      instantiateRuntimeTerm_erase_of_rustNatValueU64 context hrightValue]
    exact hmiddleConv.1
  exact ⟨rustDefeqFuel_numericFastPath context [] hsyntax hnormalSyntax
      hleftWhnf hrightWhnf hleftValue hrightValue,
    ⟨MiniKernel.DependentPi.Conv.trans hleftSourceConv.1
        (MiniKernel.DependentPi.Conv.trans hmiddleInstConv
          (MiniKernel.DependentPi.Conv.symm hrightSourceConv.1)),
      hleftScoped, hrightScoped⟩⟩

/-- When the two successful WHNF runs reach the same term, the modeled
comparator takes its post-WHNF syntax fast path and returns true. -/
theorem rustDefeqFuel_commonWhnfTarget
    (context : RustRuntimeContext)
    {fuel : Nat} {left right common : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    (hsyntax : left ≠ right)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = common)
    (hrightShape : rightResult.term = common) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨rightResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        omega⟩⟩ := by
  rw [rustDefeqFuel.eq_2]
  simp [beq_iff_eq, hsyntax, hleftWhnf, hrightWhnf, hleftShape, hrightShape]

/-- Characterize any successful result in the common-WHNF branch. This lets
the mutual soundness invariant consume evaluator results abstractly instead
of requiring callers to predict the returned record. -/
theorem rustDefeqFuel_commonWhnfTarget_success_result
    (context : RustRuntimeContext)
    {fuel : Nat} {left right common : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = common)
    (hrightShape : rightResult.term = common)
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result = ⟨true, ⟨rightResult.remaining.val, by
      have hleftBound := leftResult.remaining.isLt
      have hrightBound := rightResult.remaining.isLt
      omega⟩⟩ := by
  have hmodel := rustDefeqFuel_commonWhnfTarget context hsyntax
    hleftWhnf hrightWhnf hleftShape hrightShape
  exact Option.some.inj (heval.symm.trans hmodel)

/-- Complete soundness statement for the positive-fuel common-WHNF case,
using only an actual successful result and the two source-scope premises. -/
theorem rustDefeqFuel_commonWhnfTarget_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right common : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = common)
    (hrightShape : rightResult.term = common)
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hrecord := rustDefeqFuel_commonWhnfTarget_success_result context hsyntax
    hleftWhnf hrightWhnf hleftShape hrightShape heval
  have hconversion := rustWhnfFuel_commonTarget_instantiated_scopedConv
    context hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
  have hmodel := rustDefeqFuel_commonWhnfTarget context hsyntax
    hleftWhnf hrightWhnf hleftShape hrightShape
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval
    ⟨hmodel, hconversion⟩ rfl

/-- The post-WHNF syntax fast path is sound for scoped inputs: its true result
and the evaluator traces to the common target jointly establish ScopedConv. -/
theorem rustDefeqFuel_commonWhnfTarget_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right common : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    (hsyntax : left ≠ right)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = common)
    (hrightShape : rightResult.term = common) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨rightResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  exact ⟨rustDefeqFuel_commonWhnfTarget context hsyntax hleftWhnf hrightWhnf
      hleftShape hrightShape,
    rustWhnfFuel_commonTarget_instantiated_scopedConv context hleftScoped hrightScoped
      hleftWhnf hrightWhnf hleftShape hrightShape⟩

/-- Unscoped form of the common-WHNF-target case in the mutual soundness
induction. -/
theorem rustDefeqFuel_commonWhnfTarget_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right common : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = common)
    (hrightShape : rightResult.term = common) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left common := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right common := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  exact MiniKernel.DependentPi.Conv.trans hleftTrace.empty_instantiated_conv
    (MiniKernel.DependentPi.Conv.symm hrightTrace.empty_instantiated_conv)

/-- Unscoped semantic conversion for the equal-numeral fast path. The bounded
recognizer's accepted numeral syntax is unchanged by runtime instantiation. -/
theorem rustDefeqFuel_numericFastPath_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {leftValue rightValue : Nat}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftValue : rustNatValueU64 leftResult.term = some leftValue)
    (hrightValue : rustNatValueU64 rightResult.term = some rightValue)
    (hvalues : leftValue = rightValue) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left leftResult.term :=
    rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right rightResult.term :=
    rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftNumber := rustNatValueU64_toConv hleftValue
  have hrightNumber := rustNatValueU64_toConv hrightValue
  have hleftNumberInst : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase leftResult.term))
      (MiniKernel.DependentPi.unaryNumeral leftValue) := by
    rw [instantiateRuntimeTerm_erase_of_rustNatValueU64 context hleftValue]
    exact hleftNumber
  have hrightNumberInst : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase rightResult.term))
      (MiniKernel.DependentPi.unaryNumeral rightValue) := by
    rw [instantiateRuntimeTerm_erase_of_rustNatValueU64 context hrightValue]
    exact hrightNumber
  have hrightNumberSame : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase rightResult.term))
      (MiniKernel.DependentPi.unaryNumeral leftValue) := by
    simpa [hvalues] using hrightNumberInst
  exact MiniKernel.DependentPi.Conv.trans hleftTrace.empty_instantiated_conv
    (MiniKernel.DependentPi.Conv.trans hleftNumberInst
      (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.symm hrightNumberSame)
        (MiniKernel.DependentPi.Conv.symm hrightTrace.empty_instantiated_conv)))

/-- Canonical conversion used when a compact numeral meets a unary successor. -/
theorem natLitSucc_compact_conv (number : Nat) (hnumber : number ≠ 0) :
    MiniKernel.DependentPi.Conv (.succ (.natLit (number - 1))) (.natLit number) := by
  have hroundTrip : number - 1 + 1 = number := by omega
  simpa [hroundTrip] using
    MiniKernel.DependentPi.Conv.symm (MiniKernel.DependentPi.Conv.natLitSucc (number - 1))

/-- Unscoped conversion for the unary-successor versus compact-numeral
branch, composed from its recursive predecessor comparison. -/
theorem rustDefeqFuel_succNatLitBranch_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .succ predecessor)
    (hrightShape : rightResult.term = .natLit number)
    (hrightValue : rustNatValueU64 rightResult.term = some number)
    (hnumber : number ≠ 0)
    (hpredecessorConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase predecessor))
      (instantiateRuntimeTerm context (erase (.natLit (number - 1))))) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hpredecessorValue : rustNatValueU64 (.natLit (number - 1)) = some (number - 1) := by
    have hbound : number ≤ 18446744073709551615 := by
      simpa [hrightShape, rustNatValueU64, rustNatValue] using hrightValue
    simp [rustNatValueU64, rustNatValue]
    omega
  have hpredecessorConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase predecessor)) (.natLit (number - 1)) := by
    rw [instantiateRuntimeTerm_erase_of_rustNatValueU64 context hpredecessorValue] at hpredecessorConv
    simpa [erase] using hpredecessorConv
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left leftResult.term :=
    rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right rightResult.term :=
    rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.succ (instantiateRuntimeTerm context (erase predecessor))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ]
      using hleftTrace.empty_instantiated_conv
  have hrightInst : instantiateRuntimeTerm context (erase rightResult.term) = .natLit number := by
    have hvalue : rustNatValueU64 (.natLit number) = some number := by
      simpa [hrightShape] using hrightValue
    rw [hrightShape]
    simpa [erase] using instantiateRuntimeTerm_erase_of_rustNatValueU64 context hvalue
  have hrightOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right)) (.natLit number) := by
    have htrace := hrightTrace.empty_instantiated_conv
    rw [hrightInst] at htrace
    exact htrace
  exact MiniKernel.DependentPi.Conv.trans hleftOuter
    (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.succ hpredecessorConv)
      (MiniKernel.DependentPi.Conv.trans (natLitSucc_compact_conv number hnumber)
        (MiniKernel.DependentPi.Conv.symm hrightOuter)))

/-- Mirror branch for a compact numeral compared with a unary successor. -/
theorem rustDefeqFuel_natLitSuccBranch_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .natLit number)
    (hrightShape : rightResult.term = .succ predecessor)
    (hleftValue : rustNatValueU64 leftResult.term = some number)
    (hnumber : number ≠ 0)
    (hpredecessorConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase (.natLit (number - 1))))
      (instantiateRuntimeTerm context (erase predecessor))) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hpredecessorValue : rustNatValueU64 (.natLit (number - 1)) = some (number - 1) := by
    have hbound : number ≤ 18446744073709551615 := by
      simpa [hleftShape, rustNatValueU64, rustNatValue] using hleftValue
    simp [rustNatValueU64, rustNatValue]
    omega
  have hpredecessorConv : MiniKernel.DependentPi.Conv
      (.natLit (number - 1)) (instantiateRuntimeTerm context (erase predecessor)) := by
    rw [instantiateRuntimeTerm_erase_of_rustNatValueU64 context hpredecessorValue] at hpredecessorConv
    simpa [erase] using hpredecessorConv
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left leftResult.term :=
    rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right rightResult.term :=
    rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftInst : instantiateRuntimeTerm context (erase leftResult.term) = .natLit number := by
    have hvalue : rustNatValueU64 (.natLit number) = some number := by
      simpa [hleftShape] using hleftValue
    rw [hleftShape]
    simpa [erase] using instantiateRuntimeTerm_erase_of_rustNatValueU64 context hvalue
  have hleftOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left)) (.natLit number) := by
    have htrace := hleftTrace.empty_instantiated_conv
    rw [hleftInst] at htrace
    exact htrace
  have hrightOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.succ (instantiateRuntimeTerm context (erase predecessor))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ]
      using hrightTrace.empty_instantiated_conv
  exact MiniKernel.DependentPi.Conv.trans hleftOuter
    (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.symm
        (natLitSucc_compact_conv number hnumber))
      (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.succ hpredecessorConv)
        (MiniKernel.DependentPi.Conv.symm hrightOuter)))

/-- Control-flow result for a unary successor compared with a compact
numeral when the bounded fast path cannot recognize the successor. -/
theorem rustDefeqFuel_succNatLitBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {firstResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .succ predecessor)
    (hrightShape : rightResult.term = .natLit number)
    (hleftValue : rustNatValueU64 leftResult.term = none)
    (hrightValue : rustNatValueU64 rightResult.term = some number)
    (hnumber : number ≠ 0)
    (hrecursive : rustDefeqFuel context [] rightResult.remaining.val predecessor
      (.natLit (number - 1)) = some firstResult) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some (RustDefeqFuelResult.weakenTo firstResult (by
        have hleft := leftResult.remaining.isLt
        have hright := rightResult.remaining.isLt
        omega)) := by
  have hleftValue' : rustNatValueU64 (.succ predecessor) = none := by
    simpa [hleftShape] using hleftValue
  have hrightValue' : rustNatValueU64 (.natLit number) = some number := by
    simpa [hrightShape] using hrightValue
  rw [rustDefeqFuel.eq_2]
  simp [beq_iff_eq, hsyntax, hleftWhnf, hrightWhnf,
    hleftShape, hrightShape, hleftValue', hrightValue', hnumber,
    hrecursive, RustDefeqFuelResult.weakenTo]

/-- Mirror control-flow result for a compact numeral compared with a unary
successor when the bounded fast path cannot recognize the successor. -/
theorem rustDefeqFuel_natLitSuccBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {firstResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .natLit number)
    (hrightShape : rightResult.term = .succ predecessor)
    (hleftValue : rustNatValueU64 leftResult.term = some number)
    (hrightValue : rustNatValueU64 rightResult.term = none)
    (hnumber : number ≠ 0)
    (hrecursive : rustDefeqFuel context [] rightResult.remaining.val
      (.natLit (number - 1)) predecessor = some firstResult) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some (RustDefeqFuelResult.weakenTo firstResult (by
        have hleft := leftResult.remaining.isLt
        have hright := rightResult.remaining.isLt
        omega)) := by
  have hleftValue' : rustNatValueU64 (.natLit number) = some number := by
    simpa [hleftShape] using hleftValue
  have hrightValue' : rustNatValueU64 (.succ predecessor) = none := by
    simpa [hrightShape] using hrightValue
  rw [rustDefeqFuel.eq_2]
  simp [beq_iff_eq, hsyntax, hleftWhnf, hrightWhnf,
    hleftShape, hrightShape, hleftValue', hrightValue', hnumber,
    hrecursive, RustDefeqFuelResult.weakenTo]

/-- The mutual induction's successful successor-versus-compact-numeral case
is reduced to the predecessor conversion supplied by its induction
hypothesis. -/
theorem rustDefeqFuel_succNatLit_success_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {firstResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .succ predecessor)
    (hrightShape : rightResult.term = .natLit number)
    (hleftValue : rustNatValueU64 leftResult.term = none)
    (hrightValue : rustNatValueU64 rightResult.term = some number)
    (hnumber : number ≠ 0)
    (hrecursive : rustDefeqFuel context [] rightResult.remaining.val predecessor
      (.natLit (number - 1)) = some firstResult)
    (hrecursiveTrue : firstResult.equal = true)
    (hih : ∀ {subResult : RustDefeqFuelResult rightResult.remaining.val},
      rustDefeqFuel context [] rightResult.remaining.val predecessor
        (.natLit (number - 1)) = some subResult → subResult.equal = true →
      MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase predecessor))
      (instantiateRuntimeTerm context (erase (.natLit (number - 1))))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some (RustDefeqFuelResult.weakenTo firstResult (by
        have hleft := leftResult.remaining.isLt
        have hright := rightResult.remaining.isLt
        omega))) ∧
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  exact ⟨rustDefeqFuel_succNatLitBranch_control context hsyntax hleftWhnf
      hrightWhnf hleftShape hrightShape hleftValue hrightValue hnumber hrecursive,
    rustDefeqFuel_succNatLitBranch_conv context hleftWhnf hrightWhnf
      hleftShape hrightShape hrightValue hnumber (hih hrecursive hrecursiveTrue)⟩

/-- Mirror induction case for a compact numeral compared with a successor. -/
theorem rustDefeqFuel_natLitSucc_success_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {firstResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .natLit number)
    (hrightShape : rightResult.term = .succ predecessor)
    (hleftValue : rustNatValueU64 leftResult.term = some number)
    (hrightValue : rustNatValueU64 rightResult.term = none)
    (hnumber : number ≠ 0)
    (hrecursive : rustDefeqFuel context [] rightResult.remaining.val
      (.natLit (number - 1)) predecessor = some firstResult)
    (hrecursiveTrue : firstResult.equal = true)
    (hih : ∀ {subResult : RustDefeqFuelResult rightResult.remaining.val},
      rustDefeqFuel context [] rightResult.remaining.val
        (.natLit (number - 1)) predecessor = some subResult → subResult.equal = true →
      MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase (.natLit (number - 1))))
      (instantiateRuntimeTerm context (erase predecessor))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some (RustDefeqFuelResult.weakenTo firstResult (by
        have hleft := leftResult.remaining.isLt
        have hright := rightResult.remaining.isLt
        omega))) ∧
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  exact ⟨rustDefeqFuel_natLitSuccBranch_control context hsyntax hleftWhnf
      hrightWhnf hleftShape hrightShape hleftValue hrightValue hnumber hrecursive,
    rustDefeqFuel_natLitSuccBranch_conv context hleftWhnf hrightWhnf
      hleftShape hrightShape hleftValue hnumber (hih hrecursive hrecursiveTrue)⟩

/-- Result-agnostic scoped soundness for the successor/compact-numeral branch. -/
theorem rustDefeqFuel_succNatLitBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {firstResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .succ predecessor)
    (hrightShape : rightResult.term = .natLit number)
    (hleftValue : rustNatValueU64 leftResult.term = none)
    (hrightValue : rustNatValueU64 rightResult.term = some number)
    (hnumber : number ≠ 0)
    (hrecursive : rustDefeqFuel context [] rightResult.remaining.val
      predecessor (.natLit (number - 1)) = some firstResult)
    (hrecursiveTrue : firstResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 → rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧ MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hrecursiveFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hr := rightResult.remaining.isLt
    omega
  have hstep := rustDefeqFuel_succNatLit_success_inductionStep context hsyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hleftValue hrightValue hnumber
    hrecursive hrecursiveTrue
    (fun heval' htrue => hih hrecursiveFuelLt heval' htrue)
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval
    ⟨hstep.1, hstep.2, hleftScoped, hrightScoped⟩
    (by simpa [RustDefeqFuelResult.weakenTo] using hrecursiveTrue)

/-- Result-agnostic scoped soundness for the compact-numeral/successor branch. -/
theorem rustDefeqFuel_natLitSuccBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {firstResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .natLit number)
    (hrightShape : rightResult.term = .succ predecessor)
    (hleftValue : rustNatValueU64 leftResult.term = some number)
    (hrightValue : rustNatValueU64 rightResult.term = none)
    (hnumber : number ≠ 0)
    (hrecursive : rustDefeqFuel context [] rightResult.remaining.val
      (.natLit (number - 1)) predecessor = some firstResult)
    (hrecursiveTrue : firstResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 → rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧ MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hrecursiveFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hr := rightResult.remaining.isLt
    omega
  have hstep := rustDefeqFuel_natLitSucc_success_inductionStep context hsyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hleftValue hrightValue hnumber
    hrecursive hrecursiveTrue
    (fun heval' htrue => hih hrecursiveFuelLt heval' htrue)
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval
    ⟨hstep.1, hstep.2, hleftScoped, hrightScoped⟩
    (by simpa [RustDefeqFuelResult.weakenTo] using hrecursiveTrue)

/-- Scoped form of the successor/numeral induction step. The caller supplies
the source-scope facts from the surrounding typing derivation. -/
theorem rustDefeqFuel_succNatLit_success_scopedConv
    (context : RustRuntimeContext) (contextDepth : Nat)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .succ predecessor)
    (hrightShape : rightResult.term = .natLit number)
    (hrightValue : rustNatValueU64 rightResult.term = some number)
    (hnumber : number ≠ 0)
    (hpredecessorConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase predecessor))
      (instantiateRuntimeTerm context (erase (.natLit (number - 1)))))
    (hleftScoped : MiniKernel.Scoped contextDepth
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped contextDepth
      (instantiateRuntimeTerm context (erase right))) :
    MiniKernel.DependentPi.ScopedConv contextDepth
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  exact ⟨rustDefeqFuel_succNatLitBranch_conv context hleftWhnf hrightWhnf
    hleftShape hrightShape hrightValue hnumber hpredecessorConv,
    hleftScoped, hrightScoped⟩

/-- Mirror scoped conversion for a compact numeral compared with a successor. -/
theorem rustDefeqFuel_natLitSucc_success_scopedConv
    (context : RustRuntimeContext) (contextDepth : Nat)
    {fuel : Nat} {left right predecessor : RustTerm} {number : Nat}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .natLit number)
    (hrightShape : rightResult.term = .succ predecessor)
    (hleftValue : rustNatValueU64 leftResult.term = some number)
    (hnumber : number ≠ 0)
    (hpredecessorConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase (.natLit (number - 1))))
      (instantiateRuntimeTerm context (erase predecessor)))
    (hleftScoped : MiniKernel.Scoped contextDepth
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped contextDepth
      (instantiateRuntimeTerm context (erase right))) :
    MiniKernel.DependentPi.ScopedConv contextDepth
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  exact ⟨rustDefeqFuel_natLitSuccBranch_conv context hleftWhnf hrightWhnf
    hleftShape hrightShape hleftValue hnumber hpredecessorConv,
    hleftScoped, hrightScoped⟩

/-- Control-flow lemma for the modeled application branch: after both WHNFs,
when the numeric fast path is unavailable, successful field comparisons are
combined in application field order. -/
theorem rustDefeqFuel_applicationBranch
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {fuel : Nat} {left right functionLeft argumentLeft functionRight argumentRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context environment fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context environment leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .app functionLeft argumentLeft)
    (hrightShape : rightResult.term = .app functionRight argumentRight)
    (hfields : rustDefeqFields context environment rightResult.remaining.val
      [(functionLeft, functionRight), (argumentLeft, argumentRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context environment (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have happ : ¬ (functionLeft = functionRight ∧ argumentLeft = argumentRight) := by
    intro h
    apply hpostSyntax
    rw [hleftShape, hrightShape, h.1, h.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf, hrightWhnf,
    hleftShape, hrightShape, happ, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- The application branch is sound when its recursive field comparisons are
sound: WHNF converts the sources to applications, and `Conv.app` combines
the function and argument conversions. -/
theorem rustDefeqFuel_applicationBranch_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right functionLeft argumentLeft functionRight argumentRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .app functionLeft argumentLeft)
    (hrightShape : rightResult.term = .app functionRight argumentRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(functionLeft, functionRight), (argumentLeft, argumentRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hfunctionConv : MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase functionLeft))
      (instantiateRuntimeTerm context (erase functionRight)))
    (hargumentConv : MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase argumentLeft))
      (instantiateRuntimeTerm context (erase argumentRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.app functionLeft argumentLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.app functionRight argumentRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.app (instantiateRuntimeTerm context (erase functionLeft))
        (instantiateRuntimeTerm context (erase argumentLeft))) := by
    simpa [erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.app (instantiateRuntimeTerm context (erase functionRight))
        (instantiateRuntimeTerm context (erase argumentRight))) := by
    simpa [erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app] using hrightOuter.1
  exact ⟨rustDefeqFuel_applicationBranch context [] hsyntax hpostSyntax
      hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual,
    ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
        (MiniKernel.DependentPi.Conv.trans
          (MiniKernel.DependentPi.Conv.app hfunctionConv.1 hargumentConv.1)
          (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
      hleftScoped, hrightScoped⟩⟩

/-- A true ordered-field comparison must have a true first comparison and a
true comparison of the remaining fields. This exposes the recursive premises
needed to prove constructor-branch soundness. -/
theorem rustDefeqFields_true_cons_decompose
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {fuel : Nat} {left right : RustTerm}
    {rest : List (RustTerm × RustTerm)}
    {result : RustDefeqFuelResult fuel}
    (hfields : rustDefeqFields context environment fuel ((left, right) :: rest) =
      some result)
    (hresult : result.equal = true) :
    ∃ firstResult restResult,
      rustDefeqFuel context environment fuel left right = some firstResult ∧
      firstResult.equal = true ∧
      rustDefeqFields context environment firstResult.remaining.val rest =
        some restResult ∧
      restResult.equal = true := by
  rw [rustDefeqFields.eq_2] at hfields
  cases hfirst : rustDefeqFuel context environment fuel left right with
  | none => simp [hfirst] at hfields
  | some firstResult =>
      by_cases hfirstTrue : firstResult.equal = true
      · cases hrest : rustDefeqFields context environment firstResult.remaining.val rest with
        | none => simp [hfirst, hfirstTrue, hrest] at hfields
        | some restResult =>
            simp [hfirst, hfirstTrue, hrest] at hfields
            subst result
            have hrestTrue : restResult.equal = true := by
              simpa [RustDefeqFuelResult.weakenTo] using hresult
            exact ⟨firstResult, restResult, rfl, hfirstTrue, hrest, hrestTrue⟩
      · simp [hfirst, hfirstTrue] at hfields
        have hfirstResultTrue : firstResult.equal = true := by
          simpa [hfields] using hresult
        exact False.elim (hfirstTrue hfirstResultTrue)

inductive RustDefeqFieldConversions (context : RustRuntimeContext)
    (contextDepth : Nat) : List (RustTerm × RustTerm) → Prop where
  | nil : RustDefeqFieldConversions context contextDepth []
  | cons {left right : RustTerm} {rest : List (RustTerm × RustTerm)} :
      MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) →
      RustDefeqFieldConversions context contextDepth rest →
      RustDefeqFieldConversions context contextDepth ((left, right) :: rest)

/-- Pointwise scope evidence for the terms visited by the ordered comparator
field fold. Keeping this premise explicit makes the mutual soundness invariant
valid even though exact-syntax comparison itself accepts unscoped terms. -/
inductive RustDefeqFieldsScoped (context : RustRuntimeContext)
    (contextDepth : Nat) : List (RustTerm × RustTerm) → Prop where
  | nil : RustDefeqFieldsScoped context contextDepth []
  | cons {left right : RustTerm} {rest : List (RustTerm × RustTerm)} :
      MiniKernel.Scoped contextDepth (instantiateRuntimeTerm context (erase left)) →
      MiniKernel.Scoped contextDepth (instantiateRuntimeTerm context (erase right)) →
      RustDefeqFieldsScoped context contextDepth rest →
      RustDefeqFieldsScoped context contextDepth ((left, right) :: rest)

/-- Unscoped conversion evidence for the ordered field fold. This is the
induction invariant used to prove comparator soundness before adding the
top-level scope obligations. -/
inductive RustDefeqFieldConvs (context : RustRuntimeContext) :
    List (RustTerm × RustTerm) → Prop where
  | nil : RustDefeqFieldConvs context []
  | cons {left right : RustTerm} {rest : List (RustTerm × RustTerm)} :
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) →
      RustDefeqFieldConvs context rest →
      RustDefeqFieldConvs context ((left, right) :: rest)

/-- A true ordered field fold gives unscoped conversions for every field when
its recursive comparator calls satisfy the same soundness invariant. -/
theorem rustDefeqFields_true_conv_of_boundedIH
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {baseFuel currentFuel : Nat} {fields : List (RustTerm × RustTerm)}
    {result : RustDefeqFuelResult currentFuel}
    (hcurrentFuel : currentFuel ≤ baseFuel)
    (hfields : rustDefeqFields context environment currentFuel fields = some result)
    (hresult : result.equal = true)
    (hih : ∀ {subFuel : Nat} {left right : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ baseFuel →
      rustDefeqFuel context environment subFuel left right = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right))) :
    RustDefeqFieldConvs context fields := by
  induction fields generalizing currentFuel result hih with
  | nil => exact .nil
  | cons field rest ih =>
      obtain ⟨firstResult, restResult, hfirst, hfirstTrue, hrest, hrestTrue⟩ :=
        rustDefeqFields_true_cons_decompose context environment hfields hresult
      have hfirstConv := hih hcurrentFuel hfirst hfirstTrue
      have hfirstRemainingBound : firstResult.remaining.val ≤ currentFuel :=
        Nat.le_of_lt_succ firstResult.remaining.isLt
      exact .cons hfirstConv
        (ih (Nat.le_trans hfirstRemainingBound hcurrentFuel) hrest hrestTrue hih)

/-- Zero-fuel base case for the mutual field-fold soundness invariant. Every
successful comparison in the fold is exact syntax, so the whole fold yields
pointwise unscoped conversions. -/
theorem rustDefeqFields_zero_true_conv
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {fields : List (RustTerm × RustTerm)}
    {result : RustDefeqFuelResult 0}
    (hfields : rustDefeqFields context environment 0 fields = some result)
    (hresult : result.equal = true) :
    RustDefeqFieldConvs context fields := by
  apply rustDefeqFields_true_conv_of_boundedIH context environment
    (baseFuel := 0) (currentFuel := 0) (result := result)
    (Nat.le_refl _) hfields hresult
  intro subFuel left right subResult hbound hrun htrue
  have hzero : subFuel = 0 := by omega
  subst subFuel
  have hsyntax : left = right := by
    by_cases hbeq : left == right
    · exact beq_iff_eq.mp hbeq
    · simp [rustDefeqFuel.eq_1, hbeq] at hrun
  subst right
  exact MiniKernel.DependentPi.Conv.refl _

theorem rustDefeqFieldConversions_three
    (context : RustRuntimeContext) (contextDepth : Nat)
    {left₁ right₁ left₂ right₂ left₃ right₃ : RustTerm}
    (conversions : RustDefeqFieldConversions context contextDepth
      [(left₁, right₁), (left₂, right₂), (left₃, right₃)]) :
    MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left₁))
        (instantiateRuntimeTerm context (erase right₁)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left₂))
        (instantiateRuntimeTerm context (erase right₂)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left₃))
        (instantiateRuntimeTerm context (erase right₃)) := by
  cases conversions with
  | cons first rest =>
      cases rest with
      | cons second rest =>
          cases rest with
          | cons third rest =>
              cases rest with
              | nil => exact ⟨first, second, third⟩

theorem rustDefeqFieldConversions_two
    (context : RustRuntimeContext) (contextDepth : Nat)
    {left₁ right₁ left₂ right₂ : RustTerm}
    (conversions : RustDefeqFieldConversions context contextDepth
      [(left₁, right₁), (left₂, right₂)]) :
    MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left₁))
        (instantiateRuntimeTerm context (erase right₁)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left₂))
        (instantiateRuntimeTerm context (erase right₂)) := by
  cases conversions with
  | cons first rest =>
      cases rest with
      | cons second rest =>
          cases rest with
          | nil => exact ⟨first, second⟩

/-- The application branch consumes the pointwise scoped conversions produced
by the field-fold invariant, together with source scopes, to establish scoped
soundness without reopening the recursive field comparisons. -/
theorem rustDefeqFuel_applicationBranch_sound_of_fieldConversions
    (context : RustRuntimeContext)
    {fuel : Nat} {left right functionLeft argumentLeft functionRight argumentRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .app functionLeft argumentLeft)
    (hrightShape : rightResult.term = .app functionRight argumentRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(functionLeft, functionRight), (argumentLeft, argumentRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hfieldConversions : RustDefeqFieldConversions context
      (instantiatedRuntimeContext context).length
      [(functionLeft, functionRight), (argumentLeft, argumentRight)]) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  obtain ⟨hfunctionConv, hargumentConv⟩ :=
    rustDefeqFieldConversions_two context (instantiatedRuntimeContext context).length
      hfieldConversions
  exact rustDefeqFuel_applicationBranch_sound context hsyntax hpostSyntax
    hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
    hfields hfieldsEqual hfunctionConv hargumentConv

theorem rustDefeqFieldConversions_four
    (context : RustRuntimeContext) (contextDepth : Nat)
    {left₁ right₁ left₂ right₂ left₃ right₃ left₄ right₄ : RustTerm}
    (conversions : RustDefeqFieldConversions context contextDepth
      [(left₁, right₁), (left₂, right₂), (left₃, right₃), (left₄, right₄)]) :
    MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left₁))
        (instantiateRuntimeTerm context (erase right₁)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left₂))
        (instantiateRuntimeTerm context (erase right₂)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left₃))
        (instantiateRuntimeTerm context (erase right₃)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left₄))
        (instantiateRuntimeTerm context (erase right₄)) := by
  cases conversions with
  | cons first rest =>
      cases rest with
      | cons second rest =>
          cases rest with
          | cons third rest =>
              cases rest with
              | cons fourth rest =>
                  cases rest with
                  | nil => exact ⟨first, second, third, fourth⟩

theorem rustDefeqFieldConversions_six
    (context : RustRuntimeContext) (contextDepth : Nat)
    {left₁ right₁ left₂ right₂ left₃ right₃ left₄ right₄ left₅ right₅ left₆ right₆ : RustTerm}
    (conversions : RustDefeqFieldConversions context contextDepth
      [(left₁, right₁), (left₂, right₂), (left₃, right₃), (left₄, right₄),
        (left₅, right₅), (left₆, right₆)]) :
    MiniKernel.DependentPi.ScopedConv contextDepth (instantiateRuntimeTerm context (erase left₁)) (instantiateRuntimeTerm context (erase right₁)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth (instantiateRuntimeTerm context (erase left₂)) (instantiateRuntimeTerm context (erase right₂)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth (instantiateRuntimeTerm context (erase left₃)) (instantiateRuntimeTerm context (erase right₃)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth (instantiateRuntimeTerm context (erase left₄)) (instantiateRuntimeTerm context (erase right₄)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth (instantiateRuntimeTerm context (erase left₅)) (instantiateRuntimeTerm context (erase right₅)) ∧
    MiniKernel.DependentPi.ScopedConv contextDepth (instantiateRuntimeTerm context (erase left₆)) (instantiateRuntimeTerm context (erase right₆)) := by
  cases conversions with
  | cons first rest =>
      cases rest with
      | cons second rest =>
          cases rest with
          | cons third rest =>
              cases rest with
              | cons fourth rest =>
                  cases rest with
                  | cons fifth rest =>
                      cases rest with
                      | cons sixth rest =>
                          cases rest with
                          | nil => exact ⟨first, second, third, fourth, fifth, sixth⟩

/-- A successful true field comparison yields a pointwise list of scoped
conversions, assuming soundness for each recursive comparator call. -/
theorem rustDefeqFields_true_scopedConv
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {contextDepth fuel : Nat} {fields : List (RustTerm × RustTerm)}
    {result : RustDefeqFuelResult fuel}
    (hfields : rustDefeqFields context environment fuel fields = some result)
    (hresult : result.equal = true)
    (hpairSound : ∀ {subFuel : Nat} {left right : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      rustDefeqFuel context environment subFuel left right = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right))) :
    RustDefeqFieldConversions context contextDepth fields := by
  induction fields generalizing fuel result with
  | nil => exact .nil
  | cons field rest ih =>
      obtain ⟨firstResult, restResult, hfirst, hfirstTrue, hrest, hrestTrue⟩ :=
        rustDefeqFields_true_cons_decompose context environment hfields hresult
      exact .cons (hpairSound hfirst hfirstTrue) (ih hrest hrestTrue)

/-- Bounded variant of the field-fold theorem. It derives every field
conversion from soundness for comparator calls whose fuel is at most the
initial field budget. -/
theorem rustDefeqFields_true_scopedConv_of_boundedIH
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {contextDepth baseFuel currentFuel : Nat}
    {fields : List (RustTerm × RustTerm)}
    {result : RustDefeqFuelResult currentFuel}
    (hcurrentFuel : currentFuel ≤ baseFuel)
    (hfields : rustDefeqFields context environment currentFuel fields = some result)
    (hresult : result.equal = true)
    (hih : ∀ {subFuel : Nat} {left right : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ baseFuel →
      rustDefeqFuel context environment subFuel left right = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right))) :
    RustDefeqFieldConversions context contextDepth fields := by
  induction fields generalizing currentFuel result hih with
  | nil => exact .nil
  | cons field rest ih =>
      obtain ⟨firstResult, restResult, hfirst, hfirstTrue, hrest, hrestTrue⟩ :=
        rustDefeqFields_true_cons_decompose context environment hfields hresult
      have hfirstConv := hih hcurrentFuel hfirst hfirstTrue
      have hfirstRemainingBound : firstResult.remaining.val ≤ currentFuel :=
        Nat.le_of_lt_succ firstResult.remaining.isLt
      exact .cons hfirstConv
        (ih (Nat.le_trans hfirstRemainingBound hcurrentFuel) hrest hrestTrue hih)

/-- Scoped field-fold induction step. Each recursive comparison is invoked
only after obtaining scope evidence for its two terms from the corresponding
field entry. -/
theorem rustDefeqFields_true_scopedConv_of_boundedScopedIH
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {contextDepth baseFuel currentFuel : Nat}
    {fields : List (RustTerm × RustTerm)}
    {result : RustDefeqFuelResult currentFuel}
    (hcurrentFuel : currentFuel ≤ baseFuel)
    (hfieldsScoped : RustDefeqFieldsScoped context contextDepth fields)
    (hfields : rustDefeqFields context environment currentFuel fields = some result)
    (hresult : result.equal = true)
    (hih : ∀ {subFuel : Nat} {left right : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ baseFuel →
      rustDefeqFuel context environment subFuel left right = some subResult →
      subResult.equal = true →
      MiniKernel.Scoped contextDepth (instantiateRuntimeTerm context (erase left)) →
      MiniKernel.Scoped contextDepth (instantiateRuntimeTerm context (erase right)) →
      MiniKernel.DependentPi.ScopedConv contextDepth
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right))) :
    RustDefeqFieldConversions context contextDepth fields := by
  induction fields generalizing currentFuel result hih with
  | nil => exact .nil
  | cons field rest ih =>
      cases field with
      | mk left right =>
          cases hfieldsScoped with
          | cons hleftScoped hrightScoped hrestScoped =>
              obtain ⟨firstResult, restResult, hfirst, hfirstTrue,
                hrest, hrestTrue⟩ :=
                  rustDefeqFields_true_cons_decompose context environment hfields hresult
              have hfirstConv := hih hcurrentFuel hfirst hfirstTrue
                hleftScoped hrightScoped
              have hfirstRemainingBound : firstResult.remaining.val ≤ currentFuel :=
                Nat.le_of_lt_succ firstResult.remaining.isLt
              exact .cons hfirstConv
                (ih (Nat.le_trans hfirstRemainingBound hcurrentFuel) hrestScoped
                  hrest hrestTrue hih)

/-- Application branch induction step: soundness for strictly smaller fuel
calls supplies the function and argument conversions required by the
compositional application theorem. -/
theorem rustDefeqFuel_applicationBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right functionLeft argumentLeft functionRight argumentRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .app functionLeft argumentLeft)
    (hrightShape : rightResult.term = .app functionRight argumentRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(functionLeft, functionRight), (argumentLeft, argumentRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  obtain ⟨functionResult, argumentFieldResult, hfunctionEval, hfunctionEqual,
    hremainingEval, hremainingEqual⟩ :=
      rustDefeqFields_true_cons_decompose context [] hfields hfieldsEqual
  have hargumentFields : rustDefeqFields context [] functionResult.remaining.val
      [(argumentLeft, argumentRight)] = some argumentFieldResult := by
    exact hremainingEval
  obtain ⟨argumentResult, emptyFieldsResult, hargumentEval, hargumentEqual,
    _hemptyEval, _hemptyEqual⟩ :=
      rustDefeqFields_true_cons_decompose context [] hargumentFields hremainingEqual
  have hfunctionFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hargumentFuelLt : functionResult.remaining.val < fuel + 1 := by
    have hfunctionBound := functionResult.remaining.isLt
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfunctionConv := hih hfunctionFuelLt hfunctionEval hfunctionEqual
  have hargumentConv := hih hargumentFuelLt hargumentEval hargumentEqual
  exact rustDefeqFuel_applicationBranch_sound context hsyntax hpostSyntax
    hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
    hfields hfieldsEqual hfunctionConv hargumentConv

/-- Application induction step using unscoped recursive conversions. The
field fold needs only `Conv`; scope is attached to the outer endpoints from
the source premises. -/
theorem rustDefeqFuel_applicationBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right functionLeft argumentLeft functionRight argumentRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .app functionLeft argumentLeft)
    (hrightShape : rightResult.term = .app functionRight argumentRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(functionLeft, functionRight), (argumentLeft, argumentRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hr := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun htrue
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun htrue
  have hconversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(functionLeft, functionRight), (argumentLeft, argumentRight)])
    (result := fieldResult) (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have hfunctionConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase functionLeft))
      (instantiateRuntimeTerm context (erase functionRight)) := by
    cases hconversions with
    | cons first _ => exact first
  have hargumentConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase argumentLeft))
      (instantiateRuntimeTerm context (erase argumentRight)) := by
    cases hconversions with
    | cons _ rest =>
      cases rest with
      | cons second _ => exact second
  have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.app (instantiateRuntimeTerm context (erase functionLeft))
        (instantiateRuntimeTerm context (erase argumentLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app]
      using hleftTrace.empty_instantiated_conv
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.app (instantiateRuntimeTerm context (erase functionRight))
        (instantiateRuntimeTerm context (erase argumentRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app]
      using hrightTrace.empty_instantiated_conv
  have hcontrol := rustDefeqFuel_applicationBranch context [] hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hcontrol, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans
        (MiniKernel.DependentPi.Conv.app hfunctionConv hargumentConv)
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Application-branch soundness in the arbitrary-result form used by the
global fuel induction. -/
theorem rustDefeqFuel_applicationBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right functionLeft argumentLeft functionRight argumentRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .app functionLeft argumentLeft)
    (hrightShape : rightResult.term = .app functionRight argumentRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(functionLeft, functionRight), (argumentLeft, argumentRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_applicationBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl

/-- Control-flow lemma for the successor branch after a successful pair of
WHNFs and failed numeric fast paths. -/
theorem rustDefeqFuel_successorBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessorLeft predecessorRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {predecessorResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftValue : rustNatValueU64 leftResult.term = none)
    (hrightValue : rustNatValueU64 rightResult.term = none)
    (hleftShape : leftResult.term = .succ predecessorLeft)
    (hrightShape : rightResult.term = .succ predecessorRight)
    (hpredecessor : rustDefeqFuel context [] rightResult.remaining.val
      predecessorLeft predecessorRight = some predecessorResult)
    (hpredecessorEqual : predecessorResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨predecessorResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hpredecessorBound := predecessorResult.remaining.isLt
        omega⟩⟩ := by
  have hpredecessorNe : predecessorLeft ≠ predecessorRight := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq]
  have hleftValueSucc : rustNatValueU64 (.succ predecessorLeft) = none := by
    simpa [hleftShape] using hleftValue
  have hrightValueSucc : rustNatValueU64 (.succ predecessorRight) = none := by
    simpa [hrightShape] using hrightValue
  rw [rustDefeqFuel.eq_2]
  simp [beq_iff_eq, hsyntax, hleftWhnf, hrightWhnf,
    hleftShape, hrightShape, hpredecessorNe, hleftValueSucc, hrightValueSucc,
    hpredecessor, hpredecessorEqual, RustDefeqFuelResult.weakenTo]

/-- Control-flow and soundness step for successor comparisons. Once the
bounded numeral fast path is unavailable, the recursive predecessor proof
transports through `Conv.succ`. -/
theorem rustDefeqFuel_successorBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessorLeft predecessorRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {predecessorResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftValue : rustNatValueU64 leftResult.term = none)
    (hrightValue : rustNatValueU64 rightResult.term = none)
    (hleftShape : leftResult.term = .succ predecessorLeft)
    (hrightShape : rightResult.term = .succ predecessorRight)
    (hpredecessor : rustDefeqFuel context [] rightResult.remaining.val
      predecessorLeft predecessorRight = some predecessorResult)
    (hpredecessorEqual : predecessorResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨predecessorResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hpredecessorBound := predecessorResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hpredecessorFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hpredecessorConv := hih hpredecessorFuelLt hpredecessor hpredecessorEqual
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.succ predecessorLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.succ predecessorRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.succ (instantiateRuntimeTerm context (erase predecessorLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_succ] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.succ (instantiateRuntimeTerm context (erase predecessorRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_succ] using hrightOuter.1
  have hmodel := rustDefeqFuel_successorBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftValue hrightValue hleftShape hrightShape
    hpredecessor hpredecessorEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans
        (MiniKernel.DependentPi.Conv.succ hpredecessorConv)
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Result-agnostic soundness form of the successor branch, ready to use as a
case in the global fuel induction. -/
theorem rustDefeqFuel_successorBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right predecessorLeft predecessorRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {predecessorResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftValue : rustNatValueU64 leftResult.term = none)
    (hrightValue : rustNatValueU64 rightResult.term = none)
    (hleftShape : leftResult.term = .succ predecessorLeft)
    (hrightShape : rightResult.term = .succ predecessorRight)
    (hpredecessor : rustDefeqFuel context [] rightResult.remaining.val
      predecessorLeft predecessorRight = some predecessorResult)
    (hpredecessorEqual : predecessorResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_successorBranch_inductionStep context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftValue hrightValue hleftShape hrightShape hpredecessor
    hpredecessorEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl

/-- Control-flow proof for the pair constructor branch with its three ordered
fields. -/
theorem rustDefeqFuel_pairBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sigmaLeft firstLeft secondLeft sigmaRight firstRight secondRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .pair sigmaLeft firstLeft secondLeft)
    (hrightShape : rightResult.term = .pair sigmaRight firstRight secondRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sigmaLeft, sigmaRight), (firstLeft, firstRight), (secondLeft, secondRight)] =
      some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (sigmaLeft = sigmaRight ∧ firstLeft = firstRight ∧
      secondLeft = secondRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- The pair branch combines three ordered field comparisons and uses
dependent-pair congruence for their semantic conversions. -/
theorem rustDefeqFuel_pairBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sigmaLeft firstLeft secondLeft sigmaRight firstRight secondRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .pair sigmaLeft firstLeft secondLeft)
    (hrightShape : rightResult.term = .pair sigmaRight firstRight secondRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sigmaLeft, sigmaRight), (firstLeft, firstRight), (secondLeft, secondRight)] =
      some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hnotSameFields : ¬ (sigmaLeft = sigmaRight ∧ firstLeft = firstRight ∧
      secondLeft = secondRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2]
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(sigmaLeft, sigmaRight), (firstLeft, firstRight),
      (secondLeft, secondRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_three context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨hsigmaConv, hfirstConv, hsecondConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.pair sigmaLeft firstLeft secondLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.pair sigmaRight firstRight secondRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.pair (instantiateRuntimeTerm context (erase sigmaLeft))
        (instantiateRuntimeTerm context (erase firstLeft))
        (instantiateRuntimeTerm context (erase secondLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_pair] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.pair (instantiateRuntimeTerm context (erase sigmaRight))
        (instantiateRuntimeTerm context (erase firstRight))
        (instantiateRuntimeTerm context (erase secondRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_pair] using hrightOuter.1
  have hpairConv := MiniKernel.DependentPi.Conv.pair
    hsigmaConv.1 hfirstConv.1 hsecondConv.1
  have hmodelPair := rustDefeqFuel_pairBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodelPair, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hpairConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

 /-- Pair branch with an unscoped recursive conversion hypothesis. -/
theorem rustDefeqFuel_pairBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sigmaLeft firstLeft secondLeft sigmaRight firstRight secondRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .pair sigmaLeft firstLeft secondLeft)
    (hrightShape : rightResult.term = .pair sigmaRight firstRight secondRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sigmaLeft, sigmaRight), (firstLeft, firstRight), (secondLeft, secondRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel}, subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)) (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel}, subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hconversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(sigmaLeft, sigmaRight), (firstLeft, firstRight), (secondLeft, secondRight)])
    (result := fieldResult) (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have hsigmaConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase sigmaLeft))
      (instantiateRuntimeTerm context (erase sigmaRight)) := by
    cases hconversions with | cons h _ => exact h
  have hfirstConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase firstLeft))
      (instantiateRuntimeTerm context (erase firstRight)) := by
    cases hconversions with | cons _ rest => cases rest with | cons h _ => exact h
  have hsecondConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase secondLeft))
      (instantiateRuntimeTerm context (erase secondRight)) := by
    cases hconversions with | cons _ rest => cases rest with | cons _ rest =>
      cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left (.pair sigmaLeft firstLeft secondLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right (.pair sigmaRight firstRight secondRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (.pair (instantiateRuntimeTerm context (erase sigmaLeft))
        (instantiateRuntimeTerm context (erase firstLeft)) (instantiateRuntimeTerm context (erase secondLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pair] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase right))
      (.pair (instantiateRuntimeTerm context (erase sigmaRight))
        (instantiateRuntimeTerm context (erase firstRight)) (instantiateRuntimeTerm context (erase secondRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pair] using hrightOuter.1
  have hpairConv := MiniKernel.DependentPi.Conv.pair hsigmaConv hfirstConv hsecondConv
  have hmodelPair := rustDefeqFuel_pairBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodelPair, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hpairConv (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Dependent-pair branch in the arbitrary-result form used by the global
fuel induction. -/
theorem rustDefeqFuel_pairBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sigmaLeft firstLeft secondLeft sigmaRight firstRight secondRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .pair sigmaLeft firstLeft secondLeft)
    (hrightShape : rightResult.term = .pair sigmaRight firstRight secondRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sigmaLeft, sigmaRight), (firstLeft, firstRight), (secondLeft, secondRight)] =
      some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_pairBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl

/-- The dependent-pair branch consumes the three scoped conversions produced
by the field-fold invariant and closes both evaluator control flow and
semantic conversion. -/
theorem rustDefeqFuel_pairBranch_sound_of_fieldConversions
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sigmaLeft firstLeft secondLeft sigmaRight firstRight secondRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .pair sigmaLeft firstLeft secondLeft)
    (hrightShape : rightResult.term = .pair sigmaRight firstRight secondRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sigmaLeft, sigmaRight), (firstLeft, firstRight), (secondLeft, secondRight)] =
      some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hfieldConversions : RustDefeqFieldConversions context
      (instantiatedRuntimeContext context).length
      [(sigmaLeft, sigmaRight), (firstLeft, firstRight), (secondLeft, secondRight)]) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  obtain ⟨hsigmaConv, hfirstConv, hsecondConv⟩ :=
    rustDefeqFieldConversions_three context (instantiatedRuntimeContext context).length
      hfieldConversions
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.pair sigmaLeft firstLeft secondLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.pair sigmaRight firstRight secondRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right
      hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.pair (instantiateRuntimeTerm context (erase sigmaLeft))
        (instantiateRuntimeTerm context (erase firstLeft))
        (instantiateRuntimeTerm context (erase secondLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_pair] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.pair (instantiateRuntimeTerm context (erase sigmaRight))
        (instantiateRuntimeTerm context (erase firstRight))
        (instantiateRuntimeTerm context (erase secondRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_pair] using hrightOuter.1
  have hpairConv := MiniKernel.DependentPi.Conv.pair
    hsigmaConv.1 hfirstConv.1 hsecondConv.1
  have hcontrol := rustDefeqFuel_pairBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hcontrol, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hpairConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Control-flow proof for the binary sum type branch. -/
theorem rustDefeqFuel_sumBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right leftA leftB rightA rightB : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .sum leftA leftB)
    (hrightShape : rightResult.term = .sum rightA rightB)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(leftA, rightA), (leftB, rightB)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (leftA = rightA ∧ leftB = rightB) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- The binary sum constructor branch derives two recursive conversions from
the bounded field fold and composes them through `Conv.sum`. -/
theorem rustDefeqFuel_sumBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right leftA leftB rightA rightB : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .sum leftA leftB)
    (hrightShape : rightResult.term = .sum rightA rightB)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(leftA, rightA), (leftB, rightB)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(leftA, rightA), (leftB, rightB)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_two context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨hleftConv, hrightConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left (.sum leftA leftB) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right (.sum rightA rightB) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.sum (instantiateRuntimeTerm context (erase leftA))
        (instantiateRuntimeTerm context (erase leftB))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sum] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.sum (instantiateRuntimeTerm context (erase rightA))
        (instantiateRuntimeTerm context (erase rightB))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sum] using hrightOuter.1
  have hsumConv := MiniKernel.DependentPi.Conv.sum hleftConv.1 hrightConv.1
  have hmodel := rustDefeqFuel_sumBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hsumConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Binary-sum conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_sumBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right leftA leftB rightA rightB : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .sum leftA leftB)
    (hrightShape : rightResult.term = .sum rightA rightB)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(leftA, rightA), (leftB, rightB)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(leftA, rightA), (leftB, rightB)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have hleftConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase leftA))
      (instantiateRuntimeTerm context (erase rightA)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hrightConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase leftB))
      (instantiateRuntimeTerm context (erase rightB)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left (.sum leftA leftB) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right (.sum rightA rightB) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.sum (instantiateRuntimeTerm context (erase leftA))
        (instantiateRuntimeTerm context (erase leftB))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sum] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.sum (instantiateRuntimeTerm context (erase rightA))
        (instantiateRuntimeTerm context (erase rightB))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sum] using hrightOuter.1
  have hsumConv := MiniKernel.DependentPi.Conv.sum hleftConv hrightConv
  have hmodel := rustDefeqFuel_sumBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hsumConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Binary-sum type branch in the arbitrary-result form used by the global
fuel induction. -/
theorem rustDefeqFuel_sumBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right leftA leftB rightA rightB : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .sum leftA leftB)
    (hrightShape : rightResult.term = .sum rightA rightB)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(leftA, rightA), (leftB, rightB)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_sumBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl

/-- The binary-sum branch consumes two scoped field-fold conversions to prove
the evaluator result and the corresponding scoped constructor conversion. -/
theorem rustDefeqFuel_sumBranch_sound_of_fieldConversions
    (context : RustRuntimeContext)
    {fuel : Nat} {left right leftA leftB rightA rightB : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .sum leftA leftB)
    (hrightShape : rightResult.term = .sum rightA rightB)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(leftA, rightA), (leftB, rightB)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hfieldConversions : RustDefeqFieldConversions context
      (instantiatedRuntimeContext context).length [(leftA, rightA), (leftB, rightB)]) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  obtain ⟨hleftConv, hrightConv⟩ :=
    rustDefeqFieldConversions_two context (instantiatedRuntimeContext context).length
      hfieldConversions
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left (.sum leftA leftB) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right (.sum rightA rightB) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right
      hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.sum (instantiateRuntimeTerm context (erase leftA))
        (instantiateRuntimeTerm context (erase leftB))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sum] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.sum (instantiateRuntimeTerm context (erase rightA))
        (instantiateRuntimeTerm context (erase rightB))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sum] using hrightOuter.1
  have hsumConv := MiniKernel.DependentPi.Conv.sum hleftConv.1 hrightConv.1
  have hcontrol := rustDefeqFuel_sumBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hcontrol, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hsumConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Control-flow proof for identity-type comparison and its ordered fields. -/
theorem rustDefeqFuel_eqBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft endpointLeft endpointRight
      typeRight endpointLeft' endpointRight' : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .eq typeLeft endpointLeft endpointRight)
    (hrightShape : rightResult.term = .eq typeRight endpointLeft' endpointRight')
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (endpointLeft, endpointLeft'),
        (endpointRight, endpointRight')] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (typeLeft = typeRight ∧ endpointLeft = endpointLeft' ∧
      endpointRight = endpointRight') := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- The identity-type branch obtains conversions for the carrier and both
endpoints from the bounded field fold, then composes them through `Conv.eq`. -/
theorem rustDefeqFuel_eqBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft endpointLeft endpointRight
      typeRight endpointLeft' endpointRight' : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .eq typeLeft endpointLeft endpointRight)
    (hrightShape : rightResult.term = .eq typeRight endpointLeft' endpointRight')
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (endpointLeft, endpointLeft'),
        (endpointRight, endpointRight')] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(typeLeft, typeRight), (endpointLeft, endpointLeft'),
      (endpointRight, endpointRight')]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_three context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨htypeConv, hleftEndpointConv, hrightEndpointConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.eq typeLeft endpointLeft endpointRight) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.eq typeRight endpointLeft' endpointRight') := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.eq (instantiateRuntimeTerm context (erase typeLeft))
        (instantiateRuntimeTerm context (erase endpointLeft))
        (instantiateRuntimeTerm context (erase endpointRight))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_eq] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.eq (instantiateRuntimeTerm context (erase typeRight))
        (instantiateRuntimeTerm context (erase endpointLeft'))
        (instantiateRuntimeTerm context (erase endpointRight'))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_eq] using hrightOuter.1
  have heqConv := MiniKernel.DependentPi.Conv.eq
    htypeConv.1 hleftEndpointConv.1 hrightEndpointConv.1
  have hmodel := rustDefeqFuel_eqBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans heqConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Equality-type conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_eqBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft endpointLeft endpointRight
      typeRight endpointLeft' endpointRight' : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .eq typeLeft endpointLeft endpointRight)
    (hrightShape : rightResult.term = .eq typeRight endpointLeft' endpointRight')
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (endpointLeft, endpointLeft'),
        (endpointRight, endpointRight')] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(typeLeft, typeRight), (endpointLeft, endpointLeft'),
      (endpointRight, endpointRight')]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have htypeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase typeLeft))
      (instantiateRuntimeTerm context (erase typeRight)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hleftEndpointConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase endpointLeft))
      (instantiateRuntimeTerm context (erase endpointLeft')) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons h _ => exact h
  have hrightEndpointConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase endpointRight))
      (instantiateRuntimeTerm context (erase endpointRight')) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons _ rest =>
        cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.eq typeLeft endpointLeft endpointRight) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.eq typeRight endpointLeft' endpointRight') := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.eq (instantiateRuntimeTerm context (erase typeLeft))
        (instantiateRuntimeTerm context (erase endpointLeft))
        (instantiateRuntimeTerm context (erase endpointRight))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_eq] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.eq (instantiateRuntimeTerm context (erase typeRight))
        (instantiateRuntimeTerm context (erase endpointLeft'))
        (instantiateRuntimeTerm context (erase endpointRight'))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_eq] using hrightOuter.1
  have heqConv := MiniKernel.DependentPi.Conv.eq
    htypeConv hleftEndpointConv hrightEndpointConv
  have hmodel := rustDefeqFuel_eqBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans heqConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Equality-type branch in the arbitrary-result form used by the global fuel
induction. -/
theorem rustDefeqFuel_eqBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft endpointLeft endpointRight
      typeRight endpointLeft' endpointRight' : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .eq typeLeft endpointLeft endpointRight)
    (hrightShape : rightResult.term = .eq typeRight endpointLeft' endpointRight')
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (endpointLeft, endpointLeft'),
        (endpointRight, endpointRight')] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_eqBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl

/-- Control-flow proof for reflexivity terms and their two ordered fields. -/
theorem rustDefeqFuel_reflBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft valueLeft typeRight valueRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .refl typeLeft valueLeft)
    (hrightShape : rightResult.term = .refl typeRight valueRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (valueLeft, valueRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (typeLeft = typeRight ∧ valueLeft = valueRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- The reflexivity branch combines carrier and value conversions through
`Conv.reflTerm`. -/
theorem rustDefeqFuel_reflBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft valueLeft typeRight valueRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .refl typeLeft valueLeft)
    (hrightShape : rightResult.term = .refl typeRight valueRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (valueLeft, valueRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(typeLeft, typeRight), (valueLeft, valueRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_two context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨htypeConv, hvalueConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.refl typeLeft valueLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.refl typeRight valueRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.refl (instantiateRuntimeTerm context (erase typeLeft))
        (instantiateRuntimeTerm context (erase valueLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_refl] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.refl (instantiateRuntimeTerm context (erase typeRight))
        (instantiateRuntimeTerm context (erase valueRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_refl] using hrightOuter.1
  have hreflConv := MiniKernel.DependentPi.Conv.reflTerm htypeConv.1 hvalueConv.1
  have hmodel := rustDefeqFuel_reflBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hreflConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Reflexivity conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_reflBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft valueLeft typeRight valueRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .refl typeLeft valueLeft)
    (hrightShape : rightResult.term = .refl typeRight valueRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (valueLeft, valueRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(typeLeft, typeRight), (valueLeft, valueRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have htypeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase typeLeft))
      (instantiateRuntimeTerm context (erase typeRight)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hvalueConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase valueLeft))
      (instantiateRuntimeTerm context (erase valueRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.refl typeLeft valueLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.refl typeRight valueRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.refl (instantiateRuntimeTerm context (erase typeLeft))
        (instantiateRuntimeTerm context (erase valueLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_refl] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.refl (instantiateRuntimeTerm context (erase typeRight))
        (instantiateRuntimeTerm context (erase valueRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_refl] using hrightOuter.1
  have hreflConv := MiniKernel.DependentPi.Conv.reflTerm htypeConv hvalueConv
  have hmodel := rustDefeqFuel_reflBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hreflConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- Reflexivity-term branch in the arbitrary-result form used by the global
fuel induction. -/
theorem rustDefeqFuel_reflBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft valueLeft typeRight valueRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .refl typeLeft valueLeft)
    (hrightShape : rightResult.term = .refl typeRight valueRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (valueLeft, valueRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_reflBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl

/-- Control-flow proof for natural-number recursors with four ordered fields. -/
theorem rustDefeqFuel_natRecBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft baseLeft stepLeft targetLeft
      motiveRight baseRight stepRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .natRec motiveLeft baseLeft stepLeft targetLeft)
    (hrightShape : rightResult.term = .natRec motiveRight baseRight stepRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (baseLeft, baseRight), (stepLeft, stepRight),
        (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (motiveLeft = motiveRight ∧ baseLeft = baseRight ∧
      stepLeft = stepRight ∧ targetLeft = targetRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- NatRec conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_natRecBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft baseLeft stepLeft targetLeft
      motiveRight baseRight stepRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .natRec motiveLeft baseLeft stepLeft targetLeft)
    (hrightShape : rightResult.term = .natRec motiveRight baseRight stepRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (baseLeft, baseRight), (stepLeft, stepRight),
        (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(motiveLeft, motiveRight), (baseLeft, baseRight),
      (stepLeft, stepRight), (targetLeft, targetRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have hmotiveConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase motiveLeft))
      (instantiateRuntimeTerm context (erase motiveRight)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hbaseConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase baseLeft))
      (instantiateRuntimeTerm context (erase baseRight)) := by
    cases hfieldConversions with | cons _ rest => cases rest with
      | cons h _ => exact h
  have hstepConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase stepLeft))
      (instantiateRuntimeTerm context (erase stepRight)) := by
    cases hfieldConversions with | cons _ rest => cases rest with
      | cons _ rest => cases rest with | cons h _ => exact h
  have htargetConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase targetLeft))
      (instantiateRuntimeTerm context (erase targetRight)) := by
    cases hfieldConversions with | cons _ rest => cases rest with
      | cons _ rest => cases rest with | cons _ rest =>
        cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.natRec motiveLeft baseLeft stepLeft targetLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.natRec motiveRight baseRight stepRight targetRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.natRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase baseLeft))
        (instantiateRuntimeTerm context (erase stepLeft))
        (instantiateRuntimeTerm context (erase targetLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_natRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.natRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase baseRight))
        (instantiateRuntimeTerm context (erase stepRight))
        (instantiateRuntimeTerm context (erase targetRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_natRec] using hrightOuter.1
  have hnatRecConv := MiniKernel.DependentPi.Conv.natRec
    hmotiveConv hbaseConv hstepConv htargetConv
  have hmodel := rustDefeqFuel_natRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hnatRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- The NatRec branch derives conversions for all four fields from the bounded
field fold and composes them through `Conv.natRec`. -/
theorem rustDefeqFuel_natRecBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft baseLeft stepLeft targetLeft
      motiveRight baseRight stepRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .natRec motiveLeft baseLeft stepLeft targetLeft)
    (hrightShape : rightResult.term = .natRec motiveRight baseRight stepRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (baseLeft, baseRight), (stepLeft, stepRight),
        (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(motiveLeft, motiveRight), (baseLeft, baseRight),
      (stepLeft, stepRight), (targetLeft, targetRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_four context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨hmotiveConv, hbaseConv, hstepConv, htargetConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.natRec motiveLeft baseLeft stepLeft targetLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.natRec motiveRight baseRight stepRight targetRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.natRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase baseLeft))
        (instantiateRuntimeTerm context (erase stepLeft))
        (instantiateRuntimeTerm context (erase targetLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_natRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.natRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase baseRight))
        (instantiateRuntimeTerm context (erase stepRight))
        (instantiateRuntimeTerm context (erase targetRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_natRec] using hrightOuter.1
  have hnatRecConv := MiniKernel.DependentPi.Conv.natRec
    hmotiveConv.1 hbaseConv.1 hstepConv.1 htargetConv.1
  have hmodel := rustDefeqFuel_natRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hnatRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- NatRec branch in the arbitrary-result form used by the global fuel
induction. -/
theorem rustDefeqFuel_natRecBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft baseLeft stepLeft targetLeft
      motiveRight baseRight stepRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .natRec motiveLeft baseLeft stepLeft targetLeft)
    (hrightShape : rightResult.term = .natRec motiveRight baseRight stepRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (baseLeft, baseRight), (stepLeft, stepRight),
        (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_natRecBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl

/-- Control-flow proof for SumRec and its four ordered fields. -/
theorem rustDefeqFuel_sumRecBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft leftHandlerLeft rightHandlerLeft targetLeft
      motiveRight leftHandlerRight rightHandlerRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term =
      .sumRec motiveLeft leftHandlerLeft rightHandlerLeft targetLeft)
    (hrightShape : rightResult.term =
      .sumRec motiveRight leftHandlerRight rightHandlerRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (leftHandlerLeft, leftHandlerRight),
        (rightHandlerLeft, rightHandlerRight), (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (motiveLeft = motiveRight ∧
      leftHandlerLeft = leftHandlerRight ∧ rightHandlerLeft = rightHandlerRight ∧
      targetLeft = targetRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- SumRec conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_sumRecBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft leftHandlerLeft rightHandlerLeft targetLeft
      motiveRight leftHandlerRight rightHandlerRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term =
      .sumRec motiveLeft leftHandlerLeft rightHandlerLeft targetLeft)
    (hrightShape : rightResult.term =
      .sumRec motiveRight leftHandlerRight rightHandlerRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (leftHandlerLeft, leftHandlerRight),
        (rightHandlerLeft, rightHandlerRight), (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(motiveLeft, motiveRight), (leftHandlerLeft, leftHandlerRight),
      (rightHandlerLeft, rightHandlerRight), (targetLeft, targetRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have hmotiveConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase motiveLeft))
      (instantiateRuntimeTerm context (erase motiveRight)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hleftHandlerConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase leftHandlerLeft))
      (instantiateRuntimeTerm context (erase leftHandlerRight)) := by
    cases hfieldConversions with | cons _ rest => cases rest with
      | cons h _ => exact h
  have hrightHandlerConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase rightHandlerLeft))
      (instantiateRuntimeTerm context (erase rightHandlerRight)) := by
    cases hfieldConversions with | cons _ rest => cases rest with
      | cons _ rest => cases rest with | cons h _ => exact h
  have htargetConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase targetLeft))
      (instantiateRuntimeTerm context (erase targetRight)) := by
    cases hfieldConversions with | cons _ rest => cases rest with
      | cons _ rest => cases rest with | cons _ rest =>
        cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.sumRec motiveLeft leftHandlerLeft rightHandlerLeft targetLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.sumRec motiveRight leftHandlerRight rightHandlerRight targetRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.sumRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase leftHandlerLeft))
        (instantiateRuntimeTerm context (erase rightHandlerLeft))
        (instantiateRuntimeTerm context (erase targetLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sumRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.sumRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase leftHandlerRight))
        (instantiateRuntimeTerm context (erase rightHandlerRight))
        (instantiateRuntimeTerm context (erase targetRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sumRec] using hrightOuter.1
  have hsumRecConv := MiniKernel.DependentPi.Conv.sumRec
    hmotiveConv hleftHandlerConv hrightHandlerConv htargetConv
  have hmodel := rustDefeqFuel_sumRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hsumRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- SumRec soundness composes its motive, both handlers, and target
conversions through `Conv.sumRec`. -/
theorem rustDefeqFuel_sumRecBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft leftHandlerLeft rightHandlerLeft targetLeft
      motiveRight leftHandlerRight rightHandlerRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term =
      .sumRec motiveLeft leftHandlerLeft rightHandlerLeft targetLeft)
    (hrightShape : rightResult.term =
      .sumRec motiveRight leftHandlerRight rightHandlerRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (leftHandlerLeft, leftHandlerRight),
        (rightHandlerLeft, rightHandlerRight), (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(motiveLeft, motiveRight), (leftHandlerLeft, leftHandlerRight),
      (rightHandlerLeft, rightHandlerRight), (targetLeft, targetRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_four context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨hmotiveConv, hleftHandlerConv, hrightHandlerConv, htargetConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.sumRec motiveLeft leftHandlerLeft rightHandlerLeft targetLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.sumRec motiveRight leftHandlerRight rightHandlerRight targetRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.sumRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase leftHandlerLeft))
        (instantiateRuntimeTerm context (erase rightHandlerLeft))
        (instantiateRuntimeTerm context (erase targetLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sumRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.sumRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase leftHandlerRight))
        (instantiateRuntimeTerm context (erase rightHandlerRight))
        (instantiateRuntimeTerm context (erase targetRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sumRec] using hrightOuter.1
  have hsumRecConv := MiniKernel.DependentPi.Conv.sumRec
    hmotiveConv.1 hleftHandlerConv.1 hrightHandlerConv.1 htargetConv.1
  have hmodel := rustDefeqFuel_sumRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hsumRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- SumRec branch in the arbitrary-result form used by the global fuel
induction. -/
theorem rustDefeqFuel_sumRecBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft leftHandlerLeft rightHandlerLeft targetLeft
      motiveRight leftHandlerRight rightHandlerRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term =
      .sumRec motiveLeft leftHandlerLeft rightHandlerLeft targetLeft)
    (hrightShape : rightResult.term =
      .sumRec motiveRight leftHandlerRight rightHandlerRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (leftHandlerLeft, leftHandlerRight),
        (rightHandlerLeft, rightHandlerRight), (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_sumRecBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl


/-- SumRec branch soundness from the field conversions supplied by the mutual
fields induction. -/
theorem rustDefeqFuel_sumRecBranch_success_sound_of_fieldConversions
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft leftHandlerLeft rightHandlerLeft targetLeft
      motiveRight leftHandlerRight rightHandlerRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term =
      .sumRec motiveLeft leftHandlerLeft rightHandlerLeft targetLeft)
    (hrightShape : rightResult.term =
      .sumRec motiveRight leftHandlerRight rightHandlerRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (leftHandlerLeft, leftHandlerRight),
        (rightHandlerLeft, rightHandlerRight), (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hfieldConversions : RustDefeqFieldConversions context
      (instantiatedRuntimeContext context).length
      [(motiveLeft, motiveRight), (leftHandlerLeft, leftHandlerRight),
        (rightHandlerLeft, rightHandlerRight), (targetLeft, targetRight)])
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  rcases rustDefeqFieldConversions_four context (instantiatedRuntimeContext context).length
      hfieldConversions with ⟨hmotiveConv, hleftHandlerConv, hrightHandlerConv, htargetConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.sumRec motiveLeft leftHandlerLeft rightHandlerLeft targetLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.sumRec motiveRight leftHandlerRight rightHandlerRight targetRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.sumRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase leftHandlerLeft))
        (instantiateRuntimeTerm context (erase rightHandlerLeft))
        (instantiateRuntimeTerm context (erase targetLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sumRec]
      using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.sumRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase leftHandlerRight))
        (instantiateRuntimeTerm context (erase rightHandlerRight))
        (instantiateRuntimeTerm context (erase targetRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sumRec]
      using hrightOuter.1
  have hinner := MiniKernel.DependentPi.Conv.sumRec
    hmotiveConv.1 hleftHandlerConv.1 hrightHandlerConv.1 htargetConv.1
  have hconv := MiniKernel.DependentPi.Conv.trans hleftOuterConv
    (MiniKernel.DependentPi.Conv.trans hinner (MiniKernel.DependentPi.Conv.symm hrightOuterConv))
  have hcontrol := rustDefeqFuel_sumRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval
    ⟨hcontrol, ⟨hconv, hleftScoped, hrightScoped⟩⟩ rfl

/-- Control-flow proof for the UnitRec branch with its three ordered fields. -/
theorem rustDefeqFuel_unitRecBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft targetLeft motiveRight proofRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .unitRec motiveLeft proofLeft targetLeft)
    (hrightShape : rightResult.term = .unitRec motiveRight proofRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight), (targetLeft, targetRight)] =
      some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (motiveLeft = motiveRight ∧ proofLeft = proofRight ∧
      targetLeft = targetRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- UnitRec conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_unitRecBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft targetLeft motiveRight proofRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .unitRec motiveLeft proofLeft targetLeft)
    (hrightShape : rightResult.term = .unitRec motiveRight proofRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight), (targetLeft, targetRight)] =
      some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hnotSameFields : ¬ (motiveLeft = motiveRight ∧ proofLeft = proofRight ∧
      targetLeft = targetRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2]
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(motiveLeft, motiveRight), (proofLeft, proofRight),
      (targetLeft, targetRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have hmotiveConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase motiveLeft))
      (instantiateRuntimeTerm context (erase motiveRight)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hproofConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase proofLeft))
      (instantiateRuntimeTerm context (erase proofRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons h _ => exact h
  have htargetConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase targetLeft))
      (instantiateRuntimeTerm context (erase targetRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons _ rest => cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.unitRec motiveLeft proofLeft targetLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.unitRec motiveRight proofRight targetRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.unitRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase proofLeft))
        (instantiateRuntimeTerm context (erase targetLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_unitRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.unitRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase proofRight))
        (instantiateRuntimeTerm context (erase targetRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_unitRec] using hrightOuter.1
  have hunitRecConv := MiniKernel.DependentPi.Conv.unitRec
    hmotiveConv hproofConv htargetConv
  have hmodelUnitRec := rustDefeqFuel_unitRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodelUnitRec, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hunitRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- The UnitRec branch combines its motive, proof, and target comparisons
through the corresponding conversion congruence rule. -/
theorem rustDefeqFuel_unitRecBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft targetLeft motiveRight proofRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .unitRec motiveLeft proofLeft targetLeft)
    (hrightShape : rightResult.term = .unitRec motiveRight proofRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight), (targetLeft, targetRight)] =
      some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hnotSameFields : ¬ (motiveLeft = motiveRight ∧ proofLeft = proofRight ∧
      targetLeft = targetRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2]
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(motiveLeft, motiveRight), (proofLeft, proofRight),
      (targetLeft, targetRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_three context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨hmotiveConv, hproofConv, htargetConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.unitRec motiveLeft proofLeft targetLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.unitRec motiveRight proofRight targetRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.unitRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase proofLeft))
        (instantiateRuntimeTerm context (erase targetLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_unitRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.unitRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase proofRight))
        (instantiateRuntimeTerm context (erase targetRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_unitRec] using hrightOuter.1
  have hunitRecConv := MiniKernel.DependentPi.Conv.unitRec
    hmotiveConv.1 hproofConv.1 htargetConv.1
  have hmodelUnitRec := rustDefeqFuel_unitRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodelUnitRec, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hunitRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- UnitRec branch in the arbitrary-result form used by the global fuel
induction. -/
theorem rustDefeqFuel_unitRecBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft targetLeft motiveRight proofRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .unitRec motiveLeft proofLeft targetLeft)
    (hrightShape : rightResult.term = .unitRec motiveRight proofRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight), (targetLeft, targetRight)] =
      some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_unitRecBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl


/-- UnitRec branch soundness from the field conversions supplied by the
mutual fields induction. -/
theorem rustDefeqFuel_unitRecBranch_success_sound_of_fieldConversions
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft targetLeft motiveRight proofRight targetRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .unitRec motiveLeft proofLeft targetLeft)
    (hrightShape : rightResult.term = .unitRec motiveRight proofRight targetRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight), (targetLeft, targetRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hfieldConversions : RustDefeqFieldConversions context
      (instantiatedRuntimeContext context).length
      [(motiveLeft, motiveRight), (proofLeft, proofRight), (targetLeft, targetRight)])
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  rcases rustDefeqFieldConversions_three context (instantiatedRuntimeContext context).length
      hfieldConversions with ⟨hmotiveConv, hproofConv, htargetConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.unitRec motiveLeft proofLeft targetLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.unitRec motiveRight proofRight targetRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.unitRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase proofLeft))
        (instantiateRuntimeTerm context (erase targetLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_unitRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.unitRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase proofRight))
        (instantiateRuntimeTerm context (erase targetRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_unitRec] using hrightOuter.1
  have hinner := MiniKernel.DependentPi.Conv.unitRec
    hmotiveConv.1 hproofConv.1 htargetConv.1
  have hconv := MiniKernel.DependentPi.Conv.trans hleftOuterConv
    (MiniKernel.DependentPi.Conv.trans hinner (MiniKernel.DependentPi.Conv.symm hrightOuterConv))
  have hcontrol := rustDefeqFuel_unitRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval
    ⟨hcontrol, ⟨hconv, hleftScoped, hrightScoped⟩⟩ rfl


/-- Control-flow proof for EmptyRec and its two ordered fields. -/
theorem rustDefeqFuel_emptyRecBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft motiveRight proofRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .emptyRec motiveLeft proofLeft)
    (hrightShape : rightResult.term = .emptyRec motiveRight proofRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (motiveLeft = motiveRight ∧ proofLeft = proofRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- EmptyRec conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_emptyRecBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft motiveRight proofRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .emptyRec motiveLeft proofLeft)
    (hrightShape : rightResult.term = .emptyRec motiveRight proofRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(motiveLeft, motiveRight), (proofLeft, proofRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have hmotiveConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase motiveLeft))
      (instantiateRuntimeTerm context (erase motiveRight)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hproofConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase proofLeft))
      (instantiateRuntimeTerm context (erase proofRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.emptyRec motiveLeft proofLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.emptyRec motiveRight proofRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.emptyRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase proofLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_emptyRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.emptyRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase proofRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_emptyRec] using hrightOuter.1
  have hemptyRecConv := MiniKernel.DependentPi.Conv.emptyRec
    hmotiveConv hproofConv
  have hmodel := rustDefeqFuel_emptyRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hemptyRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- The EmptyRec branch combines motive and proof conversions through
`Conv.emptyRec`. -/
theorem rustDefeqFuel_emptyRecBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft motiveRight proofRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .emptyRec motiveLeft proofLeft)
    (hrightShape : rightResult.term = .emptyRec motiveRight proofRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(motiveLeft, motiveRight), (proofLeft, proofRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_two context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨hmotiveConv, hproofConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.emptyRec motiveLeft proofLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.emptyRec motiveRight proofRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.emptyRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase proofLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_emptyRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.emptyRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase proofRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_emptyRec] using hrightOuter.1
  have hemptyRecConv := MiniKernel.DependentPi.Conv.emptyRec
    hmotiveConv.1 hproofConv.1
  have hmodel := rustDefeqFuel_emptyRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hemptyRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- EmptyRec branch in the arbitrary-result form used by the global fuel
induction. -/
theorem rustDefeqFuel_emptyRecBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft motiveRight proofRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .emptyRec motiveLeft proofLeft)
    (hrightShape : rightResult.term = .emptyRec motiveRight proofRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_emptyRecBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl


/-- EmptyRec branch soundness from the field conversions supplied by the
mutual fields induction. -/
theorem rustDefeqFuel_emptyRecBranch_success_sound_of_fieldConversions
    (context : RustRuntimeContext)
    {fuel : Nat} {left right motiveLeft proofLeft motiveRight proofRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .emptyRec motiveLeft proofLeft)
    (hrightShape : rightResult.term = .emptyRec motiveRight proofRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(motiveLeft, motiveRight), (proofLeft, proofRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hfieldConversions : RustDefeqFieldConversions context
      (instantiatedRuntimeContext context).length
      [(motiveLeft, motiveRight), (proofLeft, proofRight)])
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  rcases rustDefeqFieldConversions_two context (instantiatedRuntimeContext context).length
      hfieldConversions with ⟨hmotiveConv, hproofConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.emptyRec motiveLeft proofLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.emptyRec motiveRight proofRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.emptyRec (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase proofLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_emptyRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.emptyRec (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase proofRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_emptyRec] using hrightOuter.1
  have hinner := MiniKernel.DependentPi.Conv.emptyRec hmotiveConv.1 hproofConv.1
  have hconv := MiniKernel.DependentPi.Conv.trans hleftOuterConv
    (MiniKernel.DependentPi.Conv.trans hinner (MiniKernel.DependentPi.Conv.symm hrightOuterConv))
  have hcontrol := rustDefeqFuel_emptyRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval
    ⟨hcontrol, ⟨hconv, hleftScoped, hrightScoped⟩⟩ rfl


/-- Control-flow proof for EqRec and its six ordered fields. -/
theorem rustDefeqFuel_eqRecBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft
      typeRight leftRight motiveRight proofRight valueRight equationRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term =
      .eqRec typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft)
    (hrightShape : rightResult.term =
      .eqRec typeRight leftRight motiveRight proofRight valueRight equationRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (leftLeft, leftRight), (motiveLeft, motiveRight),
        (proofLeft, proofRight), (valueLeft, valueRight), (equationLeft, equationRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (typeLeft = typeRight ∧ leftLeft = leftRight ∧
      motiveLeft = motiveRight ∧ proofLeft = proofRight ∧
      valueLeft = valueRight ∧ equationLeft = equationRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- EqRec conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_eqRecBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft
      typeRight leftRight motiveRight proofRight valueRight equationRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term =
      .eqRec typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft)
    (hrightShape : rightResult.term =
      .eqRec typeRight leftRight motiveRight proofRight valueRight equationRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (leftLeft, leftRight), (motiveLeft, motiveRight),
        (proofLeft, proofRight), (valueLeft, valueRight), (equationLeft, equationRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(typeLeft, typeRight), (leftLeft, leftRight), (motiveLeft, motiveRight),
      (proofLeft, proofRight), (valueLeft, valueRight), (equationLeft, equationRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have htypeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase typeLeft))
      (instantiateRuntimeTerm context (erase typeRight)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hleftConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase leftLeft))
      (instantiateRuntimeTerm context (erase leftRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons h _ => exact h
  have hmotiveConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase motiveLeft))
      (instantiateRuntimeTerm context (erase motiveRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons _ rest =>
            cases rest with | cons h _ => exact h
  have hproofConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase proofLeft))
      (instantiateRuntimeTerm context (erase proofRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons _ rest =>
            cases rest with | cons _ rest =>
                  cases rest with | cons h _ => exact h
  have hvalueConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase valueLeft))
      (instantiateRuntimeTerm context (erase valueRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons _ rest =>
            cases rest with | cons _ rest =>
                  cases rest with | cons _ rest =>
                        cases rest with | cons h _ => exact h
  have hequationConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase equationLeft))
      (instantiateRuntimeTerm context (erase equationRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons _ rest =>
            cases rest with | cons _ rest =>
                  cases rest with | cons _ rest =>
                        cases rest with | cons _ rest =>
                              cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.eqRec typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.eqRec typeRight leftRight motiveRight proofRight valueRight equationRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.eqRec (instantiateRuntimeTerm context (erase typeLeft))
        (instantiateRuntimeTerm context (erase leftLeft))
        (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase proofLeft))
        (instantiateRuntimeTerm context (erase valueLeft))
        (instantiateRuntimeTerm context (erase equationLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_eqRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.eqRec (instantiateRuntimeTerm context (erase typeRight))
        (instantiateRuntimeTerm context (erase leftRight))
        (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase proofRight))
        (instantiateRuntimeTerm context (erase valueRight))
        (instantiateRuntimeTerm context (erase equationRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_eqRec] using hrightOuter.1
  have heqRecConv := MiniKernel.DependentPi.Conv.eqRec htypeConv hleftConv hmotiveConv
    hproofConv hvalueConv hequationConv
  have hmodel := rustDefeqFuel_eqRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans heqRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- EqRec soundness composes its type, left endpoint, motive, proof, value, and
equation conversions through `Conv.eqRec`. -/
theorem rustDefeqFuel_eqRecBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft
      typeRight leftRight motiveRight proofRight valueRight equationRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term =
      .eqRec typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft)
    (hrightShape : rightResult.term =
      .eqRec typeRight leftRight motiveRight proofRight valueRight equationRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (leftLeft, leftRight), (motiveLeft, motiveRight),
        (proofLeft, proofRight), (valueLeft, valueRight), (equationLeft, equationRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(typeLeft, typeRight), (leftLeft, leftRight), (motiveLeft, motiveRight),
      (proofLeft, proofRight), (valueLeft, valueRight), (equationLeft, equationRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_six context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨htypeConv, hleftConv, hmotiveConv, hproofConv, hvalueConv, hequationConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.eqRec typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.eqRec typeRight leftRight motiveRight proofRight valueRight equationRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.eqRec (instantiateRuntimeTerm context (erase typeLeft))
        (instantiateRuntimeTerm context (erase leftLeft))
        (instantiateRuntimeTerm context (erase motiveLeft))
        (instantiateRuntimeTerm context (erase proofLeft))
        (instantiateRuntimeTerm context (erase valueLeft))
        (instantiateRuntimeTerm context (erase equationLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_eqRec] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.eqRec (instantiateRuntimeTerm context (erase typeRight))
        (instantiateRuntimeTerm context (erase leftRight))
        (instantiateRuntimeTerm context (erase motiveRight))
        (instantiateRuntimeTerm context (erase proofRight))
        (instantiateRuntimeTerm context (erase valueRight))
        (instantiateRuntimeTerm context (erase equationRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_eqRec] using hrightOuter.1
  have heqRecConv := MiniKernel.DependentPi.Conv.eqRec htypeConv.1 hleftConv.1 hmotiveConv.1
    hproofConv.1 hvalueConv.1 hequationConv.1
  have hmodel := rustDefeqFuel_eqRecBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodel, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans heqRecConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩

/-- EqRec branch in the arbitrary-result form used by the global fuel
induction. -/
theorem rustDefeqFuel_eqRecBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft
      typeRight leftRight motiveRight proofRight valueRight equationRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term =
      .eqRec typeLeft leftLeft motiveLeft proofLeft valueLeft equationLeft)
    (hrightShape : rightResult.term =
      .eqRec typeRight leftRight motiveRight proofRight valueRight equationRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(typeLeft, typeRight), (leftLeft, leftRight), (motiveLeft, motiveRight),
        (proofLeft, proofRight), (valueLeft, valueRight), (equationLeft, equationRight)] =
      some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_eqRecBranch_inductionStep_conv context
    hsyntax hpostSyntax hleftScoped hrightScoped hleftWhnf hrightWhnf
    hleftShape hrightShape hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl


/-- Control-flow proof for left sum injections and their two fields. -/
theorem rustDefeqFuel_inlBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .inl sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inl sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (sumLeft = sumRight ∧ payloadLeft = payloadRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- INL conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_inlBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .inl sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inl sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(sumLeft, sumRight), (payloadLeft, payloadRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have htypeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase sumLeft))
      (instantiateRuntimeTerm context (erase sumRight)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hvalueConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase payloadLeft))
      (instantiateRuntimeTerm context (erase payloadRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.inl sumLeft payloadLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.inl sumRight payloadRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.inl (instantiateRuntimeTerm context (erase sumLeft))
        (instantiateRuntimeTerm context (erase payloadLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_inl] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.inl (instantiateRuntimeTerm context (erase sumRight))
        (instantiateRuntimeTerm context (erase payloadRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_inl] using hrightOuter.1
  have hinlConv := MiniKernel.DependentPi.Conv.inl htypeConv hvalueConv
  have hmodelINL := rustDefeqFuel_inlBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodelINL, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hinlConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩


/-- The left injection branch combines sum type and payload conversions through
`Conv.inl`. -/
theorem rustDefeqFuel_inlBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .inl sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inl sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(sumLeft, sumRight), (payloadLeft, payloadRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_two context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨htypeConv, hvalueConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.inl sumLeft payloadLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.inl sumRight payloadRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.inl (instantiateRuntimeTerm context (erase sumLeft))
        (instantiateRuntimeTerm context (erase payloadLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_inl] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.inl (instantiateRuntimeTerm context (erase sumRight))
        (instantiateRuntimeTerm context (erase payloadRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_inl] using hrightOuter.1
  have hinlConv := MiniKernel.DependentPi.Conv.inl htypeConv.1 hvalueConv.1
  have hmodelINL := rustDefeqFuel_inlBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodelINL, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hinlConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩


/-- Control-flow proof for right sum injections and their two fields. -/

theorem rustDefeqFuel_inrBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .inr sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inr sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (sumLeft = sumRight ∧ payloadLeft = payloadRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hnotSameFields, hfields,
    hfieldsEqual, RustDefeqFuelResult.weakenTo]

/-- INR conversion step using unscoped recursive hypotheses. -/
theorem rustDefeqFuel_inrBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .inr sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inr sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_conv_of_boundedIH
    (context := context) (environment := [])
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(sumLeft, sumRight), (payloadLeft, payloadRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  have htypeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase sumLeft))
      (instantiateRuntimeTerm context (erase sumRight)) := by
    cases hfieldConversions with | cons h _ => exact h
  have hvalueConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase payloadLeft))
      (instantiateRuntimeTerm context (erase payloadRight)) := by
    cases hfieldConversions with | cons _ rest =>
      cases rest with | cons h _ => exact h
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.inr sumLeft payloadLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.inr sumRight payloadRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.inr (instantiateRuntimeTerm context (erase sumLeft))
        (instantiateRuntimeTerm context (erase payloadLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_inr] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.inr (instantiateRuntimeTerm context (erase sumRight))
        (instantiateRuntimeTerm context (erase payloadRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_inr] using hrightOuter.1
  have hinrConv := MiniKernel.DependentPi.Conv.inr htypeConv hvalueConv
  have hmodelINR := rustDefeqFuel_inrBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodelINR, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hinrConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩


/-- The right injection branch combines sum type and payload conversions through
`Conv.inr`. -/
theorem rustDefeqFuel_inrBranch_inductionStep
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftShape : leftResult.term = .inr sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inr sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight))) :
    (rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨fieldResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hfieldsBound := fieldResult.remaining.isLt
        omega⟩⟩) ∧
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hfieldFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hfieldIH : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel ≤ rightResult.remaining.val →
      rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)) := by
    intro subFuel subLeft subRight subResult hbound hrun hequal
    exact hih (Nat.lt_of_le_of_lt hbound hfieldFuelLt) hrun hequal
  have hfieldConversions := rustDefeqFields_true_scopedConv_of_boundedIH
    (context := context) (environment := [])
    (contextDepth := (instantiatedRuntimeContext context).length)
    (baseFuel := rightResult.remaining.val) (currentFuel := rightResult.remaining.val)
    (fields := [(sumLeft, sumRight), (payloadLeft, payloadRight)]) (result := fieldResult)
    (Nat.le_refl _) hfields hfieldsEqual hfieldIH
  rcases rustDefeqFieldConversions_two context
    (instantiatedRuntimeContext context).length hfieldConversions with
    ⟨htypeConv, hvalueConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.inr sumLeft payloadLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.inr sumRight payloadRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.inr (instantiateRuntimeTerm context (erase sumLeft))
        (instantiateRuntimeTerm context (erase payloadLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_inr] using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.inr (instantiateRuntimeTerm context (erase sumRight))
        (instantiateRuntimeTerm context (erase payloadRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_inr] using hrightOuter.1
  have hinrConv := MiniKernel.DependentPi.Conv.inr htypeConv.1 hvalueConv.1
  have hmodelINR := rustDefeqFuel_inrBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact ⟨hmodelINR, ⟨MiniKernel.DependentPi.Conv.trans hleftOuterConv
      (MiniKernel.DependentPi.Conv.trans hinrConv
        (MiniKernel.DependentPi.Conv.symm hrightOuterConv)),
    hleftScoped, hrightScoped⟩⟩


/-- Injection soundness cases in the arbitrary-result form used by the global
fuel induction. -/
theorem rustDefeqFuel_inlBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .inl sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inl sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 → rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧ MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_inlBranch_inductionStep_conv context hsyntax hpostSyntax
    hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
    hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl

theorem rustDefeqFuel_inrBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .inr sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inr sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 → rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧ MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hstep := rustDefeqFuel_inrBranch_inductionStep_conv context hsyntax hpostSyntax
    hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
    hfields hfieldsEqual hih
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hstep rfl


/-- INL branch soundness from the field conversions supplied by the mutual
fields induction. -/
theorem rustDefeqFuel_inlBranch_success_sound_of_fieldConversions
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .inl sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inl sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hfieldConversions : RustDefeqFieldConversions context
      (instantiatedRuntimeContext context).length
      [(sumLeft, sumRight), (payloadLeft, payloadRight)])
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  rcases rustDefeqFieldConversions_two context (instantiatedRuntimeContext context).length
      hfieldConversions with ⟨hsumConv, hpayloadConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left (.inl sumLeft payloadLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right (.inl sumRight payloadRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.inl (instantiateRuntimeTerm context (erase sumLeft))
        (instantiateRuntimeTerm context (erase payloadLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_inl]
      using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.inl (instantiateRuntimeTerm context (erase sumRight))
        (instantiateRuntimeTerm context (erase payloadRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_inl]
      using hrightOuter.1
  have hinner := MiniKernel.DependentPi.Conv.inl hsumConv.1 hpayloadConv.1
  have hconv := MiniKernel.DependentPi.Conv.trans hleftOuterConv
    (MiniKernel.DependentPi.Conv.trans hinner (MiniKernel.DependentPi.Conv.symm hrightOuterConv))
  have hcontrol := rustDefeqFuel_inlBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval
    ⟨hcontrol, ⟨hconv, hleftScoped, hrightScoped⟩⟩ rfl


/-- INR branch soundness from the field conversions supplied by the mutual
fields induction. -/
theorem rustDefeqFuel_inrBranch_success_sound_of_fieldConversions
    (context : RustRuntimeContext)
    {fuel : Nat} {left right sumLeft payloadLeft sumRight payloadRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {fieldResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right)
    (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .inr sumLeft payloadLeft)
    (hrightShape : rightResult.term = .inr sumRight payloadRight)
    (hfields : rustDefeqFields context [] rightResult.remaining.val
      [(sumLeft, sumRight), (payloadLeft, payloadRight)] = some fieldResult)
    (hfieldsEqual : fieldResult.equal = true)
    (hfieldConversions : RustDefeqFieldConversions context
      (instantiatedRuntimeContext context).length
      [(sumLeft, sumRight), (payloadLeft, payloadRight)])
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  rcases rustDefeqFieldConversions_two context (instantiatedRuntimeContext context).length
      hfieldConversions with ⟨hsumConv, hpayloadConv⟩
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left (.inr sumLeft payloadLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right (.inr sumRight payloadRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.inr (instantiateRuntimeTerm context (erase sumLeft))
        (instantiateRuntimeTerm context (erase payloadLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_inr]
      using hleftOuter.1
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.inr (instantiateRuntimeTerm context (erase sumRight))
        (instantiateRuntimeTerm context (erase payloadRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_inr]
      using hrightOuter.1
  have hinner := MiniKernel.DependentPi.Conv.inr hsumConv.1 hpayloadConv.1
  have hconv := MiniKernel.DependentPi.Conv.trans hleftOuterConv
    (MiniKernel.DependentPi.Conv.trans hinner (MiniKernel.DependentPi.Conv.symm hrightOuterConv))
  have hcontrol := rustDefeqFuel_inrBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsEqual
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval
    ⟨hcontrol, ⟨hconv, hleftScoped, hrightScoped⟩⟩ rfl

/-- Control flow for a lambda comparison: compare domains, then bodies beneath
the pushed assumption, carrying one shared fuel budget. -/
theorem rustDefeqFuel_lambdaBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm} {leftName rightName : String}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .lam leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .lam rightName domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hdomainTrue : domainResult.equal = true)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hbodyTrue : bodyResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨bodyResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hdomainBound := domainResult.remaining.isLt
        have hbodyBound := bodyResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧
      bodyLeft = bodyRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hpostSyntax, hnotSameFields,
    hdomain, hdomainTrue, hbody, hbodyTrue, RustDefeqFuelResult.weakenTo]

/-- Control flow for a Pi comparison: compare domains, then bodies beneath
the pushed assumption, carrying one shared fuel budget. -/
theorem rustDefeqFuel_piBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm} {leftName rightName : String}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .pi leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .pi rightName domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hdomainTrue : domainResult.equal = true)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hbodyTrue : bodyResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨bodyResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hdomainBound := domainResult.remaining.isLt
        have hbodyBound := bodyResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧
      bodyLeft = bodyRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2.1, heq.2.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hpostSyntax, hnotSameFields,
    hdomain, hdomainTrue, hbody, hbodyTrue, RustDefeqFuelResult.weakenTo]


/-- Conditional semantic soundness of the lambda branch. The body conversion
comes from the recursive comparison under the pushed assumption and is
identified with the binder body in Lean's `Conv.lam` rule. -/
theorem rustDefeqFuel_lambdaBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm} {leftName rightName : String}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .lam leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .lam rightName domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hdomainTrue : domainResult.equal = true)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hbodyTrue : bodyResult.equal = true)
    (hih : ∀ {subContext : RustRuntimeContext} {subFuel : Nat}
      {subLeft subRight : RustTerm} {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel subContext [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm subContext (erase subLeft))
        (instantiateRuntimeTerm subContext (erase subRight))) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hdomainFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hdomainConv := hih (subContext := context) hdomainFuelLt hdomain hdomainTrue
  have hbodyFuelLt : domainResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    have hdomainBound := domainResult.remaining.isLt
    omega
  have hbodyConvRaw := hih
    (subContext := { ty := domainLeft, value := none } :: context)
    hbodyFuelLt hbody hbodyTrue
  have hbodyConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux context 1 (erase bodyLeft))
      (instantiateRuntimeTermAux context 1 (erase bodyRight)) := by
    simpa [instantiateRuntimeTerm_cons_none] using hbodyConvRaw
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.lam leftName domainLeft bodyLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.lam rightName domainRight bodyRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_conv
  have hrightOuter := hrightTrace.empty_instantiated_conv
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.lam (instantiateRuntimeTerm context (erase domainLeft))
        (instantiateRuntimeTermAux context 1 (erase bodyLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_lam] using hleftOuter
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.lam (instantiateRuntimeTerm context (erase domainRight))
        (instantiateRuntimeTermAux context 1 (erase bodyRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_lam] using hrightOuter
  have hlamConv := MiniKernel.DependentPi.Conv.lam hdomainConv hbodyConv
  exact MiniKernel.DependentPi.Conv.trans hleftOuterConv
    (MiniKernel.DependentPi.Conv.trans hlamConv
      (MiniKernel.DependentPi.Conv.symm hrightOuterConv))

/-- Conditional semantic soundness of the Pi branch. The body conversion
comes from the recursive comparison under the pushed assumption and is
identified with the binder body in Lean's `Conv.pi` rule. -/
theorem rustDefeqFuel_piBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm} {leftName rightName : String}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .pi leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .pi rightName domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hdomainTrue : domainResult.equal = true)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hbodyTrue : bodyResult.equal = true)
    (hih : ∀ {subContext : RustRuntimeContext} {subFuel : Nat}
      {subLeft subRight : RustTerm} {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel subContext [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm subContext (erase subLeft))
        (instantiateRuntimeTerm subContext (erase subRight))) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hdomainFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hdomainConv := hih (subContext := context) hdomainFuelLt hdomain hdomainTrue
  have hbodyFuelLt : domainResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    have hdomainBound := domainResult.remaining.isLt
    omega
  have hbodyConvRaw := hih
    (subContext := { ty := domainLeft, value := none } :: context)
    hbodyFuelLt hbody hbodyTrue
  have hbodyConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux context 1 (erase bodyLeft))
      (instantiateRuntimeTermAux context 1 (erase bodyRight)) := by
    simpa [instantiateRuntimeTerm_cons_none] using hbodyConvRaw
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.pi leftName domainLeft bodyLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.pi rightName domainRight bodyRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_conv
  have hrightOuter := hrightTrace.empty_instantiated_conv
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.pi (instantiateRuntimeTerm context (erase domainLeft))
        (instantiateRuntimeTermAux context 1 (erase bodyLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_pi] using hleftOuter
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.pi (instantiateRuntimeTerm context (erase domainRight))
        (instantiateRuntimeTermAux context 1 (erase bodyRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_pi] using hrightOuter
  have hlamConv := MiniKernel.DependentPi.Conv.pi hdomainConv hbodyConv
  exact MiniKernel.DependentPi.Conv.trans hleftOuterConv
    (MiniKernel.DependentPi.Conv.trans hlamConv
      (MiniKernel.DependentPi.Conv.symm hrightOuterConv))


/-- Control flow for a Sigma comparison: compare domains, then bodies beneath
the pushed assumption, carrying one shared fuel budget. -/
theorem rustDefeqFuel_sigmaBranch_control
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .sigma domainLeft bodyLeft)
    (hrightShape : rightResult.term = .sigma domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hdomainTrue : domainResult.equal = true)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hbodyTrue : bodyResult.equal = true) :
    rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨bodyResult.remaining.val, by
        have hleftBound := leftResult.remaining.isLt
        have hrightBound := rightResult.remaining.isLt
        have hdomainBound := domainResult.remaining.isLt
        have hbodyBound := bodyResult.remaining.isLt
        omega⟩⟩ := by
  have hnotSameFields : ¬ (domainLeft = domainRight ∧ bodyLeft = bodyRight) := by
    intro heq
    apply hpostSyntax
    rw [hleftShape, hrightShape, heq.1, heq.2]
  rw [rustDefeqFuel.eq_2]
  simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf,
    hrightWhnf, hleftShape, hrightShape, hpostSyntax, hnotSameFields,
    hdomain, hdomainTrue, hbody, hbodyTrue, RustDefeqFuelResult.weakenTo]

/-- Conditional semantic soundness of the dependent Sigma branch. The body conversion
comes from the recursive comparison under the pushed assumption and is
identified with the binder body in Lean's `Conv.sigma` rule. -/
theorem rustDefeqFuel_sigmaBranch_inductionStep_conv
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .sigma domainLeft bodyLeft)
    (hrightShape : rightResult.term = .sigma domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hdomainTrue : domainResult.equal = true)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hbodyTrue : bodyResult.equal = true)
    (hih : ∀ {subContext : RustRuntimeContext} {subFuel : Nat}
      {subLeft subRight : RustTerm} {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 →
      rustDefeqFuel subContext [] subFuel subLeft subRight = some subResult →
      subResult.equal = true →
      MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm subContext (erase subLeft))
        (instantiateRuntimeTerm subContext (erase subRight))) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hdomainFuelLt : rightResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    omega
  have hdomainConv := hih (subContext := context) hdomainFuelLt hdomain hdomainTrue
  have hbodyFuelLt : domainResult.remaining.val < fuel + 1 := by
    have hrightBound := rightResult.remaining.isLt
    have hdomainBound := domainResult.remaining.isLt
    omega
  have hbodyConvRaw := hih
    (subContext := { ty := domainLeft, value := none } :: context)
    hbodyFuelLt hbody hbodyTrue
  have hbodyConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux context 1 (erase bodyLeft))
      (instantiateRuntimeTermAux context 1 (erase bodyRight)) := by
    simpa [instantiateRuntimeTerm_cons_none] using hbodyConvRaw
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.sigma domainLeft bodyLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.sigma domainRight bodyRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_conv
  have hrightOuter := hrightTrace.empty_instantiated_conv
  have hleftOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.sigma (instantiateRuntimeTerm context (erase domainLeft))
        (instantiateRuntimeTermAux context 1 (erase bodyLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sigma] using hleftOuter
  have hrightOuterConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.sigma (instantiateRuntimeTerm context (erase domainRight))
        (instantiateRuntimeTermAux context 1 (erase bodyRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux_sigma] using hrightOuter
  have hlamConv := MiniKernel.DependentPi.Conv.sigma hdomainConv hbodyConv
  exact MiniKernel.DependentPi.Conv.trans hleftOuterConv
    (MiniKernel.DependentPi.Conv.trans hlamConv
      (MiniKernel.DependentPi.Conv.symm hrightOuterConv))

/-- Turn the lambda branch's evaluator control and semantic induction step into
the success theorem consumed by the global fuel induction. -/
theorem rustDefeqFuel_lambdaBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm} {leftName rightName : String}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .lam leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .lam rightName domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hdomainTrue : domainResult.equal = true)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hbodyTrue : bodyResult.equal = true)
    (hih : ∀ {subContext : RustRuntimeContext} {subFuel : Nat}
      {subLeft subRight : RustTerm} {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 → rustDefeqFuel subContext [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm subContext (erase subLeft))
        (instantiateRuntimeTerm subContext (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧ MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hcontrol := rustDefeqFuel_lambdaBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hdomain hdomainTrue hbody hbodyTrue
  have hconv := rustDefeqFuel_lambdaBranch_inductionStep_conv context
    hleftWhnf hrightWhnf hleftShape hrightShape hdomain hdomainTrue hbody hbodyTrue
    (fun hlt heval' htrue => hih hlt heval' htrue)
  rw [hcontrol] at heval
  injection heval with heq
  subst result
  exact ⟨rfl, hconv, hleftScoped, hrightScoped⟩


/-- Turn the Pi branch's evaluator control and semantic induction step into
the success theorem consumed by the global fuel induction. -/
theorem rustDefeqFuel_piBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm} {leftName rightName : String}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .pi leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .pi rightName domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hdomainTrue : domainResult.equal = true)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hbodyTrue : bodyResult.equal = true)
    (hih : ∀ {subContext : RustRuntimeContext} {subFuel : Nat}
      {subLeft subRight : RustTerm} {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 → rustDefeqFuel subContext [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm subContext (erase subLeft))
        (instantiateRuntimeTerm subContext (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧ MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hcontrol := rustDefeqFuel_piBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hdomain hdomainTrue hbody hbodyTrue
  have hconv := rustDefeqFuel_piBranch_inductionStep_conv context
    hleftWhnf hrightWhnf hleftShape hrightShape hdomain hdomainTrue hbody hbodyTrue
    (fun hlt heval' htrue => hih hlt heval' htrue)
  rw [hcontrol] at heval
  injection heval with heq
  subst result
  exact ⟨rfl, hconv, hleftScoped, hrightScoped⟩


/-- Turn the Sigma branch's evaluator control and semantic induction step into
the success theorem consumed by the global fuel induction. -/
theorem rustDefeqFuel_sigmaBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm} {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .sigma domainLeft bodyLeft)
    (hrightShape : rightResult.term = .sigma domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hdomainTrue : domainResult.equal = true)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hbodyTrue : bodyResult.equal = true)
    (hih : ∀ {subContext : RustRuntimeContext} {subFuel : Nat}
      {subLeft subRight : RustTerm} {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 → rustDefeqFuel subContext [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm subContext (erase subLeft))
        (instantiateRuntimeTerm subContext (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧ MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hcontrol := rustDefeqFuel_sigmaBranch_control context hsyntax hpostSyntax
    hleftWhnf hrightWhnf hleftShape hrightShape hdomain hdomainTrue hbody hbodyTrue
  have hconv := rustDefeqFuel_sigmaBranch_inductionStep_conv context
    hleftWhnf hrightWhnf hleftShape hrightShape hdomain hdomainTrue hbody hbodyTrue
    (fun hlt heval' htrue => hih hlt heval' htrue)
  rw [hcontrol] at heval
  injection heval with heq
  subst result
  exact ⟨rfl, hconv, hleftScoped, hrightScoped⟩

/-- A successful projection comparison is sound when its projected values
compare successfully. -/
theorem rustDefeqFuel_fstBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right pairLeft pairRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {pairResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .fst pairLeft)
    (hrightShape : rightResult.term = .fst pairRight)
    (hpair : rustDefeqFuel context [] rightResult.remaining.val pairLeft pairRight = some pairResult)
    (hpairTrue : pairResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 → rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧ MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hcontrol : rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨pairResult.remaining.val, by
        have hl := leftResult.remaining.isLt
        have hr := rightResult.remaining.isLt
        have hp := pairResult.remaining.isLt
        omega⟩⟩ := by
    have hpairNe : pairLeft ≠ pairRight := by
      intro heq
      apply hpostSyntax
      rw [hleftShape, hrightShape, heq]
    rw [rustDefeqFuel.eq_2]
    simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hpairNe, hpair, hpairTrue, RustDefeqFuelResult.weakenTo]
  have hpairFuel : rightResult.remaining.val < fuel + 1 := by
    have hr := rightResult.remaining.isLt
    omega
  have hpairConv := (hih hpairFuel hpair hpairTrue)
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left (.fst pairLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right (.fst pairRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftShapeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.fst (instantiateRuntimeTerm context (erase pairLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_fst]
      using hleftOuter.1
  have hrightShapeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.fst (instantiateRuntimeTerm context (erase pairRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_fst]
      using hrightOuter.1
  rw [hcontrol] at heval
  injection heval with heq
  subst result
  exact ⟨rfl, MiniKernel.DependentPi.Conv.trans hleftShapeConv
    (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.fst hpairConv)
      (MiniKernel.DependentPi.Conv.symm hrightShapeConv)), hleftScoped, hrightScoped⟩


/-- A successful projection comparison is sound when its projected values
compare successfully. -/
theorem rustDefeqFuel_sndBranch_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right pairLeft pairRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {pairResult : RustDefeqFuelResult rightResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    (hsyntax : left ≠ right) (hpostSyntax : leftResult.term ≠ rightResult.term)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .snd pairLeft)
    (hrightShape : rightResult.term = .snd pairRight)
    (hpair : rustDefeqFuel context [] rightResult.remaining.val pairLeft pairRight = some pairResult)
    (hpairTrue : pairResult.equal = true)
    (hih : ∀ {subFuel : Nat} {subLeft subRight : RustTerm}
      {subResult : RustDefeqFuelResult subFuel},
      subFuel < fuel + 1 → rustDefeqFuel context [] subFuel subLeft subRight = some subResult →
      subResult.equal = true → MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase subLeft))
        (instantiateRuntimeTerm context (erase subRight)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧ MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hcontrol : rustDefeqFuel context [] (fuel + 1) left right =
      some ⟨true, ⟨pairResult.remaining.val, by
        have hl := leftResult.remaining.isLt
        have hr := rightResult.remaining.isLt
        have hp := pairResult.remaining.isLt
        omega⟩⟩ := by
    have hpairNe : pairLeft ≠ pairRight := by
      intro heq
      apply hpostSyntax
      rw [hleftShape, hrightShape, heq]
    rw [rustDefeqFuel.eq_2]
    simp [rustNatValueU64, rustNatValue, beq_iff_eq, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hpairNe, hpair, hpairTrue, RustDefeqFuelResult.weakenTo]
  have hpairFuel : rightResult.remaining.val < fuel + 1 := by
    have hr := rightResult.remaining.isLt
    omega
  have hpairConv := (hih hpairFuel hpair hpairTrue)
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left (.snd pairLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right (.snd pairRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context []
      leftResult.remaining.val right hrightWhnf
  have hleftOuter := hleftTrace.empty_instantiated_scopedConv_ofSourceScope hleftScoped
  have hrightOuter := hrightTrace.empty_instantiated_scopedConv_ofSourceScope hrightScoped
  have hleftShapeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.snd (instantiateRuntimeTerm context (erase pairLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_snd]
      using hleftOuter.1
  have hrightShapeConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.snd (instantiateRuntimeTerm context (erase pairRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_snd]
      using hrightOuter.1
  rw [hcontrol] at heval
  injection heval with heq
  subst result
  exact ⟨rfl, MiniKernel.DependentPi.Conv.trans hleftShapeConv
    (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.snd hpairConv)
      (MiniKernel.DependentPi.Conv.symm hrightShapeConv)), hleftScoped, hrightScoped⟩


/-- Exact syntax is accepted before consulting fuel, leaving the budget intact. -/
theorem rustDefeqFuel_syntax_fastPath (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) (term : RustTerm) :
    rustDefeqFuel context environment fuel term term =
      some ⟨true, ⟨fuel, by omega⟩⟩ := by
  cases fuel with
  | zero => rw [rustDefeqFuel.eq_1]; simp
  | succ remaining => rw [rustDefeqFuel.eq_2]; simp

/-- Any successful exact-syntax comparison returns true without spending
fuel, even when the result is supplied abstractly by the caller. -/
theorem rustDefeqFuel_syntax_success_result
    (context : RustRuntimeContext) (environment : RustEnvironment)
    (fuel : Nat) (term : RustTerm) {result : RustDefeqFuelResult fuel}
    (heval : rustDefeqFuel context environment fuel term term = some result) :
    result.equal = true ∧ result.remaining.val = fuel := by
  cases fuel with
  | zero =>
      rw [rustDefeqFuel.eq_1] at heval
      simp at heval
      cases heval
      simp
  | succ remaining =>
      rw [rustDefeqFuel.eq_2] at heval
      simp at heval
      cases heval
      simp

/-- Base case for fuel induction: a successful comparison at zero fuel can
only be the exact-syntax fast path, so its semantic conversion is reflexive. -/
theorem rustDefeqFuel_zero_success_result
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {left right : RustTerm} {result : RustDefeqFuelResult 0}
    (heval : rustDefeqFuel context environment 0 left right = some result) :
    result.equal = true ∧ result.remaining.val = 0 := by
  by_cases hsyntax : left == right
  · simp [rustDefeqFuel.eq_1, hsyntax] at heval
    cases heval
    simp
  · simp [rustDefeqFuel.eq_1, hsyntax] at heval

theorem rustDefeqFuel_zero_true_conv
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {left right : RustTerm} {result : RustDefeqFuelResult 0}
    (heval : rustDefeqFuel context environment 0 left right = some result) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hterms : left = right := by
    by_cases hsyntax : left == right
    · exact beq_iff_eq.mp hsyntax
    · simp [rustDefeqFuel.eq_1, hsyntax] at heval
  subst right
  exact MiniKernel.DependentPi.Conv.refl _

/-- Scoped base case for mutual comparator soundness. At zero fuel, any
successful result must use exact syntax, so its inputs are related by the
reflexive scoped conversion. -/
theorem rustDefeqFuel_zero_true_scopedConv
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {contextDepth : Nat} {left right : RustTerm}
    {result : RustDefeqFuelResult 0}
    (heval : rustDefeqFuel context environment 0 left right = some result)
    (hleftScoped : MiniKernel.Scoped contextDepth
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped contextDepth
      (instantiateRuntimeTerm context (erase right))) :
    MiniKernel.DependentPi.ScopedConv contextDepth
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have ⟨_, _⟩ := rustDefeqFuel_zero_success_result context environment heval
  have hsyntax : left = right := by
    by_cases hbeq : left == right
    · exact beq_iff_eq.mp hbeq
    · simp [rustDefeqFuel.eq_1, hbeq] at heval
  subst right
  exact ⟨MiniKernel.DependentPi.Conv.refl _, hleftScoped, hrightScoped⟩

/-- Scoped zero-fuel base case for ordered field folds. Each successful field
comparison is exact syntax, and the fold's pointwise scope invariant turns
those reflexive conversions into scoped conversions. -/
theorem rustDefeqFields_zero_true_scopedConv
    (context : RustRuntimeContext) (environment : RustEnvironment)
    {contextDepth : Nat} {fields : List (RustTerm × RustTerm)}
    {result : RustDefeqFuelResult 0}
    (hfields : rustDefeqFields context environment 0 fields = some result)
    (hresult : result.equal = true)
    (hfieldsScoped : RustDefeqFieldsScoped context contextDepth fields) :
    RustDefeqFieldConversions context contextDepth fields := by
  apply rustDefeqFields_true_scopedConv_of_boundedScopedIH
    (context := context) (environment := environment)
    (contextDepth := contextDepth) (baseFuel := 0) (currentFuel := 0)
    (fields := fields) (result := result) (Nat.le_refl _)
    hfieldsScoped hfields hresult
  intro subFuel left right subResult hbound hrun htrue hleftScoped hrightScoped
  have hzero : subFuel = 0 := by omega
  subst subFuel
  exact rustDefeqFuel_zero_true_scopedConv context environment hrun
    hleftScoped hrightScoped

/-- Successful WHNF preserves scope after runtime-local instantiation. This
lets the comparator induction recover scopes for constructor fields from the
scoped source terms supplied by its invariant. -/
theorem rustWhnfFuel_preserves_instantiatedScope
    (context : RustRuntimeContext)
    {fuel : Nat} {source : RustTerm} {result : WhnfFuelResult fuel}
    (hsourceScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase source)))
    (hwhnf : rustWhnfFuel context [] fuel source = some result) :
    MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase result.term)) := by
  have htrace := rustWhnfFuel_sound context [] fuel source hwhnf
  have hconversion := htrace.empty_instantiated_scopedConv_ofSourceScope hsourceScoped
  exact hconversion.2.2

/-- Complete soundness statement for the positive-fuel equal-numeral branch,
including successful WHNF runs that change either source term and an abstract
successful result record from the evaluator. -/
theorem rustDefeqFuel_numericFastPath_success_sound
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {result : RustDefeqFuelResult (fuel + 1)}
    {value : Nat}
    (hsyntax : left ≠ right)
    (hnormalSyntax : leftResult.term ≠ rightResult.term)
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right =
      some rightResult)
    (hleftValue : rustNatValueU64 leftResult.term = some value)
    (hrightValue : rustNatValueU64 rightResult.term = some value)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right)))
    (heval : rustDefeqFuel context [] (fuel + 1) left right = some result) :
    result.equal = true ∧
      MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase left))
        (instantiateRuntimeTerm context (erase right)) := by
  have hleftResultScoped := rustNatValueU64_scoped
    (contextDepth := (instantiatedRuntimeContext context).length) hleftValue
  have hrightResultScoped := rustNatValueU64_scoped
    (contextDepth := (instantiatedRuntimeContext context).length) hrightValue
  have hmodel := rustDefeqFuel_numericFastPath_normalized_sound context
    hsyntax hnormalSyntax hleftWhnf hrightWhnf hleftValue hrightValue
    hleftScoped hrightScoped hleftResultScoped hrightResultScoped
  exact rustDefeqFuel_actualResult_of_soundStep context [] heval hmodel rfl

/-- A successful exact-syntax comparison denotes reflexive conversion after
runtime local definitions are instantiated. The evaluator result is abstract,
so this is directly usable in the mutual soundness invariant. -/
theorem rustDefeqFuel_syntax_fastPath_sound (context : RustRuntimeContext)
    (environment : RustEnvironment) (fuel : Nat) (term : RustTerm)
    {result : RustDefeqFuelResult fuel}
    (_hresult : rustDefeqFuel context environment fuel term term = some result)
    (hscoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase term))) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase term))
      (instantiateRuntimeTerm context (erase term)) := by
  exact ⟨MiniKernel.DependentPi.Conv.refl _, hscoped, hscoped⟩

/- Behavioral fixtures pin down the fast path, shared WHNF budget,
   alpha-insensitive binders, mixed numerals, and a value mismatch. These
   `#guard`s exercise compiled code and are not kernel proofs. -/
#guard (rustDefeqFuel [] [] 0 .zero .zero).map (·.equal) = some true

#guard (rustDefeqFuel [] [] 5
  (.app (.lam "x" .natTy (.bound 0)) .zero) .zero).map (·.equal) = some true
#guard (rustDefeqFuel [] [] 5
  (.app (.lam "x" .natTy (.bound 0)) .zero) .zero).map (·.remaining.val) = some 0

#guard (rustDefeqFuel [] [] 4
  (.lam "x" .natTy (.bound 0))
  (.lam "y" .natTy (.bound 0))).map (·.equal) = some true
#guard (rustDefeqFuel [] [] 4
  (.lam "x" .natTy (.bound 0))
  (.lam "y" .natTy (.bound 0))).map (·.remaining.val) = some 1

#guard (rustDefeqFuel [] [] 8
  (.pi "x" .natTy .natTy) (.pi "y" .natTy .natTy)).map (·.equal) = some true
#guard (rustDefeqFuel [] [] 8
  (.lam "x" .natTy (.bound 0))
  (.lam "y" .natTy (.bound 0))).map (·.equal) = some true

#guard (rustDefeqFuel [] [] 3 (.succ .zero) (.natLit 1)).map (·.equal) = some true
#guard (rustDefeqFuel [] [] 3 (.succ .zero) (.natLit 1)).map (·.remaining.val) = some 0

#guard (rustDefeqFuel [] [] 3 .zero (.natLit 1)).map (·.equal) = some false
#guard (rustDefeqFuel [] [] 3 .zero (.natLit 1)).map (·.remaining.val) = some 0

#guard
  let expensiveLeft := .app (.app .zero .zero) .zero
  let expensiveRight := .app (.app .zero .unit) .zero
  rustDefeqFuel [] [] 3 expensiveLeft expensiveRight = none

#guard
  let expensiveLeft := .app (.app .zero .zero) .zero
  let expensiveRight := .app (.app .zero .unit) .zero
  (rustDefeqFuel [] [] 6 (.sum .natTy expensiveLeft)
    (.sum .unit expensiveRight)).map (·.equal) = some false

#guard
  let expensiveLeft := .app (.app .zero .zero) .zero
  let expensiveRight := .app (.app .zero .unit) .zero
  (rustDefeqFuel [] [] 6 (.sum .natTy expensiveLeft)
    (.sum .unit expensiveRight)).map (·.remaining.val) = some 0

#guard
  (rustDefeqFuel [] [] 9 (.sum (.natLit 1) (.natLit 1))
    (.sum (.succ .zero) (.succ .zero))).map (·.equal) = some true

#guard
  (rustDefeqFuel [] [] 9 (.sum (.natLit 1) (.natLit 1))
    (.sum (.succ .zero) (.succ .zero))).map (·.remaining.val) = some 0

#guard
  rustDefeqFuel [] [] 8 (.sum (.natLit 1) (.natLit 1))
    (.sum (.succ .zero) (.succ .zero)) = none

def rustDefeqFieldsConversionProperty (context : RustRuntimeContext) (fuel : Nat) (fields : List (RustTerm × RustTerm)) : Prop :=
  ∀ {result : RustDefeqFuelResult fuel}, rustDefeqFields context [] fuel fields = some result → result.equal = true → RustDefeqFieldsScoped context (instantiatedRuntimeContext context).length fields → RustDefeqFieldConversions context (instantiatedRuntimeContext context).length fields

def rustDefeqFuelScopedSoundProperty (context : RustRuntimeContext) (fuel : Nat) (left right : RustTerm) : Prop :=
  ∀ {result : RustDefeqFuelResult fuel}, rustDefeqFuel context [] fuel left right = some result → result.equal = true → MiniKernel.Scoped (instantiatedRuntimeContext context).length (instantiateRuntimeTerm context (erase left)) → MiniKernel.Scoped (instantiatedRuntimeContext context).length (instantiateRuntimeTerm context (erase right)) → MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length (instantiateRuntimeTerm context (erase left)) (instantiateRuntimeTerm context (erase right))

theorem rustDefeqFuel_lambdaBranchConv_fromMutual
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm} {leftName rightName : String}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .lam leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .lam rightName domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hdomainConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase domainLeft))
      (instantiateRuntimeTerm context (erase domainRight)))
    (hbodyConvRaw : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase bodyLeft))
      (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase bodyRight))) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hbodyConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux context 1 (erase bodyLeft))
      (instantiateRuntimeTermAux context 1 (erase bodyRight)) := by
    simpa [instantiateRuntimeTerm_cons_none] using hbodyConvRaw
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.lam leftName domainLeft bodyLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.lam rightName domainRight bodyRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.lam (instantiateRuntimeTerm context (erase domainLeft))
        (instantiateRuntimeTermAux context 1 (erase bodyLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_lam]
      using hleftTrace.empty_instantiated_conv
  have hrightOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.lam (instantiateRuntimeTerm context (erase domainRight))
        (instantiateRuntimeTermAux context 1 (erase bodyRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_lam]
      using hrightTrace.empty_instantiated_conv
  exact MiniKernel.DependentPi.Conv.trans hleftOuter
    (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.lam hdomainConv hbodyConv)
      (MiniKernel.DependentPi.Conv.symm hrightOuter))

theorem rustDefeqFuel_piBranchConv_fromMutual
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm} {leftName rightName : String}
    {domainLeft bodyLeft domainRight bodyRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .pi leftName domainLeft bodyLeft)
    (hrightShape : rightResult.term = .pi rightName domainRight bodyRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val bodyLeft bodyRight = some bodyResult)
    (hdomainConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase domainLeft))
      (instantiateRuntimeTerm context (erase domainRight)))
    (hbodyConvRaw : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase bodyLeft))
      (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase bodyRight))) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hbodyConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux context 1 (erase bodyLeft))
      (instantiateRuntimeTermAux context 1 (erase bodyRight)) := by
    simpa [instantiateRuntimeTerm_cons_none] using hbodyConvRaw
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.pi leftName domainLeft bodyLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.pi rightName domainRight bodyRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.pi (instantiateRuntimeTerm context (erase domainLeft))
        (instantiateRuntimeTermAux context 1 (erase bodyLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pi]
      using hleftTrace.empty_instantiated_conv
  have hrightOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.pi (instantiateRuntimeTerm context (erase domainRight))
        (instantiateRuntimeTermAux context 1 (erase bodyRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pi]
      using hrightTrace.empty_instantiated_conv
  exact MiniKernel.DependentPi.Conv.trans hleftOuter
    (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.pi hdomainConv hbodyConv)
      (MiniKernel.DependentPi.Conv.symm hrightOuter))

theorem rustDefeqFuel_sigmaBranchConv_fromMutual
    (context : RustRuntimeContext)
    {fuel : Nat} {left right : RustTerm}
    {domainLeft codomainLeft domainRight codomainRight : RustTerm}
    {leftResult : WhnfFuelResult fuel}
    {rightResult : WhnfFuelResult leftResult.remaining.val}
    {domainResult : RustDefeqFuelResult rightResult.remaining.val}
    {bodyResult : RustDefeqFuelResult domainResult.remaining.val}
    (hleftWhnf : rustWhnfFuel context [] fuel left = some leftResult)
    (hrightWhnf : rustWhnfFuel context [] leftResult.remaining.val right = some rightResult)
    (hleftShape : leftResult.term = .sigma domainLeft codomainLeft)
    (hrightShape : rightResult.term = .sigma domainRight codomainRight)
    (hdomain : rustDefeqFuel context [] rightResult.remaining.val domainLeft domainRight = some domainResult)
    (hbody : rustDefeqFuel ({ ty := domainLeft, value := none } :: context) []
      domainResult.remaining.val codomainLeft codomainRight = some bodyResult)
    (hdomainConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase domainLeft))
      (instantiateRuntimeTerm context (erase domainRight)))
    (hbodyConvRaw : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase codomainLeft))
      (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase codomainRight))) :
    MiniKernel.DependentPi.Conv (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) := by
  have hbodyConv : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTermAux context 1 (erase codomainLeft))
      (instantiateRuntimeTermAux context 1 (erase codomainRight)) := by
    simpa [instantiateRuntimeTerm_cons_none] using hbodyConvRaw
  have hleftTrace : RustRuntimeWhnfMultiStep context [] left
      (.sigma domainLeft codomainLeft) := by
    simpa [hleftShape] using rustWhnfFuel_sound context [] fuel left hleftWhnf
  have hrightTrace : RustRuntimeWhnfMultiStep context [] right
      (.sigma domainRight codomainRight) := by
    simpa [hrightShape] using rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
  have hleftOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase left))
      (.sigma (instantiateRuntimeTerm context (erase domainLeft))
        (instantiateRuntimeTermAux context 1 (erase codomainLeft))) := by
    simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sigma]
      using hleftTrace.empty_instantiated_conv
  have hrightOuter : MiniKernel.DependentPi.Conv
      (instantiateRuntimeTerm context (erase right))
      (.sigma (instantiateRuntimeTerm context (erase domainRight))
        (instantiateRuntimeTermAux context 1 (erase codomainRight))) := by
    simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sigma]
      using hrightTrace.empty_instantiated_conv
  exact MiniKernel.DependentPi.Conv.trans hleftOuter
    (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.sigma hdomainConv hbodyConv)
      (MiniKernel.DependentPi.Conv.symm hrightOuter))

/-- A successful fuelled comparison of scoped terms produces a scoped
conversion in the instantiation of the runtime context. This is the global
soundness theorem for the comparator's success result. -/
theorem rustDefeqFuel_scopedSound (context : RustRuntimeContext) (fuel : Nat)
    (left right : RustTerm) : rustDefeqFuelScopedSoundProperty context fuel left right := by
  apply rustDefeqFuel.induct [] rustDefeqFieldsConversionProperty rustDefeqFuelScopedSoundProperty
  case case1 => intro context fuel; intro result heval htrue hscoped; exact .nil
  case case2 =>
    intro context fuel left right rest hfirst hM2
    intro result hfields htrue hscoped
    simp [rustDefeqFields, hfirst] at hfields
  case case3 =>
    intro context fuel left right rest firstResult hfirst hfirstTrue hrest hM2 hM1
    intro result hfields htrue hscoped
    simp [rustDefeqFields, hfirst, hfirstTrue, hrest] at hfields
  case case4 =>
    intro context fuel left right rest firstResult hfirst hfirstTrue restResult hrest hM2 hM1
    intro result hfields htrue hscoped
    simp [rustDefeqFields, hfirst, hfirstTrue, hrest] at hfields
    cases hfields
    simp [RustDefeqFuelResult.weakenTo] at htrue
    cases hscoped with
    | cons hleftScoped hrightScoped hrestScoped =>
        exact .cons (hM2 hfirst hfirstTrue hleftScoped hrightScoped)
          (hM1 hrest htrue hrestScoped)
  case case5 =>
    intro context fuel left right rest firstResult hfirst hfirstFalse hM2
    intro result hfields htrue hscoped
    simp [rustDefeqFields, hfirst, hfirstFalse] at hfields
    cases hfields
    exact False.elim (hfirstFalse htrue)
  case case8 =>
    intro context left right hsyntax fuel hwhnf
    intro result heval htrue hleftScoped hrightScoped
    simp [rustDefeqFuel.eq_2, hsyntax, hwhnf] at heval
  case case9 =>
    intro context left right hsyntax fuel leftResult hleftWhnf hrightWhnf
    intro result heval htrue hleftScoped hrightScoped
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf] at heval
  case case10 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf hpost
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hcommon : leftResult.term = rightResult.term := beq_iff_eq.mp hpost
    exact (rustDefeqFuel_commonWhnfTarget_success_sound context hneq
      hleftScoped hrightScoped hleftWhnf hrightWhnf rfl hcommon.symm heval).2
  case case12 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf hpost predecessor number hrightShape hleftShape hnumberZero hvaluesFalse
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnumber : number = 0 := beq_iff_eq.mp hnumberZero
    subst number
    have hrightValue : rustNatValueU64 rightResult.term = some 0 := by
      simpa [hrightShape, rustNatValueU64, rustNatValue] using rfl
    have hleftValue : rustNatValueU64 leftResult.term = none := by
      cases hvalue : rustNatValueU64 leftResult.term with
      | none => rfl
      | some value =>
          have hfalse := hvaluesFalse value 0 (by simpa [hleftShape] using hvalue)
            (by simpa [hrightShape] using hrightValue)
          exact False.elim hfalse
    have hleftValueShape : rustNatValueU64 (.succ predecessor) = none := by
      simpa [hleftShape] using hleftValue
    have hrightValueShape : rustNatValueU64 (.natLit 0) = some 0 := by
      simpa [hrightShape] using hrightValue
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hleftValueShape, hrightValueShape] at heval
    cases heval
    simp at htrue
  case case13 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost predecessor number hrightShape hleftShape hnumber hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    cases hleftValue : rustNatValueU64 leftResult.term with
    | none =>
      have hleftValueAtShape : rustNatValueU64 (.succ predecessor) = none := by
        simpa [hleftShape] using hleftValue
      cases hrightValue : rustNatValueU64 rightResult.term with
      | none =>
          have hrightValueAtShape : rustNatValueU64 (.natLit number) = none := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
      | some rightValue =>
          have hrightValueAtShape : rustNatValueU64 (.natLit number) = some rightValue := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
    | some leftValue =>
      have hleftValueAtShape : rustNatValueU64 (.succ predecessor) = some leftValue := by
        simpa [hleftShape] using hleftValue
      cases hrightValue : rustNatValueU64 rightResult.term with
      | none =>
          have hrightValueAtShape : rustNatValueU64 (.natLit number) = none := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
      | some rightValue =>
          have hrightValueAtShape : rustNatValueU64 (.natLit number) = some rightValue := by
            simpa [hrightShape] using hrightValue
          exact False.elim (hvaluesFalse leftValue rightValue hleftValue hrightValue)
  case case16 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost number predecessor hrightShape hleftShape hnumber hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    cases hleftValue : rustNatValueU64 leftResult.term with
    | none =>
      have hleftValueAtShape : rustNatValueU64 (.natLit number) = none := by
        simpa [hleftShape] using hleftValue
      cases hrightValue : rustNatValueU64 rightResult.term with
      | none =>
          have hrightValueAtShape : rustNatValueU64 (.succ predecessor) = none := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
      | some rightValue =>
          have hrightValueAtShape : rustNatValueU64 (.succ predecessor) = some rightValue := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
    | some leftValue =>
      have hleftValueAtShape : rustNatValueU64 (.natLit number) = some leftValue := by
        simpa [hleftShape] using hleftValue
      cases hrightValue : rustNatValueU64 rightResult.term with
      | none =>
          have hrightValueAtShape : rustNatValueU64 (.succ predecessor) = none := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
      | some rightValue =>
          have hrightValueAtShape : rustNatValueU64 (.succ predecessor) = some rightValue := by
            simpa [hrightShape] using hrightValue
          exact False.elim (hvaluesFalse leftValue rightValue hleftValue hrightValue)
  case case14 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost predecessor number hrightShape hleftShape hnumber firstResult hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hrecursiveTrue : firstResult.equal = true := by
      cases hleftValue : rustNatValueU64 leftResult.term with
      | none =>
        have hleftValueAtShape : rustNatValueU64 (.succ predecessor) = none := by
          simpa [hleftShape] using hleftValue
        cases hrightValue : rustNatValueU64 rightResult.term with
        | none =>
          have hrightValueAtShape : rustNatValueU64 (.natLit number) = none := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
        | some rightValue =>
          have hrightValueAtShape : rustNatValueU64 (.natLit number) = some rightValue := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
      | some leftValue =>
        have hleftValueAtShape : rustNatValueU64 (.succ predecessor) = some leftValue := by
          simpa [hleftShape] using hleftValue
        cases hrightValue : rustNatValueU64 rightResult.term with
        | none =>
          have hrightValueAtShape : rustNatValueU64 (.natLit number) = none := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
        | some rightValue =>
          have hrightValueAtShape : rustNatValueU64 (.natLit number) = some rightValue := by
            simpa [hrightShape] using hrightValue
          exact False.elim (hvaluesFalse leftValue rightValue hleftValue hrightValue)
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hpredScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase predecessor)) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ,
        MiniKernel.Scoped] using hleftNormalScoped
    have hnumberInst : instantiateRuntimeTerm context (erase (.natLit (number - 1))) =
        .natLit (number - 1) := by
      exact instantiateRuntimeTerm_of_scoped_zero context (erase (.natLit (number - 1)))
        (by simp [erase, MiniKernel.Scoped])
    have hnumberScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase (.natLit (number - 1)))) := by
      rw [hnumberInst]
      simp [MiniKernel.Scoped]
    have hpredConv := hM2 hrecursive hrecursiveTrue hpredScoped hnumberScoped
    have hpredConv' : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase predecessor)) (.natLit (number - 1)) := by
      simpa [hnumberInst] using hpredConv.1
    have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
    have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
    have hleftOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (.succ (instantiateRuntimeTerm context (erase predecessor))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ]
        using hleftTrace.empty_instantiated_conv
    have hrightInst : instantiateRuntimeTerm context (erase rightResult.term) = .natLit number := by
      rw [hrightShape]
      exact instantiateRuntimeTerm_of_scoped_zero context (.natLit number)
        (by simp [erase, MiniKernel.Scoped])
    have hrightOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase right)) (.natLit number) := by
      have htrace := hrightTrace.empty_instantiated_conv
      rw [hrightInst] at htrace
      exact htrace
    have hconv := MiniKernel.DependentPi.Conv.trans hleftOuter
      (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.succ hpredConv' )
        (MiniKernel.DependentPi.Conv.trans (natLitSucc_compact_conv number
          (by intro heq; exact hnumber (by simp [heq])))
          (MiniKernel.DependentPi.Conv.symm hrightOuter)))
    exact ⟨hconv, hleftScoped, hrightScoped⟩
  case case17 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost number predecessor hrightShape hleftShape hnumber firstResult hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hrecursiveTrue : firstResult.equal = true := by
      cases hleftValue : rustNatValueU64 leftResult.term with
      | none =>
        have hleftValueAtShape : rustNatValueU64 (.natLit number) = none := by
          simpa [hleftShape] using hleftValue
        cases hrightValue : rustNatValueU64 rightResult.term with
        | none =>
          have hrightValueAtShape : rustNatValueU64 (.succ predecessor) = none := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
        | some rightValue =>
          have hrightValueAtShape : rustNatValueU64 (.succ predecessor) = some rightValue := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
      | some leftValue =>
        have hleftValueAtShape : rustNatValueU64 (.natLit number) = some leftValue := by
          simpa [hleftShape] using hleftValue
        cases hrightValue : rustNatValueU64 rightResult.term with
        | none =>
          have hrightValueAtShape : rustNatValueU64 (.succ predecessor) = none := by
            simpa [hrightShape] using hrightValue
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hleftValueAtShape, hrightValueAtShape, hnumber, remaining, hrecursive] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
        | some rightValue =>
          have hrightValueAtShape : rustNatValueU64 (.succ predecessor) = some rightValue := by
            simpa [hrightShape] using hrightValue
          exact False.elim (hvaluesFalse leftValue rightValue hleftValue hrightValue)
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hpredScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase predecessor)) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ,
        MiniKernel.Scoped] using hrightNormalScoped
    have hnumberInst : instantiateRuntimeTerm context (erase (.natLit (number - 1))) =
        .natLit (number - 1) := by
      exact instantiateRuntimeTerm_of_scoped_zero context (erase (.natLit (number - 1)))
        (by simp [erase, MiniKernel.Scoped])
    have hnumberScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (instantiateRuntimeTerm context (erase (.natLit (number - 1)))) := by
      rw [hnumberInst]
      simp [MiniKernel.Scoped]
    have hpredConv := hM2 hrecursive hrecursiveTrue hnumberScoped hpredScoped
    have hpredConv' : MiniKernel.DependentPi.Conv
        (.natLit (number - 1)) (instantiateRuntimeTerm context (erase predecessor)) := by
      simpa [hnumberInst] using hpredConv.1
    have hleftInst : instantiateRuntimeTerm context (erase leftResult.term) = .natLit number := by
      rw [hleftShape]
      exact instantiateRuntimeTerm_of_scoped_zero context (.natLit number)
        (by simp [erase, MiniKernel.Scoped])
    have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
    have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
    have hleftOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left)) (.natLit number) := by
      have htrace := hleftTrace.empty_instantiated_conv
      rw [hleftInst] at htrace
      exact htrace
    have hrightOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase right))
        (.succ (instantiateRuntimeTerm context (erase predecessor))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ]
        using hrightTrace.empty_instantiated_conv
    have hconv := MiniKernel.DependentPi.Conv.trans hleftOuter
      (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.symm
        (natLitSucc_compact_conv number (by intro heq; exact hnumber (by simp [heq]))))
        (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.succ hpredConv')
          (MiniKernel.DependentPi.Conv.symm hrightOuter)))
    exact ⟨hconv, hleftScoped, hrightScoped⟩
  case case15 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf hpost number predecessor hrightShape hleftShape hnumberZero hvaluesFalse
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnumber : number = 0 := beq_iff_eq.mp hnumberZero
    subst number
    have hleftValue : rustNatValueU64 leftResult.term = some 0 := by
      simpa [hleftShape, rustNatValueU64, rustNatValue] using rfl
    have hrightValue : rustNatValueU64 rightResult.term = none := by
      cases hvalue : rustNatValueU64 rightResult.term with
      | none => rfl
      | some value =>
          have hfalse := hvaluesFalse 0 value (by simpa [hleftShape] using hleftValue)
            (by simpa [hrightShape] using hvalue)
          exact False.elim hfalse
    have hleftValueShape : rustNatValueU64 (.natLit 0) = some 0 := by
      simpa [hleftShape] using hleftValue
    have hrightValueShape : rustNatValueU64 (.succ predecessor) = none := by
      simpa [hrightShape] using hrightValue
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hleftValueShape, hrightValueShape] at heval
    cases heval
    simp at htrue
  case case11 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf hpost leftValue rightValue hrightValue hleftValue
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hevalTop := heval
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hpost, hleftValue, hrightValue] at heval
    cases heval
    have hvalueEq : leftValue = rightValue := beq_iff_eq.mp htrue
    subst rightValue
    exact (rustDefeqFuel_numericFastPath_success_sound context hneq hnormal
      hleftWhnf hrightWhnf hleftValue hrightValue hleftScoped hrightScoped hevalTop).2
  case case6 =>
    intro context fuel left right hsyntax
    intro result heval htrue hleftScoped hrightScoped
    have heq : left = right := beq_iff_eq.mp hsyntax
    subst right
    exact ⟨MiniKernel.DependentPi.Conv.refl _, hleftScoped, hrightScoped⟩
  case case7 =>
    intro context left right hsyntax
    intro result heval htrue hleftScoped hrightScoped
    exact rustDefeqFuel_zero_true_scopedConv context [] heval hleftScoped hrightScoped
  case case18 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost f1 a1 f2 a2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (f1 = f2 ∧ a1 = a2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    have hvaluesFalse' : ∀ lv rv,
        rustNatValueU64 (.app f1 a1) = some lv →
        rustNatValueU64 (.app f2 a2) = some rv → False := by
      intro lv rv hl hr
      exact hvaluesFalse lv rv (by simpa [hleftShape] using hl) (by simpa [hrightShape] using hr)
    cases hl : rustNatValueU64 (.app f1 a1) with
    | none =>
      cases hr : rustNatValueU64 (.app f2 a2) with
      | none =>
        simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
          hleftShape, hrightShape, hnotSame, hl, hr, remaining, hfields] at heval
      | some rv =>
        simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
          hleftShape, hrightShape, hnotSame, hl, hr, remaining, hfields] at heval
    | some lv =>
      cases hr : rustNatValueU64 (.app f2 a2) with
      | none =>
        simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
          hleftShape, hrightShape, hnotSame, hl, hr, remaining, hfields] at heval
      | some rv => exact False.elim (hvaluesFalse' lv rv hl hr)
  case case19 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost f1 a1 f2 a2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (f1 = f2 ∧ a1 = a2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    have hfieldResultTrue : fieldResult.equal = true := by
      have hvaluesFalse' : ∀ lv rv,
          rustNatValueU64 (.app f1 a1) = some lv →
          rustNatValueU64 (.app f2 a2) = some rv → False := by
        intro lv rv hl hr
        exact hvaluesFalse lv rv (by simpa [hleftShape] using hl) (by simpa [hrightShape] using hr)
      cases hl : rustNatValueU64 (.app f1 a1) with
      | none =>
        cases hr : rustNatValueU64 (.app f2 a2) with
        | none =>
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hnotSame, hl, hr, remaining, hfields] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
        | some rv =>
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hnotSame, hl, hr, remaining, hfields] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
      | some lv =>
        cases hr : rustNatValueU64 (.app f2 a2) with
        | none =>
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
            hleftShape, hrightShape, hnotSame, hl, hr, remaining, hfields] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
        | some rv => exact False.elim (hvaluesFalse' lv rv hl hr)
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftAppScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.app (instantiateRuntimeTerm context (erase f1))
          (instantiateRuntimeTerm context (erase a1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app]
        using hleftNormalScoped
    have hrightAppScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.app (instantiateRuntimeTerm context (erase f2))
          (instantiateRuntimeTerm context (erase a2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftAppScoped hrightAppScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length [(f1, f2), (a1, a2)] := by
      exact .cons hleftAppScoped.1 hrightAppScoped.1
        (.cons hleftAppScoped.2 hrightAppScoped.2 .nil)
    have hfieldConversions := hM1 hfields hfieldResultTrue hfieldsScoped
    have hbranch := rustDefeqFuel_applicationBranch_sound_of_fieldConversions context
      hneq hnormal hleftScoped hrightScoped hleftWhnf hrightWhnf
      hleftShape hrightShape hfields hfieldResultTrue hfieldConversions
    exact (rustDefeqFuel_actualResult_of_soundStep context [] heval hbranch rfl).2
  case case20 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost leftName domainLeft bodyLeft rightName domainRight bodyRight hrightShape hleftShape hdomain hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧ bodyLeft = bodyRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining, hdomain] at heval
  case case21 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost leftName domainLeft bodyLeft rightName domainRight bodyRight hrightShape hleftShape domainResult hdomain hdomainTrue hbody hvaluesFalse hdomIH hbodyIH
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧ bodyLeft = bodyRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining, hdomain, hdomainTrue, hbody] at heval
  case case22 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost leftName domainLeft bodyLeft rightName domainRight bodyRight hrightShape hleftShape domainResult hdomain hdomainTrue bodyResult hbody hvaluesFalse hdomainIH hbodyIH
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧ bodyLeft = bodyRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    have hbodyResultTrue : bodyResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
        hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining,
        hdomain, hdomainTrue, hbody] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftLamScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.lam (instantiateRuntimeTerm context (erase domainLeft))
          (instantiateRuntimeTermAux context 1 (erase bodyLeft))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_lam]
        using hleftNormalScoped
    have hrightLamScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.lam (instantiateRuntimeTerm context (erase domainRight))
          (instantiateRuntimeTermAux context 1 (erase bodyRight))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_lam]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftLamScoped hrightLamScoped
    have hleftBodyScoped : MiniKernel.Scoped
        (instantiatedRuntimeContext ({ ty := domainLeft, value := none } :: context)).length
        (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase bodyLeft)) := by
      rw [instantiatedRuntimeContext_cons_none_length, instantiateRuntimeTerm_cons_none]
      exact hleftLamScoped.2
    have hrightBodyScoped : MiniKernel.Scoped
        (instantiatedRuntimeContext ({ ty := domainLeft, value := none } :: context)).length
        (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase bodyRight)) := by
      rw [instantiatedRuntimeContext_cons_none_length, instantiateRuntimeTerm_cons_none]
      exact hrightLamScoped.2
    have hdomainConv := hdomainIH hdomain hdomainTrue hleftLamScoped.1 hrightLamScoped.1
    have hbodyConv := hbodyIH hbody hbodyResultTrue hleftBodyScoped hrightBodyScoped
    have hconv := rustDefeqFuel_lambdaBranchConv_fromMutual context hleftWhnf hrightWhnf
      hleftShape hrightShape hdomain hbody hdomainConv.1 hbodyConv.1
    exact ⟨hconv, hleftScoped, hrightScoped⟩
  case case23 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost leftName domainLeft bodyLeft rightName domainRight bodyRight hrightShape hleftShape domainResult hdomain hdomainFalse hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧ bodyLeft = bodyRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining, hdomain, hdomainFalse] at heval
    cases heval
    exact False.elim (hdomainFalse (by simpa [RustDefeqFuelResult.weakenTo] using htrue))
  case case24 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost leftName domainLeft bodyLeft rightName domainRight bodyRight hrightShape hleftShape hdomain hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧ bodyLeft = bodyRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining, hdomain] at heval
  case case25 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost leftName domainLeft bodyLeft rightName domainRight bodyRight hrightShape hleftShape domainResult hdomain hdomainTrue hbody hvaluesFalse hdomIH hbodyIH
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧ bodyLeft = bodyRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining, hdomain, hdomainTrue, hbody] at heval
  case case26 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost leftName domainLeft bodyLeft rightName domainRight bodyRight hrightShape hleftShape domainResult hdomain hdomainTrue bodyResult hbody hvaluesFalse hdomainIH hbodyIH
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧ bodyLeft = bodyRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    have hbodyResultTrue : bodyResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
        hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining,
        hdomain, hdomainTrue, hbody] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftPiScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.pi (instantiateRuntimeTerm context (erase domainLeft))
          (instantiateRuntimeTermAux context 1 (erase bodyLeft))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pi]
        using hleftNormalScoped
    have hrightPiScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.pi (instantiateRuntimeTerm context (erase domainRight))
          (instantiateRuntimeTermAux context 1 (erase bodyRight))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pi]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftPiScoped hrightPiScoped
    have hleftBodyScoped : MiniKernel.Scoped
        (instantiatedRuntimeContext ({ ty := domainLeft, value := none } :: context)).length
        (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase bodyLeft)) := by
      rw [instantiatedRuntimeContext_cons_none_length, instantiateRuntimeTerm_cons_none]
      exact hleftPiScoped.2
    have hrightBodyScoped : MiniKernel.Scoped
        (instantiatedRuntimeContext ({ ty := domainLeft, value := none } :: context)).length
        (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase bodyRight)) := by
      rw [instantiatedRuntimeContext_cons_none_length, instantiateRuntimeTerm_cons_none]
      exact hrightPiScoped.2
    have hdomainConv := hdomainIH hdomain hdomainTrue hleftPiScoped.1 hrightPiScoped.1
    have hbodyConv := hbodyIH hbody hbodyResultTrue hleftBodyScoped hrightBodyScoped
    have hconv := rustDefeqFuel_piBranchConv_fromMutual context hleftWhnf hrightWhnf
      hleftShape hrightShape hdomain hbody hdomainConv.1 hbodyConv.1
    exact ⟨hconv, hleftScoped, hrightScoped⟩
  case case27 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost leftName domainLeft bodyLeft rightName domainRight bodyRight hrightShape hleftShape domainResult hdomain hdomainFalse hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (leftName = rightName ∧ domainLeft = domainRight ∧ bodyLeft = bodyRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining, hdomain, hdomainFalse] at heval
    cases heval
    exact False.elim (hdomainFalse (by simpa [RustDefeqFuelResult.weakenTo] using htrue))

  case case28 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost x y hrightShape hleftShape hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hxy : x ≠ y := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape, heq]
    cases hl : rustNatValueU64 leftResult.term with
    | none =>
      have hl' : rustNatValueU64 (.succ x) = none := by simpa [hleftShape] using hl
      cases hr : rustNatValueU64 rightResult.term with
      | none =>
        have hr' : rustNatValueU64 (.succ y) = none := by simpa [hrightShape] using hr
        simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
          hrightShape, hxy, hl', hr', remaining, hrecursive] at heval
      | some rv =>
        have hr' : rustNatValueU64 (.succ y) = some rv := by simpa [hrightShape] using hr
        simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
          hrightShape, hxy, hl', hr', remaining, hrecursive] at heval
    | some lv =>
      have hl' : rustNatValueU64 (.succ x) = some lv := by simpa [hleftShape] using hl
      cases hr : rustNatValueU64 rightResult.term with
      | none =>
        have hr' : rustNatValueU64 (.succ y) = none := by simpa [hrightShape] using hr
        simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
          hrightShape, hxy, hl', hr', remaining, hrecursive] at heval
      | some rv =>
        have hr' : rustNatValueU64 (.succ y) = some rv := by simpa [hrightShape] using hr
        exact False.elim (hvaluesFalse lv rv hl hr)
  case case29 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost x y hrightShape hleftShape firstResult hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hxy : x ≠ y := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape, heq]
    have hrecursiveTrue : firstResult.equal = true := by
      cases hl : rustNatValueU64 leftResult.term with
      | none =>
        have hl' : rustNatValueU64 (.succ x) = none := by simpa [hleftShape] using hl
        cases hr : rustNatValueU64 rightResult.term with
        | none =>
          have hr' : rustNatValueU64 (.succ y) = none := by simpa [hrightShape] using hr
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
            hrightShape, hxy, hl', hr', remaining, hrecursive] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
        | some rv =>
          have hr' : rustNatValueU64 (.succ y) = some rv := by simpa [hrightShape] using hr
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
            hrightShape, hxy, hl', hr', remaining, hrecursive] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
      | some lv =>
        have hl' : rustNatValueU64 (.succ x) = some lv := by simpa [hleftShape] using hl
        cases hr : rustNatValueU64 rightResult.term with
        | none =>
          have hr' : rustNatValueU64 (.succ y) = none := by simpa [hrightShape] using hr
          simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
            hrightShape, hxy, hl', hr', remaining, hrecursive] at heval
          cases heval
          simpa [RustDefeqFuelResult.weakenTo] using htrue
        | some rv =>
          have hr' : rustNatValueU64 (.succ y) = some rv := by simpa [hrightShape] using hr
          exact False.elim (hvaluesFalse lv rv hl hr)
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftSuccScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.succ (instantiateRuntimeTerm context (erase x))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ,
        MiniKernel.Scoped] using hleftNormalScoped
    have hrightSuccScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.succ (instantiateRuntimeTerm context (erase y))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ,
        MiniKernel.Scoped] using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftSuccScoped hrightSuccScoped
    have hsubConv := hM2 hrecursive hrecursiveTrue hleftSuccScoped hrightSuccScoped
    have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
    have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
    have hleftOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (.succ (instantiateRuntimeTerm context (erase x))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ]
        using hleftTrace.empty_instantiated_conv
    have hrightOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase right))
        (.succ (instantiateRuntimeTerm context (erase y))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_succ]
        using hrightTrace.empty_instantiated_conv
    exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuter
      (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.succ hsubConv.1)
        (MiniKernel.DependentPi.Conv.symm hrightOuter)), hleftScoped, hrightScoped⟩
  case case30 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost x y hrightShape hleftShape hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hxy : x ≠ y := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape, heq]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hxy, rustNatValueU64, rustNatValue,
      remaining, hrecursive] at heval
  case case31 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost x y hrightShape hleftShape firstResult hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hxy : x ≠ y := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape, heq]
    have hrecursiveTrue : firstResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
        hrightShape, hxy, rustNatValueU64, rustNatValue,
        remaining, hrecursive] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftFstScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.fst (instantiateRuntimeTerm context (erase x))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_fst,
        MiniKernel.Scoped] using hleftNormalScoped
    have hrightFstScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.fst (instantiateRuntimeTerm context (erase y))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_fst,
        MiniKernel.Scoped] using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftFstScoped hrightFstScoped
    have hsubConv := hM2 hrecursive hrecursiveTrue hleftFstScoped hrightFstScoped
    have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
    have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
    have hleftOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (.fst (instantiateRuntimeTerm context (erase x))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_fst]
        using hleftTrace.empty_instantiated_conv
    have hrightOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase right))
        (.fst (instantiateRuntimeTerm context (erase y))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_fst]
        using hrightTrace.empty_instantiated_conv
    exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuter
      (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.fst hsubConv.1)
        (MiniKernel.DependentPi.Conv.symm hrightOuter)), hleftScoped, hrightScoped⟩
  case case32 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost x y hrightShape hleftShape hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hxy : x ≠ y := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape, heq]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hxy, rustNatValueU64, rustNatValue,
      remaining, hrecursive] at heval
  case case33 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost x y hrightShape hleftShape firstResult hrecursive hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hxy : x ≠ y := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape, heq]
    have hrecursiveTrue : firstResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
        hrightShape, hxy, rustNatValueU64, rustNatValue,
        remaining, hrecursive] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftSndScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.snd (instantiateRuntimeTerm context (erase x))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_snd,
        MiniKernel.Scoped] using hleftNormalScoped
    have hrightSndScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.snd (instantiateRuntimeTerm context (erase y))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_snd,
        MiniKernel.Scoped] using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftSndScoped hrightSndScoped
    have hsubConv := hM2 hrecursive hrecursiveTrue hleftSndScoped hrightSndScoped
    have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
    have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
    have hleftOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (.snd (instantiateRuntimeTerm context (erase x))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_snd]
        using hleftTrace.empty_instantiated_conv
    have hrightOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase right))
        (.snd (instantiateRuntimeTerm context (erase y))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_snd]
        using hrightTrace.empty_instantiated_conv
    exact ⟨MiniKernel.DependentPi.Conv.trans hleftOuter
      (MiniKernel.DependentPi.Conv.trans (MiniKernel.DependentPi.Conv.snd hsubConv.1)
        (MiniKernel.DependentPi.Conv.symm hrightOuter)), hleftScoped, hrightScoped⟩

  case case34 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost domain1 codomain1 domain2 codomain2 hrightShape hleftShape hdomain hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (domain1 = domain2 ∧ codomain1 = codomain2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining, hdomain] at heval
  case case35 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost domain1 codomain1 domain2 codomain2 hrightShape hleftShape domainResult hdomain hdomainTrue hcodomain hvaluesFalse hdomainIH hcodomainIH
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (domain1 = domain2 ∧ codomain1 = codomain2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining,
      hdomain, hdomainTrue, hcodomain] at heval
  case case36 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost domainLeft codomainLeft domainRight codomainRight hrightShape hleftShape domainResult hdomain hdomainTrue restResult hcodomain hvaluesFalse hdomainIH hcodomainIH
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (domainLeft = domainRight ∧ codomainLeft = codomainRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    have hcodomainResultTrue : restResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
        hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining,
        hdomain, hdomainTrue, hcodomain] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftSigmaScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.sigma (instantiateRuntimeTerm context (erase domainLeft))
          (instantiateRuntimeTermAux context 1 (erase codomainLeft))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sigma]
        using hleftNormalScoped
    have hrightSigmaScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.sigma (instantiateRuntimeTerm context (erase domainRight))
          (instantiateRuntimeTermAux context 1 (erase codomainRight))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sigma]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftSigmaScoped hrightSigmaScoped
    have hleftBodyScoped : MiniKernel.Scoped
        (instantiatedRuntimeContext ({ ty := domainLeft, value := none } :: context)).length
        (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase codomainLeft)) := by
      rw [instantiatedRuntimeContext_cons_none_length, instantiateRuntimeTerm_cons_none]
      exact hleftSigmaScoped.2
    have hrightBodyScoped : MiniKernel.Scoped
        (instantiatedRuntimeContext ({ ty := domainLeft, value := none } :: context)).length
        (instantiateRuntimeTerm ({ ty := domainLeft, value := none } :: context) (erase codomainRight)) := by
      rw [instantiatedRuntimeContext_cons_none_length, instantiateRuntimeTerm_cons_none]
      exact hrightSigmaScoped.2
    have hdomainConv := hdomainIH hdomain hdomainTrue hleftSigmaScoped.1 hrightSigmaScoped.1
    have hcodomainConv := hcodomainIH hcodomain hcodomainResultTrue hleftBodyScoped hrightBodyScoped
    have hconv := rustDefeqFuel_sigmaBranchConv_fromMutual context hleftWhnf hrightWhnf
      hleftShape hrightShape hdomain hcodomain hdomainConv.1 hcodomainConv.1
    exact ⟨hconv, hleftScoped, hrightScoped⟩

  case case37 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost domain1 codomain1 domain2 codomain2 hrightShape hleftShape domainResult hdomain hdomainFalse hvaluesFalse hM2
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (domain1 = domain2 ∧ codomain1 = codomain2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf, hleftShape,
      hrightShape, hnotSame, rustNatValueU64, rustNatValue, remaining, hdomain,
      hdomainFalse] at heval
    cases heval
    exact False.elim (hdomainFalse (by simpa [RustDefeqFuelResult.weakenTo] using htrue))
  case case38 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost m1 z1 s1 n1 m2 z2 s2 n2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (m1 = m2 ∧ z1 = z2 ∧ s1 = s2 ∧ n1 = n2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case39 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost m1 z1 s1 n1 m2 z2 s2 n2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (m1 = m2 ∧ z1 = z2 ∧ s1 = s2 ∧ n1 = n2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.natRec (instantiateRuntimeTerm context (erase m1))
          (instantiateRuntimeTerm context (erase z1))
          (instantiateRuntimeTerm context (erase s1))
          (instantiateRuntimeTerm context (erase n1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_natRec]
        using hleftNormalScoped
    have hrightRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.natRec (instantiateRuntimeTerm context (erase m2))
          (instantiateRuntimeTerm context (erase z2))
          (instantiateRuntimeTerm context (erase s2))
          (instantiateRuntimeTerm context (erase n2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_natRec]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftRecScoped hrightRecScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length [(m1,m2),(z1,z2),(s1,s2),(n1,n2)] := by
      exact .cons hleftRecScoped.1 hrightRecScoped.1
        (.cons hleftRecScoped.2.1 hrightRecScoped.2.1
          (.cons hleftRecScoped.2.2.1 hrightRecScoped.2.2.1
            (.cons hleftRecScoped.2.2.2 hrightRecScoped.2.2.2 .nil)))
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    have hfieldTuple := rustDefeqFieldConversions_four context
      (instantiatedRuntimeContext context).length hfieldConversions
    have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
    have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
    have hleftOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (.natRec (instantiateRuntimeTerm context (erase m1))
          (instantiateRuntimeTerm context (erase z1))
          (instantiateRuntimeTerm context (erase s1))
          (instantiateRuntimeTerm context (erase n1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_natRec]
        using hleftTrace.empty_instantiated_conv
    have hrightOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase right))
        (.natRec (instantiateRuntimeTerm context (erase m2))
          (instantiateRuntimeTerm context (erase z2))
          (instantiateRuntimeTerm context (erase s2))
          (instantiateRuntimeTerm context (erase n2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_natRec]
        using hrightTrace.empty_instantiated_conv
    have hrecConv := MiniKernel.DependentPi.Conv.natRec
      hfieldTuple.1.1 hfieldTuple.2.1.1
      hfieldTuple.2.2.1.1 hfieldTuple.2.2.2.1
    have hconv := MiniKernel.DependentPi.Conv.trans hleftOuter
      (MiniKernel.DependentPi.Conv.trans hrecConv (MiniKernel.DependentPi.Conv.symm hrightOuter))
    have hcontrol := rustDefeqFuel_natRecBranch_control context hneq hnormal
      hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsTrue
    exact (rustDefeqFuel_actualResult_of_soundStep context [] heval
      ⟨hcontrol, ⟨hconv, hleftScoped, hrightScoped⟩⟩ rfl).2

  case case40 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost a1 x1 y1 a2 x2 y2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (a1 = a2 ∧ x1 = x2 ∧ y1 = y2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case41 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost a1 x1 y1 a2 x2 y2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (a1 = a2 ∧ x1 = x2 ∧ y1 = y2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftEqScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.eq (instantiateRuntimeTerm context (erase a1))
          (instantiateRuntimeTerm context (erase x1))
          (instantiateRuntimeTerm context (erase y1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eq]
        using hleftNormalScoped
    have hrightEqScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.eq (instantiateRuntimeTerm context (erase a2))
          (instantiateRuntimeTerm context (erase x2))
          (instantiateRuntimeTerm context (erase y2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eq]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftEqScoped hrightEqScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length [(a1,a2),(x1,x2),(y1,y2)] := by
      exact .cons hleftEqScoped.1 hrightEqScoped.1
        (.cons hleftEqScoped.2.1 hrightEqScoped.2.1
          (.cons hleftEqScoped.2.2 hrightEqScoped.2.2 .nil))
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    have hfieldTuple := rustDefeqFieldConversions_three context
      (instantiatedRuntimeContext context).length hfieldConversions
    have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
    have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
    have hleftOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (.eq (instantiateRuntimeTerm context (erase a1))
          (instantiateRuntimeTerm context (erase x1))
          (instantiateRuntimeTerm context (erase y1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eq]
        using hleftTrace.empty_instantiated_conv
    have hrightOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase right))
        (.eq (instantiateRuntimeTerm context (erase a2))
          (instantiateRuntimeTerm context (erase x2))
          (instantiateRuntimeTerm context (erase y2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eq]
        using hrightTrace.empty_instantiated_conv
    have heqConv := MiniKernel.DependentPi.Conv.eq
      hfieldTuple.1.1 hfieldTuple.2.1.1 hfieldTuple.2.2.1
    have hconv := MiniKernel.DependentPi.Conv.trans hleftOuter
      (MiniKernel.DependentPi.Conv.trans heqConv (MiniKernel.DependentPi.Conv.symm hrightOuter))
    have hcontrol := rustDefeqFuel_eqBranch_control context hneq hnormal
      hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsTrue
    exact (rustDefeqFuel_actualResult_of_soundStep context [] heval
      ⟨hcontrol, ⟨hconv, hleftScoped, hrightScoped⟩⟩ rfl).2

  case case42 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost a1 x1 a2 x2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (a1 = a2 ∧ x1 = x2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case43 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost a1 x1 a2 x2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (a1 = a2 ∧ x1 = x2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftReflScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.refl (instantiateRuntimeTerm context (erase a1))
          (instantiateRuntimeTerm context (erase x1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_refl]
        using hleftNormalScoped
    have hrightReflScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.refl (instantiateRuntimeTerm context (erase a2))
          (instantiateRuntimeTerm context (erase x2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_refl]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftReflScoped hrightReflScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length [(a1,a2),(x1,x2)] := by
      exact .cons hleftReflScoped.1 hrightReflScoped.1
        (.cons hleftReflScoped.2 hrightReflScoped.2 .nil)
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    have hfieldTuple := rustDefeqFieldConversions_two context
      (instantiatedRuntimeContext context).length hfieldConversions
    have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
    have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
    have hleftOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (.refl (instantiateRuntimeTerm context (erase a1))
          (instantiateRuntimeTerm context (erase x1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_refl]
        using hleftTrace.empty_instantiated_conv
    have hrightOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase right))
        (.refl (instantiateRuntimeTerm context (erase a2))
          (instantiateRuntimeTerm context (erase x2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_refl]
        using hrightTrace.empty_instantiated_conv
    have hreflConv := MiniKernel.DependentPi.Conv.reflTerm hfieldTuple.1.1 hfieldTuple.2.1
    have hconv := MiniKernel.DependentPi.Conv.trans hleftOuter
      (MiniKernel.DependentPi.Conv.trans hreflConv (MiniKernel.DependentPi.Conv.symm hrightOuter))
    have hcontrol := rustDefeqFuel_reflBranch_control context hneq hnormal
      hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsTrue
    exact (rustDefeqFuel_actualResult_of_soundStep context [] heval
      ⟨hcontrol, ⟨hconv, hleftScoped, hrightScoped⟩⟩ rfl).2

  case case44 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost a1 l1 m1 h1 x1 e1 a2 l2 m2 h2 x2 e2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (a1 = a2 ∧ l1 = l2 ∧ m1 = m2 ∧ h1 = h2 ∧ x1 = x2 ∧ e1 = e2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case45 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost a1 l1 m1 h1 x1 e1 a2 l2 m2 h2 x2 e2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (a1 = a2 ∧ l1 = l2 ∧ m1 = m2 ∧ h1 = h2 ∧ x1 = x2 ∧ e1 = e2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2.1, heq.2.2.2.2.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftEqRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.eqRec (instantiateRuntimeTerm context (erase a1))
          (instantiateRuntimeTerm context (erase l1))
          (instantiateRuntimeTerm context (erase m1))
          (instantiateRuntimeTerm context (erase h1))
          (instantiateRuntimeTerm context (erase x1))
          (instantiateRuntimeTerm context (erase e1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eqRec]
        using hleftNormalScoped
    have hrightEqRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.eqRec (instantiateRuntimeTerm context (erase a2))
          (instantiateRuntimeTerm context (erase l2))
          (instantiateRuntimeTerm context (erase m2))
          (instantiateRuntimeTerm context (erase h2))
          (instantiateRuntimeTerm context (erase x2))
          (instantiateRuntimeTerm context (erase e2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eqRec]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftEqRecScoped hrightEqRecScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length
        [(a1,a2),(l1,l2),(m1,m2),(h1,h2),(x1,x2),(e1,e2)] := by
      exact .cons hleftEqRecScoped.1 hrightEqRecScoped.1
        (.cons hleftEqRecScoped.2.1 hrightEqRecScoped.2.1
          (.cons hleftEqRecScoped.2.2.1 hrightEqRecScoped.2.2.1
            (.cons hleftEqRecScoped.2.2.2.1 hrightEqRecScoped.2.2.2.1
              (.cons hleftEqRecScoped.2.2.2.2.1 hrightEqRecScoped.2.2.2.2.1
                (.cons hleftEqRecScoped.2.2.2.2.2 hrightEqRecScoped.2.2.2.2.2 .nil)))))
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    have hfieldTuple := rustDefeqFieldConversions_six context
      (instantiatedRuntimeContext context).length hfieldConversions
    have hleftTrace := rustWhnfFuel_sound context [] fuel left hleftWhnf
    have hrightTrace := rustWhnfFuel_sound context [] leftResult.remaining.val right hrightWhnf
    have hleftOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase left))
        (.eqRec (instantiateRuntimeTerm context (erase a1))
          (instantiateRuntimeTerm context (erase l1))
          (instantiateRuntimeTerm context (erase m1))
          (instantiateRuntimeTerm context (erase h1))
          (instantiateRuntimeTerm context (erase x1))
          (instantiateRuntimeTerm context (erase e1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eqRec]
        using hleftTrace.empty_instantiated_conv
    have hrightOuter : MiniKernel.DependentPi.Conv
        (instantiateRuntimeTerm context (erase right))
        (.eqRec (instantiateRuntimeTerm context (erase a2))
          (instantiateRuntimeTerm context (erase l2))
          (instantiateRuntimeTerm context (erase m2))
          (instantiateRuntimeTerm context (erase h2))
          (instantiateRuntimeTerm context (erase x2))
          (instantiateRuntimeTerm context (erase e2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_eqRec]
        using hrightTrace.empty_instantiated_conv
    have heqRecConv := MiniKernel.DependentPi.Conv.eqRec
      hfieldTuple.1.1 hfieldTuple.2.1.1 hfieldTuple.2.2.1.1
      hfieldTuple.2.2.2.1.1 hfieldTuple.2.2.2.2.1.1 hfieldTuple.2.2.2.2.2.1
    have hconv := MiniKernel.DependentPi.Conv.trans hleftOuter
      (MiniKernel.DependentPi.Conv.trans heqRecConv (MiniKernel.DependentPi.Conv.symm hrightOuter))
    have hcontrol := rustDefeqFuel_eqRecBranch_control context hneq hnormal
      hleftWhnf hrightWhnf hleftShape hrightShape hfields hfieldsTrue
    exact (rustDefeqFuel_actualResult_of_soundStep context [] heval
      ⟨hcontrol, ⟨hconv, hleftScoped, hrightScoped⟩⟩ rfl).2

  case case46 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost s1 a1 s2 a2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (s1 = s2 ∧ a1 = a2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case47 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost motiveLeft proofLeft motiveRight proofRight hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (motiveLeft = motiveRight ∧ proofLeft = proofRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftEmptyRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.emptyRec (instantiateRuntimeTerm context (erase motiveLeft))
          (instantiateRuntimeTerm context (erase proofLeft))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_emptyRec]
        using hleftNormalScoped
    have hrightEmptyRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.emptyRec (instantiateRuntimeTerm context (erase motiveRight))
          (instantiateRuntimeTerm context (erase proofRight))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_emptyRec]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftEmptyRecScoped hrightEmptyRecScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length
        [(motiveLeft, motiveRight), (proofLeft, proofRight)] := by
      exact .cons hleftEmptyRecScoped.1 hrightEmptyRecScoped.1
        (.cons hleftEmptyRecScoped.2 hrightEmptyRecScoped.2 .nil)
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    exact (rustDefeqFuel_emptyRecBranch_success_sound_of_fieldConversions context
      hneq hnormal hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
      hfields hfieldsTrue hfieldConversions heval).2
  case case48 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost m1 h1 u1 m2 h2 u2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (m1 = m2 ∧ h1 = h2 ∧ u1 = u2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case49 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost motiveLeft proofLeft targetLeft motiveRight proofRight targetRight hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (motiveLeft = motiveRight ∧ proofLeft = proofRight ∧ targetLeft = targetRight) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftUnitRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.unitRec (instantiateRuntimeTerm context (erase motiveLeft))
          (instantiateRuntimeTerm context (erase proofLeft))
          (instantiateRuntimeTerm context (erase targetLeft))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_unitRec]
        using hleftNormalScoped
    have hrightUnitRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.unitRec (instantiateRuntimeTerm context (erase motiveRight))
          (instantiateRuntimeTerm context (erase proofRight))
          (instantiateRuntimeTerm context (erase targetRight))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_unitRec]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftUnitRecScoped hrightUnitRecScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length
        [(motiveLeft, motiveRight), (proofLeft, proofRight), (targetLeft, targetRight)] := by
      exact .cons hleftUnitRecScoped.1 hrightUnitRecScoped.1
        (.cons hleftUnitRecScoped.2.1 hrightUnitRecScoped.2.1
          (.cons hleftUnitRecScoped.2.2 hrightUnitRecScoped.2.2 .nil))
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    exact (rustDefeqFuel_unitRecBranch_success_sound_of_fieldConversions context
      hneq hnormal hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
      hfields hfieldsTrue hfieldConversions heval).2

  case case50 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost a1 b1 a2 b2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (a1 = a2 ∧ b1 = b2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case51 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost a1 b1 a2 b2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (a1 = a2 ∧ b1 = b2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftSumScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.sum (instantiateRuntimeTerm context (erase a1))
          (instantiateRuntimeTerm context (erase b1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sum]
        using hleftNormalScoped
    have hrightSumScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.sum (instantiateRuntimeTerm context (erase a2))
          (instantiateRuntimeTerm context (erase b2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sum]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftSumScoped hrightSumScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length [(a1,a2),(b1,b2)] := by
      exact .cons hleftSumScoped.1 hrightSumScoped.1
        (.cons hleftSumScoped.2 hrightSumScoped.2 .nil)
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    have hsound := rustDefeqFuel_sumBranch_sound_of_fieldConversions context
      hneq hnormal hleftScoped hrightScoped hleftWhnf hrightWhnf
      hleftShape hrightShape hfields hfieldsTrue hfieldConversions
    exact (rustDefeqFuel_actualResult_of_soundStep context [] heval hsound rfl).2
  case case52 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost s1 a1 b1 s2 a2 b2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (s1 = s2 ∧ a1 = a2 ∧ b1 = b2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case53 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost s1 a1 b1 s2 a2 b2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (s1 = s2 ∧ a1 = a2 ∧ b1 = b2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftPairScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.pair (instantiateRuntimeTerm context (erase s1))
          (instantiateRuntimeTerm context (erase a1))
          (instantiateRuntimeTerm context (erase b1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pair]
        using hleftNormalScoped
    have hrightPairScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.pair (instantiateRuntimeTerm context (erase s2))
          (instantiateRuntimeTerm context (erase a2))
          (instantiateRuntimeTerm context (erase b2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_pair]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftPairScoped hrightPairScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length
        [(s1,s2),(a1,a2),(b1,b2)] := by
      exact .cons hleftPairScoped.1 hrightPairScoped.1
        (.cons hleftPairScoped.2.1 hrightPairScoped.2.1
          (.cons hleftPairScoped.2.2 hrightPairScoped.2.2 .nil))
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    have hsound := rustDefeqFuel_pairBranch_sound_of_fieldConversions context
      hneq hnormal hleftScoped hrightScoped hleftWhnf hrightWhnf
      hleftShape hrightShape hfields hfieldsTrue hfieldConversions
    exact (rustDefeqFuel_actualResult_of_soundStep context [] heval hsound rfl).2

  case case54 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost s1 a1 s2 a2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (s1 = s2 ∧ a1 = a2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case55 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost s1 a1 s2 a2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (s1 = s2 ∧ a1 = a2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftInlScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.inl (instantiateRuntimeTerm context (erase s1))
          (instantiateRuntimeTerm context (erase a1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_inl]
        using hleftNormalScoped
    have hrightInlScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.inl (instantiateRuntimeTerm context (erase s2))
          (instantiateRuntimeTerm context (erase a2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_inl]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftInlScoped hrightInlScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length [(s1,s2),(a1,a2)] := by
      exact .cons hleftInlScoped.1 hrightInlScoped.1
        (.cons hleftInlScoped.2 hrightInlScoped.2 .nil)
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    exact (rustDefeqFuel_inlBranch_success_sound_of_fieldConversions context
      hneq hnormal hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
      hfields hfieldsTrue hfieldConversions heval).2
  case case56 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost s1 a1 s2 a2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (s1 = s2 ∧ a1 = a2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case57 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost s1 a1 s2 a2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (s1 = s2 ∧ a1 = a2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftInrScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.inr (instantiateRuntimeTerm context (erase s1))
          (instantiateRuntimeTerm context (erase a1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_inr]
        using hleftNormalScoped
    have hrightInrScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.inr (instantiateRuntimeTerm context (erase s2))
          (instantiateRuntimeTerm context (erase a2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_inr]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftInrScoped hrightInrScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length [(s1,s2),(a1,a2)] := by
      exact .cons hleftInrScoped.1 hrightInrScoped.1
        (.cons hleftInrScoped.2 hrightInrScoped.2 .nil)
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    exact (rustDefeqFuel_inrBranch_success_sound_of_fieldConversions context
      hneq hnormal hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
      hfields hfieldsTrue hfieldConversions heval).2
  case case58 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost m1 l1 r1 s1 m2 l2 r2 s2 hrightShape hleftShape hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hnotSame : ¬ (m1 = m2 ∧ l1 = l2 ∧ r1 = r2 ∧ s1 = s2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
      remaining, hfields] at heval
  case case59 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf remaining hpost m1 l1 r1 s1 m2 l2 r2 s2 hrightShape hleftShape fieldResult hfields hvaluesFalse hM1
    intro result heval htrue hleftScoped hrightScoped
    have hneq : left ≠ right := by
      intro heq
      exact False.elim (hsyntax (beq_iff_eq.mpr heq))
    have hnormal : leftResult.term ≠ rightResult.term := by
      intro heq
      exact False.elim (hpost (beq_iff_eq.mpr heq))
    have hnotSame : ¬ (m1 = m2 ∧ l1 = l2 ∧ r1 = r2 ∧ s1 = s2) := by
      intro heq
      apply hpost
      apply beq_iff_eq.mpr
      rw [hleftShape, hrightShape]
      simp [heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
    have hfieldsTrue : fieldResult.equal = true := by
      simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
        hleftShape, hrightShape, hnotSame, hvaluesFalse, rustNatValueU64, rustNatValue,
        remaining, hfields] at heval
      cases heval
      simpa [RustDefeqFuelResult.weakenTo] using htrue
    have hleftNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hleftScoped hleftWhnf
    have hrightNormalScoped := rustWhnfFuel_preserves_instantiatedScope context hrightScoped hrightWhnf
    have hleftSumRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.sumRec (instantiateRuntimeTerm context (erase m1))
          (instantiateRuntimeTerm context (erase l1))
          (instantiateRuntimeTerm context (erase r1))
          (instantiateRuntimeTerm context (erase s1))) := by
      simpa [hleftShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sumRec]
        using hleftNormalScoped
    have hrightSumRecScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
        (.sumRec (instantiateRuntimeTerm context (erase m2))
          (instantiateRuntimeTerm context (erase l2))
          (instantiateRuntimeTerm context (erase r2))
          (instantiateRuntimeTerm context (erase s2))) := by
      simpa [hrightShape, erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_sumRec]
        using hrightNormalScoped
    simp only [MiniKernel.Scoped] at hleftSumRecScoped hrightSumRecScoped
    have hfieldsScoped : RustDefeqFieldsScoped context
        (instantiatedRuntimeContext context).length
        [(m1,m2),(l1,l2),(r1,r2),(s1,s2)] := by
      exact .cons hleftSumRecScoped.1 hrightSumRecScoped.1
        (.cons hleftSumRecScoped.2.1 hrightSumRecScoped.2.1
          (.cons hleftSumRecScoped.2.2.1 hrightSumRecScoped.2.2.1
            (.cons hleftSumRecScoped.2.2.2 hrightSumRecScoped.2.2.2 .nil)))
    have hfieldConversions := hM1 hfields hfieldsTrue hfieldsScoped
    exact (rustDefeqFuel_sumRecBranch_success_sound_of_fieldConversions context
      hneq hnormal hleftScoped hrightScoped hleftWhnf hrightWhnf hleftShape hrightShape
      hfields hfieldsTrue hfieldConversions heval).2

  case case60 =>
    intro context left right hsyntax fuel leftResult hleftWhnf rightResult hrightWhnf hpost hnumeric hsuccNat hnatSucc happ hlam hpi hsucc hfst hsnd hsigma hnatRec heq hrefl heqRec hempty hunit hsum hpair hinl hinr hsumRec
    intro result heval htrue hleftScoped hrightScoped
    simp [rustDefeqFuel.eq_2, hsyntax, hleftWhnf, hrightWhnf,
      hpost, hnumeric, hsuccNat, hnatSucc, happ, hlam, hpi, hsucc,
      hfst, hsnd, hsigma, hnatRec, heq, hrefl, heqRec, hempty, hunit,
      hsum, hpair, hinl, hinr, hsumRec, rustNatValueU64, rustNatValue] at heval

    split at heval
    · rename_i leftValue rightValue hleftValue hrightValue
      exact False.elim (hnumeric leftValue rightValue hleftValue hrightValue)
    · have hresultFalse : result.equal = false := by
        have hrecord := Option.some.inj heval
        have hprojection := congrArg
          (fun record : RustDefeqFuelResult (fuel + 1) => record.equal) hrecord
        exact hprojection.symm
      rw [hresultFalse] at htrue
      cases htrue


/-- Convenient theorem form for callers that already have a successful
comparison and scoped inputs. -/
theorem rustDefeqFuel_success_scopedConv
    (context : RustRuntimeContext) {fuel : Nat} {left right : RustTerm}
    {result : RustDefeqFuelResult fuel}
    (heval : rustDefeqFuel context [] fuel left right = some result)
    (htrue : result.equal = true)
    (hleftScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left)))
    (hrightScoped : MiniKernel.Scoped (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase right))) :
    MiniKernel.DependentPi.ScopedConv (instantiatedRuntimeContext context).length
      (instantiateRuntimeTerm context (erase left))
      (instantiateRuntimeTerm context (erase right)) :=
  (rustDefeqFuel_scopedSound context fuel left right) heval htrue hleftScoped hrightScoped

/-- A successful fuelled definitional-equality comparison between a let value's
inferred type and its annotation supplies the conversion premise required by
the general let-inference contract. This composes checker-shaped comparison
evidence with the declarative let rule in an assumptions-only runtime context. -/
theorem RustLetInfer.ofFuelledValueComparison {maxLevel fuel : Nat}
    {context : RustContext} {name : String}
    {type value valueType body bodyType : RustTerm} {level : Nat}
    {comparison : RustDefeqFuelResult fuel}
    (hcontext : MiniKernel.DependentPi.ContextOKConv (context.map erase))
    (htype : RustInferFragment maxLevel context type (.sort level))
    (hvalue : RustInferFragment maxLevel context value valueType)
    (hcompare : rustDefeqFuel (assumptionRuntimeContext context) [] fuel
      valueType type = some comparison)
    (hequal : comparison.equal = true)
    (hbody : RustInferFragment maxLevel (type :: context) body bodyType) :
    RustLetInfer maxLevel context (.letE name type value body)
      (substTop value bodyType) := by
  have hvalueScope := MiniKernel.DependentPi.HasTypeConv.scoped
    hvalue.soundConv hcontext.scoped
  have htypeScope := MiniKernel.DependentPi.HasTypeConv.scoped
    htype.soundConv hcontext.scoped
  have hcontextNoValues : ∀ entry ∈ assumptionRuntimeContext context,
      entry.value = none := by
    intro entry hentry
    simp only [assumptionRuntimeContext, List.mem_map] at hentry
    rcases hentry with ⟨ty, _, rfl⟩
    rfl
  have hinstantiatedContext :
      instantiatedRuntimeContext (assumptionRuntimeContext context) =
        context.map erase := by
    rw [instantiatedRuntimeContext_of_noValues hcontextNoValues]
    simp [assumptionRuntimeContext, eraseRuntimeContextTypes]
  have hvalueInstantiated : instantiateRuntimeTerm
      (assumptionRuntimeContext context) (erase valueType) = erase valueType :=
    instantiateRuntimeTerm_of_noValues hcontextNoValues
  have htypeInstantiated : instantiateRuntimeTerm
      (assumptionRuntimeContext context) (erase type) = erase type :=
    instantiateRuntimeTerm_of_noValues hcontextNoValues
  have hconversion : MiniKernel.DependentPi.ScopedConv context.length
      (erase valueType) (erase type) := by
    have hvalueScoped : MiniKernel.Scoped
        (instantiatedRuntimeContext (assumptionRuntimeContext context)).length
        (instantiateRuntimeTerm (assumptionRuntimeContext context) (erase valueType)) := by
      rw [hinstantiatedContext, hvalueInstantiated]
      exact hvalueScope.2
    have htypeScoped : MiniKernel.Scoped
        (instantiatedRuntimeContext (assumptionRuntimeContext context)).length
        (instantiateRuntimeTerm (assumptionRuntimeContext context) (erase type)) := by
      rw [hinstantiatedContext, htypeInstantiated]
      exact htypeScope.1
    have hconverted := rustDefeqFuel_success_scopedConv
      (assumptionRuntimeContext context) hcompare hequal hvalueScoped htypeScoped
    simpa [hinstantiatedContext, hvalueInstantiated, htypeInstantiated] using hconverted
  exact .letE htype hvalue hconversion hbody

/-- Let inference whose value type is justified by the audited fuelled
comparison has a typed zeta reduct at its substituted result type. -/
theorem RustLetInfer.fuelledValueComparison_contract {maxLevel fuel : Nat}
    {context : RustContext} {type value valueType body bodyType : RustTerm}
    {level : Nat}
    {comparison : RustDefeqFuelResult fuel}
    (hcontext : MiniKernel.DependentPi.ContextOKConv (context.map erase))
    (htype : RustInferFragment maxLevel context type (.sort level))
    (hvalue : RustInferFragment maxLevel context value valueType)
    (hcompare : rustDefeqFuel (assumptionRuntimeContext context) [] fuel
      valueType type = some comparison)
    (hequal : comparison.equal = true)
    (hbody : RustInferFragment maxLevel (type :: context) body bodyType) :
    MiniKernel.DependentPi.HasTypeConv (context.map erase)
      (erase (substTop value body)) (erase (substTop value bodyType)) := by
  have hinfer : RustLetInfer maxLevel context (.letE "" type value body)
      (substTop value bodyType) :=
    RustLetInfer.ofFuelledValueComparison (name := "")
      hcontext htype hvalue hcompare hequal hbody
  exact RustLetInfer.sound_contracts hcontext hinfer

/-- The empty-context Sum application contract can consume the successful
results of the fuelled definitional-equality model directly. This composes
the function-type WHNF path, both conversion checks performed around
application (argument domain and requested result type), and expected-type
validation into one public check contract. It remains a theorem about the
Lean executable-shaped models, not a proof that Rust or C# refines them. -/
theorem RustSumInferFragment.application_fuelled_defeq_successfulCheck_empty
    {maxLevel : Nat} {fn arg fnType argType domain codomain expected : RustTerm}
    {name : String} {whnfFuel argFuel resultFuel level : Nat}
    {whnfResult : WhnfFuelResult whnfFuel}
    {argResult : RustDefeqFuelResult argFuel}
    {resultResult : RustDefeqFuelResult resultFuel}
    (hfn : RustSumInferFragment maxLevel [] fn fnType)
    (harg : RustSumInferFragment maxLevel [] arg argType)
    (hwhnf : rustWhnfFuel [] [] whnfFuel fnType = some whnfResult)
    (hshape : whnfResult.term = .pi name domain codomain)
    (hshapeScoped : MiniKernel.Scoped 0 (erase (.pi name domain codomain)))
    (hargCompare : rustDefeqFuel [] [] argFuel argType domain = some argResult)
    (hargEqual : argResult.equal = true)
    (hresultCompare : rustDefeqFuel [] [] resultFuel
      (substTop arg codomain) expected = some resultResult)
    (hresultEqual : resultResult.equal = true)
    (hexpected : MiniKernel.DependentPi.HasTypeSum []
      (erase expected) (.sort level)) :
    SuccessfulCheck [] (.app fn arg) expected := by
  have hargTyped := harg.sound
  have hargScoped : MiniKernel.Scoped 0 (erase arg) :=
    (MiniKernel.DependentPi.HasTypeSum.scoped hargTyped
      MiniKernel.DependentPi.ContextScoped.nil).1
  have hargTypeScoped : MiniKernel.Scoped 0 (erase argType) :=
    (MiniKernel.DependentPi.HasTypeSum.scoped hargTyped
      MiniKernel.DependentPi.ContextScoped.nil).2
  have hshapeScoped' : MiniKernel.Scoped 0
      (.pi (erase domain) (erase codomain)) := by
    simpa [erase] using hshapeScoped
  have hdomainScoped := hshapeScoped'.1
  have hcodomainScoped := hshapeScoped'.2
  have hresultScoped : MiniKernel.Scoped 0
      (erase (substTop arg codomain)) := by
    rw [erase_substTop]
    exact MiniKernel.substTop_preserves_scoped 0 (erase arg) (erase codomain)
      hargScoped hcodomainScoped
  have hexpectedScoped : MiniKernel.Scoped 0 (erase expected) :=
    (MiniKernel.DependentPi.HasTypeSum.scoped hexpected
      MiniKernel.DependentPi.ContextScoped.nil).1
  have hargDomain := rustDefeqFuel_success_scopedConv [] hargCompare hargEqual
    hargTypeScoped hdomainScoped
  have hresultConv := rustDefeqFuel_success_scopedConv [] hresultCompare
    hresultEqual hresultScoped hexpectedScoped
  exact RustSumInferFragment.application_fuelled_successfulCheck_empty
    hfn harg hwhnf hshape hshapeScoped hargDomain hresultConv hexpected

/-- End-to-end empty-context application check from successful recursive
Sum-aware inference results. This removes the inference-fragment premises of
the preceding theorem: function, argument, and expected-type derivations are
all obtained from the executable-shaped recursive inference function. The
remaining WHNF and equality premises are successful runs of their fuelled
models. -/
theorem rustInferPrimitiveSumTree_application_fuelled_successfulCheck_empty
    {maxLevel : Nat} {fn arg fnType argType domain codomain expected : RustTerm}
    {name : String} {inferenceLevel whnfFuel argFuel resultFuel : Nat}
    {whnfResult : WhnfFuelResult whnfFuel}
    {argResult : RustDefeqFuelResult argFuel}
    {resultResult : RustDefeqFuelResult resultFuel}
    (hfn : rustInferPrimitiveSumTree maxLevel [] fn = some fnType)
    (harg : rustInferPrimitiveSumTree maxLevel [] arg = some argType)
    (hwhnf : rustWhnfFuel [] [] whnfFuel fnType = some whnfResult)
    (hshape : whnfResult.term = .pi name domain codomain)
    (hshapeScoped : MiniKernel.Scoped 0 (erase (.pi name domain codomain)))
    (hargCompare : rustDefeqFuel [] [] argFuel argType domain = some argResult)
    (hargEqual : argResult.equal = true)
    (hresultCompare : rustDefeqFuel [] [] resultFuel
      (substTop arg codomain) expected = some resultResult)
    (hresultEqual : resultResult.equal = true)
    (hexpected : rustInferPrimitiveSumTree maxLevel [] expected =
      some (.sort inferenceLevel)) :
    SuccessfulCheck [] (.app fn arg) expected := by
  have hcontext : MiniKernel.DependentPi.ContextOKSum
      (([] : RustContext).map erase) :=
    .base MiniKernel.DependentPi.ContextOKConv.nil
  have hfnFragment := rustInferPrimitiveSumTree_sound hcontext hfn
  have hargFragment := rustInferPrimitiveSumTree_sound hcontext harg
  have hexpectedFragment := rustInferPrimitiveSumTree_sound hcontext hexpected
  exact RustSumInferFragment.application_fuelled_defeq_successfulCheck_empty
    hfnFragment hargFragment hwhnf hshape hshapeScoped hargCompare hargEqual
    hresultCompare hresultEqual hexpectedFragment.sound

/-- General empty-environment check contract for the recursive Sum-aware
inference model. Unlike the exact-result contract, the inferred and requested
types may differ: a successful fuelled comparison supplies their conversion.
This models `check`'s two inference operations, conversion check, and
expected-type sort check for every constructor implemented by the recursive
reference function. -/
theorem rustInferPrimitiveSumTree_successfulCheck_fuelled_empty
    {maxLevel : Nat} {term inferred expected : RustTerm} {level fuel : Nat}
    {comparison : RustDefeqFuelResult fuel}
    (hvalue : rustInferPrimitiveSumTree maxLevel [] term = some inferred)
    (hcompare : rustDefeqFuel [] [] fuel inferred expected = some comparison)
    (hequal : comparison.equal = true)
    (hexpected : rustInferPrimitiveSumTree maxLevel [] expected = some (.sort level)) :
    SuccessfulCheck [] term expected := by
  have hcontext : MiniKernel.DependentPi.ContextOKSum
      (([] : RustContext).map erase) :=
    .base MiniKernel.DependentPi.ContextOKConv.nil
  have hvalueFragment := rustInferPrimitiveSumTree_sound hcontext hvalue
  have hexpectedFragment := rustInferPrimitiveSumTree_sound hcontext hexpected
  have hvalueTyped := hvalueFragment.sound
  have hexpectedTyped := hexpectedFragment.sound
  have hvalueScopes := MiniKernel.DependentPi.HasTypeSum.scoped hvalueTyped
    MiniKernel.DependentPi.ContextScoped.nil
  have hexpectedScopes := MiniKernel.DependentPi.HasTypeSum.scoped hexpectedTyped
    MiniKernel.DependentPi.ContextScoped.nil
  have hconversion : MiniKernel.DependentPi.ScopedConv 0
      (erase inferred) (erase expected) := by
    simpa [instantiateRuntimeTerm, instantiatedRuntimeContext,
      instantiateRuntimeTermAux, instantiateRuntimeTypesAux,
      eraseRuntimeContextTypes] using
      rustDefeqFuel_success_scopedConv [] hcompare hequal
        (by simpa [instantiateRuntimeTerm, instantiatedRuntimeContext,
          instantiateRuntimeTermAux, instantiateRuntimeTypesAux,
          eraseRuntimeContextTypes] using hvalueScopes.2)
        (by simpa [instantiateRuntimeTerm, instantiatedRuntimeContext,
          instantiateRuntimeTermAux, instantiateRuntimeTypesAux,
          eraseRuntimeContextTypes] using hexpectedScopes.1)
  refine SuccessfulCheck.returnsUnit (level := level) ?_ ?_ ?_ ?_
  · simpa [erase] using hvalueScopes.1
  · simpa [erase] using hexpectedScopes.1
  · simpa [erase, resolveGlobalNames_nil, resolvedRuntimeContext,
      runtimeEnvironmentContext, eraseRuntimeContextTypes] using hexpectedTyped
  · simpa [erase, resolveGlobalNames_nil, resolvedRuntimeContext,
      runtimeEnvironmentContext, eraseRuntimeContextTypes] using
      (MiniKernel.DependentPi.HasTypeSum.convert hvalueTyped hconversion)

/-- Fuelled recursive inference and comparison establish public `check` for
certified environments whose resolved entries are assumptions. This supports
global axioms while keeping declaration validation, source closure, and the
expected type's sort check explicit. Let-valued global definitions require the
separate instantiation bridge. -/
theorem rustInferPrimitiveSumTree_successfulCheck_fuelled_resolvedAxioms
    {maxLevel : Nat} {environment : RustEnvironment}
    {term inferred expected : RustTerm} {level fuel : Nat}
    {comparison : RustDefeqFuelResult fuel}
    (hcert : CertifiedGlobalEnvironment environment)
    (hvalues : ∀ entry ∈ resolvedRuntimeContext environment, entry.value = none)
    (htermClosed : MiniKernel.Scoped 0 (erase term))
    (hexpectedClosed : MiniKernel.Scoped 0 (erase expected))
    (hvalue : rustInferPrimitiveSumTree maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 term) = some inferred)
    (hcompare : rustDefeqFuel (resolvedRuntimeContext environment) [] fuel inferred
      (resolveGlobalNames environment 0 expected) = some comparison)
    (hequal : comparison.equal = true)
    (hexpected : rustInferPrimitiveSumTree maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 expected) = some (.sort level)) :
    SuccessfulCheck environment term expected := by
  let runtimeContext := resolvedRuntimeContext environment
  have hcontext : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes runtimeContext).map erase) := by
    simpa [erase_contextTypes] using hcert.runtimeContextOK.toContextOKSum
  have hvalueFragment := rustInferPrimitiveSumTree_sound hcontext hvalue
  have hexpectedFragment := rustInferPrimitiveSumTree_sound hcontext hexpected
  have hvalueTyped := hvalueFragment.sound
  have hexpectedTyped := hexpectedFragment.sound
  have hscopes := MiniKernel.DependentPi.HasTypeSum.scoped hvalueTyped hcontext.scoped
  have hexpectedScopes := MiniKernel.DependentPi.HasTypeSum.scoped hexpectedTyped
    hcontext.scoped
  have hinferredScopeInst : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase inferred)) := by
    rw [instantiateRuntimeTerm_of_noValues hvalues,
      instantiatedRuntimeContext_of_noValues hvalues, ← erase_contextTypes]
    exact hscopes.2
  have hexpectedScopeInst : MiniKernel.Scoped (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext
        (erase (resolveGlobalNames environment 0 expected))) := by
    rw [instantiateRuntimeTerm_of_noValues hvalues,
      instantiatedRuntimeContext_of_noValues hvalues, ← erase_contextTypes]
    exact hexpectedScopes.1
  have hconversionInst := rustDefeqFuel_success_scopedConv runtimeContext
    hcompare hequal hinferredScopeInst hexpectedScopeInst
  have hconversion : MiniKernel.DependentPi.ScopedConv
      ((contextTypes runtimeContext).map erase).length
      (erase inferred) (erase (resolveGlobalNames environment 0 expected)) := by
    rw [instantiateRuntimeTerm_of_noValues hvalues,
      instantiateRuntimeTerm_of_noValues hvalues,
      instantiatedRuntimeContext_of_noValues hvalues, ← erase_contextTypes] at hconversionInst
    exact hconversionInst
  have hchecked := MiniKernel.DependentPi.HasTypeSum.convert hvalueTyped hconversion
  refine SuccessfulCheck.returnsUnit (level := level) htermClosed hexpectedClosed ?_ ?_
  · simpa [erase, erase_contextTypes] using hexpectedTyped
  · simpa [erase, erase_contextTypes] using hchecked

/-- Fuelled recursive inference and conversion establish the public check
contract after validated global definitions are unfolded into the evaluator's
runtime context. This covers value-bearing certified environments without
identifying their declaration context with the instantiated context. -/
theorem rustInferPrimitiveSumTree_successfulCheck_fuelled_resolvedInstantiated
    {maxLevel : Nat} {environment : RustEnvironment}
    {term inferred expected : RustTerm} {level fuel : Nat}
    {comparison : RustDefeqFuelResult fuel}
    (hcert : CertifiedGlobalEnvironment environment)
    (htermClosed : MiniKernel.Scoped 0 (erase term))
    (hexpectedClosed : MiniKernel.Scoped 0 (erase expected))
    (hvalue : rustInferPrimitiveSumTree maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 term) = some inferred)
    (hcompare : rustDefeqFuel (resolvedRuntimeContext environment) [] fuel inferred
      (resolveGlobalNames environment 0 expected) = some comparison)
    (hequal : comparison.equal = true)
    (hexpected : rustInferPrimitiveSumTree maxLevel
      (contextTypes (resolvedRuntimeContext environment))
      (resolveGlobalNames environment 0 expected) = some (.sort level)) :
    SuccessfulCheckAfterInstantiation environment term expected := by
  let runtimeContext := resolvedRuntimeContext environment
  have hcontext : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes runtimeContext).map erase) := by
    simpa [erase_contextTypes] using hcert.runtimeContextOK.toContextOKSum
  have hvalueTyping := (rustInferPrimitiveSumTree_sound hcontext hvalue).sound
  have hexpectedTyping := (rustInferPrimitiveSumTree_sound hcontext hexpected).sound
  have hvalueTyping' : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext)
      (erase (resolveGlobalNames environment 0 term)) (erase inferred) := by
    simpa [erase_contextTypes] using hvalueTyping
  have hexpectedTyping' : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext)
      (erase (resolveGlobalNames environment 0 expected)) (erase (.sort level)) := by
    simpa [erase_contextTypes] using hexpectedTyping
  have hvalueInst := hcert.runtimeContextOK.instantiation_preserves_typing hvalueTyping'
  have hexpectedInst := hcert.runtimeContextOK.instantiation_preserves_typing hexpectedTyping'
  have hinferredScoped :=
    MiniKernel.DependentPi.HasTypeSum.scoped hvalueInst
      hcert.runtimeContextOK.instantiated_contextOK.scoped
  have hexpectedScoped :=
    MiniKernel.DependentPi.HasTypeSum.scoped hexpectedInst
      hcert.runtimeContextOK.instantiated_contextOK.scoped
  have hconversion := rustDefeqFuel_success_scopedConv runtimeContext
    hcompare hequal hinferredScoped.2 hexpectedScoped.1
  have hchecked := MiniKernel.DependentPi.HasTypeSum.convert hvalueInst hconversion
  refine SuccessfulCheckAfterInstantiation.returnsUnit
    (level := level) htermClosed hexpectedClosed ?_ ?_
  · simpa [runtimeContext, instantiateRuntimeTerm, instantiateRuntimeTermAux, erase]
      using hexpectedInst
  · simpa [runtimeContext] using hchecked

/-- A root-application model layered over the recursive inference reference.
It follows the executable order for application: infer the function, WHNF its
type, infer the argument, then run definitional equality on the argument type
and Pi domain. Inference itself remains the current unmetered reference
function; WHNF and comparison use their audited fuelled models. -/
theorem assumptionRuntimeContext_lookupRuntimeValue_none
    (context : RustContext) (index : Nat) :
    lookupRuntimeValue (assumptionRuntimeContext context) index = none := by
  induction context generalizing index with
  | nil => cases index <;> rfl
  | cons domain older ih =>
      cases index with
      | zero => rfl
      | succ index => exact ih index

def rustInferPrimitiveSumTreeApplicationFuelled (maxLevel fuel : Nat)
    (context : RustContext) (fn arg : RustTerm) : Option RustTerm :=
  match rustInferPrimitiveSumTree maxLevel context fn with
  | none => none
  | some fnType =>
      match rustWhnfFuel (assumptionRuntimeContext context) [] fuel fnType with
      | none => none
      | some whnfResult =>
          match whnfResult.term with
          | .pi _ domain codomain =>
              match rustInferPrimitiveSumTree maxLevel context arg with
              | none => none
              | some argType =>
                  match rustDefeqFuel (assumptionRuntimeContext context) []
                      whnfResult.remaining.val argType domain with
                  | none => none
                  | some comparison =>
                      if comparison.equal then some (substTop arg codomain) else none
          | _ => none

/-- Runtime-context application model. Unlike the assumption-only slice above,
this follows stored global and local definitions during function-type WHNF
and argument-domain comparison. -/
def rustInferPrimitiveSumTreeApplicationRuntimeFuelled (maxLevel fuel : Nat)
    (runtimeContext : RustRuntimeContext) (fn arg : RustTerm) : Option RustTerm :=
  let context := contextTypes runtimeContext
  match rustInferPrimitiveSumTree maxLevel context fn with
  | none => none
  | some fnType =>
      match rustWhnfFuel runtimeContext [] fuel fnType with
      | none => none
      | some whnfResult =>
          match whnfResult.term with
          | .pi _ domain codomain =>
              match rustInferPrimitiveSumTree maxLevel context arg with
              | none => none
              | some argType =>
                  match rustDefeqFuel runtimeContext [] whnfResult.remaining.val
                      argType domain with
                  | none => none
                  | some comparison =>
                      if comparison.equal then some (substTop arg codomain) else none
          | _ => none

/-- A runtime context matching the two validated declarations `NatAlias` and
`idNatAlias` from the shared executable regression. -/
def globalDefinitionApplicationContext : RustRuntimeContext :=
  [ ⟨.pi "n" (.bound 0) (.bound 1),
      some (.lam "n" (.bound 0) (.bound 0))⟩
  , ⟨.sort 1, some .natTy⟩ ]

theorem globalDefinitionApplicationContext_ok :
    RustRuntimeContextOK globalDefinitionApplicationContext := by
  have hbase : RustRuntimeContextOK
      ([⟨.sort 1, some .natTy⟩] : RustRuntimeContext) := by
    apply RustRuntimeContextOK.extend RustRuntimeContextOK.nil
    · exact .base (.exact (.sort [] 1))
    · intro value hvalue
      cases hvalue
      exact .base (.exact (.natTy []))
  have hdomain : MiniKernel.DependentPi.HasTypeSum [.sort 1]
      (.var 0) (.sort 1) := by
    exact MiniKernel.DependentPi.HasTypeSum.base
      (MiniKernel.DependentPi.HasTypeConv.exact
        (.var (by simp [MiniKernel.DependentPi.lookupType,
          MiniKernel.DependentPi.lookupHome, MiniKernel.liftBy])))
  have hcodomain : MiniKernel.DependentPi.HasTypeSum
      ([.var 0, .sort 1] : List MiniKernel.Term) (.var 1) (.sort 1) := by
    exact MiniKernel.DependentPi.HasTypeSum.base
      (MiniKernel.DependentPi.HasTypeConv.exact
        (.var (by simp [MiniKernel.DependentPi.lookupType,
          MiniKernel.DependentPi.lookupHome, MiniKernel.liftBy])))
  have hbody : MiniKernel.DependentPi.HasTypeSum
      ([.var 0, .sort 1] : List MiniKernel.Term) (.var 0) (.var 1) := by
    exact MiniKernel.DependentPi.HasTypeSum.base
      (MiniKernel.DependentPi.HasTypeConv.exact
        (.var (by simp [MiniKernel.DependentPi.lookupType,
          MiniKernel.DependentPi.lookupHome, MiniKernel.liftBy])))
  have hvalue : MiniKernel.DependentPi.HasTypeSum [.sort 1]
      (.lam (.var 0) (.var 0)) (.pi (.var 0) (.var 1)) :=
    .lam hdomain hbody
  change RustRuntimeContextOK
    ([⟨.pi "n" (.bound 0) (.bound 1),
        some (.lam "n" (.bound 0) (.bound 0))⟩,
      ⟨.sort 1, some .natTy⟩] : RustRuntimeContext)
  apply RustRuntimeContextOK.extend hbase
  · exact .pi hdomain hcodomain
  · intro value hstored
    cases hstored
    exact hvalue

/-- The older stored `NatAlias` unfolds a bound variable to `Nat` in any
runtime fuel budget large enough for the variable and its value. -/
theorem globalDefinitionApplicationContext_natAlias_whnf (fuel : Nat)
    (hfuel : 2 ≤ fuel) :
    ∃ result,
      rustWhnfFuel globalDefinitionApplicationContext [] fuel (.bound 1) = some result ∧
      result.term = .natTy ∧ 2 + result.remaining.val = fuel := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp [rustWhnfFuel, liftedRuntimeValue, lookupRuntimeValue,
        globalDefinitionApplicationContext, lift, mapVars,
        WhnfFuelResult.weakenTo]
      omega

/-- The application regression's Nat alias comparison succeeds uniformly
above its small fuel boundary. This keeps the proof independent of a single
large evaluator reduction and gives the soundness theorem an ordinary Nat
fuel premise. -/
theorem globalDefinitionApplicationContext_natAlias_defeq (fuel : Nat)
    (hfuel : 4 ≤ fuel) :
    ∃ result,
      rustDefeqFuel globalDefinitionApplicationContext [] fuel .natTy (.bound 1) =
        some result ∧ result.equal = true := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    let leftResult : WhnfFuelResult fuel :=
      ⟨.natTy, ⟨fuel - 1, by omega⟩⟩
    have hleft : rustWhnfFuel globalDefinitionApplicationContext [] fuel .natTy =
        some leftResult := by
      cases fuel with
      | zero => simp at hfuel
      | succ fuel => simp [leftResult, rustWhnfFuel]
    have hleftTerm : leftResult.term = .natTy := rfl
    have hrightFuel : 2 ≤ leftResult.remaining.val := by
      change 2 ≤ fuel - 1
      omega
    obtain ⟨rightResult, hright, hrightTerm, hrightRemaining⟩ :=
      globalDefinitionApplicationContext_natAlias_whnf leftResult.remaining.val hrightFuel
    refine ⟨⟨true, ⟨rightResult.remaining.val, by omega⟩⟩, ?_, rfl⟩
    simp [rustDefeqFuel, hleft, hright, hleftTerm, hrightTerm]

#guard rustInferPrimitiveSumTreeApplicationRuntimeFuelled 8 100
  globalDefinitionApplicationContext (.bound 0) .zero = some (.bound 1)

/-- Runtime-context application is type preserving after definition
instantiation. The explicit substitution-commutation premise isolates the
dependent result-type transport from evaluator soundness. Proving this law
generically is the remaining algebraic obligation for a fully closed bridge. -/
theorem rustInferPrimitiveSumTreeApplicationRuntimeFuelled_sound_instantiated
    {maxLevel fuel : Nat} {runtimeContext : RustRuntimeContext}
    {fn arg fnType argType domain codomain : RustTerm} {name : String}
    {whnfResult : WhnfFuelResult fuel}
    {comparison : RustDefeqFuelResult whnfResult.remaining.val}
    (hcontext : RustRuntimeContextOK runtimeContext)
    (hfunction : rustInferPrimitiveSumTree maxLevel
      (contextTypes runtimeContext) fn = some fnType)
    (hwhnf : rustWhnfFuel runtimeContext [] fuel fnType = some whnfResult)
    (hshape : whnfResult.term = .pi name domain codomain)
    (hargument : rustInferPrimitiveSumTree maxLevel
      (contextTypes runtimeContext) arg = some argType)
    (hcompare : rustDefeqFuel runtimeContext [] whnfResult.remaining.val
      argType domain = some comparison)
    (hequal : comparison.equal = true)
    (hsubst : instantiateRuntimeTerm runtimeContext
        (erase (substTop arg codomain)) =
      MiniKernel.substTop
        (instantiateRuntimeTerm runtimeContext (erase arg))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomain))) :
    ∃ inferred,
      rustInferPrimitiveSumTreeApplicationRuntimeFuelled maxLevel fuel
        runtimeContext fn arg = some inferred ∧
      MiniKernel.DependentPi.HasTypeSum (instantiatedRuntimeContext runtimeContext)
        (instantiateRuntimeTerm runtimeContext (erase (.app fn arg)))
        (instantiateRuntimeTerm runtimeContext (erase inferred)) := by
  have hcontextSum : MiniKernel.DependentPi.ContextOKSum
      ((contextTypes runtimeContext).map erase) := by
    simpa [erase_contextTypes] using hcontext.toContextOKSum
  have hfunctionTyping := (rustInferPrimitiveSumTree_sound hcontextSum hfunction).sound
  have hargumentTyping := (rustInferPrimitiveSumTree_sound hcontextSum hargument).sound
  have hfunctionTyping' : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext) (erase fn) (erase fnType) := by
    simpa [erase_contextTypes] using hfunctionTyping
  have hargumentTyping' : MiniKernel.DependentPi.HasTypeSum
      (eraseRuntimeContextTypes runtimeContext) (erase arg) (erase argType) := by
    simpa [erase_contextTypes] using hargumentTyping
  have hfunctionInst := hcontext.instantiation_preserves_typing hfunctionTyping'
  have hargumentInst := hcontext.instantiation_preserves_typing hargumentTyping'
  have hfunctionScope := (MiniKernel.DependentPi.HasTypeSum.scoped hfunctionInst
    hcontext.instantiated_contextOK.scoped).2
  have hargumentScopes := MiniKernel.DependentPi.HasTypeSum.scoped hargumentInst
    hcontext.instantiated_contextOK.scoped
  have htrace := rustWhnfFuel_sound runtimeContext [] fuel fnType hwhnf
  have hfunctionShape := htrace.empty_instantiated_scopedConv_ofSourceScope
    hfunctionScope
  have hfunctionShape' : MiniKernel.DependentPi.ScopedConv
      (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase fnType))
      (.pi (instantiateRuntimeTerm runtimeContext (erase domain))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomain))) := by
    simpa [hshape, instantiateRuntimeTerm, instantiateRuntimeTermAux_pi, erase]
      using hfunctionShape
  have hdomainScope := hfunctionShape'.2.2.1
  have hargumentDomain := rustDefeqFuel_success_scopedConv runtimeContext
    hcompare hequal hargumentScopes.2 hdomainScope
  have hfunctionTyped := MiniKernel.DependentPi.HasTypeSum.convert
    hfunctionInst hfunctionShape'
  have hargumentTyped := MiniKernel.DependentPi.HasTypeSum.convert
    hargumentInst hargumentDomain
  have happTyped := MiniKernel.DependentPi.HasTypeSum.app hfunctionTyped hargumentTyped
  have hresultEq : instantiateRuntimeTerm runtimeContext
      (erase (substTop arg codomain)) =
      MiniKernel.substTop
        (instantiateRuntimeTerm runtimeContext (erase arg))
        (instantiateRuntimeTermAux runtimeContext 1 (erase codomain)) := hsubst
  rw [← hresultEq] at happTyped
  have happTyped' : MiniKernel.DependentPi.HasTypeSum
      (instantiatedRuntimeContext runtimeContext)
      (instantiateRuntimeTerm runtimeContext (erase (.app fn arg)))
      (instantiateRuntimeTerm runtimeContext (erase (substTop arg codomain))) := by
    simpa [erase, instantiateRuntimeTerm, instantiateRuntimeTermAux_app]
      using happTyped
  refine ⟨substTop arg codomain, ?_, happTyped'⟩
  simp [rustInferPrimitiveSumTreeApplicationRuntimeFuelled, hfunction, hwhnf,
    hshape, hargument, hcompare, hequal]

/-- When the runtime context contains no stored values, runtime instantiation
commutes with dependent substitution directly. Thus the conditional bridge
above closes for the assumption-only case. -/
theorem rustInferPrimitiveSumTreeApplicationRuntimeFuelled_sound_noValues
    {maxLevel fuel : Nat} {runtimeContext : RustRuntimeContext}
    {fn arg fnType argType domain codomain : RustTerm} {name : String}
    {whnfResult : WhnfFuelResult fuel}
    {comparison : RustDefeqFuelResult whnfResult.remaining.val}
    (hcontext : RustRuntimeContextOK runtimeContext)
    (hvalues : ∀ entry ∈ runtimeContext, entry.value = none)
    (hfunction : rustInferPrimitiveSumTree maxLevel
      (contextTypes runtimeContext) fn = some fnType)
    (hwhnf : rustWhnfFuel runtimeContext [] fuel fnType = some whnfResult)
    (hshape : whnfResult.term = .pi name domain codomain)
    (hargument : rustInferPrimitiveSumTree maxLevel
      (contextTypes runtimeContext) arg = some argType)
    (hcompare : rustDefeqFuel runtimeContext [] whnfResult.remaining.val
      argType domain = some comparison)
    (hequal : comparison.equal = true) :
    ∃ inferred,
      rustInferPrimitiveSumTreeApplicationRuntimeFuelled maxLevel fuel
        runtimeContext fn arg = some inferred ∧
      MiniKernel.DependentPi.HasTypeSum (instantiatedRuntimeContext runtimeContext)
        (instantiateRuntimeTerm runtimeContext (erase (.app fn arg)))
        (instantiateRuntimeTerm runtimeContext (erase inferred)) := by
  apply rustInferPrimitiveSumTreeApplicationRuntimeFuelled_sound_instantiated
    hcontext hfunction hwhnf hshape hargument hcompare hequal
  rw [instantiateRuntimeTerm_of_noValues hvalues,
    instantiateRuntimeTerm_of_noValues hvalues,
    instantiateRuntimeTermAux_of_noValues hvalues, erase_substTop]

/-- The shared definition-valued application regression is type preserving
after runtime instantiation. The comparison success is supplied by the
uniform fuel theorem above rather than an untrusted evaluator shortcut. -/
theorem globalDefinitionApplicationRuntime_sound :
    ∃ inferred,
      rustInferPrimitiveSumTreeApplicationRuntimeFuelled 8 100
        globalDefinitionApplicationContext (.bound 0) .zero = some inferred ∧
      MiniKernel.DependentPi.HasTypeSum
        (instantiatedRuntimeContext globalDefinitionApplicationContext)
        (instantiateRuntimeTerm globalDefinitionApplicationContext
          (erase (.app (.bound 0) .zero)))
        (instantiateRuntimeTerm globalDefinitionApplicationContext (erase inferred)) := by
  let fnType : RustTerm := .pi "n" (.bound 1) (.bound 2)
  let whnfResult : WhnfFuelResult 100 := ⟨fnType, ⟨99, by omega⟩⟩
  have hfunction : rustInferPrimitiveSumTree 8
      (contextTypes globalDefinitionApplicationContext) (.bound 0) = some fnType := by
    decide
  have hwhnf : rustWhnfFuel globalDefinitionApplicationContext [] 100 fnType =
      some whnfResult := by
    simp [whnfResult, fnType, rustWhnfFuel]
  have hargument : rustInferPrimitiveSumTree 8
      (contextTypes globalDefinitionApplicationContext) .zero = some .natTy := by
    decide
  have hsubst : instantiateRuntimeTerm globalDefinitionApplicationContext
      (erase (substTop .zero (.bound 2))) =
      MiniKernel.substTop
        (instantiateRuntimeTerm globalDefinitionApplicationContext (erase .zero))
        (instantiateRuntimeTermAux globalDefinitionApplicationContext 1
          (erase (.bound 2))) := by
    decide
  have hcompareFuel : 4 ≤ whnfResult.remaining.val := by
    change 4 ≤ 99
    omega
  obtain ⟨comparison, hcompare, hequal⟩ :=
    globalDefinitionApplicationContext_natAlias_defeq whnfResult.remaining.val hcompareFuel
  exact rustInferPrimitiveSumTreeApplicationRuntimeFuelled_sound_instantiated
    globalDefinitionApplicationContext_ok hfunction hwhnf rfl hargument
    hcompare hequal hsubst


/-- Regression input whose function domain computes to `Nat` by beta. The
older recursive reference application branch rejects this exact case because
it compares inferred types syntactically; the operation-level model below
uses WHNF and conversion, as the executable ports do. -/
def rustApplicationConvertibleNatDomain : RustTerm :=
  .app (.lam "A" (.sort 1) (.bound 0)) .natTy

def rustApplicationConvertibleNatFunction : RustTerm :=
  .lam "n" rustApplicationConvertibleNatDomain (.bound 0)

#guard rustInferPrimitiveSumTree 8 []
  (.app rustApplicationConvertibleNatFunction .zero) = none

#guard rustInferPrimitiveSumTreeApplicationFuelled 8 100
  [] rustApplicationConvertibleNatFunction .zero =
    some rustApplicationConvertibleNatDomain

#guard rustInferPrimitiveSumTreeApplicationFuelled 8 100
  [.natTy] rustApplicationConvertibleNatFunction (.bound 0) =
    some rustApplicationConvertibleNatDomain

/-- Every successful root-application model run produces declarative Sum
typing. The premises expose each operation result so this theorem also serves
as a compositional, kernel-checked rule bridge for the model's evaluation
order. -/
theorem rustInferPrimitiveSumTreeApplicationFuelled_sound
    {maxLevel fuel : Nat}
    {context : RustContext} {fn arg fnType argType domain codomain : RustTerm}
    {name : String}
    {whnfResult : WhnfFuelResult fuel}
    {comparison : RustDefeqFuelResult whnfResult.remaining.val}
    (hcontext : MiniKernel.DependentPi.ContextOKSum (context.map erase))
    (hfunction : rustInferPrimitiveSumTree maxLevel context fn = some fnType)
    (hwhnf : rustWhnfFuel (assumptionRuntimeContext context) [] fuel fnType =
      some whnfResult)
    (hshape : whnfResult.term = .pi name domain codomain)
    (hargument : rustInferPrimitiveSumTree maxLevel context arg = some argType)
    (hcompare : rustDefeqFuel (assumptionRuntimeContext context) []
      whnfResult.remaining.val argType domain = some comparison)
    (hequal : comparison.equal = true) :
    ∃ inferred,
      rustInferPrimitiveSumTreeApplicationFuelled maxLevel fuel
        context fn arg = some inferred ∧
      MiniKernel.DependentPi.HasTypeSum (context.map erase)
        (erase (.app fn arg)) (erase inferred) := by
  let hctx : MiniKernel.DependentPi.ContextOKSum
      (context.map erase) := hcontext
  let hfunctionFragment := rustInferPrimitiveSumTree_sound hctx hfunction
  let hargumentFragment := rustInferPrimitiveSumTree_sound hctx hargument
  have hfunctionTyped := hfunctionFragment.sound
  have hfunctionScopedCore : MiniKernel.Scoped (context.map erase).length
      (erase fnType) :=
    (MiniKernel.DependentPi.HasTypeSum.scoped hfunctionTyped hctx.scoped).2
  let runtimeContext := assumptionRuntimeContext context
  have hfunctionScoped : MiniKernel.Scoped (contextTypes runtimeContext).length
      (erase fnType) := by
    simpa [runtimeContext, contextTypes, assumptionRuntimeContext] using hfunctionScopedCore
  have hvalues : ∀ index, lookupRuntimeValue runtimeContext index = none :=
    assumptionRuntimeContext_lookupRuntimeValue_none context
  have hwhnfTrace := rustWhnfFuel_sound runtimeContext [] fuel fnType hwhnf
  have henvWhnfTrace := hwhnfTrace.noValues_toEnv hvalues
  have hwhnfResultScoped := henvWhnfTrace.empty_preserves_scope
    (contextTypes runtimeContext).length
    hfunctionScoped
  have hshapeScoped : MiniKernel.Scoped (contextTypes runtimeContext).length
      (erase (.pi name domain codomain)) := by
    simpa [hshape] using hwhnfResultScoped
  have hfunctionShape := rustWhnfFuel_toScopedConversion_sum runtimeContext
    hvalues (target := .pi name domain codomain) fuel
    hfunctionScoped hshapeScoped hwhnf hshape
  have hdomainScoped : MiniKernel.Scoped (contextTypes runtimeContext).length
      (erase domain) := by
    simpa [erase, MiniKernel.Scoped] using hshapeScoped.1
  have hargumentTyped := hargumentFragment.sound
  have hargumentTypeScopedCore : MiniKernel.Scoped (context.map erase).length
      (erase argType) :=
    (MiniKernel.DependentPi.HasTypeSum.scoped hargumentTyped hctx.scoped).2
  have hentries : ∀ entry ∈ runtimeContext, entry.value = none := by
    intro entry hentry
    simp [runtimeContext, assumptionRuntimeContext] at hentry
    rcases hentry with ⟨ty, hty, hentryEq⟩
    subst entry
    rfl
  have hinstantiatedContext : instantiatedRuntimeContext runtimeContext =
      context.map erase := by
    rw [instantiatedRuntimeContext_of_noValues hentries]
    simp [runtimeContext, assumptionRuntimeContext, eraseRuntimeContextTypes]
  have hargumentTypeScoped : MiniKernel.Scoped (context.map erase).length
      (erase argType) := hargumentTypeScopedCore
  have hargumentTypeScopedInst : MiniKernel.Scoped
      (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase argType)) := by
    rw [instantiateRuntimeTerm_of_noValues hentries,
      hinstantiatedContext]
    simpa using hargumentTypeScoped
  have hdomainScopedInst : MiniKernel.Scoped
      (instantiatedRuntimeContext runtimeContext).length
      (instantiateRuntimeTerm runtimeContext (erase domain)) := by
    rw [instantiateRuntimeTerm_of_noValues hentries,
      hinstantiatedContext]
    simpa [contextTypes, runtimeContext, assumptionRuntimeContext] using hdomainScoped
  have hargumentDomainInst := rustDefeqFuel_success_scopedConv runtimeContext
    hcompare hequal hargumentTypeScopedInst hdomainScopedInst
  rw [instantiateRuntimeTerm_of_noValues hentries,
    instantiateRuntimeTerm_of_noValues hentries,
    hinstantiatedContext] at hargumentDomainInst
  have hargumentDomain : MiniKernel.DependentPi.ScopedConv context.length
      (erase argType) (erase domain) := by
    simpa using hargumentDomainInst
  have hfunctionShape' : MiniKernel.DependentPi.ScopedConv context.length
      (erase fnType) (erase (.pi name domain codomain)) := by
    simpa [erase, contextTypes, assumptionRuntimeContext, runtimeContext] using
      hfunctionShape
  have happlication : RustSumAppInfer maxLevel context (.app fn arg)
      (substTop arg codomain) := by
    exact .app hfunctionFragment hfunctionShape' hargumentFragment hargumentDomain
  refine ⟨substTop arg codomain, ?_, happlication.sound⟩
  simp [rustInferPrimitiveSumTreeApplicationFuelled, hfunction, hwhnf,
    hshape, hargument, hcompare, hequal]

/-- Connect the NatRec relation's conversion premises to successful fuelled
Rust definitional-equality checks. The child inference derivations and scope
proofs remain explicit; each equality result is obtained from the evaluator
model and translated to `ScopedConv` by its global scoped-soundness theorem. -/
theorem rustSumInferNatRec_ofFuelledDefeq
    {maxLevel : Nat} {motive base step target baseType stepType targetType : RustTerm}
    {name : String} {level : Nat}
    (hmotive : RustSumInferFragment maxLevel [] motive
      (.pi name .natTy (.sort level)))
    (hbase : RustSumInferFragment maxLevel [] base baseType)
    (hstep : RustSumInferFragment maxLevel [] step stepType)
    (htarget : RustSumInferFragment maxLevel [] target targetType)
    {baseFuel stepFuel targetFuel : Nat}
    {baseResult : RustDefeqFuelResult baseFuel}
    {stepResult : RustDefeqFuelResult stepFuel}
    {targetResult : RustDefeqFuelResult targetFuel}
    (hbaseEval : rustDefeqFuel [] [] baseFuel baseType (.app motive .zero) =
      some baseResult)
    (hbaseEqual : baseResult.equal = true)
    (hstepEval : rustDefeqFuel [] [] stepFuel stepType
      (.pi "n" .natTy
        (.pi "ih" (.app (lift motive 0 1) (.bound 0))
          (.app (lift motive 0 2) (.succ (.bound 1))))) = some stepResult)
    (hstepEqual : stepResult.equal = true)
    (htargetEval : rustDefeqFuel [] [] targetFuel targetType .natTy =
      some targetResult)
    (htargetEqual : targetResult.equal = true)
    (hbaseTypeScoped : MiniKernel.Scoped 0 (erase baseType))
    (hbaseExpectedScoped : MiniKernel.Scoped 0 (erase (.app motive .zero)))
    (hstepTypeScoped : MiniKernel.Scoped 0 (erase stepType))
    (hstepExpectedScoped : MiniKernel.Scoped 0 (erase (.pi "n" .natTy
      (.pi "ih" (.app (lift motive 0 1) (.bound 0))
        (.app (lift motive 0 2) (.succ (.bound 1)))))))
    (htargetTypeScoped : MiniKernel.Scoped 0 (erase targetType)) :
    RustSumInferFragment maxLevel [] (.natRec motive base step target)
      (.app motive target) := by
  have hmotiveShape : MiniKernel.DependentPi.ScopedConv 0
      (erase (.pi name .natTy (.sort level)))
      (.pi .natTy (.sort level)) := by
    refine ⟨MiniKernel.DependentPi.Conv.refl _, ?_, ?_⟩ <;>
      simp [erase, MiniKernel.Scoped]
  have hbaseConv := rustDefeqFuel_success_scopedConv [] hbaseEval hbaseEqual
    hbaseTypeScoped hbaseExpectedScoped
  have hstepConv := rustDefeqFuel_success_scopedConv [] hstepEval hstepEqual
    hstepTypeScoped hstepExpectedScoped
  have htargetConv := rustDefeqFuel_success_scopedConv [] htargetEval htargetEqual
    htargetTypeScoped (by simp [erase, instantiateRuntimeTerm,
      instantiateRuntimeTermAux, instantiatedRuntimeContext,
      instantiateRuntimeTypesAux, eraseRuntimeContextTypes, MiniKernel.Scoped])
  have hbaseConv' : MiniKernel.DependentPi.ScopedConv 0
      (erase baseType) (erase (.app motive .zero)) := by
    simpa [erase, instantiateRuntimeTerm, instantiateRuntimeTermAux,
      instantiatedRuntimeContext, instantiateRuntimeTypesAux,
      eraseRuntimeContextTypes] using hbaseConv
  have hstepConv' : MiniKernel.DependentPi.ScopedConv 0
      (erase stepType) (erase (.pi "n" .natTy
        (.pi "ih" (.app (lift motive 0 1) (.bound 0))
          (.app (lift motive 0 2) (.succ (.bound 1)))))) := by
    simpa [erase, instantiateRuntimeTerm, instantiateRuntimeTermAux,
      instantiatedRuntimeContext, instantiateRuntimeTypesAux,
      eraseRuntimeContextTypes] using hstepConv
  have htargetConv' : MiniKernel.DependentPi.ScopedConv 0
      (erase targetType) .natTy := by
    simpa [erase, instantiateRuntimeTerm, instantiateRuntimeTermAux,
      instantiatedRuntimeContext, instantiateRuntimeTypesAux,
      eraseRuntimeContextTypes] using htargetConv
  exact RustSumInferFragment.natRecConverted (name := name) (level := level)
    hmotive hmotiveShape hbase hbaseConv' hstep hstepConv' htarget htargetConv'

/-- Concrete evaluator evidence for the dependent NatRec fixture's base
check. The expected type beta-reduces to the inferred equality type, so the
fuelled comparator reaches the same WHNF on both sides and returns true. -/
theorem dependentEqNatRecBase_fuelledDefeq :
    rustDefeqFuel [] [] 6 (.eq .natTy .zero .zero)
      (.app dependentEqNatMotive .zero) =
      some ⟨true, ⟨1, by omega⟩⟩ := by
  let baseType : RustTerm := .eq .natTy .zero .zero
  let baseResult (fuel : Nat) : WhnfFuelResult (fuel + 1) :=
    ⟨baseType, ⟨fuel, by omega⟩⟩
  have hleft : rustWhnfFuel [] [] 5 baseType = some (baseResult 4) := by
    simp [rustWhnfFuel, baseType, baseResult]
  have hmotive : rustWhnfFuel [] [] 3 dependentEqNatMotive =
      some ⟨dependentEqNatMotive, ⟨2, by omega⟩⟩ := by
    simp [rustWhnfFuel, dependentEqNatMotive]
  have hbody : rustWhnfFuel [] [] 2
      (substTop .zero (.eq .natTy (.bound 0) (.bound 0))) =
      some (baseResult 1) := by
    simp [rustWhnfFuel, substTop, substAt, lift, mapVars, baseType, baseResult]
  have hright : rustWhnfFuel [] [] 4 (.app dependentEqNatMotive .zero) =
      some (⟨baseType, ⟨1, by omega⟩⟩ : WhnfFuelResult 4) := by
    have hmotiveTrace := rustWhnfFuel_value_sound [] [] 2
      (term := dependentEqNatMotive)
      (RustWhnfValue.lam "n" .natTy (.eq .natTy (.bound 0) (.bound 0))) hmotive
    have hbodyTrace := rustWhnfFuel_value_sound [] [] 1
      (term := baseType) (RustWhnfValue.eq .natTy .zero .zero) hbody
    have happ := rustWhnfFuel_appLambdaBranch [] [] 3
      (fn := dependentEqNatMotive) (arg := .zero)
      (functionResult := ⟨dependentEqNatMotive, ⟨2, by omega⟩⟩)
      (name := "n") (domain := .natTy)
      (body := .eq .natTy (.bound 0) (.bound 0))
      (bodyResult := baseResult 1) hmotive rfl hbody hmotiveTrace hbodyTrace
    simpa [WhnfFuelResult.weakenTo, baseResult, baseType] using happ.1
  have hcommon := rustDefeqFuel_commonWhnfTarget []
    (by decide : baseType ≠ .app dependentEqNatMotive .zero)
    hleft hright rfl rfl
  simpa [baseType] using hcommon

/-- Fuel-accounted comparison between a reflexive equality family instance
and its beta-redex presentation. The argument may mention locals, so this
lemma also handles the NatRec step's two binder depths. -/
theorem rustDefeqFuel_eqFamilyBeta (context : RustRuntimeContext)
    (fuel : Nat) (argument : RustTerm) :
    rustDefeqFuel context [] (fuel + 5) (.eq .natTy argument argument)
      (.app (.lam "n" .natTy (.eq .natTy (.bound 0) (.bound 0))) argument) =
      some ⟨true, ⟨fuel, by omega⟩⟩ := by
  let equalityType : RustTerm := .eq .natTy argument argument
  let family : RustTerm :=
    .lam "n" .natTy (.eq .natTy (.bound 0) (.bound 0))
  have hidentity (term : RustTerm) (depth : Nat) :
      mapVars term (fun index _ => .bound index) depth = term := by
    induction term generalizing depth <;> simp_all [mapVars, Nat.add_zero]
  have hliftZero (term : RustTerm) : lift term 0 0 = term := by
    simp [lift, hidentity]
  have hleft : rustWhnfFuel context [] (fuel + 4) equalityType =
      some (⟨equalityType, ⟨fuel + 3, by omega⟩⟩ : WhnfFuelResult (fuel + 4)) := by
    simp [rustWhnfFuel, equalityType]
  have hmotive : rustWhnfFuel context [] (fuel + 2) family =
      some (⟨family, ⟨fuel + 1, by omega⟩⟩ : WhnfFuelResult (fuel + 2)) := by
    simp [rustWhnfFuel, family]
  have hsubst : substTop argument (.eq .natTy (.bound 0) (.bound 0)) = equalityType := by
    simp [equalityType, substTop, substAt, mapVars, hliftZero, hidentity]
  have hbody : rustWhnfFuel context [] (fuel + 1)
      (substTop argument (.eq .natTy (.bound 0) (.bound 0))) =
      some (⟨equalityType, ⟨fuel, by omega⟩⟩ : WhnfFuelResult (fuel + 1)) := by
    rw [hsubst]
    simp [rustWhnfFuel, equalityType]
  have hbodyValue : rustWhnfFuel context [] (fuel + 1) equalityType =
      some (⟨equalityType, ⟨fuel, by omega⟩⟩ : WhnfFuelResult (fuel + 1)) := by
    simpa [hsubst] using hbody
  have hright : rustWhnfFuel context [] (fuel + 3)
      (.app family argument) =
      some (⟨equalityType, ⟨fuel, by omega⟩⟩ : WhnfFuelResult (fuel + 3)) := by
    let functionResult : WhnfFuelResult (fuel + 2) :=
      ⟨family, ⟨fuel + 1, by omega⟩⟩
    let bodyResult : WhnfFuelResult (fuel + 1) :=
      ⟨equalityType, ⟨fuel, by omega⟩⟩
    have hmotiveTrace := rustWhnfFuel_value_sound context [] (fuel + 1)
      (term := family)
      (RustWhnfValue.lam "n" .natTy (.eq .natTy (.bound 0) (.bound 0))) hmotive
    have hbodyTrace := rustWhnfFuel_value_sound context [] fuel
      (term := equalityType) (RustWhnfValue.eq .natTy argument argument) hbodyValue
    have happ := rustWhnfFuel_appLambdaBranch context [] (fuel + 2)
      (fn := family) (arg := argument)
      (functionResult := functionResult)
      (name := "n") (domain := .natTy)
      (body := .eq .natTy (.bound 0) (.bound 0))
      (bodyResult := bodyResult)
      hmotive rfl hbody hmotiveTrace (by simpa [hsubst] using hbodyTrace)
    simpa [WhnfFuelResult.weakenTo, equalityType, family] using happ.1
  have hcommon := rustDefeqFuel_commonWhnfTarget context
    (by simp [equalityType, family]) hleft hright rfl rfl
  simpa [equalityType, family] using hcommon

/-- Fuelled conversion of the two dependent function fields in the NatRec
step fixture. -/
theorem dependentEqNatRecStep_closedMotive_fuelledDefeq :
    rustDefeqFuel [] [] 16
      (.pi "n" .natTy
        (.pi "ih" (.eq .natTy (.bound 0) (.bound 0))
          (.eq .natTy (.succ (.bound 1)) (.succ (.bound 1)))))
      (.pi "n" .natTy
        (.pi "ih" (.app dependentEqNatMotive (.bound 0))
          (.app (lift dependentEqNatMotive 0 1) (.succ (.bound 1))))) =
      some ⟨true, ⟨0, by omega⟩⟩ := by
  let innerLeft : RustTerm :=
    .pi "ih" (.eq .natTy (.bound 0) (.bound 0))
      (.eq .natTy (.succ (.bound 1)) (.succ (.bound 1)))
  let innerRight : RustTerm :=
    .pi "ih" (.app dependentEqNatMotive (.bound 0))
      (.app (lift dependentEqNatMotive 0 1) (.succ (.bound 1)))
  let left : RustTerm := .pi "n" .natTy innerLeft
  let right : RustTerm := .pi "n" .natTy innerRight
  have hmotive0 : dependentEqNatMotive =
      .lam "n" .natTy (.eq .natTy (.bound 0) (.bound 0)) := rfl
  have houterLeft : rustWhnfFuel [] [] 15 left =
      some (⟨left, ⟨14, by omega⟩⟩ : WhnfFuelResult 15) := by
    simp [rustWhnfFuel, left, innerLeft]
  have houterRight : rustWhnfFuel [] [] 14 right =
      some (⟨right, ⟨13, by omega⟩⟩ : WhnfFuelResult 14) := by
    simp [rustWhnfFuel, right, innerRight]
  have hnat : rustDefeqFuel [] [] 13 .natTy .natTy =
      some (⟨true, ⟨13, by omega⟩⟩ : RustDefeqFuelResult 13) := by
    simp [rustDefeqFuel]
  have hinnerLeft : rustWhnfFuel [{ ty := .natTy, value := none }] [] 12 innerLeft =
      some (⟨innerLeft, ⟨11, by omega⟩⟩ : WhnfFuelResult 12) := by
    simp [rustWhnfFuel, innerLeft]
  have hinnerRight : rustWhnfFuel [{ ty := .natTy, value := none }] [] 11 innerRight =
      some (⟨innerRight, ⟨10, by omega⟩⟩ : WhnfFuelResult 11) := by
    simp [rustWhnfFuel, innerRight]
  let domainResult : RustDefeqFuelResult 10 := ⟨true, ⟨5, by omega⟩⟩
  have hdomainFuel : domainResult.remaining.val = 5 := rfl
  have hdomain := rustDefeqFuel_eqFamilyBeta
    ([{ ty := .natTy, value := none }]) 5 (.bound 0)
  have hbody := rustDefeqFuel_eqFamilyBeta
    ([{ ty := .eq .natTy (.bound 0) (.bound 0), value := none },
      { ty := .natTy, value := none }]) 0 (.succ (.bound 1))
  have hinner := rustDefeqFuel_piBranch_control
    ([{ ty := .natTy, value := none }])
    (left := innerLeft) (right := innerRight)
    (leftName := "ih") (rightName := "ih")
    (domainLeft := .eq .natTy (.bound 0) (.bound 0))
    (bodyLeft := .eq .natTy (.succ (.bound 1)) (.succ (.bound 1)))
    (domainRight := .app dependentEqNatMotive (.bound 0))
    (bodyRight := .app (lift dependentEqNatMotive 0 1) (.succ (.bound 1)))
    (fuel := 12)
    (leftResult := (⟨innerLeft, ⟨11, by omega⟩⟩ : WhnfFuelResult 12))
    (rightResult := (⟨innerRight, ⟨10, by omega⟩⟩ : WhnfFuelResult 11))
    (domainResult := domainResult)
    (bodyResult := (⟨true, ⟨0, by omega⟩⟩ :
      RustDefeqFuelResult domainResult.remaining.val))
    (by simp [innerLeft, innerRight])
    (by simp [innerLeft, innerRight]) hinnerLeft hinnerRight rfl rfl
    (by simpa only [hmotive0] using hdomain)
    rfl (by
      cases hdomainFuel
      simpa [dependentEqNatMotive, lift, mapVars] using hbody) rfl
  have houter := rustDefeqFuel_piBranch_control []
    (left := left) (right := right)
    (leftName := "n") (rightName := "n")
    (domainLeft := .natTy) (bodyLeft := innerLeft)
    (domainRight := .natTy) (bodyRight := innerRight)
    (fuel := 15)
    (leftResult := (⟨left, ⟨14, by omega⟩⟩ : WhnfFuelResult 15))
    (rightResult := (⟨right, ⟨13, by omega⟩⟩ : WhnfFuelResult 14))
    (domainResult := (⟨true, ⟨13, by omega⟩⟩ : RustDefeqFuelResult 13))
    (bodyResult := (⟨true, ⟨0, by omega⟩⟩ : RustDefeqFuelResult 13))
    (by simp [left, right, innerLeft, innerRight])
    (by simp [left, right, innerLeft, innerRight]) houterLeft houterRight rfl rfl
    hnat rfl hinner rfl
  simpa [left, right, innerLeft, innerRight] using houter

/-- The same concrete result stated with the exact one- and two-binder lifts
used by the NatRec step rule. The fixture motive is closed, so both lifts
compute to the closed motive. -/
theorem dependentEqNatRecStep_fuelledDefeq :
    rustDefeqFuel [] [] 16
      (.pi "n" .natTy
        (.pi "ih" (.eq .natTy (.bound 0) (.bound 0))
          (.eq .natTy (.succ (.bound 1)) (.succ (.bound 1)))))
      (.pi "n" .natTy
        (.pi "ih" (.app (lift dependentEqNatMotive 0 1) (.bound 0))
          (.app (lift dependentEqNatMotive 0 2) (.succ (.bound 1))))) =
      some ⟨true, ⟨0, by omega⟩⟩ := by
  simpa [dependentEqNatMotive, lift, mapVars] using
    dependentEqNatRecStep_closedMotive_fuelledDefeq

/-- The concrete dependent NatRec fixture now uses its fuelled base, step,
and target comparisons to construct recursive typing evidence. The motive and
children come from the Lean reference inference tree; executable port
simulation remains a separate theorem. -/
theorem dependentEqNatRec_fuelledTree_sound :
    RustSumInferFragment 8 [] dependentEqNatRec
      (.app dependentEqNatMotive (.natLit 2)) := by
  have hcontext : MiniKernel.DependentPi.ContextOKSum
      (([] : RustContext).map erase) := by
    simpa using (MiniKernel.DependentPi.ContextOKSum.base
      MiniKernel.DependentPi.ContextOKConv.nil)
  have hmotive := rustInferPrimitiveSumTree_sound hcontext (by decide :
    rustInferPrimitiveSumTree 8 [] dependentEqNatMotive =
      some (.pi "n" .natTy (.sort 1)))
  have hbase := rustInferPrimitiveSumTree_sound hcontext (by decide :
    rustInferPrimitiveSumTree 8 [] dependentEqNatBase =
      some (.eq .natTy .zero .zero))
  have hstep := rustInferPrimitiveSumTree_sound hcontext (by decide :
    rustInferPrimitiveSumTree 8 [] dependentEqNatStep =
      some (.pi "n" .natTy
        (.pi "ih" (.eq .natTy (.bound 0) (.bound 0))
          (.eq .natTy (.succ (.bound 1)) (.succ (.bound 1))))))
  have htarget := rustInferPrimitiveSumTree_sound hcontext (by decide :
    rustInferPrimitiveSumTree 8 [] (.natLit 2) = some .natTy)
  have htargetFuel : rustDefeqFuel [] [] 0 .natTy .natTy =
      some (⟨true, ⟨0, by omega⟩⟩ : RustDefeqFuelResult 0) := by
    simp [rustDefeqFuel]
  exact rustSumInferNatRec_ofFuelledDefeq hmotive hbase hstep htarget
    dependentEqNatRecBase_fuelledDefeq rfl
    dependentEqNatRecStep_fuelledDefeq rfl htargetFuel rfl
    (by simp [erase, MiniKernel.Scoped])
    (by simp [erase, dependentEqNatMotive, MiniKernel.Scoped])
    (by simp [erase, dependentEqNatStep, MiniKernel.Scoped])
    (by simp [erase, dependentEqNatMotive, lift, mapVars, MiniKernel.Scoped])
    (by simp [erase, MiniKernel.Scoped])



end MiniKernel.PortCorrespondence
