; Natural numbers: addition by recursion, with proofs by computation.
; The punchline of this file: (add one one) reduces to two by iota steps
; (delta-unfold add, beta twice, then natRec on succ/succ/zero), so `refl` —
; which only proves `X = X` — proves `1 + 1 = 2`, because the checker's
; definitional equality computes the left side down to the right side.

(def one Nat (succ zero))
(def two Nat (succ (succ zero)))

; Addition recursing on the second argument. Read the natRec call: the motive
; (lam (_ : Nat) Nat) says "at every number I compute another Nat" (a plain
; recursion, not an induction — the motive ignores its argument); m is the
; base value (adding m to zero gives m); the step (lam (p : Nat) (lam (r :
; Nat) (succ r))) says "adding m to (succ p) is one more than adding m to p",
; ignoring p and successor-ing the recursive result r; n is the target.
(def add (pi (m : Nat) (pi (n : Nat) Nat))
  (lam (m : Nat)
    (lam (n : Nat)
      (natRec (lam (_ : Nat) Nat)
              m
              (lam (p : Nat) (lam (r : Nat) (succ r)))
              n))))

; Sanity: application is well-typed before we prove anything about it.
(check (app (app add one) one) Nat)

; 1 + 1 is definitionally 2, so reflexivity is the proof. If you change two
; to (succ (succ (succ zero))), this fails with the computed normal form
; shown in the error — try it.
(check (refl Nat (app (app add one) one))
       (Eq Nat (app (app add one) one) two))

; Numerals work as literals too: 1 means (succ zero), elaborated identically.
(check (refl Nat (app (app add 1) 1))
       (Eq Nat (app (app add 1) 1) 2))

; Zero is a left identity *by computation*: (add zero two) iota-reduces to
; two in one natRec-zero step, so again refl suffices. (Right identity needs
; induction — a good first exercise: prove it with natRec into Prop.)
(check (refl Nat (app (app add zero) two))
       (Eq Nat (app (app add zero) two) two))
