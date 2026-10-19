; Common proposition notation elaborates to the existing trusted core.

; Prop.True is Empty -> Empty; Prop.False is Empty.
(check (lam (e : Empty) e) Prop.True)
(check (lam (f : Prop.False) (emptyRec Nat f)) (Prop.Forall (f : Prop.False) Nat))

; Forall and Exists elaborate to dependent Pi and Sigma.
(check (lam (n : Nat) (refl Nat n))
  (Prop.Forall (n : Nat) (Eq Nat n n)))
(check (pair (Prop.Exists (n : Nat) (Eq Nat n n)) 2 (refl Nat 2))
  (Prop.Exists (n : Nat) (Eq Nat n n)))

; And and Or elaborate to Sigma and Sum. The And codomain is shifted beneath
; its anonymous binder, including when it refers to surrounding variables.
(check (lam (P : Prop) (lam (hp : P)
  (pair (Prop.And P P) hp hp)))
  (Prop.Forall (P : Prop) (Prop.Forall (hp : P) (Prop.And P P))))
(check (inl (Prop.Or Prop.True Prop.False) (lam (e : Empty) e)) (Prop.Or Prop.True Prop.False))
(check (lam (e : Empty) e) (Prop.Not Empty))

; Implication and equivalence use binder-shifted Pi types and a Sigma pair.
(check (lam (P : Prop) (pair (Prop.Iff P P)
  (lam (hp : P) hp) (lam (hp : P) hp)))
  (Prop.Forall (P : Prop) (Prop.Iff P P)))
