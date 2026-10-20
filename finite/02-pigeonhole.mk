; A function between finite indices is injective when equal outputs imply equal inputs.
(def FinInjective
  (pi (n : Nat) (pi (m : Nat)
    (pi (f : (FinFunction n (Fin m))) Prop)))
  (lam (n : Nat) (lam (m : Nat) (lam (f : (FinFunction n (Fin m)))
    (pi (i : (Fin n)) (pi (j : (Fin n))
      (pi (same : (Eq Nat
        (finValue m (f i)) (finValue m (f j))))
        (Eq Nat (finValue n i) (finValue n j)))))))))

; A function is surjective when every target has a preimage.
(def FinSurjective
  (pi (n : Nat) (pi (m : Nat)
    (pi (f : (FinFunction n (Fin m))) (Type 0))))
  (lam (n : Nat) (lam (m : Nat) (lam (f : (FinFunction n (Fin m)))
    (pi (j : (Fin m))
      (Sigma (i : (Fin n))
        (Eq Nat (finValue m (f i)) (finValue m j))))))))

; An injective function cannot map an earlier index to the image of the last.
(def finInjectiveAvoidsLastImage
  (pi (n : Nat)
    (pi (f : (FinFunction (succ n) (Fin (succ n))))
      (pi (injective : (FinInjective (succ n) (succ n) f))
        (pi (i : (Fin n))
          (Not (Eq Nat
            (finValue (succ n) (f (finWeaken n i)))
            (finValue (succ n) (f (finLast n)))))))))
  (lam (n : Nat) (lam (f : (FinFunction (succ n) (Fin (succ n))))
    (lam (injective : (FinInjective (succ n) (succ n) f))
      (lam (i : (Fin n))
        (lam (same : (Eq Nat
          (finValue (succ n) (f (finWeaken n i)))
          (finValue (succ n) (f (finLast n)))))
          (finWeakenNotLast n i
            (injective (finWeaken n i) (finLast n) same))))))))

; Restrict an endofunction to all but its last input and delete its last output.
(def finDeleteRestrict
  (pi (n : Nat)
    (pi (f : (FinFunction (succ n) (Fin (succ n))))
      (pi (injective : (FinInjective (succ n) (succ n) f))
        (FinFunction n (Fin n)))))
  (lam (n : Nat) (lam (f : (FinFunction (succ n) (Fin (succ n))))
    (lam (injective : (FinInjective (succ n) (succ n) f))
      (lam (i : (Fin n))
        (finDeleteIndex n (f (finLast n)) (f (finWeaken n i))
          (finInjectiveAvoidsLastImage n f injective i)))))))

; Deleting the selected output preserves injectivity on the remaining inputs.
(def finDeleteRestrictInjective
  (pi (n : Nat)
    (pi (f : (FinFunction (succ n) (Fin (succ n))))
      (pi (injective : (FinInjective (succ n) (succ n) f))
        (FinInjective n n (finDeleteRestrict n f injective)))))
  (lam (n : Nat) (lam (f : (FinFunction (succ n) (Fin (succ n))))
    (lam (injective : (FinInjective (succ n) (succ n) f))
      (lam (i : (Fin n)) (lam (j : (Fin n))
        (lam (same : (Eq Nat
          (finValue n ((finDeleteRestrict n f injective) i))
          (finValue n ((finDeleteRestrict n f injective) j))))
          (finWeakenInjective n i j
            (injective (finWeaken n i) (finWeaken n j)
              (finDeleteIndexInjective n (f (finLast n))
                (f (finWeaken n i)) (f (finWeaken n j))
                (finInjectiveAvoidsLastImage n f injective i)
                (finInjectiveAvoidsLastImage n f injective j)
                same))))))))) )

; Surjectivity after deletion lifts to a preimage of any nondeleted target.
(def finDeleteRestrictPreimage
  (pi (n : Nat)
    (pi (f : (FinFunction (succ n) (Fin (succ n))))
      (pi (injective : (FinInjective (succ n) (succ n) f))
        (pi (restrictedSurjective :
          (FinSurjective n n (finDeleteRestrict n f injective)))
          (pi (j : (Fin (succ n)))
            (pi (different : (Not (Eq Nat
              (finValue (succ n) j)
              (finValue (succ n) (f (finLast n))))))
              (Sigma (i : (Fin (succ n)))
                (Eq Nat (finValue (succ n) (f i))
                  (finValue (succ n) j)))))))))
  (lam (n : Nat) (lam (f : (FinFunction (succ n) (Fin (succ n))))
    (lam (injective : (FinInjective (succ n) (succ n) f))
      (lam (restrictedSurjective :
        (FinSurjective n n (finDeleteRestrict n f injective)))
        (lam (j : (Fin (succ n)))
          (lam (different : (Not (Eq Nat
            (finValue (succ n) j)
            (finValue (succ n) (f (finLast n))))))
            (let (deleted : (Fin n) :=
              (finDeleteIndex n (f (finLast n)) j different))
              (let (preimage :
                (Sigma (i : (Fin n))
                  (Eq Nat
                    (finValue n ((finDeleteRestrict n f injective) i))
                    (finValue n deleted))) :=
                (restrictedSurjective deleted))
                (pair
                  (Sigma (i : (Fin (succ n)))
                    (Eq Nat (finValue (succ n) (f i))
                      (finValue (succ n) j)))
                  (finWeaken n (fst preimage))
                  (finDeleteIndexInjective n (f (finLast n))
                    (f (finWeaken n (fst preimage))) j
                    (finInjectiveAvoidsLastImage n f injective (fst preimage))
                    different (snd preimage))))))))))) )

; On a finite set, an injective self-map is also surjective.
(def finInjectiveSurjective
  (pi (n : Nat)
    (pi (f : (FinFunction n (Fin n)))
      (pi (injective : (FinInjective n n f))
        (pi (j : (Fin n))
          (Sigma (i : (Fin n))
            (Eq Nat (finValue n (f i)) (finValue n j)))))))
  (induction
    (intro (intro (intro (absurd (finZeroEmpty j)))) )
    (intro (intro (intro (intro (intro
      (sumRec
        (lam (_comparison :
          (Sum
            (Eq Nat (finValue (succ n) j)
              (finValue (succ n) (f (finLast n))))
            (Sum
              (Lt (finValue (succ n) j)
                (finValue (succ n) (f (finLast n))))
              (Lt (finValue (succ n) (f (finLast n)))
                (finValue (succ n) j)))))
          (Sigma (i : (Fin (succ n)))
            (Eq Nat (finValue (succ n) (f i))
              (finValue (succ n) j))))
        (lam (same : (Eq Nat (finValue (succ n) j)
          (finValue (succ n) (f (finLast n)))))
          (pair
            (Sigma (i : (Fin (succ n)))
              (Eq Nat (finValue (succ n) (f i))
                (finValue (succ n) j)))
            (finLast n)
            (eqSymm Nat
              (finValue (succ n) j)
              (finValue (succ n) (f (finLast n))) same)))
        (lam (strict :
          (Sum
            (Lt (finValue (succ n) j)
              (finValue (succ n) (f (finLast n))))
            (Lt (finValue (succ n) (f (finLast n)))
              (finValue (succ n) j))))
          (sumRec
            (lam (_order :
              (Sum
                (Lt (finValue (succ n) j)
                  (finValue (succ n) (f (finLast n))))
                (Lt (finValue (succ n) (f (finLast n)))
                  (finValue (succ n) j))))
            (Sigma (i : (Fin (succ n)))
              (Eq Nat (finValue (succ n) (f i))
                (finValue (succ n) j))))
            (lam (below :
              (Lt (finValue (succ n) j)
                (finValue (succ n) (f (finLast n)))))
              (finDeleteRestrictPreimage n f injective
                (ih (finDeleteRestrict n f injective)
                  (finDeleteRestrictInjective n f injective))
                j
                (lam (same : (Eq Nat
                  (finValue (succ n) j)
                  (finValue (succ n) (f (finLast n)))))
                  (finLtNe
                    (finValue (succ n) j)
                    (finValue (succ n) (f (finLast n)))
                    below same))))
            (lam (above :
              (Lt (finValue (succ n) (f (finLast n)))
                (finValue (succ n) j)))
              (finDeleteRestrictPreimage n f injective
                (ih (finDeleteRestrict n f injective)
                  (finDeleteRestrictInjective n f injective))
                j
                (lam (same : (Eq Nat
                  (finValue (succ n) j)
                  (finValue (succ n) (f (finLast n)))))
                  (finLtNe
                    (finValue (succ n) (f (finLast n)))
                    (finValue (succ n) j)
                    above
                    (eqSymm Nat
                      (finValue (succ n) j)
                      (finValue (succ n) (f (finLast n))) same)))))
            strict))
        (finValueTrichotomy (succ n) j (f (finLast n)))))))))))

; There is no injection from one more finite index into a smaller range.
(def finNoInjectionSuccessor
  (pi (n : Nat)
    (pi (f : (FinFunction (succ n) (Fin n)))
      (pi (injective : (FinInjective (succ n) n f)) Empty)))
  (lam (n : Nat) (lam (f : (FinFunction (succ n) (Fin n)))
    (lam (injective : (FinInjective (succ n) n f))
      (let (lifted : (FinFunction (succ n) (Fin (succ n))) :=
        (lam (i : (Fin (succ n))) (finWeaken n (f i))))
        (let (liftedInjective : (FinInjective (succ n) (succ n) lifted) :=
          (lam (i : (Fin (succ n))) (lam (j : (Fin (succ n)))
            (lam (same : (Eq Nat
              (finValue (succ n) (lifted i))
              (finValue (succ n) (lifted j))))
              (injective i j (finWeakenInjective n (f i) (f j) same))))))
          (let (lastPreimage :
            (Sigma (i : (Fin (succ n)))
              (Eq Nat (finValue (succ n) (lifted i))
                (finValue (succ n) (finLast n)))) :=
            (finInjectiveSurjective (succ n) lifted liftedInjective
              (finLast n)))
            (finWeakenNotLast n (f (fst lastPreimage))
              (eqTrans Nat
                (finValue (succ n) (finWeaken n (f (fst lastPreimage))))
                (finValue (succ n) (finLast n)) n
                (snd lastPreimage) (finLastValue n)))))))))
)

; Include a smaller finite range into a larger one when given its size bound.
(def finEmbed
  (pi (a : Nat) (pi (b : Nat)
    (pi (bound : (Le a b)) (FinFunction a (Fin b)))))
  (lam (a : Nat) (lam (b : Nat) (lam (bound : (Le a b))
    (lam (i : (Fin a))
      (finIntro b (finValue a i)
        (leTrans (succ (finValue a i)) a b (finBelow a i) bound)))))))

(def finEmbedValue
  (pi (a : Nat) (pi (b : Nat) (pi (bound : (Le a b))
    (pi (i : (Fin a))
      (Eq Nat (finValue b (finEmbed a b bound i)) (finValue a i))))))
  (lam (a : Nat) (lam (b : Nat) (lam (bound : (Le a b))
    (lam (i : (Fin a)) (refl Nat (finValue a i)))))))

; Equality of embedded values implies equality of the original values.
(def finEmbedInjective
  (pi (a : Nat) (pi (b : Nat) (pi (bound : (Le a b))
    (pi (i : (Fin a)) (pi (j : (Fin a))
      (pi (same : (Eq Nat
        (finValue b (finEmbed a b bound i))
        (finValue b (finEmbed a b bound j))))
        (Eq Nat (finValue a i) (finValue a j))))))))
  (lam (a : Nat) (lam (b : Nat) (lam (bound : (Le a b))
    (lam (i : (Fin a)) (lam (j : (Fin a))
      (lam (same : (Eq Nat
        (finValue b (finEmbed a b bound i))
        (finValue b (finEmbed a b bound j))))
        (eqTrans Nat (finValue a i)
          (finValue b (finEmbed a b bound i)) (finValue a j)
          (eqSymm Nat (finValue b (finEmbed a b bound i))
            (finValue a i) (finEmbedValue a b bound i))
          (eqTrans Nat (finValue b (finEmbed a b bound i))
            (finValue b (finEmbed a b bound j)) (finValue a j)
            same (finEmbedValue a b bound j))))))))))

; No finite range can inject into a strictly smaller one.
(def finNoInjectionLarger
  (pi (n : Nat) (pi (m : Nat) (pi (smaller : (Lt n m))
    (pi (f : (FinFunction m (Fin n)))
      (pi (injective : (FinInjective m n f)) Empty)))))
  (lam (n : Nat) (lam (m : Nat) (lam (smaller : (Lt n m))
    (lam (f : (FinFunction m (Fin n)))
      (lam (injective : (FinInjective m n f))
        (let (restricted : (FinFunction (succ n) (Fin n)) :=
          (lam (i : (Fin (succ n)))
            (f (finEmbed (succ n) m smaller i))))
          (let (restrictedInjective :
            (FinInjective (succ n) n restricted) :=
            (lam (i : (Fin (succ n))) (lam (j : (Fin (succ n)))
              (lam (same : (Eq Nat
                (finValue n (restricted i))
                (finValue n (restricted j))))
                (finEmbedInjective (succ n) m smaller i j
                  (injective
                    (finEmbed (succ n) m smaller i)
                    (finEmbed (succ n) m smaller j) same))))))
            (finNoInjectionSuccessor n restricted restrictedInjective)))))))
))

; An injective map between finite ranges cannot increase their size.
(def finInjectionBound
  (pi (m : Nat) (pi (n : Nat)
    (pi (f : (FinFunction m (Fin n)))
      (pi (injective : (FinInjective m n f)) (Le m n)))))
  (lam (m : Nat) (lam (n : Nat)
    (lam (f : (FinFunction m (Fin n)))
      (lam (injective : (FinInjective m n f))
        (sumRec
          (lam (_case : (Sum (Le m n) (Lt n m))) (Le m n))
          (lam (bound : (Le m n)) bound)
          (lam (tooLarge : (Lt n m))
            (emptyRec (Le m n)
              (finNoInjectionLarger n m tooLarge f injective)))
          (leOrGt m n))))))
)

; A collision is an explicit pair of distinct inputs with equal output values.
(def FinCollision
  (pi (n : Nat) (pi (m : Nat)
    (pi (f : (FinFunction n (Fin m))) (Type 0))))
  (lam (n : Nat) (lam (m : Nat) (lam (f : (FinFunction n (Fin m)))
    (Sigma (i : (Fin n))
      (Sigma (j : (Fin n))
        (Sigma (different : (Not (Eq Nat
          (finValue n i) (finValue n j))))
          (Eq Nat (finValue m (f i)) (finValue m (f j))))))))))

; If a function has no collision, it is injective.
(def finNoCollisionInjective
  (pi (n : Nat) (pi (m : Nat)
    (pi (f : (FinFunction n (Fin m)))
      (pi (noCollision : (pi (collision : (FinCollision n m f)) Empty))
        (FinInjective n m f)))))
  (lam (n : Nat) (lam (m : Nat) (lam (f : (FinFunction n (Fin m)))
    (lam (noCollision : (pi (collision : (FinCollision n m f)) Empty))
      (lam (i : (Fin n)) (lam (j : (Fin n))
        (lam (sameOutput : (Eq Nat
          (finValue m (f i)) (finValue m (f j))))
          (sumRec
            (lam (_decision :
              (Sum
                (Eq Nat (finValue n i) (finValue n j))
                (Not (Eq Nat (finValue n i) (finValue n j)))))
              (Eq Nat (finValue n i) (finValue n j)))
            (lam (sameInput : (Eq Nat (finValue n i) (finValue n j)))
              sameInput)
            (lam (differentInput :
              (Not (Eq Nat (finValue n i) (finValue n j))))
              (emptyRec (Eq Nat (finValue n i) (finValue n j))
                (noCollision
                  (pair (FinCollision n m f) i
                    (pair
                      (Sigma (j : (Fin n))
                        (Sigma (different : (Not (Eq Nat
                          (finValue n i) (finValue n j))))
                          (Eq Nat (finValue m (f i)) (finValue m (f j)))))
                      j
                      (pair
                        (Sigma (different : (Not (Eq Nat
                          (finValue n i) (finValue n j))))
                          (Eq Nat (finValue m (f i)) (finValue m (f j))))
                        differentInput sameOutput))))))
            (eqDec (finValue n i) (finValue n j)))))))))
))

; With more inputs than outputs, one cannot prove that collisions are impossible.
(def finNoCollisionImpossible
  (pi (n : Nat)
    (pi (m : Nat)
      (pi (larger : (Lt n m))
        (pi (f : (FinFunction m (Fin n)))
          (pi (noCollision :
            (pi (collision : (FinCollision m n f)) Empty))
            Empty)))))
  (lam (n : Nat)
    (lam (m : Nat)
      (lam (larger : (Lt n m))
        (lam (f : (FinFunction m (Fin n)))
          (lam (noCollision :
            (pi (collision : (FinCollision m n f)) Empty))
            (finNoInjectionLarger n m larger f
              (finNoCollisionInjective m n f noCollision)))))))
)

; The predicate P holds at every index below n.
(def FinForallNat
  (pi (P : (pi (k : Nat) Prop)) (pi (n : Nat) Prop))
  (lam (P : (pi (k : Nat) Prop)) (lam (n : Nat)
    (pi (i : (Fin n)) (P (finValue n i))))))

; A pointwise decision procedure decides whether a Nat predicate holds below n.
(def finForallNatDec
  (pi (P : (pi (k : Nat) Prop))
    (pi (decide : (pi (k : Nat) (Sum (P k) (Not (P k)))))
      (pi (n : Nat)
        (Sum (FinForallNat P n) (Not (FinForallNat P n))))))
  (intro
    (intro
      (induction
        (inl
          (Sum (FinForallNat P zero) (Not (FinForallNat P zero)))
          (lam (i : (Fin zero))
            (emptyRec (P (finValue zero i)) (finZeroEmpty i))))
        (lam (n : Nat) (lam (ih :
          (Sum (FinForallNat P n) (Not (FinForallNat P n))))
          (sumRec
            (lam (_oldDecision :
              (Sum (FinForallNat P n) (Not (FinForallNat P n))))
              (Sum (FinForallNat P (succ n))
                (Not (FinForallNat P (succ n)))))
            (lam (old : (FinForallNat P n))
              (sumRec
                (lam (_lastDecision : (Sum (P n) (Not (P n))))
                  (Sum (FinForallNat P (succ n))
                    (Not (FinForallNat P (succ n)))))
                (lam (last : (P n))
                  (inl
                    (Sum (FinForallNat P (succ n))
                      (Not (FinForallNat P (succ n))) )
                    (finSuccAll n P old last)))
                (lam (notLast : (Not (P n)))
                  (inr
                    (Sum (FinForallNat P (succ n))
                      (Not (FinForallNat P (succ n))))
                    (lam (all : (FinForallNat P (succ n)))
                      (notLast
                        (transport P n (finValue (succ n) (finLast n))
                          (eqSymm Nat n
                            (finValue (succ n) (finLast n))
                            (finLastValue n))
                          (all (finLast n)))))) )
                (decide n)))
            (lam (notOld : (Not (FinForallNat P n)))
              (inr
                (Sum (FinForallNat P (succ n))
                  (Not (FinForallNat P (succ n))))
                (lam (all : (FinForallNat P (succ n)))
                  (notOld
                    (lam (i : (Fin n))
                      (transport P
                        (finValue (succ n) (finWeaken n i))
                        (finValue n i) (finWeakenValue n i)
                        (all (finWeaken n i))))))) )
            ih))
        ))))
)

; A failed finite universal check returns a finite index witnessing failure.
(def FinForallNatFailure
  (pi (P : (pi (k : Nat) Prop)) (pi (n : Nat) (Type 0)))
  (lam (P : (pi (k : Nat) Prop)) (lam (n : Nat)
    (Sigma (i : (Fin n)) (Not (P (finValue n i)))))))

(def finForallNatSearch
  (pi (P : (pi (k : Nat) Prop))
    (pi (decide : (pi (k : Nat) (Sum (P k) (Not (P k)))))
      (pi (n : Nat)
        (Sum (FinForallNat P n) (FinForallNatFailure P n)))))
  (intro
    (intro
      (induction
        (inl
          (Sum (FinForallNat P zero) (FinForallNatFailure P zero))
          (lam (i : (Fin zero))
            (emptyRec (P (finValue zero i)) (finZeroEmpty i))))
        (lam (n : Nat) (lam (ih :
          (Sum (FinForallNat P n) (FinForallNatFailure P n)))
          (sumRec
            (lam (_oldSearch :
              (Sum (FinForallNat P n) (FinForallNatFailure P n)))
              (Sum (FinForallNat P (succ n))
                (FinForallNatFailure P (succ n))))
            (lam (old : (FinForallNat P n))
              (sumRec
                (lam (_lastDecision : (Sum (P n) (Not (P n))))
                  (Sum (FinForallNat P (succ n))
                    (FinForallNatFailure P (succ n))))
                (lam (last : (P n))
                  (inl
                    (Sum (FinForallNat P (succ n))
                      (FinForallNatFailure P (succ n)))
                    (finSuccAll n P old last)))
                (lam (notLast : (Not (P n)))
                  (inr
                    (Sum (FinForallNat P (succ n))
                      (FinForallNatFailure P (succ n)))
                    (pair (FinForallNatFailure P (succ n))
                      (finLast n)
                      (lam (holds :
                        (P (finValue (succ n) (finLast n))))
                        (notLast
                          (transport P
                            (finValue (succ n) (finLast n)) n
                            (finLastValue n) holds))))) )
                (decide n)))
            (lam (oldFailure : (FinForallNatFailure P n))
              (inr
                (Sum (FinForallNat P (succ n))
                  (FinForallNatFailure P (succ n)))
                (pair (FinForallNatFailure P (succ n))
                  (finWeaken n (fst oldFailure))
                  (lam (holds :
                    (P (finValue (succ n) (finWeaken n (fst oldFailure)))))
                    (app (snd oldFailure)
                      (transport P
                        (finValue (succ n) (finWeaken n (fst oldFailure)))
                        (finValue n (fst oldFailure))
                        (finWeakenValue n (fst oldFailure)) holds))))) )
            ih))
        ))))
)

; Decide whether equality of one Nat pair implies equality of another.
(def finEqImpDec
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat)
    (Sum
      (pi (same : (Eq Nat a b)) (Eq Nat c d))
      (Not (pi (same : (Eq Nat a b)) (Eq Nat c d))))))))
  (lam (a : Nat) (lam (b : Nat) (lam (c : Nat) (lam (d : Nat)
    (sumRec
      (lam (_rightDecision :
        (Sum (Eq Nat c d) (Not (Eq Nat c d))))
        (Sum
          (pi (same : (Eq Nat a b)) (Eq Nat c d))
          (Not (pi (same : (Eq Nat a b)) (Eq Nat c d)))))
      (lam (sameRight : (Eq Nat c d))
        (inl
          (Sum
            (pi (same : (Eq Nat a b)) (Eq Nat c d))
            (Not (pi (same : (Eq Nat a b)) (Eq Nat c d))))
          (lam (sameLeft : (Eq Nat a b)) sameRight)))
      (lam (differentRight : (Not (Eq Nat c d)))
        (sumRec
          (lam (_leftDecision :
            (Sum (Eq Nat a b) (Not (Eq Nat a b))))
            (Sum
              (pi (same : (Eq Nat a b)) (Eq Nat c d))
              (Not (pi (same : (Eq Nat a b)) (Eq Nat c d)))))
          (lam (sameLeft : (Eq Nat a b))
            (inr
              (Sum
                (pi (same : (Eq Nat a b)) (Eq Nat c d))
                (Not (pi (same : (Eq Nat a b)) (Eq Nat c d))))
              (lam (implies :
                (pi (same : (Eq Nat a b)) (Eq Nat c d)))
                (differentRight (implies sameLeft)))))
          (lam (differentLeft : (Not (Eq Nat a b)))
            (inl
              (Sum
                (pi (same : (Eq Nat a b)) (Eq Nat c d))
                (Not (pi (same : (Eq Nat a b)) (Eq Nat c d))))
              (lam (sameLeft : (Eq Nat a b))
                (emptyRec (Eq Nat c d) (differentLeft sameLeft)))))
          (eqDec a b)))
      (eqDec c d)))))
)
)

; At a fixed input i, equal outputs must imply equality with input j.
(def FinNatPairCondition
  (pi (g : (pi (k : Nat) Nat)) (pi (i : Nat) (pi (j : Nat) Prop)))
  (lam (g : (pi (k : Nat) Nat)) (lam (i : Nat) (lam (j : Nat)
    (pi (sameOutput : (Eq Nat (g i) (g j))) (Eq Nat i j))))))

(def finNatPairConditionDec
  (pi (g : (pi (k : Nat) Nat)) (pi (i : Nat) (pi (j : Nat)
    (Sum
      (FinNatPairCondition g i j)
      (Not (FinNatPairCondition g i j))))))
  (lam (g : (pi (k : Nat) Nat)) (lam (i : Nat) (lam (j : Nat)
    (finEqImpDec (g i) (g j) i j)))))


; A collision has equal outputs and unequal input values.
(def FinNatCollision
  (pi (g : (pi (k : Nat) Nat)) (pi (i : Nat) (pi (j : Nat) Prop)))
  (lam (g : (pi (k : Nat) Nat)) (lam (i : Nat) (lam (j : Nat)
    (Sigma (sameOutput : (Eq Nat (g i) (g j)))
      (Not (Eq Nat i j))))))
)


; Refuting the pairwise implication yields a concrete collision.
(def finNatPairFailureCollision
  (pi (g : (pi (k : Nat) Nat)) (pi (i : Nat) (pi (j : Nat)
    (pi (failure : (Not (FinNatPairCondition g i j)))
      (FinNatCollision g i j)))))
  (lam (g : (pi (k : Nat) Nat)) (lam (i : Nat) (lam (j : Nat)
    (lam (failure : (Not (FinNatPairCondition g i j)))
      (sumRec
        (lam (_outputDecision :
          (Sum (Eq Nat (g i) (g j)) (Not (Eq Nat (g i) (g j)))))
          (FinNatCollision g i j))
        (lam (sameOutput : (Eq Nat (g i) (g j)))
          (sumRec
            (lam (_inputDecision : (Sum (Eq Nat i j) (Not (Eq Nat i j))))
              (FinNatCollision g i j))
            (lam (sameInput : (Eq Nat i j))
              (emptyRec (FinNatCollision g i j)
                (failure (lam (_sameOutput : (Eq Nat (g i) (g j)))
                  sameInput))))
            (lam (differentInput : (Not (Eq Nat i j)))
              (pair (FinNatCollision g i j) sameOutput differentInput))
            (eqDec i j)))
        (lam (differentOutput : (Not (Eq Nat (g i) (g j))))
          (emptyRec (FinNatCollision g i j)
            (failure
              (lam (sameOutput : (Eq Nat (g i) (g j)))
                (emptyRec (Eq Nat i j)
                  (differentOutput sameOutput))))))
        (eqDec (g i) (g j)))))))
)

; For one input, either every equal output forces equality with it,
; or a finite input index gives an explicit collision.
(def FinNatRowSearchResult
  (pi (g : (pi (k : Nat) Nat)) (pi (m : Nat) (pi (i : Nat) (Type 0))))
  (lam (g : (pi (k : Nat) Nat)) (lam (m : Nat) (lam (i : Nat)
    (Sum
      (FinForallNat (lam (j : Nat) (FinNatPairCondition g i j)) m)
      (Sigma (j : (Fin m))
        (FinNatCollision g i (finValue m j)))))))
)

(def finNatRowSearch
  (pi (g : (pi (k : Nat) Nat)) (pi (m : Nat) (pi (i : Nat)
    (FinNatRowSearchResult g m i))))
  (lam (g : (pi (k : Nat) Nat)) (lam (m : Nat) (lam (i : Nat)
    (sumRec
      (lam (_search :
        (Sum
          (FinForallNat (lam (j : Nat) (FinNatPairCondition g i j)) m)
          (FinForallNatFailure (lam (j : Nat) (FinNatPairCondition g i j)) m)))
        (FinNatRowSearchResult g m i))
      (lam (all :
        (FinForallNat (lam (j : Nat) (FinNatPairCondition g i j)) m))
        (inl (FinNatRowSearchResult g m i) all))
      (lam (failed :
        (FinForallNatFailure (lam (j : Nat) (FinNatPairCondition g i j)) m))
        (inr (FinNatRowSearchResult g m i)
          (pair
            (Sigma (j : (Fin m))
              (FinNatCollision g i (finValue m j)))
            (fst failed)
            (finNatPairFailureCollision g i (finValue m (fst failed))
              (snd failed)))))
      (finForallNatSearch
        (lam (j : Nat) (FinNatPairCondition g i j))
        (lam (j : Nat) (finNatPairConditionDec g i j)) m)))))
)

; Every pair in the finite range satisfies the injectivity implication.
(def FinNatRowProperty
  (pi (g : (pi (k : Nat) Nat)) (pi (m : Nat) (pi (i : Nat) Prop)))
  (lam (g : (pi (k : Nat) Nat)) (lam (m : Nat) (lam (i : Nat)
    (FinForallNat (lam (j : Nat) (FinNatPairCondition g i j)) m))))
)

(def finNatRowPropertyDec
  (pi (g : (pi (k : Nat) Nat)) (pi (m : Nat) (pi (i : Nat)
    (Sum (FinNatRowProperty g m i) (Not (FinNatRowProperty g m i))))))
  (lam (g : (pi (k : Nat) Nat)) (lam (m : Nat) (lam (i : Nat)
    (finForallNatDec
      (lam (j : Nat) (FinNatPairCondition g i j))
      (lam (j : Nat) (finNatPairConditionDec g i j)) m))))
)

(def FinNatAllRows
  (pi (g : (pi (k : Nat) Nat)) (pi (m : Nat) Prop))
  (lam (g : (pi (k : Nat) Nat)) (lam (m : Nat)
    (FinForallNat (lam (i : Nat) (FinNatRowProperty g m i)) m)))
)

(def FinNatCollisionInRange
  (pi (g : (pi (k : Nat) Nat)) (pi (m : Nat) (Type 0)))
  (lam (g : (pi (k : Nat) Nat)) (lam (m : Nat)
    (Sigma (i : (Fin m))
      (Sigma (j : (Fin m))
        (FinNatCollision g (finValue m i) (finValue m j))))))
)

(def FinNatAllRowsSearchResult
  (pi (g : (pi (k : Nat) Nat)) (pi (m : Nat) (Type 0)))
  (lam (g : (pi (k : Nat) Nat)) (lam (m : Nat)
    (Sum (FinNatAllRows g m) (FinNatCollisionInRange g m))))
)

; Search all finite input pairs, returning either injectivity or a collision.
(def finNatAllRowsSearch
  (pi (g : (pi (k : Nat) Nat)) (pi (m : Nat)
    (FinNatAllRowsSearchResult g m)))
  (lam (g : (pi (k : Nat) Nat)) (lam (m : Nat)
    (sumRec
      (lam (_search :
        (Sum (FinNatAllRows g m)
          (FinForallNatFailure (lam (i : Nat) (FinNatRowProperty g m i)) m)))
        (FinNatAllRowsSearchResult g m))
      (lam (all : (FinNatAllRows g m))
        (inl (FinNatAllRowsSearchResult g m) all))
      (lam (failedRow :
        (FinForallNatFailure (lam (i : Nat) (FinNatRowProperty g m i)) m))
        (sumRec
          (lam (_rowSearch :
            (FinNatRowSearchResult g m (finValue m (fst failedRow))))
            (FinNatAllRowsSearchResult g m))
          (lam (allPairs :
            (FinForallNat (lam (j : Nat)
              (FinNatPairCondition g (finValue m (fst failedRow)) j)) m))
            (emptyRec (FinNatAllRowsSearchResult g m)
              ((snd failedRow) allPairs)))
          (lam (rowCollision :
            (Sigma (j : (Fin m))
              (FinNatCollision g (finValue m (fst failedRow))
                (finValue m j))))
            (inr (FinNatAllRowsSearchResult g m)
              (pair
                (FinNatCollisionInRange g m)
                (fst failedRow)
                rowCollision)))
          (finNatRowSearch g m (finValue m (fst failedRow)))))
      (finForallNatSearch
        (lam (i : Nat) (FinNatRowProperty g m i))
        (lam (i : Nat) (finNatRowPropertyDec g m i)) m))))
)

; A predicate on natural-number vertex labels.
(def NatPredicate
  (Type 0)
  (pi (i : Nat) Prop))

; A constructive decision procedure for a predicate at every label.
(def NatPredicateDecision
  (pi (P : NatPredicate) Prop)
  (lam (P : NatPredicate)
    (pi (i : Nat) (Sum (P i) (Not (P i)))))
)

; Combine two constructive predicate decisions into a decision for conjunction.
(def natPredicateAndDecision
  (pi (P : NatPredicate) (pi (Q : NatPredicate)
    (pi (pDecision : (NatPredicateDecision P))
      (pi (qDecision : (NatPredicateDecision Q))
        (NatPredicateDecision (lam (i : Nat) (And (P i) (Q i))))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate)
    (lam (pDecision : (NatPredicateDecision P))
      (lam (qDecision : (NatPredicateDecision Q))
        (lam (i : Nat)
          (sumRec
            (lam (_pChoice : (Sum (P i) (Not (P i))))
              (Sum (And (P i) (Q i)) (Not (And (P i) (Q i)))))
            (lam (yesP : (P i))
              (sumRec
                (lam (_qChoice : (Sum (Q i) (Not (Q i))))
                  (Sum (And (P i) (Q i)) (Not (And (P i) (Q i)))))
                (lam (yesQ : (Q i))
                  (inl (Sum (And (P i) (Q i)) (Not (And (P i) (Q i))))
                    (pair (And (P i) (Q i)) yesP yesQ)))
                (lam (noQ : (Not (Q i)))
                  (inr (Sum (And (P i) (Q i)) (Not (And (P i) (Q i))))
                    (lam (both : (And (P i) (Q i))) (noQ (snd both)))))
                (qDecision i)))
            (lam (noP : (Not (P i)))
              (inr (Sum (And (P i) (Q i)) (Not (And (P i) (Q i))))
                (lam (both : (And (P i) (Q i))) (noP (fst both)))))
            (pDecision i)))))))
)

; The three exclusive cases for a finite three-class partition.
(def NatPredicatePartition3First
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (i : Nat) Prop))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (i : Nat)
      (And (P i) (And (Not (Q i)) (Not (R i))))))))
)
(def NatPredicatePartition3Second
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (i : Nat) Prop))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (i : Nat)
      (And (Q i) (And (Not (P i)) (Not (R i))))))))
)
(def NatPredicatePartition3Third
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (i : Nat) Prop))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (i : Nat)
      (And (R i) (And (Not (P i)) (Not (Q i))))))))
)

; Evidence that exactly one of three decidable classes contains each label.
(def NatPredicatePartition3
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate) Prop)))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (pi (i : Nat)
      (Sum
        (NatPredicatePartition3First P Q R i)
        (Sum
          (NatPredicatePartition3Second P Q R i)
          (NatPredicatePartition3Third P Q R i)))))))
)

; Project membership and non-membership for the first class.
(def natPredicatePartition3PDecision
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (NatPredicateDecision P)))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R))
      (lam (i : Nat)
        (sumRec
          (lam (_choice : (Sum
            (NatPredicatePartition3First P Q R i)
            (Sum
              (NatPredicatePartition3Second P Q R i)
              (NatPredicatePartition3Third P Q R i))))
            (Sum (P i) (Not (P i))))
          (lam (first : (NatPredicatePartition3First P Q R i))
            (inl (Sum (P i) (Not (P i))) (fst first)))
          (lam (rest : (Sum
            (NatPredicatePartition3Second P Q R i)
            (NatPredicatePartition3Third P Q R i)))
            (sumRec
              (lam (_rest : (Sum
                (NatPredicatePartition3Second P Q R i)
                (NatPredicatePartition3Third P Q R i)))
                (Sum (P i) (Not (P i))))
              (lam (second : (NatPredicatePartition3Second P Q R i))
                (inr (Sum (P i) (Not (P i))) (fst (snd second))))
              (lam (third : (NatPredicatePartition3Third P Q R i))
                (inr (Sum (P i) (Not (P i))) (fst (snd third))))
              rest))
          (partition i)))))))
)

(def natPredicatePartition3QDecision
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (NatPredicateDecision Q)))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R))
      (lam (i : Nat)
        (sumRec
          (lam (_choice : (Sum
            (NatPredicatePartition3First P Q R i)
            (Sum
              (NatPredicatePartition3Second P Q R i)
              (NatPredicatePartition3Third P Q R i))))
            (Sum (Q i) (Not (Q i))))
          (lam (first : (NatPredicatePartition3First P Q R i))
            (inr (Sum (Q i) (Not (Q i))) (fst (snd first))))
          (lam (rest : (Sum
            (NatPredicatePartition3Second P Q R i)
            (NatPredicatePartition3Third P Q R i)))
            (sumRec
              (lam (_rest : (Sum
                (NatPredicatePartition3Second P Q R i)
                (NatPredicatePartition3Third P Q R i)))
                (Sum (Q i) (Not (Q i))))
              (lam (second : (NatPredicatePartition3Second P Q R i))
                (inl (Sum (Q i) (Not (Q i))) (fst second)))
              (lam (third : (NatPredicatePartition3Third P Q R i))
                (inr (Sum (Q i) (Not (Q i))) (snd (snd third))))
              rest))
          (partition i)))))))
)

(def natPredicatePartition3RDecision
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (NatPredicateDecision R)))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R))
      (lam (i : Nat)
        (sumRec
          (lam (_choice : (Sum
            (NatPredicatePartition3First P Q R i)
            (Sum
              (NatPredicatePartition3Second P Q R i)
              (NatPredicatePartition3Third P Q R i))))
            (Sum (R i) (Not (R i))))
          (lam (first : (NatPredicatePartition3First P Q R i))
            (inr (Sum (R i) (Not (R i))) (snd (snd first))))
          (lam (rest : (Sum
            (NatPredicatePartition3Second P Q R i)
            (NatPredicatePartition3Third P Q R i)))
            (sumRec
              (lam (_rest : (Sum
                (NatPredicatePartition3Second P Q R i)
                (NatPredicatePartition3Third P Q R i)))
                (Sum (R i) (Not (R i))))
              (lam (second : (NatPredicatePartition3Second P Q R i))
                (inr (Sum (R i) (Not (R i))) (snd (snd second))))
              (lam (third : (NatPredicatePartition3Third P Q R i))
                (inl (Sum (R i) (Not (R i))) (fst third)))
              rest))
          (partition i)))))))
)

; Three natural-number counters, one for each class in a partition.
(def NatCountTriple
  (Type 0)
  (Sigma (first : Nat) (Sigma (second : Nat) Nat)))
(def natCountTriple
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat) NatCountTriple)))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (pair NatCountTriple first
      (pair (Sigma (secondValue : Nat) Nat) second third)))))
)
(def natCountTripleFirst
  (pi (counts : NatCountTriple) Nat)
  (lam (counts : NatCountTriple) (fst counts)))
(def natCountTripleSecond
  (pi (counts : NatCountTriple) Nat)
  (lam (counts : NatCountTriple) (fst (snd counts))))
(def natCountTripleThird
  (pi (counts : NatCountTriple) Nat)
  (lam (counts : NatCountTriple) (snd (snd counts))))
(def natCountTripleTotal
  (pi (counts : NatCountTriple) Nat)
  (lam (counts : NatCountTriple)
    (add
      (natCountTripleFirst counts)
      (add (natCountTripleSecond counts) (natCountTripleThird counts))))
)

; Incrementing any one class count increments the combined total.
(def natCountTripleIncrementFirst
  (pi (p : Nat) (pi (q : Nat) (pi (r : Nat)
    (Eq Nat
      (natCountTripleTotal (natCountTriple (succ p) q r))
      (succ (natCountTripleTotal (natCountTriple p q r)))))))
  (lam (p : Nat) (lam (q : Nat) (lam (r : Nat)
    (addSuccLeft p (add q r)))) )
)
(def natCountTripleIncrementSecond
  (pi (p : Nat) (pi (q : Nat) (pi (r : Nat)
    (Eq Nat
      (natCountTripleTotal (natCountTriple p (succ q) r))
      (succ (natCountTripleTotal (natCountTriple p q r)))))))
  (lam (p : Nat) (lam (q : Nat) (lam (r : Nat)
    (eqTrans Nat
      (add p (add (succ q) r))
      (add p (succ (add q r)))
      (succ (add p (add q r)))
      (addCongRight
        (add (succ q) r) (succ (add q r)) p (addSuccLeft q r))
      (addSuccRight p (add q r))))) )
)
(def natCountTripleIncrementThird
  (pi (p : Nat) (pi (q : Nat) (pi (r : Nat)
    (Eq Nat
      (natCountTripleTotal (natCountTriple p q (succ r)))
      (succ (natCountTripleTotal (natCountTriple p q r)))))))
  (lam (p : Nat) (lam (q : Nat) (lam (r : Nat)
    (eqTrans Nat
      (add p (add q (succ r)))
      (add p (succ (add q r)))
      (succ (add p (add q r)))
      (addCongRight
        (add q (succ r)) (succ (add q r)) p (addSuccRight q r))
      (addSuccRight p (add q r))))) )
)

; Update the three counters from one explicit classification choice.
(def natPredicatePartition3CountStep
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (k : Nat) (pi (counts : NatCountTriple)
      (pi (choice : (Sum
        (NatPredicatePartition3First P Q R k)
        (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k))))
        NatCountTriple))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (k : Nat) (lam (counts : NatCountTriple) (lam (choice : (Sum
      (NatPredicatePartition3First P Q R k)
      (Sum
        (NatPredicatePartition3Second P Q R k)
        (NatPredicatePartition3Third P Q R k))))
      (sumRec
        (lam (_choice : (Sum
          (NatPredicatePartition3First P Q R k)
          (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k)))) NatCountTriple)
        (lam (_first : (NatPredicatePartition3First P Q R k))
          (natCountTriple
            (succ (natCountTripleFirst counts))
            (natCountTripleSecond counts)
            (natCountTripleThird counts)))
        (lam (rest : (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k)))
          (sumRec
            (lam (_rest : (Sum
              (NatPredicatePartition3Second P Q R k)
              (NatPredicatePartition3Third P Q R k))) NatCountTriple)
            (lam (_second : (NatPredicatePartition3Second P Q R k))
              (natCountTriple
                (natCountTripleFirst counts)
                (succ (natCountTripleSecond counts))
                (natCountTripleThird counts)))
            (lam (_third : (NatPredicatePartition3Third P Q R k))
              (natCountTriple
                (natCountTripleFirst counts)
                (natCountTripleSecond counts)
                (succ (natCountTripleThird counts))))
            rest))
        choice)))))))
)

; Every classification choice increments exactly one of the three counters.
(def natPredicatePartition3CountStepTotal
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (k : Nat) (pi (counts : NatCountTriple)
      (pi (choice : (Sum
        (NatPredicatePartition3First P Q R k)
        (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k))))
        (Eq Nat
          (natCountTripleTotal
            (natPredicatePartition3CountStep P Q R k counts choice))
          (succ (natCountTripleTotal counts)))))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (k : Nat) (lam (counts : NatCountTriple) (lam (choice : (Sum
      (NatPredicatePartition3First P Q R k)
      (Sum
        (NatPredicatePartition3Second P Q R k)
        (NatPredicatePartition3Third P Q R k))))
      (sumRec
        (lam (_choice : (Sum
          (NatPredicatePartition3First P Q R k)
          (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k))))
          (Eq Nat
            (natCountTripleTotal
              (natPredicatePartition3CountStep P Q R k counts _choice))
            (succ (natCountTripleTotal counts))))
        (lam (_first : (NatPredicatePartition3First P Q R k))
          (natCountTripleIncrementFirst
            (natCountTripleFirst counts)
            (natCountTripleSecond counts)
            (natCountTripleThird counts)))
        (lam (rest : (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k)))
          (sumRec
            (lam (_rest : (Sum
              (NatPredicatePartition3Second P Q R k)
              (NatPredicatePartition3Third P Q R k)))
              (Eq Nat
                (natCountTripleTotal
                  (natPredicatePartition3CountStep P Q R k counts
                    (inr (Sum
                      (NatPredicatePartition3First P Q R k)
                      (Sum
                        (NatPredicatePartition3Second P Q R k)
                        (NatPredicatePartition3Third P Q R k))) _rest)))
                (succ (natCountTripleTotal counts))))
            (lam (_second : (NatPredicatePartition3Second P Q R k))
              (natCountTripleIncrementSecond
                (natCountTripleFirst counts)
                (natCountTripleSecond counts)
                (natCountTripleThird counts)))
            (lam (_third : (NatPredicatePartition3Third P Q R k))
              (natCountTripleIncrementThird
                (natCountTripleFirst counts)
                (natCountTripleSecond counts)
                (natCountTripleThird counts)))
            rest))
        choice)))))))
)

; A certificate that the three counts sum to the prefix length.
(def NatPredicatePartition3CountCertificate
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (pi (n : Nat) (Type 0))))) )
  (intro (intro (intro (intro (intro
      (Sigma (counts : NatCountTriple)
        (Eq Nat (natCountTripleTotal counts) n)))))))
)

(def natPredicatePartition3CountCertificateZero
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (NatPredicatePartition3CountCertificate P Q R partition zero)))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R))
      (pair (NatPredicatePartition3CountCertificate P Q R partition zero)
        (natCountTriple zero zero zero)
        (refl Nat zero)))))
) )

(def natPredicatePartition3CountCertificateStep
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (pi (k : Nat)
        (pi (previous :
          (NatPredicatePartition3CountCertificate P Q R partition k))
          (NatPredicatePartition3CountCertificate P Q R partition (succ k))))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R))
      (lam (k : Nat) (lam (previous :
        (NatPredicatePartition3CountCertificate P Q R partition k))
        (let (counts : NatCountTriple := (fst previous))
          (let (choice : (Sum
            (NatPredicatePartition3First P Q R k)
            (Sum
              (NatPredicatePartition3Second P Q R k)
              (NatPredicatePartition3Third P Q R k))) := (partition k))
            (let (next : NatCountTriple :=
              (natPredicatePartition3CountStep P Q R k counts choice))
              (pair
                (NatPredicatePartition3CountCertificate P Q R partition (succ k))
                next
                (eqTrans Nat
                  (natCountTripleTotal next)
                  (succ (natCountTripleTotal counts))
                  (succ k)
                  (natPredicatePartition3CountStepTotal P Q R k counts choice)
                  (succCong (natCountTripleTotal counts) k (snd previous)))))))))))))
)

(def natPredicatePartition3CountCertificate
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (pi (n : Nat)
        (NatPredicatePartition3CountCertificate P Q R partition n))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R)) (lam (n : Nat)
      (natRec
        (lam (m : Nat)
          (NatPredicatePartition3CountCertificate P Q R partition m))
        (natPredicatePartition3CountCertificateZero P Q R partition)
        (lam (k : Nat) (lam (previous :
          (NatPredicatePartition3CountCertificate P Q R partition k))
          (natPredicatePartition3CountCertificateStep P Q R partition k previous)))
        n)))))
) )

; The three class counts for a finite prefix.
(def natPredicatePartition3Counts
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (pi (n : Nat) NatCountTriple)))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R)) (lam (n : Nat)
      (fst (natPredicatePartition3CountCertificate P Q R partition n)))))))
)

; The three class counts add up to the entire prefix length.
(def natPredicatePartition3CountsTotal
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (pi (n : Nat)
        (Eq Nat
          (natCountTripleTotal
            (natPredicatePartition3Counts P Q R partition n))
          n))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R)) (lam (n : Nat)
      (snd (natPredicatePartition3CountCertificate P Q R partition n)))))))
)

; Decide whether a label satisfies the complementary predicate.
(def natPredicateComplementDecisionCase
  (pi (P : NatPredicate) (pi (i : Nat)
    (pi (choice : (Sum (P i) (Not (P i))))
      (Sum (Not (P i)) (Not (Not (P i)))))))
  (lam (P : NatPredicate) (lam (i : Nat) (lam (choice :
    (Sum (P i) (Not (P i))))
    (sumRec
      (lam (_case : (Sum (P i) (Not (P i))))
        (Sum (Not (P i)) (Not (Not (P i)))))
      (lam (yes : (P i))
        (inr (Sum (Not (P i)) (Not (Not (P i))))
          (lam (no : (Not (P i))) (no yes))))
      (lam (no : (Not (P i)))
        (inl (Sum (Not (P i)) (Not (Not (P i)))) no))
      choice))))
)

; Lift pointwise decisions to the complementary predicate.
(def natPredicateComplementDecision
  (pi (P : NatPredicate) (pi (decision : (NatPredicateDecision P))
    (NatPredicateDecision (lam (i : Nat) (Not (P i))))))
  (lam (P : NatPredicate) (lam (decision : (NatPredicateDecision P))
    (lam (i : Nat)
      (natPredicateComplementDecisionCase P i (decision i)))))
)

; Count one more label from its previous count and explicit decision.
(def natPredicatePrefixCountStep
  (pi (P : NatPredicate) (pi (decision : (NatPredicateDecision P))
    (pi (n : Nat) (pi (previous : Nat)
      (pi (choice : (Sum (P n) (Not (P n)))) Nat)))))
  (lam (P : NatPredicate) (lam (decision : (NatPredicateDecision P))
    (lam (n : Nat) (lam (previous : Nat) (lam (choice :
      (Sum (P n) (Not (P n))))
      (sumRec
        (lam (_case : (Sum (P n) (Not (P n)))) Nat)
        (lam (_yes : (P n)) (succ previous))
        (lam (_no : (Not (P n))) previous)
        choice))))))
)

; Extract first-class membership from one supplied three-way choice.
(def natPredicatePartition3PChoiceDecision
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (k : Nat)
      (pi (choice : (Sum
        (NatPredicatePartition3First P Q R k)
        (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k))))
        (Sum (P k) (Not (P k))))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (k : Nat) (lam (choice : (Sum
      (NatPredicatePartition3First P Q R k)
      (Sum
        (NatPredicatePartition3Second P Q R k)
        (NatPredicatePartition3Third P Q R k))))
      (sumRec
        (lam (_choice : (Sum
          (NatPredicatePartition3First P Q R k)
          (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k))))
          (Sum (P k) (Not (P k))))
        (lam (first : (NatPredicatePartition3First P Q R k))
          (inl (Sum (P k) (Not (P k))) (fst first)))
        (lam (rest : (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k)))
          (sumRec
            (lam (_rest : (Sum
              (NatPredicatePartition3Second P Q R k)
              (NatPredicatePartition3Third P Q R k)))
              (Sum (P k) (Not (P k))))
            (lam (second : (NatPredicatePartition3Second P Q R k))
              (inr (Sum (P k) (Not (P k))) (fst (snd second))))
            (lam (third : (NatPredicatePartition3Third P Q R k))
              (inr (Sum (P k) (Not (P k))) (fst (snd third))))
            rest))
        choice))))))
)

(def natPredicatePartition3QChoiceDecision
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (k : Nat)
      (pi (choice : (Sum
        (NatPredicatePartition3First P Q R k)
        (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k))))
        (Sum (Q k) (Not (Q k))))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (k : Nat) (lam (choice : (Sum
      (NatPredicatePartition3First P Q R k)
      (Sum
        (NatPredicatePartition3Second P Q R k)
        (NatPredicatePartition3Third P Q R k))))
      (sumRec
        (lam (_choice : (Sum
          (NatPredicatePartition3First P Q R k)
          (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k))))
          (Sum (Q k) (Not (Q k))))
        (lam (first : (NatPredicatePartition3First P Q R k))
          (inr (Sum (Q k) (Not (Q k))) (fst (snd first))))
        (lam (rest : (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k)))
          (sumRec
            (lam (_rest : (Sum
              (NatPredicatePartition3Second P Q R k)
              (NatPredicatePartition3Third P Q R k)))
              (Sum (Q k) (Not (Q k))))
            (lam (second : (NatPredicatePartition3Second P Q R k))
              (inl (Sum (Q k) (Not (Q k))) (fst second)))
            (lam (third : (NatPredicatePartition3Third P Q R k))
              (inr (Sum (Q k) (Not (Q k))) (snd (snd third))))
            rest))
        choice))))))
)

(def natPredicatePartition3RChoiceDecision
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (k : Nat)
      (pi (choice : (Sum
        (NatPredicatePartition3First P Q R k)
        (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k))))
        (Sum (R k) (Not (R k))))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (k : Nat) (lam (choice : (Sum
      (NatPredicatePartition3First P Q R k)
      (Sum
        (NatPredicatePartition3Second P Q R k)
        (NatPredicatePartition3Third P Q R k))))
      (sumRec
        (lam (_choice : (Sum
          (NatPredicatePartition3First P Q R k)
          (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k))))
          (Sum (R k) (Not (R k))))
        (lam (first : (NatPredicatePartition3First P Q R k))
          (inr (Sum (R k) (Not (R k))) (snd (snd first))))
        (lam (rest : (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k)))
          (sumRec
            (lam (_rest : (Sum
              (NatPredicatePartition3Second P Q R k)
              (NatPredicatePartition3Third P Q R k)))
              (Sum (R k) (Not (R k))))
            (lam (second : (NatPredicatePartition3Second P Q R k))
              (inr (Sum (R k) (Not (R k))) (snd (snd second))))
            (lam (third : (NatPredicatePartition3Third P Q R k))
              (inl (Sum (R k) (Not (R k))) (fst third)))
            rest))
        choice))))))
)

; The same explicit choice drives the first-class triple and predicate counters.
(def natPredicatePartition3FirstStepMatchesPrefix
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (pi (k : Nat) (pi (counts : NatCountTriple)
        (pi (choice : (Sum
          (NatPredicatePartition3First P Q R k)
          (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k))))
          (Eq Nat
            (natCountTripleFirst
              (natPredicatePartition3CountStep P Q R k counts choice))
            (natPredicatePrefixCountStep P
              (natPredicatePartition3PDecision P Q R partition) k
              (natCountTripleFirst counts)
              (natPredicatePartition3PChoiceDecision P Q R k choice))))))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R))
      (lam (k : Nat) (lam (counts : NatCountTriple) (lam (choice : (Sum
        (NatPredicatePartition3First P Q R k)
        (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k))))
        (sumRec
          (lam (selected : (Sum
            (NatPredicatePartition3First P Q R k)
            (Sum
              (NatPredicatePartition3Second P Q R k)
              (NatPredicatePartition3Third P Q R k))))
            (Eq Nat
              (natCountTripleFirst
                (natPredicatePartition3CountStep P Q R k counts selected))
              (natPredicatePrefixCountStep P
                (natPredicatePartition3PDecision P Q R partition) k
                (natCountTripleFirst counts)
                (natPredicatePartition3PChoiceDecision P Q R k selected))))
          (lam (_first : (NatPredicatePartition3First P Q R k))
            (refl Nat (succ (natCountTripleFirst counts))))
          (lam (rest : (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k)))
            (sumRec
              (lam (selectedRest : (Sum
                (NatPredicatePartition3Second P Q R k)
                (NatPredicatePartition3Third P Q R k)))
                (Eq Nat
                  (natCountTripleFirst
                    (natPredicatePartition3CountStep P Q R k counts
                      (inr (Sum
                        (NatPredicatePartition3First P Q R k)
                        (Sum
                          (NatPredicatePartition3Second P Q R k)
                          (NatPredicatePartition3Third P Q R k))) selectedRest)))
                  (natPredicatePrefixCountStep P
                    (natPredicatePartition3PDecision P Q R partition) k
                    (natCountTripleFirst counts)
                    (natPredicatePartition3PChoiceDecision P Q R k
                      (inr (Sum
                        (NatPredicatePartition3First P Q R k)
                        (Sum
                          (NatPredicatePartition3Second P Q R k)
                          (NatPredicatePartition3Third P Q R k))) selectedRest)))))
              (lam (_second : (NatPredicatePartition3Second P Q R k))
                (refl Nat (natCountTripleFirst counts)))
              (lam (_third : (NatPredicatePartition3Third P Q R k))
                (refl Nat (natCountTripleFirst counts)))
              rest))
          choice))))))))
)

; The shared choice also aligns the second-class counter updates.
(def natPredicatePartition3SecondStepMatchesPrefix
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (pi (k : Nat) (pi (counts : NatCountTriple)
        (pi (choice : (Sum
          (NatPredicatePartition3First P Q R k)
          (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k))))
          (Eq Nat
            (natCountTripleSecond
              (natPredicatePartition3CountStep P Q R k counts choice))
            (natPredicatePrefixCountStep Q
              (natPredicatePartition3QDecision P Q R partition) k
              (natCountTripleSecond counts)
              (natPredicatePartition3QChoiceDecision P Q R k choice))))))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R))
      (lam (k : Nat) (lam (counts : NatCountTriple) (lam (choice : (Sum
        (NatPredicatePartition3First P Q R k)
        (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k))))
        (sumRec
          (lam (selected : (Sum
            (NatPredicatePartition3First P Q R k)
            (Sum
              (NatPredicatePartition3Second P Q R k)
              (NatPredicatePartition3Third P Q R k))))
            (Eq Nat
              (natCountTripleSecond
                (natPredicatePartition3CountStep P Q R k counts selected))
              (natPredicatePrefixCountStep Q
                (natPredicatePartition3QDecision P Q R partition) k
                (natCountTripleSecond counts)
                (natPredicatePartition3QChoiceDecision P Q R k selected))))
          (lam (_first : (NatPredicatePartition3First P Q R k))
            (refl Nat (natCountTripleSecond counts)))
          (lam (rest : (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k)))
            (sumRec
              (lam (selectedRest : (Sum
                (NatPredicatePartition3Second P Q R k)
                (NatPredicatePartition3Third P Q R k)))
                (Eq Nat
                  (natCountTripleSecond
                    (natPredicatePartition3CountStep P Q R k counts
                      (inr (Sum
                        (NatPredicatePartition3First P Q R k)
                        (Sum
                          (NatPredicatePartition3Second P Q R k)
                          (NatPredicatePartition3Third P Q R k))) selectedRest)))
                  (natPredicatePrefixCountStep Q
                    (natPredicatePartition3QDecision P Q R partition) k
                    (natCountTripleSecond counts)
                    (natPredicatePartition3QChoiceDecision P Q R k
                      (inr (Sum
                        (NatPredicatePartition3First P Q R k)
                        (Sum
                          (NatPredicatePartition3Second P Q R k)
                          (NatPredicatePartition3Third P Q R k))) selectedRest)))))
              (lam (_second : (NatPredicatePartition3Second P Q R k))
                (refl Nat (succ (natCountTripleSecond counts))))
              (lam (_third : (NatPredicatePartition3Third P Q R k))
                (refl Nat (natCountTripleSecond counts)))
              rest))
          choice))))))))
)

; The shared choice also aligns the third-class counter updates.
(def natPredicatePartition3ThirdStepMatchesPrefix
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R))
      (pi (k : Nat) (pi (counts : NatCountTriple)
        (pi (choice : (Sum
          (NatPredicatePartition3First P Q R k)
          (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k))))
          (Eq Nat
            (natCountTripleThird
              (natPredicatePartition3CountStep P Q R k counts choice))
            (natPredicatePrefixCountStep R
              (natPredicatePartition3RDecision P Q R partition) k
              (natCountTripleThird counts)
              (natPredicatePartition3RChoiceDecision P Q R k choice))))))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R))
      (lam (k : Nat) (lam (counts : NatCountTriple) (lam (choice : (Sum
        (NatPredicatePartition3First P Q R k)
        (Sum
          (NatPredicatePartition3Second P Q R k)
          (NatPredicatePartition3Third P Q R k))))
        (sumRec
          (lam (selected : (Sum
            (NatPredicatePartition3First P Q R k)
            (Sum
              (NatPredicatePartition3Second P Q R k)
              (NatPredicatePartition3Third P Q R k))))
            (Eq Nat
              (natCountTripleThird
                (natPredicatePartition3CountStep P Q R k counts selected))
              (natPredicatePrefixCountStep R
                (natPredicatePartition3RDecision P Q R partition) k
                (natCountTripleThird counts)
                (natPredicatePartition3RChoiceDecision P Q R k selected))))
          (lam (_first : (NatPredicatePartition3First P Q R k))
            (refl Nat (natCountTripleThird counts)))
          (lam (rest : (Sum
            (NatPredicatePartition3Second P Q R k)
            (NatPredicatePartition3Third P Q R k)))
            (sumRec
              (lam (selectedRest : (Sum
                (NatPredicatePartition3Second P Q R k)
                (NatPredicatePartition3Third P Q R k)))
                (Eq Nat
                  (natCountTripleThird
                    (natPredicatePartition3CountStep P Q R k counts
                      (inr (Sum
                        (NatPredicatePartition3First P Q R k)
                        (Sum
                          (NatPredicatePartition3Second P Q R k)
                          (NatPredicatePartition3Third P Q R k))) selectedRest)))
                  (natPredicatePrefixCountStep R
                    (natPredicatePartition3RDecision P Q R partition) k
                    (natCountTripleThird counts)
                    (natPredicatePartition3RChoiceDecision P Q R k
                      (inr (Sum
                        (NatPredicatePartition3First P Q R k)
                        (Sum
                          (NatPredicatePartition3Second P Q R k)
                          (NatPredicatePartition3Third P Q R k))) selectedRest)))))
              (lam (_second : (NatPredicatePartition3Second P Q R k))
                (refl Nat (natCountTripleThird counts)))
              (lam (_third : (NatPredicatePartition3Third P Q R k))
                (refl Nat (succ (natCountTripleThird counts))))
              rest))
          choice))))))))
)

; Count the labels below n satisfying a decidable predicate.
(def natPredicatePrefixCount
  (pi (P : NatPredicate) (pi (decision : (NatPredicateDecision P))
    (pi (n : Nat) Nat)))
  (lam (P : NatPredicate) (lam (decision : (NatPredicateDecision P))
    (lam (n : Nat)
      (natRec
        (lam (_ : Nat) Nat)
        zero
        (lam (k : Nat) (lam (previous : Nat)
          (natPredicatePrefixCountStep P decision k previous
            (decision k))))
        n))))
)

; The first stored partition count equals the ordinary prefix counter.
(def natPredicatePartition3FirstCountMatchesPrefix
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R)) (pi (n : Nat)
      (Eq Nat
        (natCountTripleFirst (natPredicatePartition3Counts P Q R partition n))
        (natPredicatePrefixCount P
          (natPredicatePartition3PDecision P Q R partition) n)))))))
  (intro (intro (intro (intro
      (induction
        (refl Nat zero)
        (lam (k : Nat) (lam (ih : (Eq Nat
          (natCountTripleFirst
            (natPredicatePartition3Counts P Q R partition k))
          (natPredicatePrefixCount P
            (natPredicatePartition3PDecision P Q R partition) k)))
          (let (counts : NatCountTriple :=
            (natPredicatePartition3Counts P Q R partition k))
            (eqTrans Nat
              (natCountTripleFirst
                (natPredicatePartition3Counts P Q R partition (succ k)))
              (natPredicatePrefixCountStep P
                (natPredicatePartition3PDecision P Q R partition) k
                (natCountTripleFirst counts)
                (natPredicatePartition3PChoiceDecision P Q R k
                  (partition k)))
              (natPredicatePrefixCount P
                (natPredicatePartition3PDecision P Q R partition) (succ k))
              (natPredicatePartition3FirstStepMatchesPrefix P Q R partition
                k counts (partition k))
              (eqTrans Nat
                (natPredicatePrefixCountStep P
                  (natPredicatePartition3PDecision P Q R partition) k
                  (natCountTripleFirst counts)
                  (natPredicatePartition3PChoiceDecision P Q R k
                    (partition k)))
                (natPredicatePrefixCountStep P
                  (natPredicatePartition3PDecision P Q R partition) k
                  (natPredicatePrefixCount P
                    (natPredicatePartition3PDecision P Q R partition) k)
                  (natPredicatePartition3PDecision P Q R partition k))
                (natPredicatePrefixCount P
                  (natPredicatePartition3PDecision P Q R partition) (succ k))
                (congr Nat Nat
                  (lam (previous : Nat)
                    (natPredicatePrefixCountStep P
                      (natPredicatePartition3PDecision P Q R partition) k
                      previous
                      (natPredicatePartition3PDecision P Q R partition k)))
                  (natCountTripleFirst counts)
                  (natPredicatePrefixCount P
                    (natPredicatePartition3PDecision P Q R partition) k)
                  ih)
                (refl Nat
                  (natPredicatePrefixCount P
                    (natPredicatePartition3PDecision P Q R partition) (succ k))))))))))))
)
)

; The second stored partition count equals the ordinary prefix counter.
(def natPredicatePartition3SecondCountMatchesPrefix
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R)) (pi (n : Nat)
      (Eq Nat
        (natCountTripleSecond (natPredicatePartition3Counts P Q R partition n))
        (natPredicatePrefixCount Q
          (natPredicatePartition3QDecision P Q R partition) n)))))))
  (intro (intro (intro (intro
      (induction
        (refl Nat zero)
        (lam (k : Nat) (lam (ih : (Eq Nat
          (natCountTripleSecond
            (natPredicatePartition3Counts P Q R partition k))
          (natPredicatePrefixCount Q
            (natPredicatePartition3QDecision P Q R partition) k)))
          (let (counts : NatCountTriple :=
            (natPredicatePartition3Counts P Q R partition k))
            (eqTrans Nat
              (natCountTripleSecond
                (natPredicatePartition3Counts P Q R partition (succ k)))
              (natPredicatePrefixCountStep Q
                (natPredicatePartition3QDecision P Q R partition) k
                (natCountTripleSecond counts)
                (natPredicatePartition3QChoiceDecision P Q R k
                  (partition k)))
              (natPredicatePrefixCount Q
                (natPredicatePartition3QDecision P Q R partition) (succ k))
              (natPredicatePartition3SecondStepMatchesPrefix P Q R partition
                k counts (partition k))
              (eqTrans Nat
                (natPredicatePrefixCountStep Q
                  (natPredicatePartition3QDecision P Q R partition) k
                  (natCountTripleSecond counts)
                  (natPredicatePartition3QChoiceDecision P Q R k
                    (partition k)))
                (natPredicatePrefixCountStep Q
                  (natPredicatePartition3QDecision P Q R partition) k
                  (natPredicatePrefixCount Q
                    (natPredicatePartition3QDecision P Q R partition) k)
                  (natPredicatePartition3QDecision P Q R partition k))
                (natPredicatePrefixCount Q
                  (natPredicatePartition3QDecision P Q R partition) (succ k))
                (congr Nat Nat
                  (lam (previous : Nat)
                    (natPredicatePrefixCountStep Q
                      (natPredicatePartition3QDecision P Q R partition) k
                      previous
                      (natPredicatePartition3QDecision P Q R partition k)))
                  (natCountTripleSecond counts)
                  (natPredicatePrefixCount Q
                    (natPredicatePartition3QDecision P Q R partition) k)
                  ih)
                (refl Nat
                  (natPredicatePrefixCount Q
                    (natPredicatePartition3QDecision P Q R partition) (succ k))))))))))))
)
)

; The third stored partition count equals the ordinary prefix counter.
(def natPredicatePartition3ThirdCountMatchesPrefix
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R)) (pi (n : Nat)
      (Eq Nat
        (natCountTripleThird (natPredicatePartition3Counts P Q R partition n))
        (natPredicatePrefixCount R
          (natPredicatePartition3RDecision P Q R partition) n)))))))
  (intro (intro (intro (intro
      (induction
        (refl Nat zero)
        (lam (k : Nat) (lam (ih : (Eq Nat
          (natCountTripleThird
            (natPredicatePartition3Counts P Q R partition k))
          (natPredicatePrefixCount R
            (natPredicatePartition3RDecision P Q R partition) k)))
          (let (counts : NatCountTriple :=
            (natPredicatePartition3Counts P Q R partition k))
            (eqTrans Nat
              (natCountTripleThird
                (natPredicatePartition3Counts P Q R partition (succ k)))
              (natPredicatePrefixCountStep R
                (natPredicatePartition3RDecision P Q R partition) k
                (natCountTripleThird counts)
                (natPredicatePartition3RChoiceDecision P Q R k
                  (partition k)))
              (natPredicatePrefixCount R
                (natPredicatePartition3RDecision P Q R partition) (succ k))
              (natPredicatePartition3ThirdStepMatchesPrefix P Q R partition
                k counts (partition k))
              (eqTrans Nat
                (natPredicatePrefixCountStep R
                  (natPredicatePartition3RDecision P Q R partition) k
                  (natCountTripleThird counts)
                  (natPredicatePartition3RChoiceDecision P Q R k
                    (partition k)))
                (natPredicatePrefixCountStep R
                  (natPredicatePartition3RDecision P Q R partition) k
                  (natPredicatePrefixCount R
                    (natPredicatePartition3RDecision P Q R partition) k)
                  (natPredicatePartition3RDecision P Q R partition k))
                (natPredicatePrefixCount R
                  (natPredicatePartition3RDecision P Q R partition) (succ k))
                (congr Nat Nat
                  (lam (previous : Nat)
                    (natPredicatePrefixCountStep R
                      (natPredicatePartition3RDecision P Q R partition) k
                      previous
                      (natPredicatePartition3RDecision P Q R partition k)))
                  (natCountTripleThird counts)
                  (natPredicatePrefixCount R
                    (natPredicatePartition3RDecision P Q R partition) k)
                  ih)
                (refl Nat
                  (natPredicatePrefixCount R
                    (natPredicatePartition3RDecision P Q R partition) (succ k))))))))))))
)
)

; The three ordinary predicate counters cover every label in the prefix.
(def natPredicatePartition3PrefixCountsTotal
  (pi (P : NatPredicate) (pi (Q : NatPredicate) (pi (R : NatPredicate)
    (pi (partition : (NatPredicatePartition3 P Q R)) (pi (n : Nat)
      (Eq Nat
        (add
          (natPredicatePrefixCount P
            (natPredicatePartition3PDecision P Q R partition) n)
          (add
            (natPredicatePrefixCount Q
              (natPredicatePartition3QDecision P Q R partition) n)
            (natPredicatePrefixCount R
              (natPredicatePartition3RDecision P Q R partition) n)))
        n))))))
  (lam (P : NatPredicate) (lam (Q : NatPredicate) (lam (R : NatPredicate)
    (lam (partition : (NatPredicatePartition3 P Q R)) (lam (n : Nat)
    (eqTrans Nat
        (add
          (natPredicatePrefixCount P
            (natPredicatePartition3PDecision P Q R partition) n)
          (add
            (natPredicatePrefixCount Q
              (natPredicatePartition3QDecision P Q R partition) n)
            (natPredicatePrefixCount R
              (natPredicatePartition3RDecision P Q R partition) n)))
        (natCountTripleTotal (natPredicatePartition3Counts P Q R partition n))
        n
        (eqSymm Nat
          (natCountTripleTotal (natPredicatePartition3Counts P Q R partition n))
          (add
            (natPredicatePrefixCount P
              (natPredicatePartition3PDecision P Q R partition) n)
            (add
              (natPredicatePrefixCount Q
                (natPredicatePartition3QDecision P Q R partition) n)
              (natPredicatePrefixCount R
                (natPredicatePartition3RDecision P Q R partition) n)))
          (eqTrans Nat
            (natCountTripleTotal (natPredicatePartition3Counts P Q R partition n))
            (add
              (natPredicatePrefixCount P
                (natPredicatePartition3PDecision P Q R partition) n)
              (add (natCountTripleSecond (natPredicatePartition3Counts P Q R partition n))
                (natCountTripleThird (natPredicatePartition3Counts P Q R partition n))))
            (add
              (natPredicatePrefixCount P
                (natPredicatePartition3PDecision P Q R partition) n)
              (add
                (natPredicatePrefixCount Q
                  (natPredicatePartition3QDecision P Q R partition) n)
                (natPredicatePrefixCount R
                  (natPredicatePartition3RDecision P Q R partition) n)))
            (congr Nat Nat
              (lam (firstCount : Nat)
                (add firstCount
                  (add (natCountTripleSecond (natPredicatePartition3Counts P Q R partition n))
                    (natCountTripleThird (natPredicatePartition3Counts P Q R partition n)))))
              (natCountTripleFirst (natPredicatePartition3Counts P Q R partition n))
              (natPredicatePrefixCount P
                (natPredicatePartition3PDecision P Q R partition) n)
              (natPredicatePartition3FirstCountMatchesPrefix
                P Q R partition n))
            (eqTrans Nat
              (add
                (natPredicatePrefixCount P
                  (natPredicatePartition3PDecision P Q R partition) n)
                (add (natCountTripleSecond (natPredicatePartition3Counts P Q R partition n))
                  (natCountTripleThird (natPredicatePartition3Counts P Q R partition n))))
              (add
                (natPredicatePrefixCount P
                  (natPredicatePartition3PDecision P Q R partition) n)
                (add
                  (natPredicatePrefixCount Q
                    (natPredicatePartition3QDecision P Q R partition) n)
                  (natCountTripleThird (natPredicatePartition3Counts P Q R partition n))))
              (add
                (natPredicatePrefixCount P
                  (natPredicatePartition3PDecision P Q R partition) n)
                (add
                  (natPredicatePrefixCount Q
                    (natPredicatePartition3QDecision P Q R partition) n)
                  (natPredicatePrefixCount R
                    (natPredicatePartition3RDecision P Q R partition) n)))
              (congr Nat Nat
                (lam (secondCount : Nat)
                  (add
                    (natPredicatePrefixCount P
                      (natPredicatePartition3PDecision P Q R partition) n)
                    (add secondCount (natCountTripleThird (natPredicatePartition3Counts P Q R partition n)))))
                (natCountTripleSecond (natPredicatePartition3Counts P Q R partition n))
                (natPredicatePrefixCount Q
                  (natPredicatePartition3QDecision P Q R partition) n)
                (natPredicatePartition3SecondCountMatchesPrefix
                  P Q R partition n))
              (congr Nat Nat
                (lam (thirdCount : Nat)
                  (add
                    (natPredicatePrefixCount P
                      (natPredicatePartition3PDecision P Q R partition) n)
                    (add
                      (natPredicatePrefixCount Q
                        (natPredicatePartition3QDecision P Q R partition) n)
                      thirdCount)))
                (natCountTripleThird (natPredicatePartition3Counts P Q R partition n))
                (natPredicatePrefixCount R
                  (natPredicatePartition3RDecision P Q R partition) n)
                (natPredicatePartition3ThirdCountMatchesPrefix
                  P Q R partition n)))))
        (natPredicatePartition3CountsTotal P Q R partition n)))))))
)

; Rearrange a sum of three witnessed bounds without changing its value.
(def natAddTripleRearrange
  (pi (p : Nat) (pi (x : Nat) (pi (q : Nat) (pi (y : Nat)
    (pi (r : Nat) (pi (z : Nat)
      (Eq Nat
        (add (add p x) (add (add q y) (add r z)))
        (add (add p (add q r)) (add x (add y z))))))))))
  (intro (intro (intro (intro (intro (intro (ring)))))))
)

; Componentwise upper bounds add to an upper bound on a three-part total.
(def natAddTripleLeOfComponents
  (pi (p : Nat) (pi (q : Nat) (pi (r : Nat)
    (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
      (pi (hp : (Le p a)) (pi (hq : (Le q b)) (pi (hr : (Le r c))
        (Le (add p (add q r)) (add a (add b c))))))))))))
  (lam (p : Nat) (lam (q : Nat) (lam (r : Nat)
    (lam (a : Nat) (lam (b : Nat) (lam (c : Nat)
      (lam (hp : (Le p a)) (lam (hq : (Le q b)) (lam (hr : (Le r c))
        (pair (Le (add p (add q r)) (add a (add b c)))
          (add (fst hp) (add (fst hq) (fst hr)))
          (eqTrans Nat
              (add (add p (add q r))
                (add (fst hp) (add (fst hq) (fst hr))))
              (add (add p (fst hp))
                (add (add q (fst hq)) (add r (fst hr))))
              (add a (add b c))
              (eqSymm Nat
                (add (add p (fst hp))
                  (add (add q (fst hq)) (add r (fst hr))))
                (add (add p (add q r))
                  (add (fst hp) (add (fst hq) (fst hr))))
                (natAddTripleRearrange p (fst hp) q (fst hq) r (fst hr)))
              (eqTrans Nat
                (add (add p (fst hp))
                  (add (add q (fst hq)) (add r (fst hr))))
                (add a (add (add q (fst hq)) (add r (fst hr))))
                (add a (add b c))
                (congr Nat Nat
                  (lam (pValue : Nat)
                    (add pValue
                      (add (add q (fst hq)) (add r (fst hr)))))
                  (add p (fst hp)) a (snd hp))
                (eqTrans Nat
                  (add a (add (add q (fst hq)) (add r (fst hr))))
                  (add a (add b (add r (fst hr))))
                  (add a (add b c))
                  (congr Nat Nat
                    (lam (qValue : Nat)
                      (add a (add qValue (add r (fst hr)))))
                    (add q (fst hq)) b (snd hq))
                  (congr Nat Nat
                    (lam (rValue : Nat) (add a (add b rValue)))
                    (add r (fst hr)) c (snd hr))))))))))))))
)
)

; If the total is above three equal bounds, one component is above its bound.
(def natTriplePigeonhole
  (pi (p : Nat) (pi (q : Nat) (pi (r : Nat) (pi (k : Nat)
    (pi (above : (Lt (add k (add k k)) (add p (add q r))))
      (Sum (Lt k p) (Sum (Lt k q) (Lt k r))))))))
  (lam (p : Nat) (lam (q : Nat) (lam (r : Nat) (lam (k : Nat)
    (lam (above : (Lt (add k (add k k)) (add p (add q r))))
      (sumRec
        (lam (_p : (Sum (Le p k) (Lt k p)))
          (Sum (Lt k p) (Sum (Lt k q) (Lt k r))))
        (lam (pBound : (Le p k))
          (sumRec
            (lam (_q : (Sum (Le q k) (Lt k q)))
              (Sum (Lt k p) (Sum (Lt k q) (Lt k r))))
            (lam (qBound : (Le q k))
              (sumRec
                (lam (_r : (Sum (Le r k) (Lt k r)))
                  (Sum (Lt k p) (Sum (Lt k q) (Lt k r))))
                (lam (rBound : (Le r k))
                  (emptyRec
                    (Sum (Lt k p) (Sum (Lt k q) (Lt k r)))
                    (leLtFalse
                      (add p (add q r)) (add k (add k k))
                      (natAddTripleLeOfComponents p q r k k k
                        pBound qBound rBound)
                      above)))
                (lam (rLarge : (Lt k r))
                  (inr (Sum (Lt k p) (Sum (Lt k q) (Lt k r)))
                    (inr (Sum (Lt k q) (Lt k r)) rLarge)))
                (leOrGt r k)))
            (lam (qLarge : (Lt k q))
              (inr (Sum (Lt k p) (Sum (Lt k q) (Lt k r)))
                (inl (Sum (Lt k q) (Lt k r)) qLarge)))
            (leOrGt q k)))
        (lam (pLarge : (Lt k p))
          (inl (Sum (Lt k p) (Sum (Lt k q) (Lt k r))) pLarge))
        (leOrGt p k))))))))

; Rearrange two witnessed natural-number bounds.
(def natAddPairRearrange
  (pi (p : Nat) (pi (x : Nat) (pi (q : Nat) (pi (y : Nat)
    (Eq Nat
      (add (add p q) (add x y))
      (add (add p x) (add q y)))))))
  (intro (intro (intro (intro (ring)))))
)

; Componentwise bounds add to a bound on a two-part total.
(def natAddPairLeOfComponents
  (pi (p : Nat) (pi (q : Nat) (pi (a : Nat) (pi (b : Nat)
    (pi (hp : (Le p a)) (pi (hq : (Le q b))
      (Le (add p q) (add a b))))))))
  (lam (p : Nat) (lam (q : Nat) (lam (a : Nat) (lam (b : Nat)
    (lam (hp : (Le p a)) (lam (hq : (Le q b))
      (pair (Le (add p q) (add a b)) (add (fst hp) (fst hq))
        (eqTrans Nat
          (add (add p q) (add (fst hp) (fst hq)))
          (add (add p (fst hp)) (add q (fst hq)))
          (add a b)
          (natAddPairRearrange p (fst hp) q (fst hq))
          (eqTrans Nat
            (add (add p (fst hp)) (add q (fst hq)))
            (add a (add q (fst hq)))
            (add a b)
            (congr Nat Nat
              (lam (x : Nat) (add x (add q (fst hq))))
              (add p (fst hp)) a (snd hp))
            (congr Nat Nat (lam (y : Nat) (add a y))
              (add q (fst hq)) b (snd hq))))))))))
)
)

; If two classes total more than twice a bound, one class exceeds it.
(def natPairPigeonhole
  (pi (p : Nat) (pi (q : Nat) (pi (k : Nat)
    (pi (above : (Lt (add k k) (add p q)))
      (Sum (Lt k p) (Lt k q))))))
  (lam (p : Nat) (lam (q : Nat) (lam (k : Nat)
    (lam (above : (Lt (add k k) (add p q)))
      (sumRec
        (lam (_p : (Sum (Le p k) (Lt k p)))
          (Sum (Lt k p) (Lt k q)))
        (lam (pBound : (Le p k))
          (sumRec
            (lam (_q : (Sum (Le q k) (Lt k q)))
              (Sum (Lt k p) (Lt k q)))
            (lam (qBound : (Le q k))
              (emptyRec (Sum (Lt k p) (Lt k q))
                (leLtFalse (add p q) (add k k)
                  (natAddPairLeOfComponents p q k k pBound qBound)
                  above)))
            (lam (qLarge : (Lt k q))
              (inr (Sum (Lt k p) (Lt k q)) qLarge))
            (leOrGt q k)))
        (lam (pLarge : (Lt k p))
          (inl (Sum (Lt k p) (Lt k q)) pLarge))
        (leOrGt p k))))))
)

; If two class sizes exceed a combined bound, one exceeds its own bound.
(def natPairPigeonholeAsymmetric
  (pi (p : Nat) (pi (q : Nat) (pi (a : Nat) (pi (b : Nat)
    (pi (above : (Lt (add a b) (add p q)))
      (Sum (Lt a p) (Lt b q)))))))
  (lam (p : Nat) (lam (q : Nat) (lam (a : Nat) (lam (b : Nat)
    (lam (above : (Lt (add a b) (add p q)))
      (sumRec
        (lam (_p : (Sum (Le p a) (Lt a p)))
          (Sum (Lt a p) (Lt b q)))
        (lam (pBound : (Le p a))
          (sumRec
            (lam (_q : (Sum (Le q b) (Lt b q)))
              (Sum (Lt a p) (Lt b q)))
            (lam (qBound : (Le q b))
              (emptyRec (Sum (Lt a p) (Lt b q))
                (leLtFalse (add p q) (add a b)
                  (natAddPairLeOfComponents p q a b pBound qBound)
                  above)))
            (lam (qLarge : (Lt b q))
              (inr (Sum (Lt a p) (Lt b q)) qLarge))
            (leOrGt q b)))
        (lam (pLarge : (Lt a p))
          (inl (Sum (Lt a p) (Lt b q)) pLarge))
        (leOrGt p a))))))))

; Transport a strict upper endpoint across a proved equality.
(def ltTransportRight
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (same : (Eq Nat b c)) (pi (below : (Lt a b)) (Lt a c))))))
  (lam (a : Nat) (lam (b : Nat) (lam (c : Nat)
    (lam (same : (Eq Nat b c)) (lam (below : (Lt a b))
      (pair (Lt a c) (fst below)
        (eqTrans Nat (add (succ a) (fst below)) b c
          (snd below) same))))))
)
)

; Count labels below n failing the same predicate.
(def natPredicatePrefixComplementCount
  (pi (P : NatPredicate) (pi (decision : (NatPredicateDecision P))
    (pi (n : Nat) Nat)))
  (lam (P : NatPredicate) (lam (decision : (NatPredicateDecision P))
    (natPredicatePrefixCount
      (lam (i : Nat) (Not (P i)))
      (natPredicateComplementDecision P decision))))
)

; The two complementary predicate counts add up to the prefix length.
(def natPredicatePrefixCountsPartition
  (pi (P : NatPredicate) (pi (decision : (NatPredicateDecision P))
    (pi (n : Nat)
      (Eq Nat
        (add
          (natPredicatePrefixCount P decision n)
          (natPredicatePrefixComplementCount P decision n))
        n))))
  (lam (P : NatPredicate) (lam (decision : (NatPredicateDecision P))
    (lam (n : Nat)
      (natRec
        (lam (m : Nat)
          (Eq Nat
            (add
              (natPredicatePrefixCount P decision m)
              (natPredicatePrefixComplementCount P decision m))
            m))
        (refl Nat zero)
        (lam (k : Nat) (lam (ih : (Eq Nat
          (add
            (natPredicatePrefixCount P decision k)
            (natPredicatePrefixComplementCount P decision k))
          k))
          (sumRec
            (lam (choice : (Sum (P k) (Not (P k))))
              (Eq Nat
                (add
                  (natPredicatePrefixCountStep P decision k
                    (natPredicatePrefixCount P decision k) choice)
                  (natPredicatePrefixCountStep
                    (lam (i : Nat) (Not (P i)))
                    (natPredicateComplementDecision P decision) k
                    (natPredicatePrefixComplementCount P decision k)
                    (natPredicateComplementDecisionCase P k choice)))
                (succ k)))
            (lam (yes : (P k))
              (eqTrans Nat
                  (add
                    (succ (natPredicatePrefixCount P decision k))
                    (natPredicatePrefixComplementCount P decision k))
                  (succ
                    (add
                      (natPredicatePrefixCount P decision k)
                      (natPredicatePrefixComplementCount P decision k)))
                  (succ k)
                  (addSuccLeft
                    (natPredicatePrefixCount P decision k)
                    (natPredicatePrefixComplementCount P decision k))
                  (succCong
                    (add
                      (natPredicatePrefixCount P decision k)
                      (natPredicatePrefixComplementCount P decision k))
                    k ih)))
            (lam (no : (Not (P k)))
              (succCong
                (add
                  (natPredicatePrefixCount P decision k)
                  (natPredicatePrefixComplementCount P decision k))
                k ih))
            (decision k))))
        n))))
)
