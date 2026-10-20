; Equality and arithmetic foundations for the fundamental theorem of arithmetic.
; Every theorem below has an explicit proof body. There are no axioms.
; The files in arithmetic/ are concatenated in numeric order before checking.

; Equality elimination gives symmetry, transitivity, congruence, and transport.
(def eqSymm
  (pi (A : (Type 0)) (pi (x : A) (pi (y : A)
    (pi (e : (Eq A x y)) (Eq A y x)))))
  (lam (A : (Type 0)) (lam (x : A) (lam (y : A)
    (lam (e : (Eq A x y))
      (eqRec A x
        (lam (z : A) (lam (q : (Eq A x z)) (Eq A z x)))
        (refl A x) y e))))))

(def eqTrans
  (pi (A : (Type 0)) (pi (x : A) (pi (y : A) (pi (z : A)
    (pi (xy : (Eq A x y)) (pi (yz : (Eq A y z)) (Eq A x z)))))))
  (lam (A : (Type 0)) (lam (x : A) (lam (y : A) (lam (z : A)
    (lam (xy : (Eq A x y)) (lam (yz : (Eq A y z))
      (eqRec A y
        (lam (w : A) (lam (q : (Eq A y w)) (Eq A x w)))
        xy z yz))))))))

(def congr
  (pi (A : (Type 0)) (pi (B : (Type 0))
    (pi (f : (pi (x : A) B)) (pi (x : A) (pi (y : A)
      (pi (e : (Eq A x y)) (Eq B (f x) (f y))))))))
  (lam (A : (Type 0)) (lam (B : (Type 0))
    (lam (f : (pi (x : A) B)) (lam (x : A) (lam (y : A)
      (lam (e : (Eq A x y))
        (eqRec A x
          (lam (z : A) (lam (q : (Eq A x z)) (Eq B (f x) (f z))))
          (refl B (f x)) y e))))))))

; Congruence when the function's input is itself a proposition.
(def propCongr
  (pi (P : Prop) (pi (Q : Prop)
    (pi (f : (pi (x : P) Q)) (pi (x : P) (pi (y : P)
      (pi (e : (Eq P x y)) (Eq Q (f x) (f y))))))))
  (lam (P : Prop) (lam (Q : Prop)
    (lam (f : (pi (x : P) Q)) (lam (x : P) (lam (y : P)
      (lam (e : (Eq P x y))
        (eqRec P x
          (lam (z : P) (lam (_ : (Eq P x z)) (Eq Q (f x) (f z))))
          (refl Q (f x)) y e))))))))

(def propEqSymm
  (pi (P : Prop) (pi (x : P) (pi (y : P)
    (pi (e : (Eq P x y)) (Eq P y x)))))
  (lam (P : Prop) (lam (x : P) (lam (y : P)
    (lam (e : (Eq P x y))
      (eqRec P x
        (lam (z : P) (lam (_ : (Eq P x z)) (Eq P z x)))
        (refl P x) y e))))))

(def propEqTrans
  (pi (P : Prop) (pi (x : P) (pi (y : P) (pi (z : P)
    (pi (xy : (Eq P x y)) (pi (yz : (Eq P y z)) (Eq P x z)))))))
  (lam (P : Prop) (lam (x : P) (lam (y : P) (lam (z : P)
    (lam (xy : (Eq P x y)) (lam (yz : (Eq P y z))
      (eqRec P y
        (lam (target : P) (lam (_ : (Eq P y target)) (Eq P x target)))
        xy z yz))))))))

(def transport
  (pi (P : (pi (n : Nat) Prop)) (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat a b)) (pi (h : (P a)) (P b))))))
  (lam (P : (pi (n : Nat) Prop)) (lam (a : Nat) (lam (b : Nat)
    (lam (e : (Eq Nat a b)) (lam (h : (P a))
      (eqRec Nat a (lam (n : Nat) (lam (q : (Eq Nat a n)) (P n)))
        h b e)))))))

; Equality codes distinguish zero/successor mismatches and recurse on successors.
; A proposition with a closed proof, and the usual logical connectives.
; Transport for families carrying computational witnesses in Type 0.
(def transportData
  (pi (P : (pi (n : Nat) (Type 0))) (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat a b)) (pi (h : (P a)) (P b))))))
  (lam (P : (pi (n : Nat) (Type 0))) (lam (a : Nat) (lam (b : Nat)
    (lam (e : (Eq Nat a b)) (lam (h : (P a))
      (eqRec Nat a (lam (n : Nat) (lam (q : (Eq Nat a n)) (P n)))
        h b e)))))))

; Equality transports values in any dependent family over any type.
(def eqTransportData
  (pi (A : (Type 0))
    (pi (P : (pi (x : A) (Type 0)))
      (pi (x : A) (pi (y : A)
        (pi (e : (Eq A x y)) (pi (value : (P x)) (P y)))))))
  (lam (A : (Type 0))
    (lam (P : (pi (x : A) (Type 0)))
      (lam (x : A) (lam (y : A)
        (lam (e : (Eq A x y)) (lam (value : (P x))
          (eqRec A x
            (lam (target : A) (lam (_ : (Eq A x target)) (P target)))
            value y e))))))))

; A dependent function preserves equality after transporting its result.
(def eqDependentCongruence
  (pi (A : (Type 0))
    (pi (P : (pi (x : A) (Type 0)))
      (pi (f : (pi (x : A) (P x)))
        (pi (x : A) (pi (y : A) (pi (e : (Eq A x y))
          (Eq (P y)
            (eqTransportData A P x y e (f x))
            (f y))))))))
  (lam (A : (Type 0))
    (lam (P : (pi (x : A) (Type 0)))
      (lam (f : (pi (x : A) (P x)))
        (lam (x : A) (lam (y : A) (lam (e : (Eq A x y))
          (eqRec A x
            (lam (target : A) (lam (path : (Eq A x target))
              (Eq (P target)
                (eqTransportData A P x target path (f x))
                (f target))))
            (refl (P x) (f x)) y e))))))))

; A proposition with a closed proof, and the usual logical connectives.
(def True Prop (Eq Nat zero zero))
(def true True (refl Nat zero))
(def And (pi (P : Prop) (pi (Q : Prop) Prop))
  (lam (P : Prop) (lam (Q : Prop) (Sigma (h : P) Q))))
(def Or (pi (P : Prop) (pi (Q : Prop) Prop))
  (lam (P : Prop) (lam (Q : Prop) (Sum P Q))))
(def Not (pi (P : Prop) Prop)
  (lam (P : Prop) (pi (h : P) Empty)))

; Addition recurses on its second input, matching examples/nat.mk.
(def add (pi (a : Nat) (pi (b : Nat) Nat))
  (lam (a : Nat) (lam (b : Nat)
    (natRec (lam (_ : Nat) Nat) a
      (lam (p : Nat) (lam (r : Nat) (succ r))) b))))
(def mul (pi (a : Nat) (pi (b : Nat) Nat))
  (lam (a : Nat) (lam (b : Nat)
    (natRec (lam (_ : Nat) Nat) zero
      (lam (p : Nat) (lam (r : Nat) (add r a))) b))))
(def pred (pi (n : Nat) Nat)
  (lam (n : Nat)
    (natRec (lam (_ : Nat) Nat) zero
      (lam (p : Nat) (lam (r : Nat) p)) n)))
(def succCong
  (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat a b)) (Eq Nat (succ a) (succ b)))))
  (lam (a : Nat) (lam (b : Nat) (lam (e : (Eq Nat a b))
    (congr Nat Nat (lam (n : Nat) (succ n)) a b e)))))
(def succInjective
  (pi (a : Nat) (pi (b : Nat)
    (pi (e : (Eq Nat (succ a) (succ b))) (Eq Nat a b))))
  (lam (a : Nat) (lam (b : Nat)
    (lam (e : (Eq Nat (succ a) (succ b)))
      (congr Nat Nat pred (succ a) (succ b) e)))))

(def NatEqualityCode
  (pi (left : Nat) (pi (right : Nat) (Type 0)))
  (lam (left : Nat)
    (natRec
      (lam (_ : Nat) (pi (right : Nat) (Type 0)))
      (lam (right : Nat)
        (natRec (lam (_ : Nat) (Type 0)) Unit
          (lam (_ : Nat) (lam (_ : (Type 0)) (Sigma (_ : Unit) Empty))) right))
      (lam (previous : Nat)
        (lam (smaller : (pi (right : Nat) (Type 0)))
          (lam (right : Nat)
            (natRec (lam (_ : Nat) (Type 0)) (Sigma (_ : Unit) Empty)
              (lam (index : Nat) (lam (_ : (Type 0)) (smaller index)))
              right))))
      left)))

(def unitEqualsStar
  (pi (value : Unit) (Eq Unit value star))
  (lam (value : Unit)
    (unitRec (lam (_ : Unit) (Eq Unit _ star))
      (refl Unit star) value)))

(def unitValuesEqual
  (pi (left : Unit) (pi (right : Unit) (Eq Unit left right)))
  (lam (left : Unit) (lam (right : Unit)
    (eqTrans Unit left star right
      (unitEqualsStar left)
      (eqSymm Unit right star (unitEqualsStar right))))))

; Each equality-code type has at most one inhabitant.
(def natEqualityCodeUnique
  (pi (left : Nat) (pi (right : Nat)
    (pi (first : (NatEqualityCode left right))
      (pi (second : (NatEqualityCode left right))
        (Eq (NatEqualityCode left right) first second)))))
  (lam (left : Nat)
    (natRec
      (lam (n : Nat)
        (pi (right : Nat)
          (pi (first : (NatEqualityCode n right))
            (pi (second : (NatEqualityCode n right))
              (Eq (NatEqualityCode n right) first second)))))
      (lam (right : Nat)
        (natRec
          (lam (m : Nat)
            (pi (first : (NatEqualityCode zero m))
              (pi (second : (NatEqualityCode zero m))
                (Eq (NatEqualityCode zero m) first second))))
          (lam (first : Unit) (lam (second : Unit)
            (unitValuesEqual first second)))
          (lam (m : Nat) (lam (_ :
            (pi (first : (NatEqualityCode zero m))
              (pi (second : (NatEqualityCode zero m))
                (Eq (NatEqualityCode zero m) first second))))
            (lam (first : (Sigma (_ : Unit) Empty))
              (emptyRec
                (pi (second : (NatEqualityCode zero (succ m)))
                  (Eq (NatEqualityCode zero (succ m)) first second))
                (snd first)))))
          right))
      (lam (n : Nat)
        (lam (smaller :
          (pi (right : Nat)
            (pi (first : (NatEqualityCode n right))
              (pi (second : (NatEqualityCode n right))
                (Eq (NatEqualityCode n right) first second)))))
          (lam (right : Nat)
            (natRec
              (lam (m : Nat)
                (pi (first : (NatEqualityCode (succ n) m))
                  (pi (second : (NatEqualityCode (succ n) m))
                    (Eq (NatEqualityCode (succ n) m) first second))))
              (lam (first : (Sigma (_ : Unit) Empty))
                (emptyRec
                  (pi (second : (NatEqualityCode (succ n) zero))
                    (Eq (NatEqualityCode (succ n) zero) first second))
                  (snd first)))
              (lam (m : Nat) (lam (_ :
                (pi (first : (NatEqualityCode (succ n) m))
                  (pi (second : (NatEqualityCode (succ n) m))
                    (Eq (NatEqualityCode (succ n) m) first second))))
                (lam (first : (NatEqualityCode n m))
                  (lam (second : (NatEqualityCode n m))
                    (smaller m first second)))))
              right))))
      left)))

(def natEqualityCodeRefl
  (pi (value : Nat) (NatEqualityCode value value))
  (lam (value : Nat)
    (natRec (lam (n : Nat) (NatEqualityCode n n))
      star
      (lam (n : Nat)
        (lam (previous : (NatEqualityCode n n)) previous))
      value)))

; Encode equality by eliminating its path into the recursively defined code.
(def natEqualityEncode
  (pi (left : Nat) (pi (right : Nat)
    (pi (path : (Eq Nat left right)) (NatEqualityCode left right))))
  (lam (left : Nat) (lam (right : Nat) (lam (path : (Eq Nat left right))
    (eqRec Nat left
      (lam (target : Nat) (lam (_ : (Eq Nat left target))
        (NatEqualityCode left target)))
      (natEqualityCodeRefl left) right path)))))

; Decode a code recursively to a natural-number equality.
(def natEqualityDecode
  (pi (left : Nat) (pi (right : Nat)
    (pi (code : (NatEqualityCode left right)) (Eq Nat left right))))
  (lam (left : Nat)
    (natRec
      (lam (n : Nat)
        (pi (right : Nat)
          (pi (code : (NatEqualityCode n right)) (Eq Nat n right))))
      (lam (right : Nat)
        (natRec
          (lam (m : Nat)
            (pi (code : (NatEqualityCode zero m)) (Eq Nat zero m)))
          (lam (code : Unit)
            (unitRec (lam (_ : Unit) (Eq Nat zero zero))
              (refl Nat zero) code))
          (lam (m : Nat) (lam (_ :
            (pi (code : (NatEqualityCode zero m)) (Eq Nat zero m)))
            (lam (code : (Sigma (_ : Unit) Empty))
              (emptyRec (Eq Nat zero (succ m)) (snd code)))))
          right))
      (lam (n : Nat)
        (lam (smaller :
          (pi (right : Nat)
            (pi (code : (NatEqualityCode n right)) (Eq Nat n right))))
          (lam (right : Nat)
            (natRec
              (lam (m : Nat)
                (pi (code : (NatEqualityCode (succ n) m))
                  (Eq Nat (succ n) m)))
              (lam (code : (Sigma (_ : Unit) Empty))
                (emptyRec (Eq Nat (succ n) zero) (snd code)))
              (lam (m : Nat) (lam (_ :
                (pi (code : (NatEqualityCode (succ n) m))
                  (Eq Nat (succ n) m)))
                (lam (code : (NatEqualityCode n m))
                  (succCong n m (smaller m code)))))
              right))))
      left)))

(def natEqualityDecodeCodeRefl
  (pi (value : Nat)
    (Eq (Eq Nat value value)
      (natEqualityDecode value value (natEqualityCodeRefl value))
      (refl Nat value)))
  (lam (value : Nat)
    (natRec
      (lam (n : Nat)
        (Eq (Eq Nat n n)
          (natEqualityDecode n n (natEqualityCodeRefl n))
          (refl Nat n)))
      (refl (Eq Nat zero zero) (refl Nat zero))
      (lam (n : Nat)
        (lam (previous :
          (Eq (Eq Nat n n)
            (natEqualityDecode n n (natEqualityCodeRefl n))
            (refl Nat n)))
          (propCongr (Eq Nat n n) (Eq Nat (succ n) (succ n))
            (lam (path : (Eq Nat n n)) (succCong n n path))
            (natEqualityDecode n n (natEqualityCodeRefl n))
            (refl Nat n) previous)))
      value)))

(def natEqualityDecodeEncode
  (pi (left : Nat) (pi (right : Nat)
    (pi (path : (Eq Nat left right))
      (Eq (Eq Nat left right)
        (natEqualityDecode left right (natEqualityEncode left right path))
        path))))
  (lam (left : Nat) (lam (right : Nat)
    (lam (path : (Eq Nat left right))
      (eqRec Nat left
        (lam (target : Nat) (lam (step : (Eq Nat left target))
          (Eq (Eq Nat left target)
            (natEqualityDecode left target
              (natEqualityEncode left target step))
            step)))
        (natEqualityDecodeCodeRefl left) right path)))))

; Natural-number equality proofs are unique, derived by encoding and decoding.
(def natEqualityProofsUnique
  (pi (left : Nat) (pi (right : Nat)
    (pi (first : (Eq Nat left right))
      (pi (second : (Eq Nat left right))
        (Eq (Eq Nat left right) first second)))))
  (lam (left : Nat) (lam (right : Nat)
    (lam (first : (Eq Nat left right))
      (lam (second : (Eq Nat left right))
        (propEqTrans (Eq Nat left right) first
          (natEqualityDecode left right
            (natEqualityEncode left right first)) second
          (propEqSymm (Eq Nat left right)
            (natEqualityDecode left right
              (natEqualityEncode left right first)) first
            (natEqualityDecodeEncode left right first))
          (propEqTrans (Eq Nat left right)
            (natEqualityDecode left right
              (natEqualityEncode left right first))
            (natEqualityDecode left right
              (natEqualityEncode left right second)) second
            (eqRec (NatEqualityCode left right)
              (natEqualityEncode left right first)
              (lam (code : (NatEqualityCode left right))
                (lam (_ : (Eq (NatEqualityCode left right)
                  (natEqualityEncode left right first) code))
                  (Eq (Eq Nat left right)
                    (natEqualityDecode left right
                      (natEqualityEncode left right first))
                    (natEqualityDecode left right code))))
              (refl (Eq Nat left right)
                (natEqualityDecode left right
                  (natEqualityEncode left right first)))
              (natEqualityEncode left right second)
              (natEqualityCodeUnique left right
                (natEqualityEncode left right first)
                (natEqualityEncode left right second)))
            (natEqualityDecodeEncode left right second))))))))

; A dependent family separates zero from every successor.
(def zeroFamily (pi (n : Nat) Prop)
  (lam (n : Nat)
    (natRec (lam (_ : Nat) Prop) True
      (lam (p : Nat) (lam (r : Prop) Empty)) n)))
(def zeroNotSucc
  (pi (n : Nat) (Not (Eq Nat zero (succ n))))
  (lam (n : Nat) (lam (e : (Eq Nat zero (succ n)))
    (transport zeroFamily zero (succ n) e true))))
(def succNotZero
  (pi (n : Nat) (Not (Eq Nat (succ n) zero)))
  (lam (n : Nat) (lam (e : (Eq Nat (succ n) zero))
    (zeroNotSucc n (eqSymm Nat (succ n) zero e)))))

(check (refl Nat (mul 6 7)) (Eq Nat (mul 6 7) 42))
