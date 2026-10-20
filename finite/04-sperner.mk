; Sperner's lemma uses three colors, represented by the finite type Fin 3.
(def SpernerColor (Type 0) (Fin (succ (succ (succ zero)))))
(def spernerColorValue
  (pi (color : SpernerColor) Nat)
  (lam (color : SpernerColor)
    (finValue (succ (succ (succ zero))) color)))

; A small triangle is described by the color at each of its three corners.
(def SpernerTriangleLabels (Type 0)
  (FinFunction (succ (succ (succ zero))) SpernerColor))
(def spernerTriangleColor
  (pi (labels : SpernerTriangleLabels)
    (pi (corner : (Fin (succ (succ (succ zero))))) SpernerColor))
  (lam (labels : SpernerTriangleLabels)
    (lam (corner : (Fin (succ (succ (succ zero)))))
      (app labels corner))))

; The three distinct colors occur exactly when the local labeling is injective.
(def SpernerRainbow
  (pi (labels : SpernerTriangleLabels) Prop)
  (lam (labels : SpernerTriangleLabels)
    (FinInjective
      (succ (succ (succ zero)))
      (succ (succ (succ zero)))
      labels)))

; An edge is counted by the parity proof precisely when its endpoint colors
; are 0 and 1 in either order.
(def SpernerMarkedEdge01
  (pi (left : SpernerColor) (pi (right : SpernerColor) Prop))
  (lam (left : SpernerColor) (lam (right : SpernerColor)
    (Or
      (And
        (Eq Nat (spernerColorValue left) zero)
        (Eq Nat (spernerColorValue right) (succ zero)))
      (And
        (Eq Nat (spernerColorValue left) (succ zero))
        (Eq Nat (spernerColorValue right) zero)))))
)

; Combine two explicit decisions without adding any trusted proof rule.
(def spernerAndDecision
  (pi (P : Prop) (pi (Q : Prop)
    (pi (pDecision : (Sum P (Not P)))
      (pi (qDecision : (Sum Q (Not Q)))
        (Sum (And P Q) (Not (And P Q)))))))
  (lam (P : Prop) (lam (Q : Prop)
    (lam (pDecision : (Sum P (Not P)))
      (lam (qDecision : (Sum Q (Not Q)))
        (sumRec
          (lam (_ : (Sum P (Not P))) (Sum (And P Q) (Not (And P Q))))
          (lam (p : P)
            (sumRec
              (lam (_ : (Sum Q (Not Q))) (Sum (And P Q) (Not (And P Q))))
              (lam (q : Q)
                (inl (Sum (And P Q) (Not (And P Q)))
                  (pair (And P Q) p q)))
              (lam (notQ : (Not Q))
                (inr (Sum (And P Q) (Not (And P Q)))
                  (lam (both : (And P Q)) (notQ (snd both)))))
              qDecision))
          (lam (notP : (Not P))
            (inr (Sum (And P Q) (Not (And P Q)))
              (lam (both : (And P Q)) (notP (fst both)))))
          pDecision)))))
)

(def spernerOrDecision
  (pi (P : Prop) (pi (Q : Prop)
    (pi (pDecision : (Sum P (Not P)))
      (pi (qDecision : (Sum Q (Not Q)))
        (Sum (Or P Q) (Not (Or P Q)))))))
  (lam (P : Prop) (lam (Q : Prop)
    (lam (pDecision : (Sum P (Not P)))
      (lam (qDecision : (Sum Q (Not Q)))
        (sumRec
          (lam (_ : (Sum P (Not P))) (Sum (Or P Q) (Not (Or P Q))))
          (lam (p : P)
            (inl (Sum (Or P Q) (Not (Or P Q)))
              (inl (Sum P Q) p)))
          (lam (notP : (Not P))
            (sumRec
              (lam (_ : (Sum Q (Not Q))) (Sum (Or P Q) (Not (Or P Q))))
              (lam (q : Q)
                (inl (Sum (Or P Q) (Not (Or P Q)))
                  (inr (Sum P Q) q)))
              (lam (notQ : (Not Q))
                (inr (Sum (Or P Q) (Not (Or P Q)))
                  (lam (either : (Or P Q))
                    (sumRec (lam (_ : (Sum P Q)) Empty)
                      (lam (p : P) (notP p))
                      (lam (q : Q) (notQ q))
                      either))))
              qDecision))
          pDecision)))))
)

(def spernerMarkedEdgeDecision
  (pi (left : SpernerColor) (pi (right : SpernerColor)
    (Sum (SpernerMarkedEdge01 left right)
      (Not (SpernerMarkedEdge01 left right)))))
  (lam (left : SpernerColor) (lam (right : SpernerColor)
    (spernerOrDecision
      (And
        (Eq Nat (spernerColorValue left) zero)
        (Eq Nat (spernerColorValue right) (succ zero)))
      (And
        (Eq Nat (spernerColorValue left) (succ zero))
        (Eq Nat (spernerColorValue right) zero))
      (spernerAndDecision
        (Eq Nat (spernerColorValue left) zero)
        (Eq Nat (spernerColorValue right) (succ zero))
        (eqDec (spernerColorValue left) zero)
        (eqDec (spernerColorValue right) (succ zero)))
      (spernerAndDecision
        (Eq Nat (spernerColorValue left) (succ zero))
        (Eq Nat (spernerColorValue right) zero)
        (eqDec (spernerColorValue left) (succ zero))
        (eqDec (spernerColorValue right) zero)))))
)

; The marked-edge condition does not depend on the direction used to list
; the two endpoints.
(def spernerMarkedEdge01Symmetric
  (pi (left : SpernerColor) (pi (right : SpernerColor)
    (pi (marked : (SpernerMarkedEdge01 left right))
      (SpernerMarkedEdge01 right left))))
  (lam (left : SpernerColor) (lam (right : SpernerColor)
    (lam (marked : (SpernerMarkedEdge01 left right))
      (sumRec
        (lam (_case :
          (Or
            (And
              (Eq Nat (spernerColorValue left) zero)
              (Eq Nat (spernerColorValue right) (succ zero)))
            (And
              (Eq Nat (spernerColorValue left) (succ zero))
              (Eq Nat (spernerColorValue right) zero))))
          (Or
            (And
              (Eq Nat (spernerColorValue right) zero)
              (Eq Nat (spernerColorValue left) (succ zero)))
            (And
              (Eq Nat (spernerColorValue right) (succ zero))
              (Eq Nat (spernerColorValue left) zero))))
        (lam (zeroOne :
          (And
            (Eq Nat (spernerColorValue left) zero)
            (Eq Nat (spernerColorValue right) (succ zero))))
          (inr
            (Or
              (And
                (Eq Nat (spernerColorValue right) zero)
                (Eq Nat (spernerColorValue left) (succ zero)))
              (And
                (Eq Nat (spernerColorValue right) (succ zero))
                (Eq Nat (spernerColorValue left) zero)))
            (pair
                (And
                  (Eq Nat (spernerColorValue right) (succ zero))
                  (Eq Nat (spernerColorValue left) zero))
                (snd zeroOne) (fst zeroOne))))
        (lam (oneZero :
          (And
            (Eq Nat (spernerColorValue left) (succ zero))
            (Eq Nat (spernerColorValue right) zero)))
          (inl
            (Or
              (And
                (Eq Nat (spernerColorValue right) zero)
                (Eq Nat (spernerColorValue left) (succ zero)))
              (And
                (Eq Nat (spernerColorValue right) (succ zero))
                (Eq Nat (spernerColorValue left) zero)))
            (pair
              (And
                (Eq Nat (spernerColorValue right) zero)
                (Eq Nat (spernerColorValue left) (succ zero)))
              (snd oneZero) (fst oneZero))))
        marked)))))

; A marked edge cannot have equal colors at its endpoints.
(def spernerMarkedEdge01Distinct
  (pi (left : SpernerColor) (pi (right : SpernerColor)
    (pi (marked : (SpernerMarkedEdge01 left right))
      (Not (Eq Nat (spernerColorValue left) (spernerColorValue right))))))
  (lam (left : SpernerColor) (lam (right : SpernerColor)
    (lam (marked : (SpernerMarkedEdge01 left right))
      (lam (same :
        (Eq Nat (spernerColorValue left) (spernerColorValue right)))
        (sumRec
          (lam (_case :
            (Or
              (And
                (Eq Nat (spernerColorValue left) zero)
                (Eq Nat (spernerColorValue right) (succ zero)))
              (And
                (Eq Nat (spernerColorValue left) (succ zero))
                (Eq Nat (spernerColorValue right) zero))))
            Empty)
          (lam (zeroOne :
            (And
              (Eq Nat (spernerColorValue left) zero)
              (Eq Nat (spernerColorValue right) (succ zero))))
            (zeroNotSucc zero
              (eqTrans Nat zero
                (spernerColorValue left) (succ zero)
                (eqSymm Nat (spernerColorValue left) zero (fst zeroOne))
                (eqTrans Nat
                  (spernerColorValue left)
                  (spernerColorValue right) (succ zero)
                  same (snd zeroOne)))))
          (lam (oneZero :
            (And
              (Eq Nat (spernerColorValue left) (succ zero))
              (Eq Nat (spernerColorValue right) zero)))
            (zeroNotSucc zero
              (eqTrans Nat zero
                (spernerColorValue right) (succ zero)
                (eqSymm Nat (spernerColorValue right) zero (snd oneZero))
                (eqTrans Nat
                  (spernerColorValue right)
                  (spernerColorValue left) (succ zero)
                  (eqSymm Nat
                    (spernerColorValue left)
                    (spernerColorValue right) same)
                  (fst oneZero)))))
          marked))))))

(def spernerIndicator
  (pi (P : Prop) (pi (decision : (Sum P (Not P))) Nat))
  (lam (P : Prop) (lam (decision : (Sum P (Not P)))
    (sumRec (lam (_ : (Sum P (Not P))) Nat)
      (lam (_ : P) (succ zero))
      (lam (_ : (Not P)) zero)
      decision)))
)

(def spernerCornerZero
  (Fin (succ (succ (succ zero))))
  (finIntro (succ (succ (succ zero))) zero
    (pair (Le (succ zero) (succ (succ (succ zero))))
      (succ (succ zero)) (refl Nat (succ (succ (succ zero)))))))
(def spernerCornerOne
  (Fin (succ (succ (succ zero))))
  (finIntro (succ (succ (succ zero))) (succ zero)
    (pair (Le (succ (succ zero)) (succ (succ (succ zero))))
      (succ zero) (refl Nat (succ (succ (succ zero)))))))
(def spernerCornerTwo
  (Fin (succ (succ (succ zero))))
  (finLast (succ (succ zero))))

; The same edge test can be computed from the numeric color values alone.
(def SpernerMarkedValues01
  (pi (left : Nat) (pi (right : Nat) Prop))
  (lam (left : Nat) (lam (right : Nat)
    (Or
      (And (Eq Nat left zero) (Eq Nat right (succ zero)))
      (And (Eq Nat left (succ zero)) (Eq Nat right zero))))))
(def spernerMarkedValuesDecision
  (pi (left : Nat) (pi (right : Nat)
    (Sum (SpernerMarkedValues01 left right)
      (Not (SpernerMarkedValues01 left right)))))
  (lam (left : Nat) (lam (right : Nat)
    (spernerOrDecision
      (And (Eq Nat left zero) (Eq Nat right (succ zero)))
      (And (Eq Nat left (succ zero)) (Eq Nat right zero))
      (spernerAndDecision
        (Eq Nat left zero) (Eq Nat right (succ zero))
        (eqDec left zero) (eqDec right (succ zero)))
      (spernerAndDecision
        (Eq Nat left (succ zero)) (Eq Nat right zero)
        (eqDec left (succ zero)) (eqDec right zero))))))
(def spernerValuesMarkedEdgeCount
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat) Nat)))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (add
      (spernerIndicator
        (SpernerMarkedValues01 first second)
        (spernerMarkedValuesDecision first second))
      (add
        (spernerIndicator
          (SpernerMarkedValues01 second third)
          (spernerMarkedValuesDecision second third))
        (spernerIndicator
          (SpernerMarkedValues01 third first)
          (spernerMarkedValuesDecision third first))))))))

; Replacing each endpoint value by an equal numeral preserves the count.
(def spernerValuesMarkedEdgeCountCongruence
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat)
    (pi (firstValue : Nat) (pi (secondValue : Nat) (pi (thirdValue : Nat)
      (pi (sameFirst : (Eq Nat first firstValue))
        (pi (sameSecond : (Eq Nat second secondValue))
          (pi (sameThird : (Eq Nat third thirdValue))
            (Eq Nat
              (spernerValuesMarkedEdgeCount first second third)
              (spernerValuesMarkedEdgeCount firstValue secondValue thirdValue)))))))))))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (lam (firstValue : Nat) (lam (secondValue : Nat) (lam (thirdValue : Nat)
      (lam (sameFirst : (Eq Nat first firstValue))
        (lam (sameSecond : (Eq Nat second secondValue))
          (lam (sameThird : (Eq Nat third thirdValue))
            (eqTrans Nat
              (spernerValuesMarkedEdgeCount first second third)
              (spernerValuesMarkedEdgeCount firstValue second third)
              (spernerValuesMarkedEdgeCount firstValue secondValue thirdValue)
              (congr Nat Nat
                (lam (value : Nat)
                  (spernerValuesMarkedEdgeCount value second third))
                first firstValue sameFirst)
              (eqTrans Nat
                (spernerValuesMarkedEdgeCount firstValue second third)
                (spernerValuesMarkedEdgeCount firstValue secondValue third)
                (spernerValuesMarkedEdgeCount firstValue secondValue thirdValue)
                (congr Nat Nat
                  (lam (value : Nat)
                    (spernerValuesMarkedEdgeCount firstValue value third))
                  second secondValue sameSecond)
                (congr Nat Nat
                  (lam (value : Nat)
                    (spernerValuesMarkedEdgeCount firstValue secondValue value))
                  third thirdValue sameThird)))))))))))))

(def spernerTriangleMarkedEdgeCount
  (pi (labels : SpernerTriangleLabels) Nat)
  (lam (labels : SpernerTriangleLabels)
    (spernerValuesMarkedEdgeCount
      (spernerColorValue (app labels spernerCornerZero))
      (spernerColorValue (app labels spernerCornerOne))
      (spernerColorValue (app labels spernerCornerTwo))))
)

; The identity labeling gives a checked concrete rainbow triangle with one
; marked edge, illustrating the local count used in the parity argument.
(def spernerIdentityTriangleLabels SpernerTriangleLabels
  (lam (color : SpernerColor) color))
(def spernerIdentityTriangleRainbow
  (SpernerRainbow spernerIdentityTriangleLabels)
  (lam (i : (Fin (succ (succ (succ zero)))))
    (lam (j : (Fin (succ (succ (succ zero)))))
      (lam (same : (Eq Nat (finValue (succ (succ (succ zero))) i)
        (finValue (succ (succ (succ zero))) j)))
        same))))
(check (refl Nat (succ zero))
  (Eq Nat
    (spernerTriangleMarkedEdgeCount spernerIdentityTriangleLabels)
    (succ zero)))

; Natural numbers split into even and odd counts using checked witnesses.
(def SpernerEven
  (pi (n : Nat) (Type 0))
  (lam (n : Nat) (Sigma (half : Nat) (Eq Nat n (add half half))))
)
(def SpernerOdd
  (pi (n : Nat) (Type 0))
  (lam (n : Nat)
    (Sigma (half : Nat) (Eq Nat n (succ (add half half)))))
)

(def spernerDoubleSuccessor
  (pi (half : Nat)
    (Eq Nat
      (add (succ half) (succ half))
      (succ (succ (add half half)))))
  (lam (half : Nat)
    (eqTrans Nat
      (add (succ half) (succ half))
      (succ (add half (succ half)))
      (succ (succ (add half half)))
      (addSuccLeft half (succ half))
      (succCong (add half (succ half)) (succ (add half half))
        (addSuccRight half half))))
)

(def spernerParityCases
  (pi (n : Nat) (Sum (SpernerEven n) (SpernerOdd n)))
  (lam (n : Nat)
    (natRec
      (lam (k : Nat) (Sum (SpernerEven k) (SpernerOdd k)))
      (inl
        (Sum (SpernerEven zero) (SpernerOdd zero))
        (pair (SpernerEven zero) zero (refl Nat zero)))
      (lam (k : Nat)
        (lam (previous : (Sum (SpernerEven k) (SpernerOdd k)))
          (sumRec
            (lam (_ : (Sum (SpernerEven k) (SpernerOdd k)))
              (Sum (SpernerEven (succ k)) (SpernerOdd (succ k))))
            (lam (evenWitness : (SpernerEven k))
              (inr
                (Sum (SpernerEven (succ k)) (SpernerOdd (succ k)))
                (pair (SpernerOdd (succ k))
                  (fst evenWitness)
                  (succCong k (add (fst evenWitness) (fst evenWitness))
                    (snd evenWitness)))))
            (lam (oddWitness : (SpernerOdd k))
              (inl
                (Sum (SpernerEven (succ k)) (SpernerOdd (succ k)))
                (pair (SpernerEven (succ k))
                  (succ (fst oddWitness))
                  (eqTrans Nat
                    (succ k)
                    (succ (succ (add (fst oddWitness) (fst oddWitness))))
                    (add (succ (fst oddWitness)) (succ (fst oddWitness)))
                    (succCong k
                      (succ (add (fst oddWitness) (fst oddWitness)))
                      (snd oddWitness))
                    (eqSymm Nat
                      (add (succ (fst oddWitness)) (succ (fst oddWitness)))
                      (succ (succ (add (fst oddWitness) (fst oddWitness))))
                      (spernerDoubleSuccessor (fst oddWitness)))))))
            previous)))
      n)))

; A two-element finite color value is either zero or one.
(def spernerFinTwoValueCases
  (pi (i : (Fin (succ (succ zero))))
    (Sum
      (Eq Nat (finValue (succ (succ zero)) i) zero)
      (Eq Nat (finValue (succ (succ zero)) i) (succ zero))))
  (lam (i : (Fin (succ (succ zero))))
    (sumRec
      (lam (split :
        (Sum
          (Sigma (j : (Fin (succ zero)))
            (Eq Nat (finValue (succ zero) j)
              (finValue (succ (succ zero)) i)))
          (Eq Nat (finValue (succ (succ zero)) i) (succ zero))))
        (Sum
          (Eq Nat (finValue (succ (succ zero)) i) zero)
          (Eq Nat (finValue (succ (succ zero)) i) (succ zero))))
      (lam (earlier :
        (Sigma (j : (Fin (succ zero)))
          (Eq Nat (finValue (succ zero) j)
            (finValue (succ (succ zero)) i))))
        (inl
          (Sum
            (Eq Nat (finValue (succ (succ zero)) i) zero)
            (Eq Nat (finValue (succ (succ zero)) i) (succ zero)))
          (eqTrans Nat
            (finValue (succ (succ zero)) i)
            (finValue (succ zero) (fst earlier)) zero
            (eqSymm Nat
              (finValue (succ zero) (fst earlier))
              (finValue (succ (succ zero)) i) (snd earlier))
            (finOneValue (fst earlier)))))
      (lam (last :
        (Eq Nat (finValue (succ (succ zero)) i) (succ zero)))
        (inr
          (Sum
            (Eq Nat (finValue (succ (succ zero)) i) zero)
            (Eq Nat (finValue (succ (succ zero)) i) (succ zero)))
          last))
      (finSuccSplit (succ zero) i))))

; Every color in Fin 3 has one of the three numeral values.
(def spernerColorValueCases
  (pi (color : SpernerColor)
    (Sum
      (Eq Nat (spernerColorValue color) zero)
      (Sum
        (Eq Nat (spernerColorValue color) (succ zero))
        (Eq Nat (spernerColorValue color) (succ (succ zero))))))
  (lam (color : SpernerColor)
    (sumRec
      (lam (split :
        (Sum
          (Sigma (j : (Fin (succ (succ zero))))
            (Eq Nat (finValue (succ (succ zero)) j)
              (finValue (succ (succ (succ zero))) color)))
          (Eq Nat (finValue (succ (succ (succ zero))) color)
            (succ (succ zero)))))
        (Sum
          (Eq Nat (spernerColorValue color) zero)
          (Sum
            (Eq Nat (spernerColorValue color) (succ zero))
            (Eq Nat (spernerColorValue color) (succ (succ zero))))))
      (lam (earlier :
        (Sigma (j : (Fin (succ (succ zero))))
          (Eq Nat (finValue (succ (succ zero)) j)
            (finValue (succ (succ (succ zero))) color))))
        (sumRec
          (lam (cases :
            (Sum
              (Eq Nat (finValue (succ (succ zero)) (fst earlier)) zero)
              (Eq Nat (finValue (succ (succ zero)) (fst earlier)) (succ zero))))
            (Sum
              (Eq Nat (spernerColorValue color) zero)
              (Sum
                (Eq Nat (spernerColorValue color) (succ zero))
                (Eq Nat (spernerColorValue color) (succ (succ zero))))))
          (lam (isZero :
            (Eq Nat (finValue (succ (succ zero)) (fst earlier)) zero))
            (inl
              (Sum
                (Eq Nat (spernerColorValue color) zero)
                (Sum
                  (Eq Nat (spernerColorValue color) (succ zero))
                  (Eq Nat (spernerColorValue color) (succ (succ zero)))))
              (eqTrans Nat (spernerColorValue color)
                (finValue (succ (succ zero)) (fst earlier)) zero
                (eqSymm Nat
                  (finValue (succ (succ zero)) (fst earlier))
                  (finValue (succ (succ (succ zero))) color)
                  (snd earlier))
                isZero)))
          (lam (isOne :
            (Eq Nat (finValue (succ (succ zero)) (fst earlier)) (succ zero)))
            (inr
              (Sum
                (Eq Nat (spernerColorValue color) zero)
                (Sum
                  (Eq Nat (spernerColorValue color) (succ zero))
                  (Eq Nat (spernerColorValue color) (succ (succ zero)))))
              (inl
                (Sum
                  (Eq Nat (spernerColorValue color) (succ zero))
                  (Eq Nat (spernerColorValue color) (succ (succ zero))))
                (eqTrans Nat (spernerColorValue color)
                  (finValue (succ (succ zero)) (fst earlier)) (succ zero)
                  (eqSymm Nat
                    (finValue (succ (succ zero)) (fst earlier))
                    (finValue (succ (succ (succ zero))) color)
                    (snd earlier))
                  isOne))))
          (spernerFinTwoValueCases (fst earlier))))
      (lam (last :
        (Eq Nat (finValue (succ (succ (succ zero))) color)
          (succ (succ zero))))
        (inr
          (Sum
            (Eq Nat (spernerColorValue color) zero)
            (Sum
              (Eq Nat (spernerColorValue color) (succ zero))
              (Eq Nat (spernerColorValue color) (succ (succ zero)))))
          (inr
            (Sum
              (Eq Nat (spernerColorValue color) (succ zero))
              (Eq Nat (spernerColorValue color) (succ (succ zero))))
            last)))
      (finSuccSplit (succ (succ zero)) color))))

; Boundary incidence records which outer simplex side contains a vertex.
(def SpernerBoundaryIncidence
  (pi (n : Nat) (Type 0))
  (lam (n : Nat)
    (pi (vertex : (Fin n))
      (pi (missingColor : SpernerColor) Prop)))
)

; On the side opposite color c, a properly labeled boundary vertex cannot
; receive color c. Multiple incidences handle the three corners correctly.
(def SpernerProperBoundaryLabeling
  (pi (n : Nat)
    (pi (labels : (FinFunction n SpernerColor))
      (pi (boundary : (SpernerBoundaryIncidence n)) Prop)))
  (lam (n : Nat) (lam (labels : (FinFunction n SpernerColor))
    (lam (boundary : (SpernerBoundaryIncidence n))
      (pi (vertex : (Fin n))
        (pi (missingColor : SpernerColor)
          (pi (onSide : (boundary vertex missingColor))
            (Not (Eq Nat
              (spernerColorValue
                (app labels vertex))
              (spernerColorValue missingColor))))))))
)
)

; A finite incidence system: each triangle has three vertex and edge slots;
; each edge has two endpoint slots. The parity theorem will add incidence laws.
(def SpernerTriangleVertexSystem
  (pi (triangleCount : Nat) (pi (vertexCount : Nat) (Type 0)))
  (lam (triangleCount : Nat) (lam (vertexCount : Nat)
    (pi (triangle : (Fin triangleCount))
      (FinFunction (succ (succ (succ zero))) (Fin vertexCount))))))
(def SpernerTriangleEdgeSystem
  (pi (triangleCount : Nat) (pi (edgeCount : Nat) (Type 0)))
  (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (pi (triangle : (Fin triangleCount))
      (FinFunction (succ (succ (succ zero))) (Fin edgeCount))))))
(def SpernerEdgeEndpointSystem
  (pi (edgeCount : Nat) (pi (vertexCount : Nat) (Type 0)))
  (lam (edgeCount : Nat) (lam (vertexCount : Nat)
    (pi (edge : (Fin edgeCount))
      (FinFunction (succ (succ zero)) (Fin vertexCount))))))

; A finite mesh skeleton records all triangle corners, triangle edge slots,
; and edge endpoints. Geometric and incidence laws are separate propositions.
(def SpernerFiniteMesh
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat) (Type 0))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (Sigma (triangleVertices :
      (SpernerTriangleVertexSystem triangleCount vertexCount))
      (Sigma (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (SpernerEdgeEndpointSystem edgeCount vertexCount))))))
)

; Pull a global vertex labeling back to the three corners of every triangle.
(def SpernerInducedTriangleLabels
  (pi (vertexCount : Nat) (pi (triangleCount : Nat)
    (pi (labels : (FinFunction vertexCount SpernerColor))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (triangle : (Fin triangleCount)) SpernerTriangleLabels)))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat)
    (lam (labels : (FinFunction vertexCount SpernerColor))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (triangle : (Fin triangleCount))
          (lam (corner : (Fin (succ (succ (succ zero)))))
            (app labels (app (triangleVertices triangle) corner))))))))
)

(def SpernerMeshHasRainbowTriangle
  (pi (vertexCount : Nat) (pi (triangleCount : Nat)
    (pi (labels : (FinFunction vertexCount SpernerColor))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount)) (Type 0)))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat)
    (lam (labels : (FinFunction vertexCount SpernerColor))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (Sigma (triangle : (Fin triangleCount))
          (SpernerRainbow
            (SpernerInducedTriangleLabels vertexCount triangleCount
              labels triangleVertices triangle)))))))
)
