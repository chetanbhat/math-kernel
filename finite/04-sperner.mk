; Sperner's lemma uses three colors, represented by the finite type Fin 3.
(def SpernerColor (Type 0) (Fin (succ (succ (succ zero)))))
(def SpernerVertexLabeling
  (pi (vertexCount : Nat) (Type 0))
  (lam (vertexCount : Nat) (pi (vertex : Nat) SpernerColor)))
(def spernerColorValue
  (pi (color : SpernerColor) Nat)
  (lam (color : SpernerColor)
    (finValue (succ (succ (succ zero))) color)))

; Natural-indexed global labels give equal values to equal vertex numbers.
(def spernerVertexLabelsRespectValue
  (pi (vertexCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (left : (Fin vertexCount)) (pi (right : (Fin vertexCount))
        (pi (sameValue : (Eq Nat
          (finValue vertexCount left) (finValue vertexCount right)))
          (Eq Nat
            (spernerColorValue (app labels (finValue vertexCount left)))
            (spernerColorValue (app labels (finValue vertexCount right)))))))))
  (lam (vertexCount : Nat) (lam (labels : (SpernerVertexLabeling vertexCount))
    (lam (left : (Fin vertexCount)) (lam (right : (Fin vertexCount))
      (lam (sameValue : (Eq Nat
        (finValue vertexCount left) (finValue vertexCount right)))
        (congr SpernerColor Nat spernerColorValue
          (app labels (finValue vertexCount left))
          (app labels (finValue vertexCount right))
          (congr Nat SpernerColor labels
            (finValue vertexCount left)
            (finValue vertexCount right)
            sameValue))))))))

(def SpernerVertexColorValue
  (pi (vertexCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (vertex : (Fin vertexCount)) Nat)))
  (lam (vertexCount : Nat) (lam (labels : (SpernerVertexLabeling vertexCount))
    (lam (vertex : (Fin vertexCount))
      (spernerColorValue (app labels (finValue vertexCount vertex)))))))

(def SpernerValuesDistinct
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat) Prop)))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (And
      (Not (Eq Nat first second))
      (And (Not (Eq Nat second third)) (Not (Eq Nat third first))))))))

; A small triangle is described by the color at each of its three corners.
(def SpernerTriangleLabels (Type 0)
  (FinFunction (succ (succ (succ zero))) SpernerColor))
(def spernerTriangleColor
  (pi (labels : SpernerTriangleLabels)
    (pi (corner : (Fin (succ (succ (succ zero))))) SpernerColor))
  (lam (labels : SpernerTriangleLabels)
    (lam (corner : (Fin (succ (succ (succ zero)))))
      (app labels corner))))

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

; Equivalent propositions with checked decisions have the same indicator.
(def spernerIndicatorIff
  (pi (P : Prop) (pi (Q : Prop)
    (pi (pDecision : (Sum P (Not P)))
      (pi (qDecision : (Sum Q (Not Q)))
        (pi (pToQ : (pi (p : P) Q))
          (pi (qToP : (pi (q : Q) P))
            (Eq Nat (spernerIndicator P pDecision)
              (spernerIndicator Q qDecision))))))))
  (lam (P : Prop) (lam (Q : Prop)
    (lam (pDecision : (Sum P (Not P)))
      (lam (qDecision : (Sum Q (Not Q)))
        (lam (pToQ : (pi (p : P) Q))
          (lam (qToP : (pi (q : Q) P))
            (sumRec
              (lam (pCase : (Sum P (Not P)))
                (Eq Nat (spernerIndicator P pCase)
                  (spernerIndicator Q qDecision)))
              (lam (p : P)
                (sumRec
                  (lam (qCase : (Sum Q (Not Q)))
                    (Eq Nat (spernerIndicator P (inl (Sum P (Not P)) p))
                      (spernerIndicator Q qCase)))
                  (lam (_ : Q) (refl Nat (succ zero)))
                  (lam (notQ : (Not Q))
                    (emptyRec
                      (Eq Nat (spernerIndicator P (inl (Sum P (Not P)) p))
                        (spernerIndicator Q (inr (Sum Q (Not Q)) notQ)))
                      (notQ (pToQ p))))
                  qDecision))
              (lam (notP : (Not P))
                (sumRec
                  (lam (qCase : (Sum Q (Not Q)))
                    (Eq Nat (spernerIndicator P (inr (Sum P (Not P)) notP))
                      (spernerIndicator Q qCase)))
                  (lam (q : Q)
                    (emptyRec
                      (Eq Nat (spernerIndicator P (inr (Sum P (Not P)) notP))
                        (spernerIndicator Q (inl (Sum Q (Not Q)) q)))
                      (notP (qToP q))))
                  (lam (_ : (Not Q)) (refl Nat zero))
                  qDecision))
              pDecision))))))))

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

; A triangle is rainbow when the three corner color values are distinct.
(def SpernerRainbow
  (pi (labels : SpernerTriangleLabels) Prop)
  (lam (labels : SpernerTriangleLabels)
    (SpernerValuesDistinct
      (spernerColorValue (app labels spernerCornerZero))
      (spernerColorValue (app labels spernerCornerOne))
      (spernerColorValue (app labels spernerCornerTwo)))))

; The same edge test can be computed from the numeric color values alone.
(def SpernerMarkedValues01
  (pi (left : Nat) (pi (right : Nat) Prop))
  (lam (left : Nat) (lam (right : Nat)
    (Or
      (And (Eq Nat left zero) (Eq Nat right (succ zero)))
      (And (Eq Nat left (succ zero)) (Eq Nat right zero))))))

; A marked-edge witness transports along equal endpoint values.
(def spernerMarkedValues01Transport
  (pi (left : Nat) (pi (right : Nat) (pi (newLeft : Nat) (pi (newRight : Nat)
    (pi (sameLeft : (Eq Nat left newLeft))
      (pi (sameRight : (Eq Nat right newRight))
        (pi (marked : (SpernerMarkedValues01 left right))
          (SpernerMarkedValues01 newLeft newRight))))))))
  (lam (left : Nat) (lam (right : Nat) (lam (newLeft : Nat) (lam (newRight : Nat)
    (lam (sameLeft : (Eq Nat left newLeft))
      (lam (sameRight : (Eq Nat right newRight))
        (lam (marked : (SpernerMarkedValues01 left right))
          (sumRec
            (lam (_case : (SpernerMarkedValues01 left right))
              (SpernerMarkedValues01 newLeft newRight))
            (lam (zeroOne :
              (And (Eq Nat left zero) (Eq Nat right (succ zero))))
              (inl (Or
                  (And (Eq Nat newLeft zero) (Eq Nat newRight (succ zero)))
                  (And (Eq Nat newLeft (succ zero)) (Eq Nat newRight zero)))
                (pair (And (Eq Nat newLeft zero) (Eq Nat newRight (succ zero)))
                  (eqTrans Nat newLeft left zero
                    (eqSymm Nat left newLeft sameLeft) (fst zeroOne))
                  (eqTrans Nat newRight right (succ zero)
                    (eqSymm Nat right newRight sameRight) (snd zeroOne)))))
            (lam (oneZero :
              (And (Eq Nat left (succ zero)) (Eq Nat right zero)))
              (inr (Or
                  (And (Eq Nat newLeft zero) (Eq Nat newRight (succ zero)))
                  (And (Eq Nat newLeft (succ zero)) (Eq Nat newRight zero)))
                (pair (And (Eq Nat newLeft (succ zero)) (Eq Nat newRight zero))
                  (eqTrans Nat newLeft left (succ zero)
                    (eqSymm Nat left newLeft sameLeft) (fst oneZero))
                  (eqTrans Nat newRight right zero
                    (eqSymm Nat right newRight sameRight) (snd oneZero)))))
            marked)))))))))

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

(def SpernerMarkedIndicator
  (pi (left : Nat) (pi (right : Nat) Nat))
  (lam (left : Nat) (lam (right : Nat)
    (spernerIndicator
      (SpernerMarkedValues01 left right)
      (spernerMarkedValuesDecision left right)))))

(def spernerMarkedValuesIndicatorCongruence
  (pi (left : Nat) (pi (right : Nat)
    (pi (newLeft : Nat) (pi (newRight : Nat)
      (pi (sameLeft : (Eq Nat left newLeft))
        (pi (sameRight : (Eq Nat right newRight))
          (Eq Nat
            (spernerIndicator
              (SpernerMarkedValues01 left right)
              (spernerMarkedValuesDecision left right))
            (spernerIndicator
              (SpernerMarkedValues01 newLeft newRight)
              (spernerMarkedValuesDecision newLeft newRight)))))))))
  (lam (left : Nat) (lam (right : Nat) (lam (newLeft : Nat) (lam (newRight : Nat)
    (lam (sameLeft : (Eq Nat left newLeft))
      (lam (sameRight : (Eq Nat right newRight))
        (spernerIndicatorIff
          (SpernerMarkedValues01 left right)
          (SpernerMarkedValues01 newLeft newRight)
          (spernerMarkedValuesDecision left right)
          (spernerMarkedValuesDecision newLeft newRight)
          (lam (marked : (SpernerMarkedValues01 left right))
            (spernerMarkedValues01Transport left right newLeft newRight
              sameLeft sameRight marked))
          (lam (marked : (SpernerMarkedValues01 newLeft newRight))
            (spernerMarkedValues01Transport newLeft newRight left right
              (eqSymm Nat left newLeft sameLeft)
              (eqSymm Nat right newRight sameRight) marked))))))))))

(def spernerMarkedValues01Symmetric
  (pi (left : Nat) (pi (right : Nat)
    (pi (marked : (SpernerMarkedValues01 left right))
      (SpernerMarkedValues01 right left))))
  (lam (left : Nat) (lam (right : Nat)
    (lam (marked : (SpernerMarkedValues01 left right))
      (sumRec
        (lam (_ : (SpernerMarkedValues01 left right))
          (SpernerMarkedValues01 right left))
        (lam (zeroOne :
          (And (Eq Nat left zero) (Eq Nat right (succ zero))))
          (inr (Or
              (And (Eq Nat right zero) (Eq Nat left (succ zero)))
              (And (Eq Nat right (succ zero)) (Eq Nat left zero)))
            (pair (And (Eq Nat right (succ zero)) (Eq Nat left zero))
              (snd zeroOne) (fst zeroOne))))
        (lam (oneZero :
          (And (Eq Nat left (succ zero)) (Eq Nat right zero)))
          (inl (Or
              (And (Eq Nat right zero) (Eq Nat left (succ zero)))
              (And (Eq Nat right (succ zero)) (Eq Nat left zero)))
            (pair (And (Eq Nat right zero) (Eq Nat left (succ zero)))
              (snd oneZero) (fst oneZero))))
        marked)))))

(def spernerMarkedValuesIndicatorSymmetric
  (pi (left : Nat) (pi (right : Nat)
    (Eq Nat
      (spernerIndicator
        (SpernerMarkedValues01 left right)
        (spernerMarkedValuesDecision left right))
      (spernerIndicator
        (SpernerMarkedValues01 right left)
        (spernerMarkedValuesDecision right left)))))
  (lam (left : Nat) (lam (right : Nat)
    (spernerIndicatorIff
      (SpernerMarkedValues01 left right)
      (SpernerMarkedValues01 right left)
      (spernerMarkedValuesDecision left right)
      (spernerMarkedValuesDecision right left)
      (spernerMarkedValues01Symmetric left right)
      (spernerMarkedValues01Symmetric right left)))))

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

(def SpernerValueCases
  (pi (value : Nat) Prop)
  (lam (value : Nat)
    (Sum (Eq Nat value zero)
      (Sum (Eq Nat value (succ zero))
        (Eq Nat value (succ (succ zero)))))))
(def SpernerCountValueCases
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat) Prop)))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) zero)
      (Sum
        (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))
        (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))))))))
(def spernerValuesMarkedEdgeCountCases
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat)
    (pi (firstCases : (SpernerValueCases first))
      (pi (secondCases : (SpernerValueCases second))
        (pi (thirdCases : (SpernerValueCases third))
          (SpernerCountValueCases first second third)))))))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (lam (firstCases : (SpernerValueCases first))
      (lam (secondCases : (SpernerValueCases second))
        (lam (thirdCases : (SpernerValueCases third))
          (sumRec (lam (_eFirstCases : (SpernerValueCases first)) (SpernerCountValueCases first second third)) (lam (eFirst0 : (Eq Nat first zero)) (sumRec (lam (_eSecondCases : (SpernerValueCases second)) (SpernerCountValueCases first second third)) (lam (eSecond0 : (Eq Nat second zero)) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (SpernerCountValueCases first second third)) (lam (eThird0 : (Eq Nat third zero)) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero zero zero) zero (spernerValuesMarkedEdgeCountCongruence first second third zero zero zero eFirst0 eSecond0 eThird0) (refl Nat zero)))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eThird1 : (Eq Nat third (succ zero))) (inr (SpernerCountValueCases first second third) (inr (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero zero (succ zero)) (succ (succ zero)) (spernerValuesMarkedEdgeCountCongruence first second third zero zero (succ zero) eFirst0 eSecond0 eThird1) (refl Nat (succ (succ zero))))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero zero (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first second third zero zero (succ (succ zero)) eFirst0 eSecond0 eThird2) (refl Nat zero)))) eThirdTail)) thirdCases)) (lam (eSecondTail : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (sumRec (lam (_eSecondTailCases : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eSecond1 : (Eq Nat second (succ zero))) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (SpernerCountValueCases first second third)) (lam (eThird0 : (Eq Nat third zero)) (inr (SpernerCountValueCases first second third) (inr (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero (succ zero) zero) (succ (succ zero)) (spernerValuesMarkedEdgeCountCongruence first second third zero (succ zero) zero eFirst0 eSecond1 eThird0) (refl Nat (succ (succ zero))))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eThird1 : (Eq Nat third (succ zero))) (inr (SpernerCountValueCases first second third) (inr (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero (succ zero) (succ zero)) (succ (succ zero)) (spernerValuesMarkedEdgeCountCongruence first second third zero (succ zero) (succ zero) eFirst0 eSecond1 eThird1) (refl Nat (succ (succ zero))))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (inr (SpernerCountValueCases first second third) (inl (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero (succ zero) (succ (succ zero))) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third zero (succ zero) (succ (succ zero)) eFirst0 eSecond1 eThird2) (refl Nat (succ zero)))))) eThirdTail)) thirdCases)) (lam (eSecond2 : (Eq Nat second (succ (succ zero)))) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (SpernerCountValueCases first second third)) (lam (eThird0 : (Eq Nat third zero)) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero (succ (succ zero)) zero) zero (spernerValuesMarkedEdgeCountCongruence first second third zero (succ (succ zero)) zero eFirst0 eSecond2 eThird0) (refl Nat zero)))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eThird1 : (Eq Nat third (succ zero))) (inr (SpernerCountValueCases first second third) (inl (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero (succ (succ zero)) (succ zero)) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third zero (succ (succ zero)) (succ zero) eFirst0 eSecond2 eThird1) (refl Nat (succ zero)))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero (succ (succ zero)) (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first second third zero (succ (succ zero)) (succ (succ zero)) eFirst0 eSecond2 eThird2) (refl Nat zero)))) eThirdTail)) thirdCases)) eSecondTail)) secondCases)) (lam (eFirstTail : (Sum (Eq Nat first (succ zero)) (Eq Nat first (succ (succ zero))))) (sumRec (lam (_eFirstTailCases : (Sum (Eq Nat first (succ zero)) (Eq Nat first (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eFirst1 : (Eq Nat first (succ zero))) (sumRec (lam (_eSecondCases : (SpernerValueCases second)) (SpernerCountValueCases first second third)) (lam (eSecond0 : (Eq Nat second zero)) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (SpernerCountValueCases first second third)) (lam (eThird0 : (Eq Nat third zero)) (inr (SpernerCountValueCases first second third) (inr (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) zero zero) (succ (succ zero)) (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) zero zero eFirst1 eSecond0 eThird0) (refl Nat (succ (succ zero))))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eThird1 : (Eq Nat third (succ zero))) (inr (SpernerCountValueCases first second third) (inr (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) zero (succ zero)) (succ (succ zero)) (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) zero (succ zero) eFirst1 eSecond0 eThird1) (refl Nat (succ (succ zero))))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (inr (SpernerCountValueCases first second third) (inl (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) zero (succ (succ zero))) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) zero (succ (succ zero)) eFirst1 eSecond0 eThird2) (refl Nat (succ zero)))))) eThirdTail)) thirdCases)) (lam (eSecondTail : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (sumRec (lam (_eSecondTailCases : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eSecond1 : (Eq Nat second (succ zero))) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (SpernerCountValueCases first second third)) (lam (eThird0 : (Eq Nat third zero)) (inr (SpernerCountValueCases first second third) (inr (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) (succ zero) zero) (succ (succ zero)) (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) (succ zero) zero eFirst1 eSecond1 eThird0) (refl Nat (succ (succ zero))))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eThird1 : (Eq Nat third (succ zero))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) (succ zero) (succ zero)) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) (succ zero) (succ zero) eFirst1 eSecond1 eThird1) (refl Nat zero)))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) (succ zero) (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) (succ zero) (succ (succ zero)) eFirst1 eSecond1 eThird2) (refl Nat zero)))) eThirdTail)) thirdCases)) (lam (eSecond2 : (Eq Nat second (succ (succ zero)))) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (SpernerCountValueCases first second third)) (lam (eThird0 : (Eq Nat third zero)) (inr (SpernerCountValueCases first second third) (inl (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) (succ (succ zero)) zero) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) (succ (succ zero)) zero eFirst1 eSecond2 eThird0) (refl Nat (succ zero)))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eThird1 : (Eq Nat third (succ zero))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) (succ (succ zero)) (succ zero)) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) (succ (succ zero)) (succ zero) eFirst1 eSecond2 eThird1) (refl Nat zero)))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) (succ (succ zero)) (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) (succ (succ zero)) (succ (succ zero)) eFirst1 eSecond2 eThird2) (refl Nat zero)))) eThirdTail)) thirdCases)) eSecondTail)) secondCases)) (lam (eFirst2 : (Eq Nat first (succ (succ zero)))) (sumRec (lam (_eSecondCases : (SpernerValueCases second)) (SpernerCountValueCases first second third)) (lam (eSecond0 : (Eq Nat second zero)) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (SpernerCountValueCases first second third)) (lam (eThird0 : (Eq Nat third zero)) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) zero zero) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) zero zero eFirst2 eSecond0 eThird0) (refl Nat zero)))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eThird1 : (Eq Nat third (succ zero))) (inr (SpernerCountValueCases first second third) (inl (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) zero (succ zero)) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) zero (succ zero) eFirst2 eSecond0 eThird1) (refl Nat (succ zero)))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) zero (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) zero (succ (succ zero)) eFirst2 eSecond0 eThird2) (refl Nat zero)))) eThirdTail)) thirdCases)) (lam (eSecondTail : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (sumRec (lam (_eSecondTailCases : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eSecond1 : (Eq Nat second (succ zero))) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (SpernerCountValueCases first second third)) (lam (eThird0 : (Eq Nat third zero)) (inr (SpernerCountValueCases first second third) (inl (Sum (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ zero) zero) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) (succ zero) zero eFirst2 eSecond1 eThird0) (refl Nat (succ zero)))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eThird1 : (Eq Nat third (succ zero))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ zero) (succ zero)) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) (succ zero) (succ zero) eFirst2 eSecond1 eThird1) (refl Nat zero)))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ zero) (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) (succ zero) (succ (succ zero)) eFirst2 eSecond1 eThird2) (refl Nat zero)))) eThirdTail)) thirdCases)) (lam (eSecond2 : (Eq Nat second (succ (succ zero)))) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (SpernerCountValueCases first second third)) (lam (eThird0 : (Eq Nat third zero)) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ (succ zero)) zero) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) (succ (succ zero)) zero eFirst2 eSecond2 eThird0) (refl Nat zero)))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (SpernerCountValueCases first second third)) (lam (eThird1 : (Eq Nat third (succ zero))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ (succ zero)) (succ zero)) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) (succ (succ zero)) (succ zero) eFirst2 eSecond2 eThird1) (refl Nat zero)))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (inl (SpernerCountValueCases first second third) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ (succ zero)) (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) (succ (succ zero)) (succ (succ zero)) eFirst2 eSecond2 eThird2) (refl Nat zero)))) eThirdTail)) thirdCases)) eSecondTail)) secondCases)) eFirstTail)) firstCases))))))))

(def spernerValuesEqualFirstCountNotOne
  (pi (first : Nat) (pi (third : Nat)
    (pi (firstCases : (SpernerValueCases first))
      (pi (thirdCases : (SpernerValueCases third))
        (Not (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero)))))))
  (lam (first : Nat) (lam (third : Nat)
    (lam (firstCases : (SpernerValueCases first))
      (lam (thirdCases : (SpernerValueCases third))
        (sumRec (lam (_eFirstCases : (SpernerValueCases first)) (Not (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero)))) (lam (eFirst0 : (Eq Nat first zero)) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (Not (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero)))) (lam (eThird0 : (Eq Nat third zero)) (lam (countOne : (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero))) (zeroNotSucc zero (eqTrans Nat zero (spernerValuesMarkedEdgeCount first first third) (succ zero) (eqSymm Nat (spernerValuesMarkedEdgeCount first first third) zero (eqTrans Nat (spernerValuesMarkedEdgeCount first first third) (spernerValuesMarkedEdgeCount zero zero zero) zero (spernerValuesMarkedEdgeCountCongruence first first third zero zero zero eFirst0 eFirst0 eThird0) (refl Nat zero))) countOne)))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Not (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero)))) (lam (eThird1 : (Eq Nat third (succ zero))) (lam (countOne : (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero))) (succNotZero zero (succInjective (succ zero) zero (eqTrans Nat (succ (succ zero)) (spernerValuesMarkedEdgeCount first first third) (succ zero) (eqSymm Nat (spernerValuesMarkedEdgeCount first first third) (succ (succ zero)) (eqTrans Nat (spernerValuesMarkedEdgeCount first first third) (spernerValuesMarkedEdgeCount zero zero (succ zero)) (succ (succ zero)) (spernerValuesMarkedEdgeCountCongruence first first third zero zero (succ zero) eFirst0 eFirst0 eThird1) (refl Nat (succ (succ zero))))) countOne))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (lam (countOne : (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero))) (zeroNotSucc zero (eqTrans Nat zero (spernerValuesMarkedEdgeCount first first third) (succ zero) (eqSymm Nat (spernerValuesMarkedEdgeCount first first third) zero (eqTrans Nat (spernerValuesMarkedEdgeCount first first third) (spernerValuesMarkedEdgeCount zero zero (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first first third zero zero (succ (succ zero)) eFirst0 eFirst0 eThird2) (refl Nat zero))) countOne)))) eThirdTail)) thirdCases)) (lam (eFirstTail : (Sum (Eq Nat first (succ zero)) (Eq Nat first (succ (succ zero))))) (sumRec (lam (_eFirstTail : (Sum (Eq Nat first (succ zero)) (Eq Nat first (succ (succ zero))))) (Not (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero)))) (lam (eFirst1 : (Eq Nat first (succ zero))) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (Not (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero)))) (lam (eThird0 : (Eq Nat third zero)) (lam (countOne : (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero))) (succNotZero zero (succInjective (succ zero) zero (eqTrans Nat (succ (succ zero)) (spernerValuesMarkedEdgeCount first first third) (succ zero) (eqSymm Nat (spernerValuesMarkedEdgeCount first first third) (succ (succ zero)) (eqTrans Nat (spernerValuesMarkedEdgeCount first first third) (spernerValuesMarkedEdgeCount (succ zero) (succ zero) zero) (succ (succ zero)) (spernerValuesMarkedEdgeCountCongruence first first third (succ zero) (succ zero) zero eFirst1 eFirst1 eThird0) (refl Nat (succ (succ zero))))) countOne))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Not (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero)))) (lam (eThird1 : (Eq Nat third (succ zero))) (lam (countOne : (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero))) (zeroNotSucc zero (eqTrans Nat zero (spernerValuesMarkedEdgeCount first first third) (succ zero) (eqSymm Nat (spernerValuesMarkedEdgeCount first first third) zero (eqTrans Nat (spernerValuesMarkedEdgeCount first first third) (spernerValuesMarkedEdgeCount (succ zero) (succ zero) (succ zero)) zero (spernerValuesMarkedEdgeCountCongruence first first third (succ zero) (succ zero) (succ zero) eFirst1 eFirst1 eThird1) (refl Nat zero))) countOne)))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (lam (countOne : (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero))) (zeroNotSucc zero (eqTrans Nat zero (spernerValuesMarkedEdgeCount first first third) (succ zero) (eqSymm Nat (spernerValuesMarkedEdgeCount first first third) zero (eqTrans Nat (spernerValuesMarkedEdgeCount first first third) (spernerValuesMarkedEdgeCount (succ zero) (succ zero) (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first first third (succ zero) (succ zero) (succ (succ zero)) eFirst1 eFirst1 eThird2) (refl Nat zero))) countOne)))) eThirdTail)) thirdCases)) (lam (eFirst2 : (Eq Nat first (succ (succ zero)))) (sumRec (lam (_eThirdCases : (SpernerValueCases third)) (Not (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero)))) (lam (eThird0 : (Eq Nat third zero)) (lam (countOne : (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero))) (zeroNotSucc zero (eqTrans Nat zero (spernerValuesMarkedEdgeCount first first third) (succ zero) (eqSymm Nat (spernerValuesMarkedEdgeCount first first third) zero (eqTrans Nat (spernerValuesMarkedEdgeCount first first third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ (succ zero)) zero) zero (spernerValuesMarkedEdgeCountCongruence first first third (succ (succ zero)) (succ (succ zero)) zero eFirst2 eFirst2 eThird0) (refl Nat zero))) countOne)))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Not (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero)))) (lam (eThird1 : (Eq Nat third (succ zero))) (lam (countOne : (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero))) (zeroNotSucc zero (eqTrans Nat zero (spernerValuesMarkedEdgeCount first first third) (succ zero) (eqSymm Nat (spernerValuesMarkedEdgeCount first first third) zero (eqTrans Nat (spernerValuesMarkedEdgeCount first first third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ (succ zero)) (succ zero)) zero (spernerValuesMarkedEdgeCountCongruence first first third (succ (succ zero)) (succ (succ zero)) (succ zero) eFirst2 eFirst2 eThird1) (refl Nat zero))) countOne)))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (lam (countOne : (Eq Nat (spernerValuesMarkedEdgeCount first first third) (succ zero))) (zeroNotSucc zero (eqTrans Nat zero (spernerValuesMarkedEdgeCount first first third) (succ zero) (eqSymm Nat (spernerValuesMarkedEdgeCount first first third) zero (eqTrans Nat (spernerValuesMarkedEdgeCount first first third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ (succ zero)) (succ (succ zero))) zero (spernerValuesMarkedEdgeCountCongruence first first third (succ (succ zero)) (succ (succ zero)) (succ (succ zero)) eFirst2 eFirst2 eThird2) (refl Nat zero))) countOne)))) eThirdTail)) thirdCases)) eFirstTail)) firstCases))))))

(def spernerValuesMarkedEdgeCountRotate
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat)
    (Eq Nat
      (spernerValuesMarkedEdgeCount first second third)
      (spernerValuesMarkedEdgeCount second third first)))))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (eqTrans Nat
      (spernerValuesMarkedEdgeCount first second third)
      (add
        (add
          (spernerIndicator (SpernerMarkedValues01 second third)
            (spernerMarkedValuesDecision second third))
          (spernerIndicator (SpernerMarkedValues01 third first)
            (spernerMarkedValuesDecision third first)))
        (spernerIndicator (SpernerMarkedValues01 first second)
          (spernerMarkedValuesDecision first second)))
      (spernerValuesMarkedEdgeCount second third first)
      (addComm
        (spernerIndicator (SpernerMarkedValues01 first second)
          (spernerMarkedValuesDecision first second))
        (add
          (spernerIndicator (SpernerMarkedValues01 second third)
            (spernerMarkedValuesDecision second third))
          (spernerIndicator (SpernerMarkedValues01 third first)
            (spernerMarkedValuesDecision third first))))
      (addAssoc
        (spernerIndicator (SpernerMarkedValues01 second third)
          (spernerMarkedValuesDecision second third))
        (spernerIndicator (SpernerMarkedValues01 third first)
          (spernerMarkedValuesDecision third first))
        (spernerIndicator (SpernerMarkedValues01 first second)
          (spernerMarkedValuesDecision first second))))))))

(def spernerValuesCountNotOneIfFirstTwoEqual
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat)
    (pi (firstCases : (SpernerValueCases first))
      (pi (thirdCases : (SpernerValueCases third))
        (pi (same : (Eq Nat first second))
          (Not (Eq Nat
            (spernerValuesMarkedEdgeCount first second third) (succ zero)))))))))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (lam (firstCases : (SpernerValueCases first))
      (lam (thirdCases : (SpernerValueCases third))
        (lam (same : (Eq Nat first second))
          (lam (countOne : (Eq Nat
            (spernerValuesMarkedEdgeCount first second third) (succ zero)))
            (spernerValuesEqualFirstCountNotOne first third firstCases thirdCases
              (eqTrans Nat
                (spernerValuesMarkedEdgeCount first first third)
                (spernerValuesMarkedEdgeCount first second third)
                (succ zero)
                (eqSymm Nat
                  (spernerValuesMarkedEdgeCount first second third)
                  (spernerValuesMarkedEdgeCount first first third)
                  (spernerValuesMarkedEdgeCountCongruence
                    first second third first first third
                    (refl Nat first)
                    (eqSymm Nat first second same)
                    (refl Nat third)))
                countOne))))))))))

(def spernerValuesCountNotOneIfSecondThirdEqual
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat)
    (pi (firstCases : (SpernerValueCases first))
      (pi (secondCases : (SpernerValueCases second))
        (pi (same : (Eq Nat second third))
          (Not (Eq Nat
            (spernerValuesMarkedEdgeCount first second third) (succ zero)))))))))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (lam (firstCases : (SpernerValueCases first))
      (lam (secondCases : (SpernerValueCases second))
        (lam (same : (Eq Nat second third))
          (lam (countOne : (Eq Nat
            (spernerValuesMarkedEdgeCount first second third) (succ zero)))
            (spernerValuesCountNotOneIfFirstTwoEqual second third first secondCases firstCases same
              (eqTrans Nat
                (spernerValuesMarkedEdgeCount second third first)
                (spernerValuesMarkedEdgeCount first second third)
                (succ zero)
                (eqSymm Nat
                  (spernerValuesMarkedEdgeCount first second third)
                  (spernerValuesMarkedEdgeCount second third first)
                  (spernerValuesMarkedEdgeCountRotate first second third))
                countOne))))))))))

(def spernerValuesCountNotOneIfThirdFirstEqual
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat)
    (pi (secondCases : (SpernerValueCases second))
      (pi (thirdCases : (SpernerValueCases third))
        (pi (same : (Eq Nat third first))
          (Not (Eq Nat
            (spernerValuesMarkedEdgeCount first second third) (succ zero)))))))))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (lam (secondCases : (SpernerValueCases second))
      (lam (thirdCases : (SpernerValueCases third))
        (lam (same : (Eq Nat third first))
          (lam (countOne : (Eq Nat
            (spernerValuesMarkedEdgeCount first second third) (succ zero)))
            (spernerValuesCountNotOneIfFirstTwoEqual third first second thirdCases secondCases same
              (eqTrans Nat
                (spernerValuesMarkedEdgeCount third first second)
                (spernerValuesMarkedEdgeCount first second third)
                (succ zero)
                (eqSymm Nat
                  (spernerValuesMarkedEdgeCount first second third)
                  (spernerValuesMarkedEdgeCount third first second)
                  (eqTrans Nat
                    (spernerValuesMarkedEdgeCount first second third)
                    (spernerValuesMarkedEdgeCount second third first)
                    (spernerValuesMarkedEdgeCount third first second)
                    (spernerValuesMarkedEdgeCountRotate first second third)
                    (spernerValuesMarkedEdgeCountRotate second third first)))
                countOne))))))))))

(def spernerValuesCountOneImpliesDistinct
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat)
    (pi (firstCases : (SpernerValueCases first))
      (pi (secondCases : (SpernerValueCases second))
        (pi (thirdCases : (SpernerValueCases third))
          (pi (countOne : (Eq Nat
            (spernerValuesMarkedEdgeCount first second third) (succ zero)))
            (SpernerValuesDistinct first second third))))))))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (lam (firstCases : (SpernerValueCases first))
      (lam (secondCases : (SpernerValueCases second))
        (lam (thirdCases : (SpernerValueCases third))
          (lam (countOne : (Eq Nat
            (spernerValuesMarkedEdgeCount first second third) (succ zero)))
            (pair
              (SpernerValuesDistinct first second third)
              (lam (sameFirst : (Eq Nat first second))
                (spernerValuesCountNotOneIfFirstTwoEqual
                  first second third firstCases thirdCases sameFirst countOne))
              (pair
                (And
                  (Not (Eq Nat second third))
                  (Not (Eq Nat third first)))
                (lam (sameSecond : (Eq Nat second third))
                  (spernerValuesCountNotOneIfSecondThirdEqual
                    first second third firstCases secondCases sameSecond countOne))
                (lam (sameThird : (Eq Nat third first))
                  (spernerValuesCountNotOneIfThirdFirstEqual
                    first second third secondCases thirdCases sameThird countOne))))))))))))

(def spernerValuesDistinctImpliesCountOne
  (pi (first : Nat) (pi (second : Nat) (pi (third : Nat)
    (pi (firstCases : (SpernerValueCases first))
      (pi (secondCases : (SpernerValueCases second))
        (pi (thirdCases : (SpernerValueCases third))
          (pi (distinct : (SpernerValuesDistinct first second third))
            (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)))))))))
  (lam (first : Nat) (lam (second : Nat) (lam (third : Nat)
    (lam (firstCases : (SpernerValueCases first))
      (lam (secondCases : (SpernerValueCases second))
        (lam (thirdCases : (SpernerValueCases third))
          (lam (distinct : (SpernerValuesDistinct first second third))
            (sumRec (lam (_firstCases : (SpernerValueCases first)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eFirst0 : (Eq Nat first zero)) (sumRec (lam (_secondCases : (SpernerValueCases second)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eSecond0 : (Eq Nat second zero)) (sumRec (lam (_thirdCases : (SpernerValueCases third)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird0 : (Eq Nat third zero)) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst distinct) (eqTrans Nat first zero second eFirst0 (eqSymm Nat second zero eSecond0))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_thirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird1 : (Eq Nat third (succ zero))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst distinct) (eqTrans Nat first zero second eFirst0 (eqSymm Nat second zero eSecond0))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst distinct) (eqTrans Nat first zero second eFirst0 (eqSymm Nat second zero eSecond0))))) eThirdTail)) thirdCases)) (lam (eSecondTail : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (sumRec (lam (_secondTailCases : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eSecond1 : (Eq Nat second (succ zero))) (sumRec (lam (_thirdCases : (SpernerValueCases third)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird0 : (Eq Nat third zero)) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((snd (snd distinct)) (eqTrans Nat third zero first eThird0 (eqSymm Nat first zero eFirst0))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_thirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird1 : (Eq Nat third (succ zero))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst (snd distinct)) (eqTrans Nat second (succ zero) third eSecond1 (eqSymm Nat third (succ zero) eThird1))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero (succ zero) (succ (succ zero))) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third zero (succ zero) (succ (succ zero)) eFirst0 eSecond1 eThird2) (refl Nat (succ zero)))) eThirdTail)) thirdCases)) (lam (eSecond2 : (Eq Nat second (succ (succ zero)))) (sumRec (lam (_thirdCases : (SpernerValueCases third)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird0 : (Eq Nat third zero)) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((snd (snd distinct)) (eqTrans Nat third zero first eThird0 (eqSymm Nat first zero eFirst0))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_thirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird1 : (Eq Nat third (succ zero))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount zero (succ (succ zero)) (succ zero)) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third zero (succ (succ zero)) (succ zero) eFirst0 eSecond2 eThird1) (refl Nat (succ zero)))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst (snd distinct)) (eqTrans Nat second (succ (succ zero)) third eSecond2 (eqSymm Nat third (succ (succ zero)) eThird2))))) eThirdTail)) thirdCases)) eSecondTail)) secondCases)) (lam (eFirstTail : (Sum (Eq Nat first (succ zero)) (Eq Nat first (succ (succ zero))))) (sumRec (lam (_firstTailCases : (Sum (Eq Nat first (succ zero)) (Eq Nat first (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eFirst1 : (Eq Nat first (succ zero))) (sumRec (lam (_secondCases : (SpernerValueCases second)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eSecond0 : (Eq Nat second zero)) (sumRec (lam (_thirdCases : (SpernerValueCases third)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird0 : (Eq Nat third zero)) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst (snd distinct)) (eqTrans Nat second zero third eSecond0 (eqSymm Nat third zero eThird0))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_thirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird1 : (Eq Nat third (succ zero))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((snd (snd distinct)) (eqTrans Nat third (succ zero) first eThird1 (eqSymm Nat first (succ zero) eFirst1))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) zero (succ (succ zero))) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) zero (succ (succ zero)) eFirst1 eSecond0 eThird2) (refl Nat (succ zero)))) eThirdTail)) thirdCases)) (lam (eSecondTail : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (sumRec (lam (_secondTailCases : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eSecond1 : (Eq Nat second (succ zero))) (sumRec (lam (_thirdCases : (SpernerValueCases third)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird0 : (Eq Nat third zero)) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst distinct) (eqTrans Nat first (succ zero) second eFirst1 (eqSymm Nat second (succ zero) eSecond1))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_thirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird1 : (Eq Nat third (succ zero))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst distinct) (eqTrans Nat first (succ zero) second eFirst1 (eqSymm Nat second (succ zero) eSecond1))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst distinct) (eqTrans Nat first (succ zero) second eFirst1 (eqSymm Nat second (succ zero) eSecond1))))) eThirdTail)) thirdCases)) (lam (eSecond2 : (Eq Nat second (succ (succ zero)))) (sumRec (lam (_thirdCases : (SpernerValueCases third)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird0 : (Eq Nat third zero)) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ zero) (succ (succ zero)) zero) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third (succ zero) (succ (succ zero)) zero eFirst1 eSecond2 eThird0) (refl Nat (succ zero)))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_thirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird1 : (Eq Nat third (succ zero))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((snd (snd distinct)) (eqTrans Nat third (succ zero) first eThird1 (eqSymm Nat first (succ zero) eFirst1))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst (snd distinct)) (eqTrans Nat second (succ (succ zero)) third eSecond2 (eqSymm Nat third (succ (succ zero)) eThird2))))) eThirdTail)) thirdCases)) eSecondTail)) secondCases)) (lam (eFirst2 : (Eq Nat first (succ (succ zero)))) (sumRec (lam (_secondCases : (SpernerValueCases second)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eSecond0 : (Eq Nat second zero)) (sumRec (lam (_thirdCases : (SpernerValueCases third)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird0 : (Eq Nat third zero)) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst (snd distinct)) (eqTrans Nat second zero third eSecond0 (eqSymm Nat third zero eThird0))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_thirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird1 : (Eq Nat third (succ zero))) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) zero (succ zero)) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) zero (succ zero) eFirst2 eSecond0 eThird1) (refl Nat (succ zero)))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((snd (snd distinct)) (eqTrans Nat third (succ (succ zero)) first eThird2 (eqSymm Nat first (succ (succ zero)) eFirst2))))) eThirdTail)) thirdCases)) (lam (eSecondTail : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (sumRec (lam (_secondTailCases : (Sum (Eq Nat second (succ zero)) (Eq Nat second (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eSecond1 : (Eq Nat second (succ zero))) (sumRec (lam (_thirdCases : (SpernerValueCases third)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird0 : (Eq Nat third zero)) (eqTrans Nat (spernerValuesMarkedEdgeCount first second third) (spernerValuesMarkedEdgeCount (succ (succ zero)) (succ zero) zero) (succ zero) (spernerValuesMarkedEdgeCountCongruence first second third (succ (succ zero)) (succ zero) zero eFirst2 eSecond1 eThird0) (refl Nat (succ zero)))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_thirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird1 : (Eq Nat third (succ zero))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst (snd distinct)) (eqTrans Nat second (succ zero) third eSecond1 (eqSymm Nat third (succ zero) eThird1))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((snd (snd distinct)) (eqTrans Nat third (succ (succ zero)) first eThird2 (eqSymm Nat first (succ (succ zero)) eFirst2))))) eThirdTail)) thirdCases)) (lam (eSecond2 : (Eq Nat second (succ (succ zero)))) (sumRec (lam (_thirdCases : (SpernerValueCases third)) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird0 : (Eq Nat third zero)) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst distinct) (eqTrans Nat first (succ (succ zero)) second eFirst2 (eqSymm Nat second (succ (succ zero)) eSecond2))))) (lam (eThirdTail : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (sumRec (lam (_thirdTailCases : (Sum (Eq Nat third (succ zero)) (Eq Nat third (succ (succ zero))))) (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero))) (lam (eThird1 : (Eq Nat third (succ zero))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst distinct) (eqTrans Nat first (succ (succ zero)) second eFirst2 (eqSymm Nat second (succ (succ zero)) eSecond2))))) (lam (eThird2 : (Eq Nat third (succ (succ zero)))) (emptyRec (Eq Nat (spernerValuesMarkedEdgeCount first second third) (succ zero)) ((fst distinct) (eqTrans Nat first (succ (succ zero)) second eFirst2 (eqSymm Nat second (succ (succ zero)) eSecond2))))) eThirdTail)) thirdCases)) eSecondTail)) secondCases)) eFirstTail)) firstCases)))))))))

(def spernerTriangleMarkedEdgeCount
  (pi (labels : SpernerTriangleLabels) Nat)
  (lam (labels : SpernerTriangleLabels)
    (spernerValuesMarkedEdgeCount
      (spernerColorValue (app labels spernerCornerZero))
      (spernerColorValue (app labels spernerCornerOne))
      (spernerColorValue (app labels spernerCornerTwo))))
)

; A proved proposition has indicator one for any correct decision.
(def spernerIndicatorTrue
  (pi (P : Prop) (pi (decision : (Sum P (Not P)))
    (pi (proof : P)
      (Eq Nat (spernerIndicator P decision) (succ zero)))))
  (lam (P : Prop) (lam (decision : (Sum P (Not P)))
    (lam (proof : P)
      (sumRec
        (lam (caseDecision : (Sum P (Not P)))
          (Eq Nat (spernerIndicator P caseDecision) (succ zero)))
        (lam (_ : P) (refl Nat (succ zero)))
        (lam (refutation : (Not P))
          (emptyRec
            (Eq Nat
              (spernerIndicator P (inr (Sum P (Not P)) refutation))
              (succ zero))
            (refutation proof)))
        decision))))
)

; A proved refutation makes the indicator zero for any correct decision.
(def spernerIndicatorFalse
  (pi (P : Prop) (pi (decision : (Sum P (Not P)))
    (pi (refutation : (Not P))
      (Eq Nat (spernerIndicator P decision) zero))))
  (lam (P : Prop) (lam (decision : (Sum P (Not P)))
    (lam (refutation : (Not P))
      (sumRec
        (lam (caseDecision : (Sum P (Not P)))
          (Eq Nat (spernerIndicator P caseDecision) zero))
        (lam (proof : P)
          (emptyRec
            (Eq Nat
              (spernerIndicator P (inl (Sum P (Not P)) proof)) zero)
            (refutation proof)))
        (lam (_ : (Not P)) (refl Nat zero))
        decision))))
)

; The equality indicator is one when its two numbers are equal.
(def spernerEqIndicatorTrue
  (pi (left : Nat) (pi (right : Nat)
    (pi (same : (Eq Nat left right))
      (Eq Nat
        (spernerIndicator (Eq Nat left right) (eqDec left right))
        (succ zero)))))
  (lam (left : Nat) (lam (right : Nat) (lam (same : (Eq Nat left right))
    (spernerIndicatorTrue
      (Eq Nat left right) (eqDec left right) same))))
)

; The equality indicator is zero when its two numbers are unequal.
(def spernerEqIndicatorFalse
  (pi (left : Nat) (pi (right : Nat)
    (pi (different : (Not (Eq Nat left right)))
      (Eq Nat
        (spernerIndicator (Eq Nat left right) (eqDec left right)) zero))))
  (lam (left : Nat) (lam (right : Nat)
    (lam (different : (Not (Eq Nat left right)))
      (spernerIndicatorFalse
        (Eq Nat left right) (eqDec left right) different))))
)

; Strictly increasing natural numbers cannot be equal.
(def spernerLtNotEqual
  (pi (left : Nat) (pi (right : Nat)
    (pi (less : (Lt left right)) (Not (Eq Nat left right)))))
  (lam (left : Nat) (lam (right : Nat) (lam (less : (Lt left right))
    (lam (same : (Eq Nat left right))
      (ltIrrefl right
        (transportData (lam (value : Nat) (Lt value right))
          left right same less))))))
)

; Replacing the selected number by an equal number preserves its equality
; indicator at every index.
(def spernerEqIndicatorRightCongruence
  (pi (index : Nat) (pi (first : Nat) (pi (second : Nat)
    (pi (same : (Eq Nat first second))
      (Eq Nat
        (spernerIndicator (Eq Nat index first) (eqDec index first))
        (spernerIndicator (Eq Nat index second) (eqDec index second)))))))
  (lam (index : Nat) (lam (first : Nat) (lam (second : Nat)
    (lam (same : (Eq Nat first second))
      (spernerIndicatorIff
        (Eq Nat index first) (Eq Nat index second)
        (eqDec index first) (eqDec index second)
        (lam (indexEqualsFirst : (Eq Nat index first))
          (eqTrans Nat index first second indexEqualsFirst same))
        (lam (indexEqualsSecond : (Eq Nat index second))
          (eqTrans Nat index second first indexEqualsSecond
            (eqSymm Nat first second same))))))))
)

; The identity labeling gives a checked concrete rainbow triangle with one
; marked edge, illustrating the local count used in the parity argument.
(def spernerIdentityTriangleLabels SpernerTriangleLabels
  (lam (color : SpernerColor) color))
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

; Two incidences of the same edge contribute an even marked-edge count.
(def spernerEdgePairContributionEven
  (pi (contribution : Nat)
    (SpernerEven (add contribution contribution)))
  (lam (contribution : Nat)
    (pair (SpernerEven (add contribution contribution))
      contribution (refl Nat (add contribution contribution))))
)
(def spernerMarkedEdgePairEven
  (pi (left : Nat) (pi (right : Nat)
    (SpernerEven
      (add (SpernerMarkedIndicator left right)
        (SpernerMarkedIndicator left right)))))
  (lam (left : Nat) (lam (right : Nat)
    (spernerEdgePairContributionEven
      (SpernerMarkedIndicator left right))))
)
(def spernerEqualContributionsEven
  (pi (first : Nat) (pi (second : Nat)
    (pi (same : (Eq Nat first second))
      (SpernerEven (add first second)))))
  (lam (first : Nat) (lam (second : Nat) (lam (same : (Eq Nat first second))
    (pair (SpernerEven (add first second)) first
      (eqTrans Nat (add first second) (add first first) (add first first)
        (eqSymm Nat (add first first) (add first second)
          (addCongRight first second first same))
        (refl Nat (add first first)))))))
)
(def spernerEqualMarkedIndicatorsEven
  (pi (firstLeft : Nat) (pi (firstRight : Nat)
    (pi (secondLeft : Nat) (pi (secondRight : Nat)
      (pi (same : (Eq Nat
        (SpernerMarkedIndicator firstLeft firstRight)
        (SpernerMarkedIndicator secondLeft secondRight)))
        (SpernerEven
          (add (SpernerMarkedIndicator firstLeft firstRight)
            (SpernerMarkedIndicator secondLeft secondRight))))))))
  (lam (firstLeft : Nat) (lam (firstRight : Nat)
    (lam (secondLeft : Nat) (lam (secondRight : Nat)
      (lam (same : (Eq Nat
        (SpernerMarkedIndicator firstLeft firstRight)
        (SpernerMarkedIndicator secondLeft secondRight)))
        (spernerEqualContributionsEven
          (SpernerMarkedIndicator firstLeft firstRight)
          (SpernerMarkedIndicator secondLeft secondRight)
          same))))))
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

; An equation cannot make an even number equal an odd number. The proof
; inducts on the even half and, in the successor case, removes one successor
; from both sides before applying the induction hypothesis.
(def spernerEvenOddEquationImpossible
  (pi (evenHalf : Nat)
    (pi (oddHalf : Nat)
      (pi (equation : (Eq Nat
        (add evenHalf evenHalf) (succ (add oddHalf oddHalf)))) Empty)))
  (lam (evenHalf : Nat)
    (natRec
      (lam (a : Nat)
        (pi (oddHalf : Nat)
          (pi (equation : (Eq Nat
            (add a a) (succ (add oddHalf oddHalf)))) Empty)))
      (lam (oddHalf : Nat)
        (lam (equation : (Eq Nat zero (succ (add oddHalf oddHalf))))
          (zeroNotSucc (add oddHalf oddHalf) equation)))
      (lam (a : Nat)
        (lam (ih : (pi (oddHalf : Nat)
          (pi (equation : (Eq Nat
            (add a a) (succ (add oddHalf oddHalf)))) Empty)))
          (lam (oddHalf : Nat)
            (lam (equation : (Eq Nat
              (add (succ a) (succ a)) (succ (add oddHalf oddHalf))))
              (let (twiceCancel : (Eq Nat (succ (add a a))
                    (add oddHalf oddHalf)) :=
                (succInjective
                  (succ (add a a)) (add oddHalf oddHalf)
                  (eqTrans Nat
                    (succ (succ (add a a)))
                    (add (succ a) (succ a))
                    (succ (add oddHalf oddHalf))
                    (eqSymm Nat
                      (add (succ a) (succ a))
                      (succ (succ (add a a)))
                      (spernerDoubleSuccessor a))
                    equation)))
                (sumRec
                  (lam (_ : (Sum (Eq Nat oddHalf zero)
                    (Sigma (nextHalf : Nat)
                      (Eq Nat oddHalf (succ nextHalf))))) Empty)
                  (lam (atZero : (Eq Nat oddHalf zero))
                    (succNotZero (add a a)
                      (eqTrans Nat
                        (succ (add a a))
                        (add oddHalf oddHalf) (add zero zero)
                        twiceCancel
                        (congr Nat Nat
                          (lam (number : Nat) (add number number))
                          oddHalf zero atZero))))
                  (lam (atSuccessor :
                    (Sigma (nextHalf : Nat)
                      (Eq Nat oddHalf (succ nextHalf))))
                    (ih (fst atSuccessor)
                      (succInjective (add a a)
                        (succ (add (fst atSuccessor) (fst atSuccessor)))
                        (eqTrans Nat
                          (succ (add a a))
                          (add oddHalf oddHalf)
                          (succ (succ
                            (add (fst atSuccessor) (fst atSuccessor))))
                          twiceCancel
                          (eqTrans Nat
                            (add oddHalf oddHalf)
                            (add (succ (fst atSuccessor))
                              (succ (fst atSuccessor)))
                            (succ (succ
                              (add (fst atSuccessor) (fst atSuccessor))))
                            (congr Nat Nat
                              (lam (number : Nat) (add number number))
                              oddHalf (succ (fst atSuccessor))
                              (snd atSuccessor))
                            (spernerDoubleSuccessor (fst atSuccessor)))))))
                  (natCases oddHalf)))))))
      evenHalf))
)

(def spernerEvenOddImpossible
  (pi (n : Nat) (pi (evenWitness : (SpernerEven n))
    (pi (oddWitness : (SpernerOdd n)) Empty)))
  (lam (n : Nat) (lam (evenWitness : (SpernerEven n))
    (lam (oddWitness : (SpernerOdd n))
      (spernerEvenOddEquationImpossible
        (fst evenWitness) (fst oddWitness)
        (eqTrans Nat
          (add (fst evenWitness) (fst evenWitness)) n
          (succ (add (fst oddWitness) (fst oddWitness)))
          (eqSymm Nat n
            (add (fst evenWitness) (fst evenWitness))
            (snd evenWitness))
          (snd oddWitness))))))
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

; Adding one to an even count makes it odd; adding one to an odd count makes
; it even. These are the arithmetic steps behind counting path transitions.
(def spernerEvenSuccessorOdd
  (pi (n : Nat) (pi (even : (SpernerEven n))
    (SpernerOdd (succ n))))
  (lam (n : Nat) (lam (even : (SpernerEven n))
    (pair (SpernerOdd (succ n)) (fst even)
      (succCong n (add (fst even) (fst even)) (snd even)))))
)
(def spernerOddSuccessorEven
  (pi (n : Nat) (pi (odd : (SpernerOdd n))
    (SpernerEven (succ n))))
  (lam (n : Nat) (lam (odd : (SpernerOdd n))
    (pair (SpernerEven (succ n)) (succ (fst odd))
      (eqTrans Nat
        (succ n) (succ (succ (add (fst odd) (fst odd))))
        (add (succ (fst odd)) (succ (fst odd)))
        (succCong n (succ (add (fst odd) (fst odd))) (snd odd))
        (eqSymm Nat
          (add (succ (fst odd)) (succ (fst odd)))
          (succ (succ (add (fst odd) (fst odd))) )
          (spernerDoubleSuccessor (fst odd)))))))
)

; One path step preserves the previous binary state when labels agree and
; moves to the next label when they differ.
(def spernerBinaryTransitionStep
  (pi (left : Nat) (pi (right : Nat) (pi (previous : Nat)
    (pi (decision : (Sum (Eq Nat left right) (Not (Eq Nat left right)))) Nat))))
  (lam (left : Nat) (lam (right : Nat) (lam (previous : Nat) (lam (decision :
    (Sum (Eq Nat left right) (Not (Eq Nat left right))))
    (sumRec
      (lam (_ : (Sum (Eq Nat left right) (Not (Eq Nat left right)))) Nat)
      (lam (_ : (Eq Nat left right)) previous)
      (lam (_ : (Not (Eq Nat left right))) right)
      decision)))))
)

; The step reaches the next label when its stored state is the current label.
(def spernerBinaryTransitionStepTracksNext
  (pi (left : Nat) (pi (right : Nat) (pi (previous : Nat)
    (pi (decision : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
      (pi (previousIsLeft : (Eq Nat previous left))
        (Eq Nat (spernerBinaryTransitionStep left right previous decision)
          right))))))
  (lam (left : Nat) (lam (right : Nat) (lam (previous : Nat) (lam (decision :
    (Sum (Eq Nat left right) (Not (Eq Nat left right))))
    (lam (previousIsLeft : (Eq Nat previous left))
      (sumRec
        (lam (caseDecision : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
          (Eq Nat
            (spernerBinaryTransitionStep left right previous caseDecision)
            right))
        (lam (same : (Eq Nat left right))
          (eqTrans Nat previous left right previousIsLeft same))
        (lam (_ : (Not (Eq Nat left right))) (refl Nat right))
        decision)))))))

; Accumulate the binary transition state along a finite path.
(def SpernerBinaryTransitionParity
  (pi (labels : (pi (position : Nat) Nat)) (pi (pathLength : Nat) Nat))
  (lam (labels : (pi (position : Nat) Nat)) (lam (pathLength : Nat)
    (natRec
      (lam (_ : Nat) Nat)
      zero
      (lam (position : Nat) (lam (previous : Nat)
        (spernerBinaryTransitionStep
          (labels position) (labels (succ position)) previous
          (eqDec (labels position) (labels (succ position))))))
      pathLength))))

; Count actual changes between consecutive labels. The decision is explicit so
; this count remains constructive in both kernels.
(def spernerTransitionIndicator
  (pi (left : Nat) (pi (right : Nat)
    (pi (decision : (Sum (Eq Nat left right) (Not (Eq Nat left right)))) Nat)))
  (lam (left : Nat) (lam (right : Nat) (lam (decision :
    (Sum (Eq Nat left right) (Not (Eq Nat left right))))
    (sumRec (lam (_ : (Sum (Eq Nat left right) (Not (Eq Nat left right)))) Nat)
      (lam (_ : (Eq Nat left right)) zero)
      (lam (_ : (Not (Eq Nat left right))) (succ zero))
      decision))))
)

; Every path edge contributes exactly zero or one to the transition count.
(def spernerTransitionIndicatorCases
  (pi (left : Nat) (pi (right : Nat)
    (pi (decision : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
      (Sum
        (Eq Nat (spernerTransitionIndicator left right decision) zero)
        (Eq Nat (spernerTransitionIndicator left right decision) (succ zero))))))
  (lam (left : Nat) (lam (right : Nat) (lam (decision :
    (Sum (Eq Nat left right) (Not (Eq Nat left right))))
    (sumRec
      (lam (caseDecision : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
        (Sum
          (Eq Nat (spernerTransitionIndicator left right caseDecision) zero)
          (Eq Nat (spernerTransitionIndicator left right caseDecision) (succ zero))))
      (lam (same : (Eq Nat left right))
        (inl
          (Sum
            (Eq Nat (spernerTransitionIndicator left right
              (inl (Sum (Eq Nat left right) (Not (Eq Nat left right)))
                same)) zero)
            (Eq Nat (spernerTransitionIndicator left right
              (inl (Sum (Eq Nat left right) (Not (Eq Nat left right)))
                same)) (succ zero)))
          (refl Nat zero)))
      (lam (different : (Not (Eq Nat left right)))
        (inr
          (Sum
            (Eq Nat (spernerTransitionIndicator left right
              (inr (Sum (Eq Nat left right) (Not (Eq Nat left right)))
                different)) zero)
            (Eq Nat (spernerTransitionIndicator left right
              (inr (Sum (Eq Nat left right) (Not (Eq Nat left right)))
                different)) (succ zero)))
          (refl Nat (succ zero))))
      decision))))
)

(def SpernerTransitionCount
  (pi (labels : (pi (position : Nat) Nat)) (pi (pathLength : Nat) Nat))
  (lam (labels : (pi (position : Nat) Nat)) (lam (pathLength : Nat)
    (natRec (lam (_ : Nat) Nat) zero
      (lam (position : Nat) (lam (previous : Nat)
        (add previous
          (spernerTransitionIndicator
            (labels position) (labels (succ position))
            (eqDec (labels position) (labels (succ position)))))))
      pathLength))))

; Unfolding the count at the next path length exposes the new edge's
; zero-or-one contribution.
(def spernerTransitionCountStep
  (pi (labels : (pi (position : Nat) Nat)) (pi (pathLength : Nat)
    (Eq Nat
      (SpernerTransitionCount labels (succ pathLength))
      (add (SpernerTransitionCount labels pathLength)
        (spernerTransitionIndicator
          (labels pathLength) (labels (succ pathLength))
          (eqDec (labels pathLength) (labels (succ pathLength))))))))
  (lam (labels : (pi (position : Nat) Nat)) (lam (pathLength : Nat)
    (refl Nat
      (add (SpernerTransitionCount labels pathLength)
        (spernerTransitionIndicator
          (labels pathLength) (labels (succ pathLength))
          (eqDec (labels pathLength) (labels (succ pathLength))))))))
)

; The count either stays the same or increases by one at each path step.
(def spernerTransitionCountStepCases
  (pi (labels : (pi (position : Nat) Nat)) (pi (pathLength : Nat)
    (Sum
      (Eq Nat
        (SpernerTransitionCount labels (succ pathLength))
        (SpernerTransitionCount labels pathLength))
      (Eq Nat
        (SpernerTransitionCount labels (succ pathLength))
        (succ (SpernerTransitionCount labels pathLength))))))
  (lam (labels : (pi (position : Nat) Nat)) (lam (pathLength : Nat)
    (sumRec
      (lam (_ :
        (Sum
          (Eq Nat
            (spernerTransitionIndicator
              (labels pathLength) (labels (succ pathLength))
              (eqDec (labels pathLength) (labels (succ pathLength))))
            zero)
          (Eq Nat
            (spernerTransitionIndicator
              (labels pathLength) (labels (succ pathLength))
              (eqDec (labels pathLength) (labels (succ pathLength))))
            (succ zero))))
        (Sum
          (Eq Nat
            (SpernerTransitionCount labels (succ pathLength))
            (SpernerTransitionCount labels pathLength))
          (Eq Nat
            (SpernerTransitionCount labels (succ pathLength))
            (succ (SpernerTransitionCount labels pathLength)))))
      (lam (indicatorIsZero :
        (Eq Nat
          (spernerTransitionIndicator
            (labels pathLength) (labels (succ pathLength))
            (eqDec (labels pathLength) (labels (succ pathLength))))
          zero))
        (inl
          (Sum
            (Eq Nat
              (SpernerTransitionCount labels (succ pathLength))
              (SpernerTransitionCount labels pathLength))
            (Eq Nat
              (SpernerTransitionCount labels (succ pathLength))
              (succ (SpernerTransitionCount labels pathLength))))
          (eqTrans Nat
            (SpernerTransitionCount labels (succ pathLength))
            (add (SpernerTransitionCount labels pathLength)
              (spernerTransitionIndicator
                (labels pathLength) (labels (succ pathLength))
                (eqDec (labels pathLength) (labels (succ pathLength)))))
            (SpernerTransitionCount labels pathLength)
            (spernerTransitionCountStep labels pathLength)
            (eqTrans Nat
              (add (SpernerTransitionCount labels pathLength)
                (spernerTransitionIndicator
                  (labels pathLength) (labels (succ pathLength))
                  (eqDec (labels pathLength) (labels (succ pathLength)))))
              (add (SpernerTransitionCount labels pathLength) zero)
              (SpernerTransitionCount labels pathLength)
              (addCongRight
                (spernerTransitionIndicator
                  (labels pathLength) (labels (succ pathLength))
                  (eqDec (labels pathLength) (labels (succ pathLength))))
                zero (SpernerTransitionCount labels pathLength)
                indicatorIsZero)
              (addZeroRight (SpernerTransitionCount labels pathLength))))))
      (lam (indicatorIsOne :
        (Eq Nat
          (spernerTransitionIndicator
            (labels pathLength) (labels (succ pathLength))
            (eqDec (labels pathLength) (labels (succ pathLength))))
          (succ zero)))
        (inr
          (Sum
            (Eq Nat
              (SpernerTransitionCount labels (succ pathLength))
              (SpernerTransitionCount labels pathLength))
            (Eq Nat
              (SpernerTransitionCount labels (succ pathLength))
              (succ (SpernerTransitionCount labels pathLength))))
          (eqTrans Nat
            (SpernerTransitionCount labels (succ pathLength))
            (add (SpernerTransitionCount labels pathLength)
              (spernerTransitionIndicator
                (labels pathLength) (labels (succ pathLength))
                (eqDec (labels pathLength) (labels (succ pathLength)))))
            (succ (SpernerTransitionCount labels pathLength))
            (spernerTransitionCountStep labels pathLength)
            (eqTrans Nat
              (add (SpernerTransitionCount labels pathLength)
                (spernerTransitionIndicator
                  (labels pathLength) (labels (succ pathLength))
                  (eqDec (labels pathLength) (labels (succ pathLength)))))
              (add (SpernerTransitionCount labels pathLength) (succ zero))
              (succ (SpernerTransitionCount labels pathLength))
              (addCongRight
                (spernerTransitionIndicator
                  (labels pathLength) (labels (succ pathLength))
                  (eqDec (labels pathLength) (labels (succ pathLength))))
                (succ zero) (SpernerTransitionCount labels pathLength)
                indicatorIsOne)
              (eqTrans Nat
                (add (SpernerTransitionCount labels pathLength) (succ zero))
                (succ (add (SpernerTransitionCount labels pathLength) zero))
                (succ (SpernerTransitionCount labels pathLength))
                (addSuccRight (SpernerTransitionCount labels pathLength) zero)
                (succCong
                  (add (SpernerTransitionCount labels pathLength) zero)
                  (SpernerTransitionCount labels pathLength)
                  (addZeroRight (SpernerTransitionCount labels pathLength))))))))
      (spernerTransitionIndicatorCases
        (labels pathLength) (labels (succ pathLength))
        (eqDec (labels pathLength) (labels (succ pathLength)))))
)))

; The accumulated count never exceeds the number of edges in its path.
(def spernerTransitionCountAtMostLength
  (pi (labels : (pi (position : Nat) Nat)) (pi (pathLength : Nat)
    (Le (SpernerTransitionCount labels pathLength) pathLength)))
  (lam (labels : (pi (position : Nat) Nat)) (lam (pathLength : Nat)
    (natRec
      (lam (length : Nat)
        (Le (SpernerTransitionCount labels length) length))
      (pair (Le zero zero) zero (refl Nat zero))
      (lam (length : Nat)
        (lam (previousBound :
          (Le (SpernerTransitionCount labels length) length))
          (sumRec
            (lam (_ :
              (Sum
                (Eq Nat (SpernerTransitionCount labels (succ length))
                  (SpernerTransitionCount labels length))
                (Eq Nat (SpernerTransitionCount labels (succ length))
                  (succ (SpernerTransitionCount labels length)))))
              (Le (SpernerTransitionCount labels (succ length))
                (succ length)))
            (lam (sameCount :
              (Eq Nat (SpernerTransitionCount labels (succ length))
                (SpernerTransitionCount labels length)))
              (transportData
                (lam (count : Nat) (Le count (succ length)))
                (SpernerTransitionCount labels length)
                (SpernerTransitionCount labels (succ length))
                (eqSymm Nat
                  (SpernerTransitionCount labels (succ length))
                  (SpernerTransitionCount labels length) sameCount)
                (leTrans
                  (SpernerTransitionCount labels length) length (succ length)
                  previousBound (leSelfSucc length))))
            (lam (nextCount :
              (Eq Nat (SpernerTransitionCount labels (succ length))
                (succ (SpernerTransitionCount labels length))))
              (transportData
                (lam (count : Nat) (Le count (succ length)))
                (succ (SpernerTransitionCount labels length))
                (SpernerTransitionCount labels (succ length))
                (eqSymm Nat
                  (SpernerTransitionCount labels (succ length))
                  (succ (SpernerTransitionCount labels length)) nextCount)
                (leSucc (SpernerTransitionCount labels length) length
                  previousBound)))
            (spernerTransitionCountStepCases labels length))))
      pathLength))))

; Equality decides that an edge contributes zero; inequality makes it contribute one.
(def spernerTransitionIndicatorZeroIfSame
  (pi (left : Nat) (pi (right : Nat)
    (pi (same : (Eq Nat left right))
      (Eq Nat
        (spernerTransitionIndicator left right (eqDec left right)) zero))))
  (lam (left : Nat) (lam (right : Nat) (lam (same : (Eq Nat left right))
    (sumRec
      (lam (decision : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
        (Eq Nat (spernerTransitionIndicator left right decision) zero))
      (lam (_ : (Eq Nat left right)) (refl Nat zero))
      (lam (different : (Not (Eq Nat left right)))
        (emptyRec
          (Eq Nat
            (spernerTransitionIndicator left right
              (inr (Sum (Eq Nat left right) (Not (Eq Nat left right))) different))
            zero)
          (different same)))
      (eqDec left right)))))
)

(def spernerTransitionIndicatorOneIfDifferent
  (pi (left : Nat) (pi (right : Nat)
    (pi (different : (Not (Eq Nat left right)))
      (Eq Nat
        (spernerTransitionIndicator left right (eqDec left right))
        (succ zero)))))
  (lam (left : Nat) (lam (right : Nat) (lam (different : (Not (Eq Nat left right)))
    (sumRec
      (lam (decision : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
        (Eq Nat (spernerTransitionIndicator left right decision) (succ zero)))
      (lam (same : (Eq Nat left right))
        (emptyRec
          (Eq Nat
            (spernerTransitionIndicator left right
              (inl (Sum (Eq Nat left right) (Not (Eq Nat left right))) same))
            (succ zero))
          (different same)))
      (lam (_ : (Not (Eq Nat left right))) (refl Nat (succ zero)))
      (eqDec left right)))))
)

(def spernerTransitionCountSameStep
  (pi (labels : (pi (position : Nat) Nat)) (pi (position : Nat)
    (pi (same : (Eq Nat (labels position) (labels (succ position))))
      (Eq Nat
        (SpernerTransitionCount labels (succ position))
        (SpernerTransitionCount labels position)))))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (position : Nat)
      (lam (same : (Eq Nat (labels position) (labels (succ position))))
        (eqTrans Nat
          (SpernerTransitionCount labels (succ position))
          (add (SpernerTransitionCount labels position)
            (spernerTransitionIndicator
              (labels position) (labels (succ position))
              (eqDec (labels position) (labels (succ position)))))
          (SpernerTransitionCount labels position)
          (spernerTransitionCountStep labels position)
          (eqTrans Nat
            (add (SpernerTransitionCount labels position)
              (spernerTransitionIndicator
                (labels position) (labels (succ position))
                (eqDec (labels position) (labels (succ position)))))
            (add (SpernerTransitionCount labels position) zero)
            (SpernerTransitionCount labels position)
            (addCongRight
              (spernerTransitionIndicator
                (labels position) (labels (succ position))
                (eqDec (labels position) (labels (succ position))))
              zero (SpernerTransitionCount labels position)
              (spernerTransitionIndicatorZeroIfSame
                (labels position) (labels (succ position)) same))
            (addZeroRight (SpernerTransitionCount labels position)))))))
)

(def spernerTransitionCountChangedStep
  (pi (labels : (pi (position : Nat) Nat)) (pi (position : Nat)
    (pi (different : (Not (Eq Nat (labels position) (labels (succ position)))))
      (Eq Nat
        (SpernerTransitionCount labels (succ position))
        (succ (SpernerTransitionCount labels position))))))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (position : Nat)
      (lam (different : (Not (Eq Nat (labels position) (labels (succ position)))))
        (eqTrans Nat
          (SpernerTransitionCount labels (succ position))
          (add (SpernerTransitionCount labels position)
            (spernerTransitionIndicator
              (labels position) (labels (succ position))
              (eqDec (labels position) (labels (succ position)))))
          (succ (SpernerTransitionCount labels position))
          (spernerTransitionCountStep labels position)
          (eqTrans Nat
            (add (SpernerTransitionCount labels position)
              (spernerTransitionIndicator
                (labels position) (labels (succ position))
                (eqDec (labels position) (labels (succ position)))))
            (add (SpernerTransitionCount labels position) (succ zero))
            (succ (SpernerTransitionCount labels position))
            (addCongRight
              (spernerTransitionIndicator
                (labels position) (labels (succ position))
                (eqDec (labels position) (labels (succ position))))
              (succ zero) (SpernerTransitionCount labels position)
              (spernerTransitionIndicatorOneIfDifferent
                (labels position) (labels (succ position)) different))
            (eqTrans Nat
              (add (SpernerTransitionCount labels position) (succ zero))
              (succ (add (SpernerTransitionCount labels position) zero))
              (succ (SpernerTransitionCount labels position))
              (addSuccRight (SpernerTransitionCount labels position) zero)
              (succCong
                (add (SpernerTransitionCount labels position) zero)
                (SpernerTransitionCount labels position)
                (addZeroRight (SpernerTransitionCount labels position)))))))))
)

(def spernerEvenTransport
  (pi (from : Nat) (pi (to : Nat)
    (pi (same : (Eq Nat from to))
      (pi (even : (SpernerEven from)) (SpernerEven to)))))
  (lam (from : Nat) (lam (to : Nat)
    (lam (same : (Eq Nat from to)) (lam (even : (SpernerEven from))
      (transportData (lam (number : Nat) (SpernerEven number))
        from to same even)))))
)

(def spernerOddTransport
  (pi (from : Nat) (pi (to : Nat)
    (pi (same : (Eq Nat from to))
      (pi (odd : (SpernerOdd from)) (SpernerOdd to)))))
  (lam (from : Nat) (lam (to : Nat)
    (lam (same : (Eq Nat from to)) (lam (odd : (SpernerOdd from))
      (transportData (lam (number : Nat) (SpernerOdd number))
        from to same odd)))))
)

(def spernerZeroOneEqualitiesImpossible
  (pi (number : Nat)
    (pi (isZero : (Eq Nat number zero))
      (pi (isOne : (Eq Nat number (succ zero))) Empty)))
  (lam (number : Nat) (lam (isZero : (Eq Nat number zero))
    (lam (isOne : (Eq Nat number (succ zero)))
      (zeroNotSucc zero
        (eqTrans Nat zero number (succ zero)
          (eqSymm Nat number zero isZero) isOne)))))
)

(def spernerOneZeroEqualitiesImpossible
  (pi (number : Nat)
    (pi (isOne : (Eq Nat number (succ zero)))
      (pi (isZero : (Eq Nat number zero)) Empty)))
  (lam (number : Nat) (lam (isOne : (Eq Nat number (succ zero)))
    (lam (isZero : (Eq Nat number zero))
      (succNotZero zero
        (eqTrans Nat (succ zero) number zero
          (eqSymm Nat number (succ zero) isOne) isZero)))))
)

(def SpernerBinaryValue (pi (number : Nat) Prop)
  (lam (number : Nat)
    (Sum (Eq Nat number zero) (Eq Nat number (succ zero))))
)

(def SpernerBinarySequence
  (pi (labels : (pi (position : Nat) Nat)) Prop)
  (lam (labels : (pi (position : Nat) Nat))
    (pi (position : Nat) (SpernerBinaryValue (labels position))))
)

(def SpernerCountParityMatchesLabel
  (pi (labels : (pi (position : Nat) Nat)) (pi (pathLength : Nat) (Type 0)))
  (lam (labels : (pi (position : Nat) Nat)) (lam (pathLength : Nat)
    (Sum
      (Sigma (labelIsZero : (Eq Nat (labels pathLength) zero))
        (SpernerEven (SpernerTransitionCount labels pathLength)))
      (Sigma (labelIsOne : (Eq Nat (labels pathLength) (succ zero)))
        (SpernerOdd (SpernerTransitionCount labels pathLength))))))
)

(def spernerCountParityAtZero
  (pi (labels : (pi (position : Nat) Nat))
    (pi (startsAtZero : (Eq Nat (labels zero) zero))
      (SpernerCountParityMatchesLabel labels zero)))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (startsAtZero : (Eq Nat (labels zero) zero))
      (inl
        (SpernerCountParityMatchesLabel labels zero)
        (pair
          (Sigma (labelIsZero : (Eq Nat (labels zero) zero))
            (SpernerEven (SpernerTransitionCount labels zero)))
          startsAtZero
          (pair (SpernerEven zero) zero (refl Nat zero))))))
)

(def spernerCountParitySameLabelStep
  (pi (labels : (pi (position : Nat) Nat)) (pi (position : Nat)
    (pi (same : (Eq Nat (labels position) (labels (succ position))))
      (pi (previous : (SpernerCountParityMatchesLabel labels position))
        (SpernerCountParityMatchesLabel labels (succ position))))))
  (lam (labels : (pi (position : Nat) Nat)) (lam (position : Nat)
    (lam (same : (Eq Nat (labels position) (labels (succ position))))
      (lam (previous : (SpernerCountParityMatchesLabel labels position))
        (sumRec
          (lam (_ : (SpernerCountParityMatchesLabel labels position))
            (SpernerCountParityMatchesLabel labels (succ position)))
          (lam (evenCase :
            (Sigma (labelIsZero : (Eq Nat (labels position) zero))
              (SpernerEven (SpernerTransitionCount labels position))))
            (inl
              (SpernerCountParityMatchesLabel labels (succ position))
              (pair
                (Sigma (labelIsZero : (Eq Nat (labels (succ position)) zero))
                  (SpernerEven (SpernerTransitionCount labels (succ position))))
                (eqTrans Nat (labels (succ position)) (labels position) zero
                  (eqSymm Nat (labels position) (labels (succ position)) same)
                  (fst evenCase))
                (spernerEvenTransport
                  (SpernerTransitionCount labels position)
                  (SpernerTransitionCount labels (succ position))
                  (eqSymm Nat
                    (SpernerTransitionCount labels (succ position))
                    (SpernerTransitionCount labels position)
                    (spernerTransitionCountSameStep labels position same))
                  (snd evenCase)))))
          (lam (oddCase :
            (Sigma (labelIsOne : (Eq Nat (labels position) (succ zero)))
              (SpernerOdd (SpernerTransitionCount labels position))))
            (inr
              (SpernerCountParityMatchesLabel labels (succ position))
              (pair
                (Sigma (labelIsOne : (Eq Nat (labels (succ position)) (succ zero)))
                  (SpernerOdd (SpernerTransitionCount labels (succ position))))
                (eqTrans Nat (labels (succ position)) (labels position) (succ zero)
                  (eqSymm Nat (labels position) (labels (succ position)) same)
                  (fst oddCase))
                (spernerOddTransport
                  (SpernerTransitionCount labels position)
                  (SpernerTransitionCount labels (succ position))
                  (eqSymm Nat
                    (SpernerTransitionCount labels (succ position))
                    (SpernerTransitionCount labels position)
                    (spernerTransitionCountSameStep labels position same))
                  (snd oddCase)))))
          previous))))))

(def spernerZeroToOneLabelsDifferent
  (pi (left : Nat) (pi (right : Nat)
    (pi (leftIsZero : (Eq Nat left zero))
      (pi (rightIsOne : (Eq Nat right (succ zero)))
        (Not (Eq Nat left right))))))
  (lam (left : Nat) (lam (right : Nat)
    (lam (leftIsZero : (Eq Nat left zero))
      (lam (rightIsOne : (Eq Nat right (succ zero)))
        (lam (same : (Eq Nat left right))
          (spernerZeroOneEqualitiesImpossible left leftIsZero
            (eqTrans Nat left right (succ zero) same rightIsOne)))))))
)

(def spernerOneToZeroLabelsDifferent
  (pi (left : Nat) (pi (right : Nat)
    (pi (leftIsOne : (Eq Nat left (succ zero)))
      (pi (rightIsZero : (Eq Nat right zero))
        (Not (Eq Nat left right))))))
  (lam (left : Nat) (lam (right : Nat)
    (lam (leftIsOne : (Eq Nat left (succ zero)))
      (lam (rightIsZero : (Eq Nat right zero))
        (lam (same : (Eq Nat left right))
          (spernerOneZeroEqualitiesImpossible left leftIsOne
            (eqTrans Nat left right zero same rightIsZero)))))))
)

(def spernerCountParityUpLabelStep
  (pi (labels : (pi (position : Nat) Nat)) (pi (position : Nat)
    (pi (up : (And
      (Eq Nat (labels position) zero)
      (Eq Nat (labels (succ position)) (succ zero))))
      (pi (previous : (SpernerCountParityMatchesLabel labels position))
        (SpernerCountParityMatchesLabel labels (succ position))))))
  (lam (labels : (pi (position : Nat) Nat)) (lam (position : Nat)
    (lam (up : (And
      (Eq Nat (labels position) zero)
      (Eq Nat (labels (succ position)) (succ zero))))
      (lam (previous : (SpernerCountParityMatchesLabel labels position))
        (sumRec
          (lam (_ : (SpernerCountParityMatchesLabel labels position))
            (SpernerCountParityMatchesLabel labels (succ position)))
          (lam (evenCase :
            (Sigma (labelIsZero : (Eq Nat (labels position) zero))
              (SpernerEven (SpernerTransitionCount labels position))))
            (inr
              (SpernerCountParityMatchesLabel labels (succ position))
              (pair
                (Sigma (labelIsOne :
                  (Eq Nat (labels (succ position)) (succ zero)))
                  (SpernerOdd (SpernerTransitionCount labels (succ position))))
                (snd up)
                (spernerOddTransport
                  (succ (SpernerTransitionCount labels position))
                  (SpernerTransitionCount labels (succ position))
                  (eqSymm Nat
                    (SpernerTransitionCount labels (succ position))
                    (succ (SpernerTransitionCount labels position))
                    (spernerTransitionCountChangedStep
                      labels position
                      (spernerZeroToOneLabelsDifferent
                        (labels position) (labels (succ position))
                        (fst up) (snd up))))
                  (spernerEvenSuccessorOdd
                    (SpernerTransitionCount labels position)
                    (snd evenCase))))))
          (lam (oddCase :
            (Sigma (labelIsOne : (Eq Nat (labels position) (succ zero)))
              (SpernerOdd (SpernerTransitionCount labels position))))
            (emptyRec
              (SpernerCountParityMatchesLabel labels (succ position))
              (spernerZeroOneEqualitiesImpossible
                (labels position) (fst up) (fst oddCase))))
          previous)))))
)

(def spernerCountParityDownLabelStep
  (pi (labels : (pi (position : Nat) Nat)) (pi (position : Nat)
    (pi (down : (And
      (Eq Nat (labels position) (succ zero))
      (Eq Nat (labels (succ position)) zero)))
      (pi (previous : (SpernerCountParityMatchesLabel labels position))
        (SpernerCountParityMatchesLabel labels (succ position))))))
  (lam (labels : (pi (position : Nat) Nat)) (lam (position : Nat)
    (lam (down : (And
      (Eq Nat (labels position) (succ zero))
      (Eq Nat (labels (succ position)) zero)))
      (lam (previous : (SpernerCountParityMatchesLabel labels position))
        (sumRec
          (lam (_ : (SpernerCountParityMatchesLabel labels position))
            (SpernerCountParityMatchesLabel labels (succ position)))
          (lam (evenCase :
            (Sigma (labelIsZero : (Eq Nat (labels position) zero))
              (SpernerEven (SpernerTransitionCount labels position))))
            (emptyRec
              (SpernerCountParityMatchesLabel labels (succ position))
              (spernerOneZeroEqualitiesImpossible
                (labels position) (fst down) (fst evenCase))))
          (lam (oddCase :
            (Sigma (labelIsOne : (Eq Nat (labels position) (succ zero)))
              (SpernerOdd (SpernerTransitionCount labels position))))
            (inl
              (SpernerCountParityMatchesLabel labels (succ position))
              (pair
                (Sigma (labelIsZero :
                  (Eq Nat (labels (succ position)) zero))
                  (SpernerEven
                    (SpernerTransitionCount labels (succ position))))
                (snd down)
                (spernerEvenTransport
                  (succ (SpernerTransitionCount labels position))
                  (SpernerTransitionCount labels (succ position))
                  (eqSymm Nat
                    (SpernerTransitionCount labels (succ position))
                    (succ (SpernerTransitionCount labels position))
                    (spernerTransitionCountChangedStep
                      labels position
                      (spernerOneToZeroLabelsDifferent
                        (labels position) (labels (succ position))
                        (fst down) (snd down))))
                  (spernerOddSuccessorEven
                    (SpernerTransitionCount labels position)
                    (snd oddCase))))))
          previous)))))
)

; Induction proves that the accumulated state equals the current path label.
(def spernerBinaryTransitionParityTracksLabel
  (pi (labels : (pi (position : Nat) Nat))
    (pi (startsAtZero : (Eq Nat (labels zero) zero))
      (pi (pathLength : Nat)
        (Eq Nat (SpernerBinaryTransitionParity labels pathLength)
          (labels pathLength)))))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (startsAtZero : (Eq Nat (labels zero) zero))
      (lam (pathLength : Nat)
        (natRec
          (lam (position : Nat)
            (Eq Nat
              (SpernerBinaryTransitionParity labels position)
              (labels position)))
          (eqSymm Nat (labels zero) zero startsAtZero)
          (lam (position : Nat)
            (lam (previousIsCurrent : (Eq Nat
              (SpernerBinaryTransitionParity labels position)
              (labels position)))
              (spernerBinaryTransitionStepTracksNext
                (labels position) (labels (succ position))
                (SpernerBinaryTransitionParity labels position)
                (eqDec (labels position) (labels (succ position)))
                previousIsCurrent)))
          pathLength)))))

; Distinct binary labels are exactly the two possible direction changes.
(def spernerBinaryUnequalLabelsAlternate
  (pi (left : Nat) (pi (right : Nat)
    (pi (leftBinary :
      (Sum (Eq Nat left zero) (Eq Nat left (succ zero))))
      (pi (rightBinary :
        (Sum (Eq Nat right zero) (Eq Nat right (succ zero))))
        (pi (different : (Not (Eq Nat left right)))
          (Sum
            (And (Eq Nat left zero) (Eq Nat right (succ zero)))
            (And (Eq Nat left (succ zero)) (Eq Nat right zero))))))))
  (lam (left : Nat) (lam (right : Nat)
    (lam (leftBinary :
      (Sum (Eq Nat left zero) (Eq Nat left (succ zero))))
      (lam (rightBinary :
        (Sum (Eq Nat right zero) (Eq Nat right (succ zero))))
        (lam (different : (Not (Eq Nat left right)))
          (sumRec
            (lam (_ : (Sum (Eq Nat left zero) (Eq Nat left (succ zero))))
              (Sum
                (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                (And (Eq Nat left (succ zero)) (Eq Nat right zero))))
            (lam (leftZero : (Eq Nat left zero))
              (sumRec
                (lam (_ : (Sum (Eq Nat right zero) (Eq Nat right (succ zero))))
                  (Sum
                    (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                    (And (Eq Nat left (succ zero)) (Eq Nat right zero))))
                (lam (rightZero : (Eq Nat right zero))
                  (emptyRec
                    (Sum
                      (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                      (And (Eq Nat left (succ zero)) (Eq Nat right zero)))
                    (different
                      (eqTrans Nat left zero right leftZero
                        (eqSymm Nat right zero rightZero)))))
                (lam (rightOne : (Eq Nat right (succ zero)))
                  (inl
                    (Sum
                      (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                      (And (Eq Nat left (succ zero)) (Eq Nat right zero)))
                    (pair
                      (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                      leftZero rightOne)))
                rightBinary))
            (lam (leftOne : (Eq Nat left (succ zero)))
              (sumRec
                (lam (_ : (Sum (Eq Nat right zero) (Eq Nat right (succ zero))))
                  (Sum
                    (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                    (And (Eq Nat left (succ zero)) (Eq Nat right zero))))
                (lam (rightZero : (Eq Nat right zero))
                  (inr
                    (Sum
                      (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                      (And (Eq Nat left (succ zero)) (Eq Nat right zero)))
                    (pair
                      (And (Eq Nat left (succ zero)) (Eq Nat right zero))
                      leftOne rightZero)))
                (lam (rightOne : (Eq Nat right (succ zero)))
                  (emptyRec
                    (Sum
                      (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                      (And (Eq Nat left (succ zero)) (Eq Nat right zero)))
                    (different
                      (eqTrans Nat left (succ zero) right leftOne
                        (eqSymm Nat right (succ zero) rightOne)))))
                rightBinary))
            leftBinary)))))))

(def spernerNotEqualDecisionFromEqualityDecision
  (pi (left : Nat) (pi (right : Nat)
    (pi (decision : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
      (Sum (Not (Eq Nat left right))
        (Not (Not (Eq Nat left right)))))))
  (lam (left : Nat) (lam (right : Nat)
    (lam (decision : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
      (sumRec
      (lam (_ : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
        (Sum (Not (Eq Nat left right))
          (Not (Not (Eq Nat left right)))))
      (lam (same : (Eq Nat left right))
        (inr (Sum (Not (Eq Nat left right))
          (Not (Not (Eq Nat left right))))
          (lam (different : (Not (Eq Nat left right)))
            (different same))))
      (lam (different : (Not (Eq Nat left right)))
        (inl (Sum (Not (Eq Nat left right))
          (Not (Not (Eq Nat left right)))) different))
      decision))))
)

(def spernerNotEqualDecision
  (pi (left : Nat) (pi (right : Nat)
    (Sum (Not (Eq Nat left right))
      (Not (Not (Eq Nat left right))))))
  (lam (left : Nat) (lam (right : Nat)
    (spernerNotEqualDecisionFromEqualityDecision
      left right (eqDec left right))))
)

(def spernerTransitionIndicatorAsNotEqualityIndicator
  (pi (left : Nat) (pi (right : Nat)
    (Eq Nat
      (spernerTransitionIndicator left right (eqDec left right))
      (spernerIndicator (Not (Eq Nat left right))
        (spernerNotEqualDecision left right)))))
  (lam (left : Nat) (lam (right : Nat)
    (sumRec
      (lam (decision : (Sum (Eq Nat left right) (Not (Eq Nat left right))))
        (Eq Nat
          (spernerTransitionIndicator left right decision)
          (spernerIndicator (Not (Eq Nat left right))
            (spernerNotEqualDecisionFromEqualityDecision
              left right decision))))
      (lam (_ : (Eq Nat left right)) (refl Nat zero))
      (lam (_ : (Not (Eq Nat left right))) (refl Nat (succ zero)))
      (eqDec left right))))
)

(def spernerMarkedIndicatorEqualsTransitionForBinaryValues
  (pi (left : Nat) (pi (right : Nat)
    (pi (leftBinary : (SpernerBinaryValue left))
      (pi (rightBinary : (SpernerBinaryValue right))
        (Eq Nat
          (SpernerMarkedIndicator left right)
          (spernerTransitionIndicator left right (eqDec left right)))))))
  (lam (left : Nat) (lam (right : Nat)
    (lam (leftBinary : (SpernerBinaryValue left))
      (lam (rightBinary : (SpernerBinaryValue right))
        (eqTrans Nat
          (SpernerMarkedIndicator left right)
          (spernerIndicator (Not (Eq Nat left right))
            (spernerNotEqualDecision left right))
          (spernerTransitionIndicator left right (eqDec left right))
          (spernerIndicatorIff
            (SpernerMarkedValues01 left right)
            (Not (Eq Nat left right))
            (spernerMarkedValuesDecision left right)
            (spernerNotEqualDecision left right)
            (lam (marked : (SpernerMarkedValues01 left right))
              (lam (same : (Eq Nat left right))
                (sumRec
                  (lam (_ : (SpernerMarkedValues01 left right)) Empty)
                  (lam (zeroOne :
                    (And (Eq Nat left zero) (Eq Nat right (succ zero))))
                    (spernerZeroOneEqualitiesImpossible
                      left (fst zeroOne)
                      (eqTrans Nat left right (succ zero) same
                        (snd zeroOne))))
                  (lam (oneZero :
                    (And (Eq Nat left (succ zero)) (Eq Nat right zero)))
                    (spernerOneZeroEqualitiesImpossible
                      left (fst oneZero)
                      (eqTrans Nat left right zero same
                        (snd oneZero))))
                  marked)))
            (lam (different : (Not (Eq Nat left right)))
              (sumRec
                (lam (_ : (Sum
                  (Eq Nat left zero) (Eq Nat left (succ zero))))
                  (SpernerMarkedValues01 left right))
                (lam (leftZero : (Eq Nat left zero))
                  (sumRec
                    (lam (_ : (Sum
                      (Eq Nat right zero) (Eq Nat right (succ zero))))
                      (SpernerMarkedValues01 left right))
                    (lam (rightZero : (Eq Nat right zero))
                      (emptyRec (SpernerMarkedValues01 left right)
                        (different
                          (eqTrans Nat left zero right leftZero
                            (eqSymm Nat right zero rightZero)))))
                    (lam (rightOne : (Eq Nat right (succ zero)))
                      (inl (Or
                        (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                        (And (Eq Nat left (succ zero)) (Eq Nat right zero)))
                        (pair (And (Eq Nat left zero)
                          (Eq Nat right (succ zero))) leftZero rightOne)))
                    rightBinary))
                (lam (leftOne : (Eq Nat left (succ zero)))
                  (sumRec
                    (lam (_ : (Sum
                      (Eq Nat right zero) (Eq Nat right (succ zero))))
                      (SpernerMarkedValues01 left right))
                    (lam (rightZero : (Eq Nat right zero))
                      (inr (Or
                        (And (Eq Nat left zero) (Eq Nat right (succ zero)))
                        (And (Eq Nat left (succ zero)) (Eq Nat right zero)))
                        (pair (And (Eq Nat left (succ zero))
                          (Eq Nat right zero)) leftOne rightZero)))
                    (lam (rightOne : (Eq Nat right (succ zero)))
                      (emptyRec (SpernerMarkedValues01 left right)
                        (different
                          (eqTrans Nat left (succ zero) right leftOne
                            (eqSymm Nat right (succ zero) rightOne)))))
                    rightBinary))
                leftBinary)))
          (eqSymm Nat
            (spernerTransitionIndicator left right (eqDec left right))
            (spernerIndicator (Not (Eq Nat left right))
              (spernerNotEqualDecision left right))
            (spernerTransitionIndicatorAsNotEqualityIndicator
              left right)))))))
)

; A binary side path from color zero to color one has odd transition parity.
(def spernerCountParityTracksBinaryLabel
  (pi (labels : (pi (position : Nat) Nat))
    (pi (binary : (SpernerBinarySequence labels))
      (pi (startsAtZero : (Eq Nat (labels zero) zero))
        (pi (pathLength : Nat)
          (SpernerCountParityMatchesLabel labels pathLength)))))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (binary : (SpernerBinarySequence labels))
      (lam (startsAtZero : (Eq Nat (labels zero) zero))
        (lam (pathLength : Nat)
          (natRec
            (lam (position : Nat)
              (SpernerCountParityMatchesLabel labels position))
            (spernerCountParityAtZero labels startsAtZero)
            (lam (position : Nat)
              (lam (previous :
                (SpernerCountParityMatchesLabel labels position))
                (sumRec
                  (lam (_ :
                    (Sum
                      (Eq Nat (labels position) (labels (succ position)))
                      (Not (Eq Nat (labels position) (labels (succ position))))))
                    (SpernerCountParityMatchesLabel labels (succ position)))
                  (lam (same :
                    (Eq Nat (labels position) (labels (succ position))))
                    (spernerCountParitySameLabelStep
                      labels position same previous))
                  (lam (different :
                    (Not (Eq Nat (labels position) (labels (succ position)))))
                    (sumRec
                      (lam (_ :
                        (Sum
                          (And (Eq Nat (labels position) zero)
                            (Eq Nat (labels (succ position)) (succ zero)))
                          (And (Eq Nat (labels position) (succ zero))
                            (Eq Nat (labels (succ position)) zero))))
                        (SpernerCountParityMatchesLabel labels (succ position)))
                      (lam (up :
                        (And (Eq Nat (labels position) zero)
                          (Eq Nat (labels (succ position)) (succ zero))))
                        (spernerCountParityUpLabelStep
                          labels position up previous))
                      (lam (down :
                        (And (Eq Nat (labels position) (succ zero))
                          (Eq Nat (labels (succ position)) zero)))
                        (spernerCountParityDownLabelStep
                          labels position down previous))
                      (spernerBinaryUnequalLabelsAlternate
                        (labels position) (labels (succ position))
                        (binary position) (binary (succ position)) different)))
                  (eqDec (labels position) (labels (succ position))))))
            pathLength)))))
)

(def spernerTransitionCountOddFromBinaryPath
  (pi (labels : (pi (position : Nat) Nat))
    (pi (binary : (SpernerBinarySequence labels))
      (pi (startsAtZero : (Eq Nat (labels zero) zero))
        (pi (pathLength : Nat)
          (pi (endsAtOne : (Eq Nat (labels pathLength) (succ zero)))
            (SpernerOdd (SpernerTransitionCount labels pathLength)))))))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (binary : (SpernerBinarySequence labels))
      (lam (startsAtZero : (Eq Nat (labels zero) zero))
        (lam (pathLength : Nat)
          (lam (endsAtOne : (Eq Nat (labels pathLength) (succ zero)))
            (sumRec
              (lam (_ : (SpernerCountParityMatchesLabel labels pathLength))
                (SpernerOdd (SpernerTransitionCount labels pathLength)))
              (lam (evenCase :
                (Sigma (labelIsZero : (Eq Nat (labels pathLength) zero))
                  (SpernerEven (SpernerTransitionCount labels pathLength))))
                (emptyRec
                  (SpernerOdd (SpernerTransitionCount labels pathLength))
                  (spernerZeroOneEqualitiesImpossible
                    (labels pathLength) (fst evenCase) endsAtOne)))
              (lam (oddCase :
                (Sigma (labelIsOne :
                  (Eq Nat (labels pathLength) (succ zero)))
                  (SpernerOdd (SpernerTransitionCount labels pathLength))))
                (snd oddCase))
              (spernerCountParityTracksBinaryLabel
                labels binary startsAtZero pathLength)))))))
)

(def SpernerBinaryPrefix
  (pi (labels : (pi (position : Nat) Nat))
    (pi (pathLength : Nat) Prop))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (pathLength : Nat)
      (pi (position : Nat)
        (pi (bound : (Le position pathLength))
          (SpernerBinaryValue (labels position))))))
)

(def spernerCountParityTracksBinaryPrefix
  (pi (labels : (pi (position : Nat) Nat))
    (pi (startsAtZero : (Eq Nat (labels zero) zero))
      (pi (pathLength : Nat)
        (pi (binaryPrefix : (SpernerBinaryPrefix labels pathLength))
          (SpernerCountParityMatchesLabel labels pathLength)))))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (startsAtZero : (Eq Nat (labels zero) zero))
      (lam (pathLength : Nat)
        (lam (binaryPrefix : (SpernerBinaryPrefix labels pathLength))
          ((natRec
          (lam (length : Nat)
            (pi (binaryPrefix : (SpernerBinaryPrefix labels length))
              (SpernerCountParityMatchesLabel labels length)))
          (lam (_ : (SpernerBinaryPrefix labels zero))
            (spernerCountParityAtZero labels startsAtZero))
          (lam (length : Nat)
            (lam (previous :
              (pi (binaryPrefix : (SpernerBinaryPrefix labels length))
                (SpernerCountParityMatchesLabel labels length)))
              (lam (binaryPrefix :
                (SpernerBinaryPrefix labels (succ length)))
                (sumRec
                  (lam (_ :
                    (Sum
                      (Eq Nat (labels length) (labels (succ length)))
                      (Not (Eq Nat (labels length) (labels (succ length))))))
                    (SpernerCountParityMatchesLabel labels (succ length)))
                  (lam (same :
                    (Eq Nat (labels length) (labels (succ length))))
                    (spernerCountParitySameLabelStep
                      labels length same
                      (previous
                        (lam (position : Nat)
                          (lam (bound : (Le position length))
                            (binaryPrefix position
                              (leTrans position length (succ length)
                                bound (leSelfSucc length)))))
                        )))
                  (lam (different :
                    (Not (Eq Nat (labels length) (labels (succ length)))))
                    (sumRec
                      (lam (_ :
                        (Sum
                          (And (Eq Nat (labels length) zero)
                            (Eq Nat (labels (succ length)) (succ zero)))
                          (And (Eq Nat (labels length) (succ zero))
                            (Eq Nat (labels (succ length)) zero))))
                        (SpernerCountParityMatchesLabel labels (succ length)))
                      (lam (up :
                        (And (Eq Nat (labels length) zero)
                          (Eq Nat (labels (succ length)) (succ zero))))
                        (spernerCountParityUpLabelStep
                          labels length up
                          (previous
                            (lam (position : Nat)
                              (lam (bound : (Le position length))
                                (binaryPrefix position
                                  (leTrans position length (succ length)
                                    bound (leSelfSucc length))))))))
                      (lam (down :
                        (And (Eq Nat (labels length) (succ zero))
                          (Eq Nat (labels (succ length)) zero)))
                        (spernerCountParityDownLabelStep
                          labels length down
                          (previous
                            (lam (position : Nat)
                              (lam (bound : (Le position length))
                                (binaryPrefix position
                                  (leTrans position length (succ length)
                                    bound (leSelfSucc length))))))))
                      (spernerBinaryUnequalLabelsAlternate
                        (labels length) (labels (succ length))
                        (binaryPrefix length (leSelfSucc length))
                        (binaryPrefix (succ length) (leRefl (succ length)))
                        different)))
                  (eqDec (labels length) (labels (succ length)))))))
          pathLength) binaryPrefix)))))
)

(def spernerTransitionCountOddFromBinaryPrefix
  (pi (labels : (pi (position : Nat) Nat))
    (pi (startsAtZero : (Eq Nat (labels zero) zero))
      (pi (pathLength : Nat)
        (pi (binaryPrefix : (SpernerBinaryPrefix labels pathLength))
          (pi (endsAtOne : (Eq Nat (labels pathLength) (succ zero)))
            (SpernerOdd (SpernerTransitionCount labels pathLength)))))))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (startsAtZero : (Eq Nat (labels zero) zero))
      (lam (pathLength : Nat)
        (lam (binaryPrefix : (SpernerBinaryPrefix labels pathLength))
          (lam (endsAtOne : (Eq Nat (labels pathLength) (succ zero)))
            (sumRec
              (lam (_ : (SpernerCountParityMatchesLabel labels pathLength))
                (SpernerOdd (SpernerTransitionCount labels pathLength)))
              (lam (evenCase :
                (Sigma (labelIsZero : (Eq Nat (labels pathLength) zero))
                  (SpernerEven (SpernerTransitionCount labels pathLength))))
                (emptyRec
                  (SpernerOdd (SpernerTransitionCount labels pathLength))
                  (spernerZeroOneEqualitiesImpossible
                    (labels pathLength) (fst evenCase) endsAtOne)))
              (lam (oddCase :
                (Sigma (labelIsOne :
                  (Eq Nat (labels pathLength) (succ zero)))
                  (SpernerOdd (SpernerTransitionCount labels pathLength))))
                (snd oddCase))
              (spernerCountParityTracksBinaryPrefix
                labels startsAtZero pathLength binaryPrefix)))))))
)

(def spernerBinaryPathTransitionParityIsOdd
  (pi (labels : (pi (position : Nat) Nat))
    (pi (pathLength : Nat)
      (pi (binary : (pi (position : (Fin (succ pathLength)))
        (Sum (Eq Nat (labels (finValue (succ pathLength) position)) zero)
          (Eq Nat (labels (finValue (succ pathLength) position)) (succ zero)))))
        (pi (startsAtZero : (Eq Nat (labels zero) zero))
          (pi (endsAtOne : (Eq Nat (labels pathLength) (succ zero)))
            (Eq Nat (SpernerBinaryTransitionParity labels pathLength)
              (succ zero)))))))
  (lam (labels : (pi (position : Nat) Nat))
    (lam (pathLength : Nat)
      (lam (binary : (pi (position : (Fin (succ pathLength)))
        (Sum (Eq Nat (labels (finValue (succ pathLength) position)) zero)
          (Eq Nat (labels (finValue (succ pathLength) position)) (succ zero)))))
        (lam (startsAtZero : (Eq Nat (labels zero) zero))
          (lam (endsAtOne : (Eq Nat (labels pathLength) (succ zero)))
            (eqTrans Nat
              (SpernerBinaryTransitionParity labels pathLength)
              (labels pathLength) (succ zero)
              (spernerBinaryTransitionParityTracksLabel
                labels startsAtZero pathLength)
              endsAtOne)))))))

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

; For every labeling, the marked-edge count on one triangle is 0, 1, or 2.
(def spernerTriangleMarkedEdgeCountCases
  (pi (labels : SpernerTriangleLabels)
    (SpernerCountValueCases
      (spernerColorValue (app labels spernerCornerZero))
      (spernerColorValue (app labels spernerCornerOne))
      (spernerColorValue (app labels spernerCornerTwo))))
  (lam (labels : SpernerTriangleLabels)
    (spernerValuesMarkedEdgeCountCases
      (spernerColorValue (app labels spernerCornerZero))
      (spernerColorValue (app labels spernerCornerOne))
      (spernerColorValue (app labels spernerCornerTwo))
      (spernerColorValueCases (app labels spernerCornerZero))
      (spernerColorValueCases (app labels spernerCornerOne))
      (spernerColorValueCases (app labels spernerCornerTwo)))))


(def spernerTriangleCountOneImpliesDistinctValues
  (pi (labels : SpernerTriangleLabels)
    (pi (countOne : (Eq Nat
      (spernerTriangleMarkedEdgeCount labels) (succ zero)))
      (SpernerRainbow labels)))
  (lam (labels : SpernerTriangleLabels)
    (lam (countOne : (Eq Nat
      (spernerTriangleMarkedEdgeCount labels) (succ zero)))
      (spernerValuesCountOneImpliesDistinct
        (spernerColorValue (app labels spernerCornerZero))
        (spernerColorValue (app labels spernerCornerOne))
        (spernerColorValue (app labels spernerCornerTwo))
        (spernerColorValueCases (app labels spernerCornerZero))
        (spernerColorValueCases (app labels spernerCornerOne))
        (spernerColorValueCases (app labels spernerCornerTwo))
        countOne))))

(def spernerTriangleRainbowImpliesCountOne
  (pi (labels : SpernerTriangleLabels)
    (pi (rainbow : (SpernerRainbow labels))
      (Eq Nat (spernerTriangleMarkedEdgeCount labels) (succ zero))))
  (lam (labels : SpernerTriangleLabels)
    (lam (rainbow : (SpernerRainbow labels))
      (spernerValuesDistinctImpliesCountOne
        (spernerColorValue (app labels spernerCornerZero))
        (spernerColorValue (app labels spernerCornerOne))
        (spernerColorValue (app labels spernerCornerTwo))
        (spernerColorValueCases (app labels spernerCornerZero))
        (spernerColorValueCases (app labels spernerCornerOne))
        (spernerColorValueCases (app labels spernerCornerTwo))
        rainbow))))

; A small triangle without all three colors has an even marked-edge count.
(def spernerNonRainbowTriangleMarkedCountEven
  (pi (labels : SpernerTriangleLabels)
    (pi (notRainbow : (Not (SpernerRainbow labels)))
      (SpernerEven (spernerTriangleMarkedEdgeCount labels))))
  (lam (labels : SpernerTriangleLabels)
    (lam (notRainbow : (Not (SpernerRainbow labels)))
      (sumRec
        (lam (_cases : (SpernerCountValueCases
          (spernerColorValue (app labels spernerCornerZero))
          (spernerColorValue (app labels spernerCornerOne))
          (spernerColorValue (app labels spernerCornerTwo))) )
          (SpernerEven (spernerTriangleMarkedEdgeCount labels)))
        (lam (countZero : (Eq Nat
          (spernerTriangleMarkedEdgeCount labels) zero))
          (pair (SpernerEven (spernerTriangleMarkedEdgeCount labels))
            zero countZero))
        (lam (tail : (Sum
          (Eq Nat (spernerTriangleMarkedEdgeCount labels) (succ zero))
          (Eq Nat (spernerTriangleMarkedEdgeCount labels)
            (succ (succ zero)))))
          (sumRec
            (lam (_tail : (Sum
              (Eq Nat (spernerTriangleMarkedEdgeCount labels) (succ zero))
              (Eq Nat (spernerTriangleMarkedEdgeCount labels)
                (succ (succ zero)))))
              (SpernerEven (spernerTriangleMarkedEdgeCount labels)))
            (lam (countOne : (Eq Nat
              (spernerTriangleMarkedEdgeCount labels) (succ zero)))
              (emptyRec
                (SpernerEven (spernerTriangleMarkedEdgeCount labels))
                (notRainbow
                  (spernerTriangleCountOneImpliesDistinctValues
                    labels countOne))))
            (lam (countTwo : (Eq Nat
              (spernerTriangleMarkedEdgeCount labels)
              (succ (succ zero))))
              (pair (SpernerEven (spernerTriangleMarkedEdgeCount labels))
                (succ zero) countTwo))
            tail))
        (spernerTriangleMarkedEdgeCountCases labels)))))

; Reordering the four addends preserves the sum of two even counts.
(def spernerDoubleAddEvenParts
  (pi (leftHalf : Nat) (pi (rightHalf : Nat)
    (Eq Nat
      (add (add leftHalf leftHalf) (add rightHalf rightHalf))
      (add (add leftHalf rightHalf) (add leftHalf rightHalf)))))
  (lam (leftHalf : Nat) (lam (rightHalf : Nat)
    (eqTrans Nat
      (add (add leftHalf leftHalf) (add rightHalf rightHalf))
      (add (add (add leftHalf leftHalf) rightHalf) rightHalf)
      (add (add leftHalf rightHalf) (add leftHalf rightHalf))
      (eqSymm Nat
        (add (add (add leftHalf leftHalf) rightHalf) rightHalf)
        (add (add leftHalf leftHalf) (add rightHalf rightHalf))
        (addAssoc (add leftHalf leftHalf) rightHalf rightHalf))
      (eqTrans Nat
        (add (add (add leftHalf leftHalf) rightHalf) rightHalf)
        (add (add (add leftHalf rightHalf) leftHalf) rightHalf)
        (add (add leftHalf rightHalf) (add leftHalf rightHalf))
        (addCongLeft
          (add (add leftHalf leftHalf) rightHalf)
          (add (add leftHalf rightHalf) leftHalf)
          rightHalf
          (addSwap leftHalf leftHalf rightHalf))
        (addAssoc (add leftHalf rightHalf) leftHalf rightHalf)))))
)

(def spernerEvenAdd
  (pi (leftCount : Nat) (pi (rightCount : Nat)
    (pi (leftEven : (SpernerEven leftCount))
      (pi (rightEven : (SpernerEven rightCount))
        (SpernerEven (add leftCount rightCount))))))
  (lam (leftCount : Nat) (lam (rightCount : Nat)
    (lam (leftEven : (SpernerEven leftCount))
      (lam (rightEven : (SpernerEven rightCount))
        (pair (SpernerEven (add leftCount rightCount))
          (add (fst leftEven) (fst rightEven))
          (eqTrans Nat
            (add leftCount rightCount)
            (add (add (fst leftEven) (fst leftEven)) rightCount)
            (add
              (add (fst leftEven) (fst rightEven))
              (add (fst leftEven) (fst rightEven)))
            (addCongLeft leftCount
              (add (fst leftEven) (fst leftEven)) rightCount
              (snd leftEven))
            (eqTrans Nat
              (add
                (add (fst leftEven) (fst leftEven)) rightCount)
              (add
                (add (fst leftEven) (fst leftEven))
                (add (fst rightEven) (fst rightEven)))
              (add
                (add (fst leftEven) (fst rightEven))
                (add (fst leftEven) (fst rightEven)))
              (addCongRight rightCount
                (add (fst rightEven) (fst rightEven))
                (add (fst leftEven) (fst leftEven))
                (snd rightEven))
              (spernerDoubleAddEvenParts
                (fst leftEven) (fst rightEven)))))))))
)

(def SpernerFiniteSum
  (pi (values : (pi (index : Nat) Nat)) (pi (count : Nat) Nat))
  (lam (values : (pi (index : Nat) Nat)) (lam (count : Nat)
    (natRec
      (lam (_ : Nat) Nat)
      zero
      (lam (index : Nat) (lam (previous : Nat)
        (add previous (values index))))
      count)))
)

; A finite sum of even values is even.
; Rearrange two pairs of natural-number summands by associativity and swaps.
(def spernerAddPairShuffle
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat) (pi (d : Nat)
    (Eq Nat
      (add (add a b) (add c d))
      (add (add a c) (add b d)))))))
  (lam (a : Nat) (lam (b : Nat) (lam (c : Nat) (lam (d : Nat)
    (eqTrans Nat
      (add (add a b) (add c d))
      (add (add a (add c d)) b)
      (add (add a c) (add b d))
      (addSwap a b (add c d))
      (eqTrans Nat
        (add (add a (add c d)) b)
        (add (add (add a c) d) b)
        (add (add a c) (add b d))
        (addCongLeft
          (add a (add c d)) (add (add a c) d) b
          (eqSymm Nat
            (add (add a c) d) (add a (add c d))
            (addAssoc a c d)))
        (eqTrans Nat
          (add (add (add a c) d) b)
          (add (add (add a c) b) d)
          (add (add a c) (add b d))
          (addSwap (add a c) d b)
          (addAssoc (add a c) b d))))))))
)

; A finite sum of pointwise sums equals the sum of the two finite sums.
(def spernerFiniteSumAdd
  (pi (left : (pi (index : Nat) Nat))
    (pi (right : (pi (index : Nat) Nat))
      (pi (count : Nat)
        (Eq Nat
          (SpernerFiniteSum
            (lam (index : Nat) (add (left index) (right index))) count)
          (add (SpernerFiniteSum left count)
            (SpernerFiniteSum right count))))))
  (lam (left : (pi (index : Nat) Nat))
    (lam (right : (pi (index : Nat) Nat))
      (lam (count : Nat)
        (natRec
          (lam (length : Nat)
            (Eq Nat
              (SpernerFiniteSum
                (lam (index : Nat) (add (left index) (right index))) length)
              (add (SpernerFiniteSum left length)
                (SpernerFiniteSum right length))))
          (refl Nat zero)
          (lam (index : Nat)
            (lam (previous :
              (Eq Nat
                (SpernerFiniteSum
                  (lam (position : Nat)
                    (add (left position) (right position))) index)
                (add (SpernerFiniteSum left index)
                  (SpernerFiniteSum right index))))
              (eqTrans Nat
                (add
                  (SpernerFiniteSum
                    (lam (position : Nat)
                      (add (left position) (right position))) index)
                  (add (left index) (right index)))
                (add
                  (add (SpernerFiniteSum left index)
                    (SpernerFiniteSum right index))
                  (add (left index) (right index)))
                (add
                  (add (SpernerFiniteSum left index) (left index))
                  (add (SpernerFiniteSum right index) (right index)))
                (addCongLeft
                  (SpernerFiniteSum
                    (lam (position : Nat)
                      (add (left position) (right position))) index)
                  (add (SpernerFiniteSum left index)
                    (SpernerFiniteSum right index))
                  (add (left index) (right index)) previous)
                (spernerAddPairShuffle
                  (SpernerFiniteSum left index)
                  (SpernerFiniteSum right index)
                  (left index) (right index)))))
          count))))
)

; A finite sum of three pointwise summands equals the sum of their totals.
(def spernerFiniteSumThreeTermAdd
  (pi (first : (pi (index : Nat) Nat))
    (pi (second : (pi (index : Nat) Nat))
      (pi (third : (pi (index : Nat) Nat))
        (pi (count : Nat)
          (Eq Nat
            (SpernerFiniteSum
              (lam (index : Nat)
                (add (first index)
                  (add (second index) (third index))))
              count)
            (add (SpernerFiniteSum first count)
              (add (SpernerFiniteSum second count)
                (SpernerFiniteSum third count))))))))
  (lam (first : (pi (index : Nat) Nat))
    (lam (second : (pi (index : Nat) Nat))
      (lam (third : (pi (index : Nat) Nat))
        (lam (count : Nat)
          (eqTrans Nat
            (SpernerFiniteSum
              (lam (index : Nat)
                (add (first index)
                  (add (second index) (third index))))
              count)
            (add
              (SpernerFiniteSum first count)
              (SpernerFiniteSum
                (lam (index : Nat)
                  (add (second index) (third index))) count))
            (add (SpernerFiniteSum first count)
              (add (SpernerFiniteSum second count)
                (SpernerFiniteSum third count)))
            (spernerFiniteSumAdd first
              (lam (index : Nat)
                (add (second index) (third index))) count)
            (addCongRight
              (SpernerFiniteSum
                (lam (index : Nat)
                  (add (second index) (third index))) count)
              (add (SpernerFiniteSum second count)
                (SpernerFiniteSum third count))
              (SpernerFiniteSum first count)
              (spernerFiniteSumAdd second third count)))))))
)

; A fixed multiplier can be moved outside a finite sum.
(def spernerFiniteSumMulLeft
  (pi (scalar : Nat) (pi (values : (pi (index : Nat) Nat))
    (pi (count : Nat)
      (Eq Nat
        (SpernerFiniteSum
          (lam (index : Nat) (mul scalar (values index))) count)
        (mul scalar (SpernerFiniteSum values count))))))
  (lam (scalar : Nat) (lam (values : (pi (index : Nat) Nat))
    (lam (count : Nat)
      (natRec
        (lam (length : Nat)
          (Eq Nat
            (SpernerFiniteSum
              (lam (index : Nat) (mul scalar (values index))) length)
            (mul scalar (SpernerFiniteSum values length))))
        (refl Nat zero)
        (lam (index : Nat)
          (lam (previous :
            (Eq Nat
              (SpernerFiniteSum
                (lam (position : Nat) (mul scalar (values position))) index)
              (mul scalar (SpernerFiniteSum values index))))
            (eqTrans Nat
              (add
                (SpernerFiniteSum
                  (lam (position : Nat)
                    (mul scalar (values position))) index)
                (mul scalar (values index)))
              (add
                (mul scalar (SpernerFiniteSum values index))
                (mul scalar (values index)))
              (mul scalar
                (add (SpernerFiniteSum values index) (values index)))
              (addCongLeft
                (SpernerFiniteSum
                  (lam (position : Nat)
                    (mul scalar (values position))) index)
                (mul scalar (SpernerFiniteSum values index))
                (mul scalar (values index)) previous)
              (eqSymm Nat
                (mul scalar
                  (add (SpernerFiniteSum values index) (values index)))
                (add
                  (mul scalar (SpernerFiniteSum values index))
                  (mul scalar (values index)))
                (mulAddRight scalar
                  (SpernerFiniteSum values index) (values index))))))
        count)))))

; A finite sum of zeros is zero.
(def spernerFiniteSumZero
  (pi (count : Nat)
    (Eq Nat (SpernerFiniteSum (lam (_ : Nat) zero) count) zero))
  (lam (count : Nat)
    (natRec
      (lam (length : Nat)
        (Eq Nat (SpernerFiniteSum (lam (_ : Nat) zero) length) zero))
      (refl Nat zero)
      (lam (index : Nat)
        (lam (previous :
          (Eq Nat (SpernerFiniteSum (lam (_ : Nat) zero) index) zero))
          (eqTrans Nat
            (add (SpernerFiniteSum (lam (_ : Nat) zero) index) zero)
            (add zero zero)
            zero
            (addCongLeft
              (SpernerFiniteSum (lam (_ : Nat) zero) index) zero zero
              previous)
            (refl Nat zero))))
      count)))

; A finite sum of ones is the number of entries being summed.
(def spernerFiniteSumOnes
  (pi (count : Nat)
    (Eq Nat
      (SpernerFiniteSum (lam (_ : Nat) (succ zero)) count)
      count))
  (lam (count : Nat)
    (natRec
      (lam (length : Nat)
        (Eq Nat
          (SpernerFiniteSum (lam (_ : Nat) (succ zero)) length)
          length))
      (refl Nat zero)
      (lam (index : Nat)
        (lam (previous :
          (Eq Nat
            (SpernerFiniteSum (lam (_ : Nat) (succ zero)) index)
            index))
          (eqTrans Nat
            (add
              (SpernerFiniteSum (lam (_ : Nat) (succ zero)) index)
              (succ zero))
            (add index (succ zero))
            (succ index)
            (addCongLeft
              (SpernerFiniteSum (lam (_ : Nat) (succ zero)) index)
              index (succ zero) previous)
            (refl Nat (succ index)))))
      count)))

(def spernerFiniteSumEven
  (pi (values : (pi (index : Nat) Nat))
    (pi (eachEven : (pi (index : Nat) (SpernerEven (values index))))
      (pi (count : Nat) (SpernerEven (SpernerFiniteSum values count)))))
  (lam (values : (pi (index : Nat) Nat))
    (lam (eachEven : (pi (index : Nat) (SpernerEven (values index))))
      (lam (count : Nat)
        (natRec
          (lam (length : Nat) (SpernerEven (SpernerFiniteSum values length)))
          (pair (SpernerEven zero) zero (refl Nat zero))
          (lam (index : Nat) (lam (previousEven :
            (SpernerEven (SpernerFiniteSum values index)))
            (spernerEvenAdd
              (SpernerFiniteSum values index) (values index)
              previousEven (eachEven index))))
          count))))
)

(def spernerFiniteSumCongruence
  (pi (left : (pi (index : Nat) Nat))
    (pi (right : (pi (index : Nat) Nat))
      (pi (sameAtEachIndex :
        (pi (index : Nat) (Eq Nat (left index) (right index))))
        (pi (count : Nat)
          (Eq Nat (SpernerFiniteSum left count)
            (SpernerFiniteSum right count))))))
  (lam (left : (pi (index : Nat) Nat))
    (lam (right : (pi (index : Nat) Nat))
      (lam (sameAtEachIndex :
        (pi (index : Nat) (Eq Nat (left index) (right index))))
        (lam (count : Nat)
          (natRec
            (lam (length : Nat)
              (Eq Nat (SpernerFiniteSum left length)
                (SpernerFiniteSum right length)))
            (refl Nat zero)
            (lam (index : Nat)
              (lam (previousSame :
                (Eq Nat (SpernerFiniteSum left index)
                  (SpernerFiniteSum right index)))
                (eqTrans Nat
                  (add (SpernerFiniteSum left index) (left index))
                  (add (SpernerFiniteSum right index) (left index))
                  (add (SpernerFiniteSum right index) (right index))
                  (addCongLeft
                    (SpernerFiniteSum left index)
                    (SpernerFiniteSum right index)
                    (left index) previousSame)
                  (addCongRight
                    (left index) (right index)
                    (SpernerFiniteSum right index)
                    (sameAtEachIndex index)))))
            count)))))
)

; Summing a finite rectangular table by rows or by columns gives the same
; result. This is the basic reordering step needed to regroup triangle sides
; according to their mesh-edge index.
(def spernerFiniteSumFubini
  (pi (values : (pi (row : Nat) (pi (column : Nat) Nat)))
    (pi (rows : Nat) (pi (columns : Nat)
      (Eq Nat
        (SpernerFiniteSum
          (lam (row : Nat)
            (SpernerFiniteSum
              (lam (column : Nat) (values row column)) columns))
          rows)
        (SpernerFiniteSum
          (lam (column : Nat)
            (SpernerFiniteSum
              (lam (row : Nat) (values row column)) rows))
          columns)))))
  (lam (values : (pi (row : Nat) (pi (column : Nat) Nat)))
    (lam (rows : Nat) (lam (columns : Nat)
      (natRec
        (lam (length : Nat)
          (Eq Nat
            (SpernerFiniteSum
              (lam (row : Nat)
                (SpernerFiniteSum
                  (lam (column : Nat) (values row column)) columns))
              length)
            (SpernerFiniteSum
              (lam (column : Nat)
                (SpernerFiniteSum
                  (lam (row : Nat) (values row column)) length))
              columns)))
        (eqSymm Nat
          (SpernerFiniteSum (lam (_ : Nat) zero) columns) zero
          (spernerFiniteSumZero columns))
        (lam (index : Nat)
          (lam (previous :
            (Eq Nat
              (SpernerFiniteSum
                (lam (row : Nat)
                  (SpernerFiniteSum
                    (lam (column : Nat) (values row column)) columns))
                index)
              (SpernerFiniteSum
                (lam (column : Nat)
                  (SpernerFiniteSum
                    (lam (row : Nat) (values row column)) index))
                columns)))
            (eqTrans Nat
              (add
                (SpernerFiniteSum
                  (lam (row : Nat)
                    (SpernerFiniteSum
                      (lam (column : Nat) (values row column)) columns))
                  index)
                (SpernerFiniteSum
                  (lam (column : Nat) (values index column)) columns))
              (add
                (SpernerFiniteSum
                  (lam (column : Nat)
                    (SpernerFiniteSum
                      (lam (row : Nat) (values row column)) index))
                  columns)
                (SpernerFiniteSum
                  (lam (column : Nat) (values index column)) columns))
              (SpernerFiniteSum
                (lam (column : Nat)
                  (SpernerFiniteSum
                    (lam (row : Nat) (values row column))
                    (succ index)))
                columns)
              (addCongLeft
                (SpernerFiniteSum
                  (lam (row : Nat)
                    (SpernerFiniteSum
                      (lam (column : Nat) (values row column)) columns))
                  index)
                (SpernerFiniteSum
                  (lam (column : Nat)
                    (SpernerFiniteSum
                      (lam (row : Nat) (values row column)) index))
                  columns)
                (SpernerFiniteSum
                  (lam (column : Nat) (values index column)) columns)
                previous)
              (eqSymm Nat
                (SpernerFiniteSum
                  (lam (column : Nat)
                    (add
                      (SpernerFiniteSum
                        (lam (row : Nat) (values row column)) index)
                      (values index column)))
                  columns)
                (add
                  (SpernerFiniteSum
                    (lam (column : Nat)
                      (SpernerFiniteSum
                        (lam (row : Nat) (values row column)) index))
                    columns)
                  (SpernerFiniteSum
                    (lam (column : Nat) (values index column)) columns))
                (spernerFiniteSumAdd
                  (lam (column : Nat)
                    (SpernerFiniteSum
                      (lam (row : Nat) (values row column)) index))
                  (lam (column : Nat) (values index column))
                  columns)))))
        rows)))))

; Split a finite sum into a prefix and the following interval.
(def spernerFiniteSumAppend
  (pi (values : (pi (index : Nat) Nat))
    (pi (start : Nat) (pi (length : Nat)
      (Eq Nat
        (SpernerFiniteSum values (add start length))
        (add
          (SpernerFiniteSum values start)
          (SpernerFiniteSum
            (lam (offset : Nat) (values (add start offset))) length))))))
  (lam (values : (pi (index : Nat) Nat))
    (lam (start : Nat) (lam (length : Nat)
      (natRec
        (lam (partLength : Nat)
          (Eq Nat
            (SpernerFiniteSum values (add start partLength))
            (add
              (SpernerFiniteSum values start)
              (SpernerFiniteSum
                (lam (offset : Nat) (values (add start offset))) partLength))))
        (refl Nat (SpernerFiniteSum values start))
        (lam (offset : Nat)
          (lam (previous :
            (Eq Nat
              (SpernerFiniteSum values (add start offset))
              (add
                (SpernerFiniteSum values start)
                (SpernerFiniteSum
                  (lam (position : Nat) (values (add start position)))
                  offset))))
            (eqTrans Nat
              (add
                (SpernerFiniteSum values (add start offset))
                (values (add start offset)))
              (add
                (add (SpernerFiniteSum values start)
                  (SpernerFiniteSum
                    (lam (position : Nat)
                      (values (add start position))) offset))
                (values (add start offset)))
              (add
                (SpernerFiniteSum values start)
                (add
                  (SpernerFiniteSum
                    (lam (position : Nat)
                      (values (add start position))) offset)
                  (values (add start offset))))
              (addCongLeft
                (SpernerFiniteSum values (add start offset))
                (add
                  (SpernerFiniteSum values start)
                  (SpernerFiniteSum
                    (lam (position : Nat)
                      (values (add start position))) offset))
                (values (add start offset)) previous)
              (addAssoc
                (SpernerFiniteSum values start)
                (SpernerFiniteSum
                  (lam (position : Nat)
                    (values (add start position))) offset)
                (values (add start offset))))))
        length)))))

(def spernerFiniteSumCongruenceBelowCount
  (pi (left : (pi (index : Nat) Nat))
    (pi (right : (pi (index : Nat) Nat))
      (pi (count : Nat)
        (pi (sameBelowCount :
          (pi (index : Nat)
            (pi (belowCount : (Lt index count))
              (Eq Nat (left index) (right index)))))
          (Eq Nat (SpernerFiniteSum left count)
            (SpernerFiniteSum right count))))))
  (lam (left : (pi (index : Nat) Nat))
    (lam (right : (pi (index : Nat) Nat))
      (lam (count : Nat)
        (lam (sameBelowCount :
          (pi (index : Nat)
            (pi (belowCount : (Lt index count))
              (Eq Nat (left index) (right index)))))
          ((natRec
          (lam (length : Nat)
            (pi (sameBelowLength :
              (pi (index : Nat)
                (pi (belowLength : (Lt index length))
                  (Eq Nat (left index) (right index)))))
              (Eq Nat (SpernerFiniteSum left length)
                (SpernerFiniteSum right length))))
          (lam (_ :
            (pi (index : Nat)
              (pi (belowZero : (Lt index zero))
                (Eq Nat (left index) (right index)))))
            (refl Nat zero))
          (lam (length : Nat)
            (lam (previous :
              (pi (sameBelowLength :
                (pi (index : Nat)
                  (pi (belowLength : (Lt index length))
                    (Eq Nat (left index) (right index)))))
                (Eq Nat (SpernerFiniteSum left length)
                  (SpernerFiniteSum right length))))
              (lam (sameBelowNext :
                (pi (index : Nat)
                  (pi (belowNext : (Lt index (succ length)))
                    (Eq Nat (left index) (right index)))))
                (eqTrans Nat
                  (add (SpernerFiniteSum left length) (left length))
                  (add (SpernerFiniteSum right length) (left length))
                  (add (SpernerFiniteSum right length) (right length))
                  (addCongLeft
                    (SpernerFiniteSum left length)
                    (SpernerFiniteSum right length)
                    (left length)
                    (previous
                      (lam (index : Nat)
                        (lam (belowLength : (Lt index length))
                          (sameBelowNext index
                            (leTrans (succ index) length (succ length)
                              belowLength (leSelfSucc length)))))))
                  (addCongRight
                    (left length) (right length)
                    (SpernerFiniteSum right length)
                    (sameBelowNext length
                      (leRefl (succ length))))))))
          count)
          sameBelowCount)))))
)

; No index below n equals n, so its equality indicators sum to zero.
(def spernerFiniteSumEqIndicatorPrefixZero
  (pi (count : Nat)
    (Eq Nat
      (SpernerFiniteSum
        (lam (index : Nat)
          (spernerIndicator (Eq Nat index count) (eqDec index count)))
        count)
      zero))
  (lam (count : Nat)
    (eqTrans Nat
      (SpernerFiniteSum
        (lam (index : Nat)
          (spernerIndicator (Eq Nat index count) (eqDec index count)))
        count)
      (SpernerFiniteSum (lam (_ : Nat) zero) count)
      zero
      (spernerFiniteSumCongruenceBelowCount
        (lam (index : Nat)
          (spernerIndicator (Eq Nat index count) (eqDec index count)))
        (lam (_ : Nat) zero)
        count
        (lam (index : Nat) (lam (below : (Lt index count))
          (spernerIndicatorFalse
            (Eq Nat index count) (eqDec index count)
            (lam (same : (Eq Nat index count))
              (spernerLtNotEqual index count below same))))))
      (spernerFiniteSumZero count)))
)

; Adding the equality indicator at n turns the prefix total from zero to one.
(def spernerFiniteSumEqIndicatorAtSuccessor
  (pi (count : Nat)
    (Eq Nat
      (SpernerFiniteSum
        (lam (index : Nat)
          (spernerIndicator (Eq Nat index count) (eqDec index count)))
        (succ count))
      (succ zero)))
  (lam (count : Nat)
    (eqTrans Nat
      (SpernerFiniteSum
        (lam (index : Nat)
          (spernerIndicator (Eq Nat index count) (eqDec index count)))
        (succ count))
      (add
        (SpernerFiniteSum
          (lam (index : Nat)
            (spernerIndicator (Eq Nat index count) (eqDec index count)))
          count)
        (spernerIndicator (Eq Nat count count) (eqDec count count)))
      (succ zero)
      (refl Nat
        (add
          (SpernerFiniteSum
            (lam (index : Nat)
              (spernerIndicator (Eq Nat index count) (eqDec index count)))
            count)
          (spernerIndicator (Eq Nat count count) (eqDec count count))))
      (eqTrans Nat
        (add
          (SpernerFiniteSum
            (lam (index : Nat)
              (spernerIndicator (Eq Nat index count) (eqDec index count)))
            count)
          (spernerIndicator (Eq Nat count count) (eqDec count count)))
        (add zero
          (spernerIndicator (Eq Nat count count) (eqDec count count)))
        (succ zero)
        (addCongLeft
          (SpernerFiniteSum
            (lam (index : Nat)
              (spernerIndicator (Eq Nat index count) (eqDec index count)))
            count)
          zero
          (spernerIndicator (Eq Nat count count) (eqDec count count))
          (spernerFiniteSumEqIndicatorPrefixZero count))
        (eqTrans Nat
          (add zero
            (spernerIndicator (Eq Nat count count) (eqDec count count)))
          (add zero (succ zero))
          (succ zero)
          (addCongRight
            (spernerIndicator (Eq Nat count count) (eqDec count count))
            (succ zero) zero
            (spernerEqIndicatorTrue count count (refl Nat count)))
          (refl Nat (succ zero))))))
)

; In any finite range containing n, the equality indicator for n sums to one.
(def spernerFiniteSumEqIndicatorInRange
  (pi (selected : Nat) (pi (count : Nat)
    (pi (bound : (Le (succ selected) count))
      (Eq Nat
        (SpernerFiniteSum
          (lam (index : Nat)
            (spernerIndicator (Eq Nat index selected)
              (eqDec index selected)))
          count)
        (succ zero)))))
  (lam (selected : Nat) (lam (count : Nat)
    (lam (bound : (Le (succ selected) count))
      (let (tail : Nat := (fst bound))
        (let (countAsAppend :
          (Eq Nat (add (succ selected) tail) count) :=
          (snd bound))
          (let (tailContributionZero :
            (Eq Nat
              (SpernerFiniteSum
                (lam (offset : Nat)
                  (spernerIndicator
                    (Eq Nat (add (succ selected) offset) selected)
                    (eqDec (add (succ selected) offset) selected)))
                tail)
              zero) :=
            (eqTrans Nat
              (SpernerFiniteSum
                (lam (offset : Nat)
                  (spernerIndicator
                    (Eq Nat (add (succ selected) offset) selected)
                    (eqDec (add (succ selected) offset) selected)))
                tail)
              (SpernerFiniteSum (lam (_ : Nat) zero) tail)
              zero
              (spernerFiniteSumCongruence
                (lam (offset : Nat)
                  (spernerIndicator
                    (Eq Nat (add (succ selected) offset) selected)
                    (eqDec (add (succ selected) offset) selected)))
                (lam (_ : Nat) zero)
                (lam (offset : Nat)
                  (spernerIndicatorFalse
                    (Eq Nat (add (succ selected) offset) selected)
                    (eqDec (add (succ selected) offset) selected)
                    (lam (same : (Eq Nat
                      (add (succ selected) offset) selected))
                      (spernerLtNotEqual selected
                        (add (succ selected) offset)
                        (pair (Lt selected (add (succ selected) offset))
                          offset
                          (refl Nat (add (succ selected) offset)))
                        (eqSymm Nat (add (succ selected) offset)
                          selected same)))))
                tail)
              (spernerFiniteSumZero tail)))
            (eqTrans Nat
              (SpernerFiniteSum
                (lam (index : Nat)
                  (spernerIndicator (Eq Nat index selected)
                    (eqDec index selected)))
                count)
              (SpernerFiniteSum
                (lam (index : Nat)
                  (spernerIndicator (Eq Nat index selected)
                    (eqDec index selected)))
                (add (succ selected) tail))
              (succ zero)
              (eqSymm Nat
                (SpernerFiniteSum
                  (lam (index : Nat)
                    (spernerIndicator (Eq Nat index selected)
                      (eqDec index selected)))
                  (add (succ selected) tail))
                (SpernerFiniteSum
                  (lam (index : Nat)
                    (spernerIndicator (Eq Nat index selected)
                      (eqDec index selected)))
                  count)
                (congr Nat Nat
                  (lam (range : Nat)
                    (SpernerFiniteSum
                      (lam (index : Nat)
                        (spernerIndicator (Eq Nat index selected)
                          (eqDec index selected)))
                      range))
                  (add (succ selected) tail) count countAsAppend))
              (eqTrans Nat
                (SpernerFiniteSum
                  (lam (index : Nat)
                    (spernerIndicator (Eq Nat index selected)
                      (eqDec index selected)))
                  (add (succ selected) tail))
                (add
                  (SpernerFiniteSum
                    (lam (index : Nat)
                      (spernerIndicator (Eq Nat index selected)
                        (eqDec index selected)))
                    (succ selected))
                  (SpernerFiniteSum
                    (lam (offset : Nat)
                      (spernerIndicator
                        (Eq Nat (add (succ selected) offset) selected)
                        (eqDec (add (succ selected) offset) selected)))
                    tail))
                (succ zero)
                (spernerFiniteSumAppend
                  (lam (index : Nat)
                    (spernerIndicator (Eq Nat index selected)
                      (eqDec index selected)))
                  (succ selected) tail)
                (eqTrans Nat
                  (add
                    (SpernerFiniteSum
                      (lam (index : Nat)
                        (spernerIndicator (Eq Nat index selected)
                          (eqDec index selected)))
                      (succ selected))
                    (SpernerFiniteSum
                      (lam (offset : Nat)
                        (spernerIndicator
                          (Eq Nat (add (succ selected) offset) selected)
                          (eqDec (add (succ selected) offset) selected)))
                      tail))
                  (add (succ zero)
                    (SpernerFiniteSum
                      (lam (offset : Nat)
                        (spernerIndicator
                          (Eq Nat (add (succ selected) offset) selected)
                          (eqDec (add (succ selected) offset) selected)))
                      tail))
                  (succ zero)
                  (addCongLeft
                    (SpernerFiniteSum
                      (lam (index : Nat)
                        (spernerIndicator (Eq Nat index selected)
                          (eqDec index selected)))
                      (succ selected))
                    (succ zero)
                    (SpernerFiniteSum
                      (lam (offset : Nat)
                        (spernerIndicator
                          (Eq Nat (add (succ selected) offset) selected)
                          (eqDec (add (succ selected) offset) selected)))
                      tail)
                    (spernerFiniteSumEqIndicatorAtSuccessor selected))
                  (eqTrans Nat
                    (add (succ zero)
                      (SpernerFiniteSum
                        (lam (offset : Nat)
                          (spernerIndicator
                            (Eq Nat (add (succ selected) offset) selected)
                            (eqDec (add (succ selected) offset) selected)))
                        tail))
                    (add (succ zero) zero)
                    (succ zero)
                    (addCongRight
                      (SpernerFiniteSum
                        (lam (offset : Nat)
                          (spernerIndicator
                            (Eq Nat (add (succ selected) offset) selected)
                            (eqDec (add (succ selected) offset) selected)))
                        tail)
                      zero (succ zero) tailContributionZero)
                    (refl Nat (succ zero))))))))))
)))

; Replacing three summands by equal values preserves their nested sum.
(def spernerThreeTermSumCongruence
  (pi (firstZero : Nat) (pi (firstOne : Nat) (pi (firstTwo : Nat)
    (pi (secondZero : Nat) (pi (secondOne : Nat) (pi (secondTwo : Nat)
      (pi (sameZero : (Eq Nat firstZero secondZero))
        (pi (sameOne : (Eq Nat firstOne secondOne))
          (pi (sameTwo : (Eq Nat firstTwo secondTwo))
            (Eq Nat
              (add firstZero (add firstOne firstTwo))
              (add secondZero (add secondOne secondTwo))))))))))))
  (lam (firstZero : Nat) (lam (firstOne : Nat) (lam (firstTwo : Nat)
    (lam (secondZero : Nat) (lam (secondOne : Nat) (lam (secondTwo : Nat)
      (lam (sameZero : (Eq Nat firstZero secondZero))
        (lam (sameOne : (Eq Nat firstOne secondOne))
          (lam (sameTwo : (Eq Nat firstTwo secondTwo))
            (eqTrans Nat
              (add firstZero (add firstOne firstTwo))
              (add secondZero (add firstOne firstTwo))
              (add secondZero (add secondOne secondTwo))
              (addCongLeft firstZero secondZero
                (add firstOne firstTwo) sameZero)
              (addCongRight (add firstOne firstTwo)
                (add secondOne secondTwo) secondZero
                (eqTrans Nat
                  (add firstOne firstTwo)
                  (add secondOne firstTwo)
                  (add secondOne secondTwo)
                  (addCongLeft firstOne secondOne firstTwo sameOne)
                  (addCongRight firstTwo secondTwo secondOne sameTwo))))))))))))
)
)

; Weighting the one selected equality test by a fixed contribution returns
; that contribution.
(def spernerFiniteSumWeightedEqIndicatorInRange
  (pi (contribution : Nat) (pi (selected : Nat) (pi (count : Nat)
    (pi (bound : (Le (succ selected) count))
      (Eq Nat
        (SpernerFiniteSum
          (lam (index : Nat)
            (mul contribution
              (spernerIndicator (Eq Nat index selected)
                (eqDec index selected))))
          count)
        contribution)))))
  (lam (contribution : Nat) (lam (selected : Nat)
    (lam (count : Nat) (lam (bound : (Le (succ selected) count))
      (eqTrans Nat
        (SpernerFiniteSum
          (lam (index : Nat)
            (mul contribution
              (spernerIndicator (Eq Nat index selected)
                (eqDec index selected))))
          count)
        (mul contribution
          (SpernerFiniteSum
            (lam (index : Nat)
              (spernerIndicator (Eq Nat index selected)
                (eqDec index selected)))
            count))
        contribution
        (spernerFiniteSumMulLeft contribution
          (lam (index : Nat)
            (spernerIndicator (Eq Nat index selected)
              (eqDec index selected)))
          count)
        (eqTrans Nat
          (mul contribution
            (SpernerFiniteSum
              (lam (index : Nat)
                (spernerIndicator (Eq Nat index selected)
                  (eqDec index selected)))
              count))
          (mul contribution (succ zero))
          contribution
          (mulCongRight
            (SpernerFiniteSum
              (lam (index : Nat)
                (spernerIndicator (Eq Nat index selected)
                  (eqDec index selected)))
              count)
            (succ zero) contribution
            (spernerFiniteSumEqIndicatorInRange selected count bound))
          (mulOneRight contribution)))))))
)

(def spernerIdentityTriangleRainbow
  (SpernerRainbow spernerIdentityTriangleLabels)
  (spernerTriangleCountOneImpliesDistinctValues
    spernerIdentityTriangleLabels (refl Nat (succ zero))))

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
    (pi (labels : (SpernerVertexLabeling n))
      (pi (boundary : (SpernerBoundaryIncidence n)) Prop)))
  (lam (n : Nat) (lam (labels : (SpernerVertexLabeling n))
    (lam (boundary : (SpernerBoundaryIncidence n))
      (pi (vertex : (Fin n))
        (pi (missingColor : SpernerColor)
          (pi (onSide : (boundary vertex missingColor))
            (Not (Eq Nat
              (spernerColorValue
                (app labels (finValue n vertex)))
              (spernerColorValue missingColor))))))))
)
)

; The side opposite color two therefore uses only colors zero and one.
; This is the first boundary fact needed for the transition parity count.
(def spernerBoundarySideOppositeTwoUsesZeroOrOne
  (pi (n : Nat)
    (pi (labels : (SpernerVertexLabeling n))
      (pi (boundary : (SpernerBoundaryIncidence n))
        (pi (proper : (SpernerProperBoundaryLabeling n labels boundary))
          (pi (vertex : (Fin n))
            (pi (onSide : (boundary vertex spernerCornerTwo))
              (Sum
                (Eq Nat (spernerColorValue (app labels (finValue n vertex))) zero)
                (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ zero)))))))))
  (lam (n : Nat) (lam (labels : (SpernerVertexLabeling n))
    (lam (boundary : (SpernerBoundaryIncidence n))
      (lam (proper : (SpernerProperBoundaryLabeling n labels boundary))
        (lam (vertex : (Fin n)) (lam (onSide : (boundary vertex spernerCornerTwo))
          (sumRec
            (lam (_cases : (SpernerValueCases
              (spernerColorValue (app labels (finValue n vertex)))))
              (Sum
                (Eq Nat (spernerColorValue (app labels (finValue n vertex))) zero)
                (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ zero))))
            (lam (isZero : (Eq Nat
              (spernerColorValue (app labels (finValue n vertex))) zero))
              (inl
                (Sum
                  (Eq Nat (spernerColorValue (app labels (finValue n vertex))) zero)
                  (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ zero)))
                isZero))
            (lam (tail : (Sum
              (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ zero))
              (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ (succ zero)))))
              (sumRec
                (lam (_tail : (Sum
                  (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ zero))
                  (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ (succ zero)))))
                  (Sum
                    (Eq Nat (spernerColorValue (app labels (finValue n vertex))) zero)
                    (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ zero))))
                (lam (isOne : (Eq Nat
                  (spernerColorValue (app labels (finValue n vertex))) (succ zero)))
                  (inr
                    (Sum
                      (Eq Nat (spernerColorValue (app labels (finValue n vertex))) zero)
                      (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ zero)))
                    isOne))
                (lam (isTwo : (Eq Nat
                  (spernerColorValue (app labels (finValue n vertex))) (succ (succ zero))))
                  (emptyRec
                    (Sum
                      (Eq Nat (spernerColorValue (app labels (finValue n vertex))) zero)
                      (Eq Nat (spernerColorValue (app labels (finValue n vertex))) (succ zero)))
                    (((proper vertex spernerCornerTwo) onSide) isTwo)))
                tail))
            (spernerColorValueCases (app labels (finValue n vertex)))))))))))

; A three-color value avoiding both one and two must be zero.
(def spernerValueAvoidOneAndTwoIsZero
  (pi (value : Nat)
    (pi (cases : (SpernerValueCases value))
      (pi (notOne : (Not (Eq Nat value (succ zero))))
        (pi (notTwo : (Not (Eq Nat value (succ (succ zero)))))
          (Eq Nat value zero)))))
  (lam (value : Nat) (lam (cases : (SpernerValueCases value))
    (lam (notOne : (Not (Eq Nat value (succ zero))))
      (lam (notTwo : (Not (Eq Nat value (succ (succ zero)))))
        (sumRec
          (lam (_cases : (SpernerValueCases value)) (Eq Nat value zero))
          (lam (isZero : (Eq Nat value zero)) isZero)
          (lam (tail : (Sum
            (Eq Nat value (succ zero))
            (Eq Nat value (succ (succ zero)))))
            (sumRec
              (lam (_tail : (Sum
                (Eq Nat value (succ zero))
                (Eq Nat value (succ (succ zero))))) (Eq Nat value zero))
              (lam (isOne : (Eq Nat value (succ zero))) (emptyRec
                (Eq Nat value zero) (notOne isOne)))
              (lam (isTwo : (Eq Nat value (succ (succ zero)))) (emptyRec
                (Eq Nat value zero) (notTwo isTwo)))
              tail))
          cases)))))
)

; The corner opposite zero lies on both sides that exclude the other colors.
; The proper boundary rule therefore forces its label to be zero.
(def spernerBoundaryCornerZeroHasColorZero
  (pi (n : Nat)
    (pi (labels : (SpernerVertexLabeling n))
      (pi (boundary : (SpernerBoundaryIncidence n))
        (pi (proper : (SpernerProperBoundaryLabeling n labels boundary))
          (pi (vertex : (Fin n))
            (pi (onSideOne : (boundary vertex spernerCornerOne))
              (pi (onSideTwo : (boundary vertex spernerCornerTwo))
                (Eq Nat
                  (spernerColorValue (app labels (finValue n vertex)))
                  zero))))))))
  (lam (n : Nat) (lam (labels : (SpernerVertexLabeling n))
    (lam (boundary : (SpernerBoundaryIncidence n))
      (lam (proper : (SpernerProperBoundaryLabeling n labels boundary))
        (lam (vertex : (Fin n))
          (lam (onSideOne : (boundary vertex spernerCornerOne))
            (lam (onSideTwo : (boundary vertex spernerCornerTwo))
              (spernerValueAvoidOneAndTwoIsZero
                (spernerColorValue (app labels (finValue n vertex)))
                (spernerColorValueCases (app labels (finValue n vertex)))
                ((proper vertex spernerCornerOne) onSideOne)
                ((proper vertex spernerCornerTwo) onSideTwo)))))))))
)

; Of the three colors, avoiding zero and two forces color one.
(def spernerValueAvoidZeroAndTwoIsOne
  (pi (value : Nat)
    (pi (cases : (SpernerValueCases value))
      (pi (notZero : (Not (Eq Nat value zero)))
        (pi (notTwo : (Not (Eq Nat value (succ (succ zero)))))
          (Eq Nat value (succ zero))))))
  (lam (value : Nat) (lam (cases : (SpernerValueCases value))
    (lam (notZero : (Not (Eq Nat value zero)))
      (lam (notTwo : (Not (Eq Nat value (succ (succ zero)))))
        (sumRec
          (lam (_cases : (SpernerValueCases value))
            (Eq Nat value (succ zero)))
          (lam (isZero : (Eq Nat value zero)) (emptyRec
            (Eq Nat value (succ zero)) (notZero isZero)))
          (lam (tail : (Sum
            (Eq Nat value (succ zero))
            (Eq Nat value (succ (succ zero)))))
            (sumRec
              (lam (_tail : (Sum
                (Eq Nat value (succ zero))
                (Eq Nat value (succ (succ zero)))))
                (Eq Nat value (succ zero)))
              (lam (isOne : (Eq Nat value (succ zero))) isOne)
              (lam (isTwo : (Eq Nat value (succ (succ zero)))) (emptyRec
                (Eq Nat value (succ zero)) (notTwo isTwo)))
              tail))
          cases)))))
)

; The corner opposite one is forced to have color one by the two other sides.
(def spernerBoundaryCornerOneHasColorOne
  (pi (n : Nat)
    (pi (labels : (SpernerVertexLabeling n))
      (pi (boundary : (SpernerBoundaryIncidence n))
        (pi (proper : (SpernerProperBoundaryLabeling n labels boundary))
          (pi (vertex : (Fin n))
            (pi (onSideZero : (boundary vertex spernerCornerZero))
              (pi (onSideTwo : (boundary vertex spernerCornerTwo))
                (Eq Nat
                  (spernerColorValue (app labels (finValue n vertex)))
                  (succ zero)))))))))
  (lam (n : Nat) (lam (labels : (SpernerVertexLabeling n))
    (lam (boundary : (SpernerBoundaryIncidence n))
      (lam (proper : (SpernerProperBoundaryLabeling n labels boundary))
        (lam (vertex : (Fin n))
          (lam (onSideZero : (boundary vertex spernerCornerZero))
            (lam (onSideTwo : (boundary vertex spernerCornerTwo))
              (spernerValueAvoidZeroAndTwoIsOne
                (spernerColorValue (app labels (finValue n vertex)))
                (spernerColorValueCases (app labels (finValue n vertex)))
                ((proper vertex spernerCornerZero) onSideZero)
                ((proper vertex spernerCornerTwo) onSideTwo)))))))))
)

; Of the three colors, avoiding zero and one forces color two.
(def spernerValueAvoidZeroAndOneIsTwo
  (pi (value : Nat)
    (pi (cases : (SpernerValueCases value))
      (pi (notZero : (Not (Eq Nat value zero)))
        (pi (notOne : (Not (Eq Nat value (succ zero))))
          (Eq Nat value (succ (succ zero)))))))
  (lam (value : Nat) (lam (cases : (SpernerValueCases value))
    (lam (notZero : (Not (Eq Nat value zero)))
      (lam (notOne : (Not (Eq Nat value (succ zero))))
        (sumRec
          (lam (_cases : (SpernerValueCases value))
            (Eq Nat value (succ (succ zero))))
          (lam (isZero : (Eq Nat value zero)) (emptyRec
            (Eq Nat value (succ (succ zero))) (notZero isZero)))
          (lam (tail : (Sum
            (Eq Nat value (succ zero))
            (Eq Nat value (succ (succ zero)))))
            (sumRec
              (lam (_tail : (Sum
                (Eq Nat value (succ zero))
                (Eq Nat value (succ (succ zero)))))
                (Eq Nat value (succ (succ zero))))
              (lam (isOne : (Eq Nat value (succ zero))) (emptyRec
                (Eq Nat value (succ (succ zero))) (notOne isOne)))
              (lam (isTwo : (Eq Nat value (succ (succ zero)))) isTwo)
              tail))
          cases)))))
)

; The corner opposite two is forced to have color two by the other sides.
(def spernerBoundaryCornerTwoHasColorTwo
  (pi (n : Nat)
    (pi (labels : (SpernerVertexLabeling n))
      (pi (boundary : (SpernerBoundaryIncidence n))
        (pi (proper : (SpernerProperBoundaryLabeling n labels boundary))
          (pi (vertex : (Fin n))
            (pi (onSideZero : (boundary vertex spernerCornerZero))
              (pi (onSideOne : (boundary vertex spernerCornerOne))
                (Eq Nat
                  (spernerColorValue (app labels (finValue n vertex)))
                  (succ (succ zero))))))))))
  (lam (n : Nat) (lam (labels : (SpernerVertexLabeling n))
    (lam (boundary : (SpernerBoundaryIncidence n))
      (lam (proper : (SpernerProperBoundaryLabeling n labels boundary))
        (lam (vertex : (Fin n))
          (lam (onSideZero : (boundary vertex spernerCornerZero))
            (lam (onSideOne : (boundary vertex spernerCornerOne))
              (spernerValueAvoidZeroAndOneIsTwo
                (spernerColorValue (app labels (finValue n vertex)))
                (spernerColorValueCases (app labels (finValue n vertex)))
                ((proper vertex spernerCornerZero) onSideZero)
                ((proper vertex spernerCornerOne) onSideOne)))))))))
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

; A triangle side is identified by its triangle number and its side slot.
(def SpernerTriangleSide
  (pi (triangleCount : Nat) (Type 0))
  (lam (triangleCount : Nat)
    (Sigma (triangle : (Fin triangleCount))
      (Fin (succ (succ (succ zero)))))))

; Compare sides by their numeric indices, not by bound-proof witnesses.
(def SpernerSameTriangleSide
  (pi (triangleCount : Nat)
    (pi (first : (SpernerTriangleSide triangleCount))
      (pi (second : (SpernerTriangleSide triangleCount)) Prop)))
  (lam (triangleCount : Nat)
    (lam (first : (SpernerTriangleSide triangleCount))
      (lam (second : (SpernerTriangleSide triangleCount))
        (And
          (Eq Nat
            (finValue triangleCount (fst first))
            (finValue triangleCount (fst second)))
          (Eq Nat
            (finValue (succ (succ (succ zero))) (snd first))
            (finValue (succ (succ (succ zero))) (snd second))))))))

(def SpernerTriangleSideUsesEdge
  (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (triangleEdges :
      (SpernerTriangleEdgeSystem triangleCount edgeCount))
      (pi (side : (SpernerTriangleSide triangleCount))
        (pi (edge : (Fin edgeCount)) Prop)))))
  (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (triangleEdges :
      (SpernerTriangleEdgeSystem triangleCount edgeCount))
      (lam (side : (SpernerTriangleSide triangleCount))
        (lam (edge : (Fin edgeCount))
          (Eq Nat
            (finValue edgeCount
              (app (triangleEdges (fst side)) (snd side)))
            (finValue edgeCount edge))))))))

; Exactly two incidences means two distinct sides, with no third side hidden.
(def SpernerExactlyTwoIncidences
  (pi (Side : (Type 0)) (pi (SameSide :
    (pi (first : Side) (pi (second : Side) Prop)))
    (pi (UsesEdge : (pi (side : Side) Prop)) (Type 0))))
  (lam (Side : (Type 0)) (lam (SameSide :
    (pi (first : Side) (pi (second : Side) Prop)))
    (lam (UsesEdge : (pi (side : Side) Prop))
      (Sigma (first : Side)
        (Sigma (second : Side)
          (And (Not (SameSide first second))
            (And (UsesEdge first)
              (And (UsesEdge second)
                (pi (other : Side)
                  (pi (usesOther : (UsesEdge other))
                    (Or (SameSide other first)
                      (SameSide other second)))))))))))))

(def SpernerExactlyOneIncidence
  (pi (Side : (Type 0)) (pi (SameSide :
    (pi (first : Side) (pi (second : Side) Prop)))
    (pi (UsesEdge : (pi (side : Side) Prop)) (Type 0))))
  (lam (Side : (Type 0)) (lam (SameSide :
    (pi (first : Side) (pi (second : Side) Prop)))
    (lam (UsesEdge : (pi (side : Side) Prop))
      (Sigma (onlySide : Side)
        (And (UsesEdge onlySide)
          (pi (other : Side)
            (pi (usesOther : (UsesEdge other))
              (SameSide other onlySide)))))))))

(def SpernerMeshEdgeIncidenceLaw
  (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (triangleEdges :
      (SpernerTriangleEdgeSystem triangleCount edgeCount)) (Type 0))))
  (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (triangleEdges :
      (SpernerTriangleEdgeSystem triangleCount edgeCount))
      (pi (edge : (Fin edgeCount))
        (Sum
          (SpernerExactlyOneIncidence
            (SpernerTriangleSide triangleCount)
            (SpernerSameTriangleSide triangleCount)
            (lam (side : (SpernerTriangleSide triangleCount))
              (SpernerTriangleSideUsesEdge triangleCount edgeCount
                triangleEdges side edge)))
          (SpernerExactlyTwoIncidences
            (SpernerTriangleSide triangleCount)
            (SpernerSameTriangleSide triangleCount)
            (lam (side : (SpernerTriangleSide triangleCount))
              (SpernerTriangleSideUsesEdge triangleCount edgeCount
                triangleEdges side edge)))))))))

(def spernerEndpointZero
  (Fin (succ (succ zero)))
  (finIntro (succ (succ zero)) zero
    (pair (Le (succ zero) (succ (succ zero))) (succ zero)
      (refl Nat (succ (succ zero))))))
(def spernerEndpointOne
  (Fin (succ (succ zero)))
  (finIntro (succ (succ zero)) (succ zero)
    (pair (Le (succ (succ zero)) (succ (succ zero))) zero
      (refl Nat (succ (succ zero))))))

; Endpoint order is irrelevant when an edge is matched to its two vertices.
(def SpernerEdgeEndpointsMatch
  (pi (edgeCount : Nat) (pi (vertexCount : Nat)
    (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
      (pi (edge : (Fin edgeCount))
        (pi (left : (Fin vertexCount)) (pi (right : (Fin vertexCount)) Prop))))))
  (lam (edgeCount : Nat) (lam (vertexCount : Nat)
    (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
      (lam (edge : (Fin edgeCount)) (lam (left : (Fin vertexCount))
        (lam (right : (Fin vertexCount))
          (Or
            (And
              (Eq Nat (finValue vertexCount left)
                (finValue vertexCount (app (endpoints edge) spernerEndpointZero)))
              (Eq Nat (finValue vertexCount right)
                (finValue vertexCount (app (endpoints edge) spernerEndpointOne))))
            (And
              (Eq Nat (finValue vertexCount left)
                (finValue vertexCount (app (endpoints edge) spernerEndpointOne)))
              (Eq Nat (finValue vertexCount right)
                (finValue vertexCount (app (endpoints edge) spernerEndpointZero))))))))))))

; A boundary-side walk starts and ends at its prescribed simplex corners.
(def SpernerBoundaryPathEndpointLaw
  (pi (vertexCount : Nat) (pi (pathLength : Nat)
    (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
      (pi (start : (Fin vertexCount)) (pi (finish : (Fin vertexCount)) Prop)))))
  (lam (vertexCount : Nat) (lam (pathLength : Nat)
    (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
      (lam (start : (Fin vertexCount)) (lam (finish : (Fin vertexCount))
        (And
          (Eq Nat (finValue vertexCount (vertices zero))
            (finValue vertexCount start))
          (Eq Nat (finValue vertexCount (vertices pathLength))
            (finValue vertexCount finish))))))))
)

; Every listed path vertex belongs to the selected boundary side.
(def SpernerBoundaryPathVertexLaw
  (pi (vertexCount : Nat) (pi (pathLength : Nat)
    (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
      (pi (boundary : (SpernerBoundaryIncidence vertexCount))
        (pi (missingColor : SpernerColor) Prop)))))
  (lam (vertexCount : Nat) (lam (pathLength : Nat)
    (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
      (lam (boundary : (SpernerBoundaryIncidence vertexCount))
        (lam (missingColor : SpernerColor)
          (pi (position : (Fin (succ pathLength)))
            (boundary
              (vertices (finValue (succ pathLength) position))
              missingColor)))))))
)

; Each consecutive vertex pair is joined by its listed edge.
(def SpernerBoundaryPathEdgeLaw
  (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (vertexCount : Nat) (pi (pathLength : Nat)
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
            (pi (edges : (pi (position : Nat) (Fin edgeCount))) Prop))))))))
  (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (vertexCount : Nat) (lam (pathLength : Nat)
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
            (lam (edges : (pi (position : Nat) (Fin edgeCount)))
              (pi (position : (Fin pathLength))
                (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints
                  (edges (finValue pathLength position))
                  (vertices (finValue pathLength position))
                  (vertices (succ (finValue pathLength position))))))))))))
))

; Every listed path edge has a certificate that it has exactly one incident
; triangle side in the mesh.
(def SpernerBoundaryPathEdgeIncidenceCertificates
  (pi (triangleCount : Nat) (pi (edgeCount : Nat) (pi (pathLength : Nat)
    (pi (triangleEdges :
      (SpernerTriangleEdgeSystem triangleCount edgeCount))
      (pi (edges : (pi (position : Nat) (Fin edgeCount))) (Type 0))))))
  (lam (triangleCount : Nat) (lam (edgeCount : Nat) (lam (pathLength : Nat)
    (lam (triangleEdges :
      (SpernerTriangleEdgeSystem triangleCount edgeCount))
      (lam (edges : (pi (position : Nat) (Fin edgeCount)))
        (pi (position : (Fin pathLength))
          (SpernerExactlyOneIncidence
            (SpernerTriangleSide triangleCount)
            (SpernerSameTriangleSide triangleCount)
            (lam (side : (SpernerTriangleSide triangleCount))
              (SpernerTriangleSideUsesEdge triangleCount edgeCount
                triangleEdges side
                (edges (finValue pathLength position))))))))))
))

; A side path lists distinct boundary edges from one fixed corner to another.
; Its finite sequence and the edge/vertex incidence laws are explicit data.
(def SpernerBoundaryPathEdgesDistinct
  (pi (edgeCount : Nat) (pi (pathLength : Nat)
    (pi (edges : (pi (position : Nat) (Fin edgeCount))) Prop)))
  (lam (edgeCount : Nat) (lam (pathLength : Nat)
    (lam (edges : (pi (position : Nat) (Fin edgeCount)))
      (pi (first : (Fin pathLength))
        (pi (second : (Fin pathLength))
          (pi (different : (Not (Eq Nat
            (finValue pathLength first) (finValue pathLength second))))
            (Not (Eq Nat
              (finValue edgeCount (edges (finValue pathLength first)))
              (finValue edgeCount (edges (finValue pathLength second)))))))))))
)

; An edge lies on a selected simplex side when both of its endpoints lie there.
(def SpernerBoundarySideEdge
  (pi (edgeCount : Nat) (pi (vertexCount : Nat)
    (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
      (pi (boundary : (SpernerBoundaryIncidence vertexCount))
        (pi (missingColor : SpernerColor) (pi (edge : (Fin edgeCount)) Prop))))))
  (lam (edgeCount : Nat) (lam (vertexCount : Nat)
    (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
      (lam (boundary : (SpernerBoundaryIncidence vertexCount))
        (lam (missingColor : SpernerColor) (lam (edge : (Fin edgeCount))
          (And
            (boundary (app (endpoints edge) spernerEndpointZero) missingColor)
            (boundary (app (endpoints edge) spernerEndpointOne) missingColor))))))))
)

; The side path covers every mesh edge on that side with exactly one incident
; triangle side. This turns the path from a segment of the boundary into a
; complete enumeration of the selected outer side.
(def SpernerBoundaryPathCoversSideEdges
  (pi (triangleCount : Nat) (pi (edgeCount : Nat) (pi (vertexCount : Nat)
    (pi (pathLength : Nat)
      (pi (triangleEdges : (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (boundary : (SpernerBoundaryIncidence vertexCount))
            (pi (missingColor : SpernerColor)
              (pi (edges : (pi (position : Nat) (Fin edgeCount))) (Type 0))))))))))
  (lam (triangleCount : Nat) (lam (edgeCount : Nat) (lam (vertexCount : Nat)
    (lam (pathLength : Nat) (lam (triangleEdges :
      (SpernerTriangleEdgeSystem triangleCount edgeCount))
      (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
        (lam (boundary : (SpernerBoundaryIncidence vertexCount))
          (lam (missingColor : SpernerColor) (lam (edges :
            (pi (position : Nat) (Fin edgeCount)))
            (pi (edge : (Fin edgeCount))
              (pi (onSide : (SpernerBoundarySideEdge edgeCount vertexCount
                endpoints boundary missingColor edge))
                (pi (onlyIncident :
                  (SpernerExactlyOneIncidence
                    (SpernerTriangleSide triangleCount)
                    (SpernerSameTriangleSide triangleCount)
                    (lam (side : (SpernerTriangleSide triangleCount))
                      (SpernerTriangleSideUsesEdge triangleCount edgeCount
                        triangleEdges side edge))))
                  (Sigma (position : (Fin pathLength))
                    (Eq Nat (finValue edgeCount edge)
                      (finValue edgeCount
                        (edges (finValue pathLength position))))))))))))))))
))

(def SpernerBoundarySidePath
  (pi (triangleCount : Nat) (pi (edgeCount : Nat) (pi (vertexCount : Nat)
    (pi (pathLength : Nat)
      (pi (boundary : (SpernerBoundaryIncidence vertexCount))
        (pi (missingColor : SpernerColor)
          (pi (start : (Fin vertexCount)) (pi (finish : (Fin vertexCount))
            (pi (triangleEdges :
              (SpernerTriangleEdgeSystem triangleCount edgeCount))
              (pi (endpoints :
                (SpernerEdgeEndpointSystem edgeCount vertexCount))
                (Type 0)))))))))))
  (lam (triangleCount : Nat) (lam (edgeCount : Nat) (lam (vertexCount : Nat)
    (lam (pathLength : Nat)
      (lam (boundary : (SpernerBoundaryIncidence vertexCount))
        (lam (missingColor : SpernerColor)
          (lam (start : (Fin vertexCount)) (lam (finish : (Fin vertexCount))
            (lam (triangleEdges :
              (SpernerTriangleEdgeSystem triangleCount edgeCount))
              (lam (endpoints :
                (SpernerEdgeEndpointSystem edgeCount vertexCount))
                (Sigma (vertices : (pi (position : Nat) (Fin vertexCount)))
                  (Sigma (edges : (pi (position : Nat) (Fin edgeCount)))
                    (Sigma (incidences :
                      (SpernerBoundaryPathEdgeIncidenceCertificates
                        triangleCount edgeCount pathLength triangleEdges edges))
                      (Sigma (coverage :
                        (SpernerBoundaryPathCoversSideEdges
                          triangleCount edgeCount vertexCount pathLength
                          triangleEdges endpoints boundary missingColor edges))
                        (And
                          (SpernerBoundaryPathEndpointLaw vertexCount pathLength
                            vertices start finish)
                          (And
                            (SpernerBoundaryPathVertexLaw vertexCount pathLength
                              vertices boundary missingColor)
                            (And
                              (SpernerBoundaryPathEdgesDistinct edgeCount
                                pathLength edges)
                              (SpernerBoundaryPathEdgeLaw triangleCount edgeCount
                                vertexCount pathLength triangleEdges endpoints
                                vertices edges))))))))))))))))))
)

; Proper labeling makes every vertex on the side opposite color two binary.
(def spernerBoundaryPathHasBinaryLabels
  (pi (vertexCount : Nat) (pi (pathLength : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (boundary : (SpernerBoundaryIncidence vertexCount))
        (pi (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
            (pi (onSide : (SpernerBoundaryPathVertexLaw vertexCount pathLength
              vertices boundary spernerCornerTwo))
              (pi (position : (Fin (succ pathLength)))
                (Sum
                  (Eq Nat
                    (spernerColorValue
                      (app labels
                        (finValue vertexCount
                          (vertices (finValue (succ pathLength) position)))))
                    zero)
                  (Eq Nat
                    (spernerColorValue
                      (app labels
                        (finValue vertexCount
                          (vertices (finValue (succ pathLength) position)))))
                    (succ zero)))))))))))
  (lam (vertexCount : Nat) (lam (pathLength : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (boundary : (SpernerBoundaryIncidence vertexCount))
        (lam (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
            (lam (onSide : (SpernerBoundaryPathVertexLaw vertexCount pathLength
              vertices boundary spernerCornerTwo))
              (lam (position : (Fin (succ pathLength)))
                (spernerBoundarySideOppositeTwoUsesZeroOrOne
                  vertexCount labels boundary proper
                  (vertices (finValue (succ pathLength) position))
                  (onSide position))))))))))
)

; Corner side incidences plus the endpoint value equations fix the path labels.
(def spernerBoundaryPathCornerEndpointLabels
  (pi (vertexCount : Nat) (pi (pathLength : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (boundary : (SpernerBoundaryIncidence vertexCount))
        (pi (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
            (pi (start : (Fin vertexCount)) (pi (finish : (Fin vertexCount))
              (pi (endpointLaw : (SpernerBoundaryPathEndpointLaw
                vertexCount pathLength vertices start finish))
                (pi (startOnSideOne : (boundary start spernerCornerOne))
                  (pi (startOnSideTwo : (boundary start spernerCornerTwo))
                    (pi (finishOnSideZero : (boundary finish spernerCornerZero))
                      (pi (finishOnSideTwo : (boundary finish spernerCornerTwo))
                        (And
                          (Eq Nat
                            (spernerColorValue
                              (app labels (finValue vertexCount (vertices zero))))
                            zero)
                          (Eq Nat
                            (spernerColorValue
                              (app labels (finValue vertexCount (vertices pathLength))))
                            (succ zero))))))))))))))))
  (lam (vertexCount : Nat) (lam (pathLength : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (boundary : (SpernerBoundaryIncidence vertexCount))
        (lam (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
            (lam (start : (Fin vertexCount)) (lam (finish : (Fin vertexCount))
              (lam (endpointLaw : (SpernerBoundaryPathEndpointLaw
                vertexCount pathLength vertices start finish))
                (lam (startOnSideOne : (boundary start spernerCornerOne))
                  (lam (startOnSideTwo : (boundary start spernerCornerTwo))
                    (lam (finishOnSideZero : (boundary finish spernerCornerZero))
                      (lam (finishOnSideTwo : (boundary finish spernerCornerTwo))
                        (pair
                          (And
                            (Eq Nat
                              (spernerColorValue
                                (app labels (finValue vertexCount (vertices zero))))
                              zero)
                            (Eq Nat
                              (spernerColorValue
                                (app labels (finValue vertexCount (vertices pathLength))))
                              (succ zero)))
                          (eqTrans Nat
                            (spernerColorValue
                              (app labels (finValue vertexCount (vertices zero))))
                            (spernerColorValue (app labels (finValue vertexCount start)))
                            zero
                            (spernerVertexLabelsRespectValue vertexCount labels
                              (vertices zero) start (fst endpointLaw))
                            (spernerBoundaryCornerZeroHasColorZero vertexCount
                              labels boundary proper start startOnSideOne startOnSideTwo))
                          (eqTrans Nat
                            (spernerColorValue
                              (app labels (finValue vertexCount (vertices pathLength))))
                            (spernerColorValue (app labels (finValue vertexCount finish)))
                            (succ zero)
                            (spernerVertexLabelsRespectValue vertexCount labels
                              (vertices pathLength) finish (snd endpointLaw))
                            (spernerBoundaryCornerOneHasColorOne vertexCount
                              labels boundary proper finish finishOnSideZero finishOnSideTwo))))))))))))))))
)

(def SpernerBoundaryPathColorSequence
  (pi (vertexCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
        (pi (position : Nat) Nat))))
  (lam (vertexCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
        (lam (position : Nat)
          (spernerColorValue
            (app labels (finValue vertexCount (vertices position))))))))
)

; The boundary side's proper labels and corner incidences yield odd parity.
; Restrict the boundary path's finite-indexed color facts to every numeric
; position within the path prefix.
(def spernerBoundaryPathBinaryPrefix
  (pi (vertexCount : Nat) (pi (pathLength : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (boundary : (SpernerBoundaryIncidence vertexCount))
        (pi (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
            (pi (onSide : (SpernerBoundaryPathVertexLaw vertexCount pathLength
              vertices boundary spernerCornerTwo))
              (SpernerBinaryPrefix
                (SpernerBoundaryPathColorSequence vertexCount labels vertices)
                pathLength))))))))
  (lam (vertexCount : Nat) (lam (pathLength : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (boundary : (SpernerBoundaryIncidence vertexCount))
        (lam (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
            (lam (onSide : (SpernerBoundaryPathVertexLaw vertexCount pathLength
              vertices boundary spernerCornerTwo))
              (lam (position : Nat)
                (lam (bound : (Le position pathLength))
                  (spernerBoundaryPathHasBinaryLabels
                    vertexCount pathLength labels boundary proper vertices onSide
                    (finIntro (succ pathLength) position
                      (leSucc position pathLength bound))))))))))))
)


(def spernerBoundaryPathHasOddTransitionParity
  (pi (vertexCount : Nat) (pi (pathLength : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (boundary : (SpernerBoundaryIncidence vertexCount))
        (pi (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
            (pi (onSide : (SpernerBoundaryPathVertexLaw vertexCount pathLength
              vertices boundary spernerCornerTwo))
              (pi (start : (Fin vertexCount)) (pi (finish : (Fin vertexCount))
                (pi (endpointLaw : (SpernerBoundaryPathEndpointLaw
                  vertexCount pathLength vertices start finish))
                  (pi (startOnSideOne : (boundary start spernerCornerOne))
                    (pi (startOnSideTwo : (boundary start spernerCornerTwo))
                      (pi (finishOnSideZero : (boundary finish spernerCornerZero))
                        (pi (finishOnSideTwo : (boundary finish spernerCornerTwo))
                          (Eq Nat
                            (SpernerBinaryTransitionParity
                              (SpernerBoundaryPathColorSequence
                                vertexCount labels vertices)
                              pathLength)
                            (succ zero))))))))))))))))
  (lam (vertexCount : Nat) (lam (pathLength : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (boundary : (SpernerBoundaryIncidence vertexCount))
        (lam (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
            (lam (onSide : (SpernerBoundaryPathVertexLaw vertexCount pathLength
              vertices boundary spernerCornerTwo))
              (lam (start : (Fin vertexCount)) (lam (finish : (Fin vertexCount))
                (lam (endpointLaw : (SpernerBoundaryPathEndpointLaw
                  vertexCount pathLength vertices start finish))
                  (lam (startOnSideOne : (boundary start spernerCornerOne))
                    (lam (startOnSideTwo : (boundary start spernerCornerTwo))
                      (lam (finishOnSideZero : (boundary finish spernerCornerZero))
                        (lam (finishOnSideTwo : (boundary finish spernerCornerTwo))
                          (spernerBinaryPathTransitionParityIsOdd
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices)
                            pathLength
                            (spernerBoundaryPathHasBinaryLabels
                              vertexCount pathLength labels boundary proper
                              vertices onSide)
                            (fst (spernerBoundaryPathCornerEndpointLabels
                              vertexCount pathLength labels boundary proper
                              vertices start finish endpointLaw
                              startOnSideOne startOnSideTwo
                              finishOnSideZero finishOnSideTwo))
                            (snd (spernerBoundaryPathCornerEndpointLabels
                              vertexCount pathLength labels boundary proper
                              vertices start finish endpointLaw
                              startOnSideOne startOnSideTwo
                              finishOnSideZero finishOnSideTwo)))))))))))))))))
)

; The numeric transition count on the proper boundary path is odd.
(def spernerBoundaryPathTransitionCountOdd
  (pi (vertexCount : Nat) (pi (pathLength : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (boundary : (SpernerBoundaryIncidence vertexCount))
        (pi (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
            (pi (onSide : (SpernerBoundaryPathVertexLaw vertexCount pathLength
              vertices boundary spernerCornerTwo))
              (pi (start : (Fin vertexCount)) (pi (finish : (Fin vertexCount))
                (pi (endpointLaw : (SpernerBoundaryPathEndpointLaw
                  vertexCount pathLength vertices start finish))
                  (pi (startOnSideOne : (boundary start spernerCornerOne))
                    (pi (startOnSideTwo : (boundary start spernerCornerTwo))
                      (pi (finishOnSideZero : (boundary finish spernerCornerZero))
                        (pi (finishOnSideTwo : (boundary finish spernerCornerTwo))
                          (SpernerOdd
                            (SpernerTransitionCount
                              (SpernerBoundaryPathColorSequence
                                vertexCount labels vertices)
                              pathLength))))))))))))))))
  (lam (vertexCount : Nat) (lam (pathLength : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (boundary : (SpernerBoundaryIncidence vertexCount))
        (lam (proper : (SpernerProperBoundaryLabeling vertexCount labels boundary))
          (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
            (lam (onSide : (SpernerBoundaryPathVertexLaw vertexCount pathLength
              vertices boundary spernerCornerTwo))
              (lam (start : (Fin vertexCount)) (lam (finish : (Fin vertexCount))
                (lam (endpointLaw : (SpernerBoundaryPathEndpointLaw
                  vertexCount pathLength vertices start finish))
                  (lam (startOnSideOne : (boundary start spernerCornerOne))
                    (lam (startOnSideTwo : (boundary start spernerCornerTwo))
                      (lam (finishOnSideZero : (boundary finish spernerCornerZero))
                        (lam (finishOnSideTwo : (boundary finish spernerCornerTwo))
                          (spernerTransitionCountOddFromBinaryPrefix
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices)
                            (fst (spernerBoundaryPathCornerEndpointLabels
                              vertexCount pathLength labels boundary proper
                              vertices start finish endpointLaw
                              startOnSideOne startOnSideTwo
                              finishOnSideZero finishOnSideTwo))
                            pathLength
                            (spernerBoundaryPathBinaryPrefix
                              vertexCount pathLength labels boundary proper
                              vertices onSide)
                            (snd (spernerBoundaryPathCornerEndpointLabels
                              vertexCount pathLength labels boundary proper
                              vertices start finish endpointLaw
                              startOnSideOne startOnSideTwo
                              finishOnSideZero finishOnSideTwo)))))))))))))))))
)

; Each triangle side must connect the corresponding pair of triangle corners.
(def SpernerTriangleEdgeConsistency
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (triangleVertices :
      (SpernerTriangleVertexSystem triangleCount vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount)) Prop))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (triangleVertices :
      (SpernerTriangleVertexSystem triangleCount vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (triangle : (Fin triangleCount))
            (And
              (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints
                (app (triangleEdges triangle) spernerCornerZero)
                (app (triangleVertices triangle) spernerCornerZero)
                (app (triangleVertices triangle) spernerCornerOne))
              (And
                (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints
                  (app (triangleEdges triangle) spernerCornerOne)
                  (app (triangleVertices triangle) spernerCornerOne)
                  (app (triangleVertices triangle) spernerCornerTwo))
                (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints
                  (app (triangleEdges triangle) spernerCornerTwo)
                  (app (triangleVertices triangle) spernerCornerTwo)
                  (app (triangleVertices triangle) spernerCornerZero))))))))))))

(def spernerEdgeMarkedIndicatorMatchesVertices
  (pi (vertexCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
        (pi (edge : (Fin edgeCount))
          (pi (left : (Fin vertexCount)) (pi (right : (Fin vertexCount))
            (pi (matching :
              (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge left right))
              (Eq Nat (SpernerMarkedIndicator (SpernerVertexColorValue vertexCount labels left) (SpernerVertexColorValue vertexCount labels right)) (SpernerMarkedIndicator (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointZero)) (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointOne))))))))))))
  (lam (vertexCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
        (lam (edge : (Fin edgeCount))
          (lam (left : (Fin vertexCount)) (lam (right : (Fin vertexCount))
            (lam (matching :
              (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge left right))
              (sumRec
                (lam (_ : (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge left right)) (Eq Nat (SpernerMarkedIndicator (SpernerVertexColorValue vertexCount labels left) (SpernerVertexColorValue vertexCount labels right)) (SpernerMarkedIndicator (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointZero)) (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointOne)))))
                (lam (ordered :
                  (And
                    (Eq Nat (finValue vertexCount left) (finValue vertexCount (app (endpoints edge) spernerEndpointZero)))
                    (Eq Nat (finValue vertexCount right) (finValue vertexCount (app (endpoints edge) spernerEndpointOne)))))
                  (spernerMarkedValuesIndicatorCongruence
              (SpernerVertexColorValue vertexCount labels left) (SpernerVertexColorValue vertexCount labels right) (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointZero)) (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointOne))
              (spernerVertexLabelsRespectValue vertexCount labels left (app (endpoints edge) spernerEndpointZero) (fst ordered))
              (spernerVertexLabelsRespectValue vertexCount labels right (app (endpoints edge) spernerEndpointOne) (snd ordered))))
                (lam (reversed :
                  (And
                    (Eq Nat (finValue vertexCount left) (finValue vertexCount (app (endpoints edge) spernerEndpointOne)))
                    (Eq Nat (finValue vertexCount right) (finValue vertexCount (app (endpoints edge) spernerEndpointZero)))))
                  (eqTrans Nat
                (SpernerMarkedIndicator (SpernerVertexColorValue vertexCount labels left) (SpernerVertexColorValue vertexCount labels right))
                (SpernerMarkedIndicator (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointOne)) (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointZero)))
                (SpernerMarkedIndicator (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointZero)) (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointOne)))
                (spernerMarkedValuesIndicatorCongruence
                (SpernerVertexColorValue vertexCount labels left) (SpernerVertexColorValue vertexCount labels right) (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointOne)) (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointZero))
                (spernerVertexLabelsRespectValue vertexCount labels left (app (endpoints edge) spernerEndpointOne) (fst reversed))
                (spernerVertexLabelsRespectValue vertexCount labels right (app (endpoints edge) spernerEndpointZero) (snd reversed)))
                (spernerMarkedValuesIndicatorSymmetric (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointOne)) (SpernerVertexColorValue vertexCount labels (app (endpoints edge) spernerEndpointZero)))))
                matching))))))))))

; Each listed side edge has the same marked status as the corresponding step
; between its two consecutive path vertices.
(def spernerBoundaryPathEdgeIndicatorMatchesVertices
  (pi (vertexCount : Nat) (pi (edgeCount : Nat) (pi (triangleCount : Nat)
    (pi (pathLength : Nat)
      (pi (labels : (SpernerVertexLabeling vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
              (pi (edges : (pi (position : Nat) (Fin edgeCount)))
                (pi (edgeLaw : (SpernerBoundaryPathEdgeLaw triangleCount
                  edgeCount vertexCount pathLength triangleEdges endpoints
                  vertices edges))
                  (pi (position : (Fin pathLength))
                    (Eq Nat
                      (SpernerMarkedIndicator
                        (SpernerVertexColorValue vertexCount labels
                          (vertices (finValue pathLength position)))
                        (SpernerVertexColorValue vertexCount labels
                          (vertices (succ (finValue pathLength position)))))
                      (SpernerMarkedIndicator
                        (SpernerVertexColorValue vertexCount labels
                          (app (endpoints
                            (edges (finValue pathLength position)))
                            spernerEndpointZero))
                        (SpernerVertexColorValue vertexCount labels
                          (app (endpoints
                            (edges (finValue pathLength position)))
                            spernerEndpointOne)))))))))))))))
  (lam (vertexCount : Nat) (lam (edgeCount : Nat) (lam (triangleCount : Nat)
    (lam (pathLength : Nat)
      (lam (labels : (SpernerVertexLabeling vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
              (lam (edges : (pi (position : Nat) (Fin edgeCount)))
                (lam (edgeLaw : (SpernerBoundaryPathEdgeLaw triangleCount
                  edgeCount vertexCount pathLength triangleEdges endpoints
                  vertices edges))
                  (lam (position : (Fin pathLength))
                    (spernerEdgeMarkedIndicatorMatchesVertices
                      vertexCount edgeCount labels endpoints
                      (edges (finValue pathLength position))
                      (vertices (finValue pathLength position))
                      (vertices (succ (finValue pathLength position)))
                      (edgeLaw position))))))))))))
))

(def spernerBoundaryPathEdgeMatchesTransitionIndicator
  (pi (vertexCount : Nat) (pi (edgeCount : Nat) (pi (triangleCount : Nat)
    (pi (pathLength : Nat)
      (pi (labels : (SpernerVertexLabeling vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
              (pi (edges : (pi (position : Nat) (Fin edgeCount)))
                (pi (edgeLaw : (SpernerBoundaryPathEdgeLaw triangleCount
                  edgeCount vertexCount pathLength triangleEdges endpoints
                  vertices edges))
                  (pi (binaryPrefix :
                    (SpernerBinaryPrefix
                      (SpernerBoundaryPathColorSequence
                        vertexCount labels vertices)
                      pathLength))
                    (pi (position : (Fin pathLength))
                      (Eq Nat
                        (SpernerMarkedIndicator
                          (SpernerVertexColorValue vertexCount labels
                            (app (endpoints
                              (edges (finValue pathLength position)))
                              spernerEndpointZero))
                          (SpernerVertexColorValue vertexCount labels
                            (app (endpoints
                              (edges (finValue pathLength position)))
                              spernerEndpointOne)))
                        (spernerTransitionIndicator
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices
                            (finValue pathLength position))
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices
                            (succ (finValue pathLength position)))
                          (eqDec
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices
                              (finValue pathLength position))
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices
                              (succ (finValue pathLength position))))))))))))))))))
  (lam (vertexCount : Nat) (lam (edgeCount : Nat) (lam (triangleCount : Nat)
    (lam (pathLength : Nat)
      (lam (labels : (SpernerVertexLabeling vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
              (lam (edges : (pi (position : Nat) (Fin edgeCount)))
                (lam (edgeLaw : (SpernerBoundaryPathEdgeLaw triangleCount
                  edgeCount vertexCount pathLength triangleEdges endpoints
                  vertices edges))
                  (lam (binaryPrefix :
                    (SpernerBinaryPrefix
                      (SpernerBoundaryPathColorSequence
                        vertexCount labels vertices)
                      pathLength))
                    (lam (position : (Fin pathLength))
                      (eqTrans Nat
                        (SpernerMarkedIndicator
                          (SpernerVertexColorValue vertexCount labels
                            (app (endpoints
                              (edges (finValue pathLength position)))
                              spernerEndpointZero))
                          (SpernerVertexColorValue vertexCount labels
                            (app (endpoints
                              (edges (finValue pathLength position)))
                              spernerEndpointOne)))
                        (SpernerMarkedIndicator
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices
                            (finValue pathLength position))
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices
                            (succ (finValue pathLength position))))
                        (spernerTransitionIndicator
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices
                            (finValue pathLength position))
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices
                            (succ (finValue pathLength position)))
                          (eqDec
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices
                              (finValue pathLength position))
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices
                              (succ (finValue pathLength position)))))
                        (eqSymm Nat
                          (SpernerMarkedIndicator
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices
                              (finValue pathLength position))
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices
                              (succ (finValue pathLength position))))
                          (SpernerMarkedIndicator
                            (SpernerVertexColorValue vertexCount labels
                              (app (endpoints
                                (edges (finValue pathLength position)))
                                spernerEndpointZero))
                            (SpernerVertexColorValue vertexCount labels
                              (app (endpoints
                                (edges (finValue pathLength position)))
                                spernerEndpointOne)))
                          (spernerBoundaryPathEdgeIndicatorMatchesVertices
                            vertexCount edgeCount triangleCount pathLength
                            labels triangleEdges endpoints vertices edges
                            edgeLaw position))
                        (spernerMarkedIndicatorEqualsTransitionForBinaryValues
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices
                            (finValue pathLength position))
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices
                            (succ (finValue pathLength position)))
                          (binaryPrefix
                            (finValue pathLength position)
                            (leTrans (finValue pathLength position)
                              (succ (finValue pathLength position)) pathLength
                              (leSelfSucc (finValue pathLength position))
                              (finBelow pathLength position)))
                          (binaryPrefix
                            (succ (finValue pathLength position))
                            (finBelow pathLength position))))))))))))))))
)

(def SpernerBoundaryPathMarkedEdgeSequence
  (pi (vertexCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
        (pi (edges : (pi (position : Nat) (Fin edgeCount)))
          (pi (position : Nat) Nat))))))
  (lam (vertexCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
        (lam (edges : (pi (position : Nat) (Fin edgeCount)))
          (lam (position : Nat)
            (SpernerMarkedIndicator
              (SpernerVertexColorValue vertexCount labels
                (app (endpoints (edges position)) spernerEndpointZero))
              (SpernerVertexColorValue vertexCount labels
                (app (endpoints (edges position)) spernerEndpointOne)))))))))
)

(def spernerBoundaryPathMarkedEdgeSumEqualsTransitionCount
  (pi (vertexCount : Nat) (pi (edgeCount : Nat) (pi (triangleCount : Nat)
    (pi (pathLength : Nat)
      (pi (labels : (SpernerVertexLabeling vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
              (pi (edges : (pi (position : Nat) (Fin edgeCount)))
                (pi (edgeLaw : (SpernerBoundaryPathEdgeLaw triangleCount
                  edgeCount vertexCount pathLength triangleEdges endpoints
                  vertices edges))
                  (pi (binaryPrefix :
                    (SpernerBinaryPrefix
                      (SpernerBoundaryPathColorSequence
                        vertexCount labels vertices)
                      pathLength))
                    (Eq Nat
                      (SpernerFiniteSum
                        (SpernerBoundaryPathMarkedEdgeSequence
                          vertexCount edgeCount labels endpoints edges)
                        pathLength)
                      (SpernerTransitionCount
                        (SpernerBoundaryPathColorSequence
                          vertexCount labels vertices)
                        pathLength)))))))))))))
  (lam (vertexCount : Nat) (lam (edgeCount : Nat) (lam (triangleCount : Nat)
    (lam (pathLength : Nat)
      (lam (labels : (SpernerVertexLabeling vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
              (lam (edges : (pi (position : Nat) (Fin edgeCount)))
                (lam (edgeLaw : (SpernerBoundaryPathEdgeLaw triangleCount
                  edgeCount vertexCount pathLength triangleEdges endpoints
                  vertices edges))
                  (lam (binaryPrefix :
                    (SpernerBinaryPrefix
                      (SpernerBoundaryPathColorSequence
                        vertexCount labels vertices)
                      pathLength))
                    (eqTrans Nat
                      (SpernerFiniteSum
                        (SpernerBoundaryPathMarkedEdgeSequence
                          vertexCount edgeCount labels endpoints edges)
                        pathLength)
                      (SpernerFiniteSum
                        (lam (position : Nat)
                          (spernerTransitionIndicator
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices position)
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices (succ position))
                            (eqDec
                              (SpernerBoundaryPathColorSequence
                                vertexCount labels vertices position)
                              (SpernerBoundaryPathColorSequence
                                vertexCount labels vertices (succ position)))))
                        pathLength)
                      (SpernerTransitionCount
                        (SpernerBoundaryPathColorSequence
                          vertexCount labels vertices)
                        pathLength)
                      (spernerFiniteSumCongruenceBelowCount
                        (SpernerBoundaryPathMarkedEdgeSequence
                          vertexCount edgeCount labels endpoints edges)
                        (lam (position : Nat)
                          (spernerTransitionIndicator
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices position)
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices (succ position))
                            (eqDec
                              (SpernerBoundaryPathColorSequence
                                vertexCount labels vertices position)
                              (SpernerBoundaryPathColorSequence
                                vertexCount labels vertices (succ position)))))
                        pathLength
                        (lam (position : Nat)
                          (lam (below : (Lt position pathLength))
                            (spernerBoundaryPathEdgeMatchesTransitionIndicator
                              vertexCount edgeCount triangleCount pathLength
                              labels triangleEdges endpoints vertices edges
                              edgeLaw binaryPrefix
                              (finIntro pathLength position below)))))
                      (refl Nat
                        (SpernerTransitionCount
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices)
                          pathLength)))))))))))))
)
)

; The marked-edge count along the boundary path inherits odd transition parity.
(def spernerBoundaryPathMarkedEdgeSumOdd
  (pi (vertexCount : Nat) (pi (edgeCount : Nat) (pi (triangleCount : Nat)
    (pi (pathLength : Nat)
      (pi (labels : (SpernerVertexLabeling vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (vertices : (pi (position : Nat) (Fin vertexCount)))
              (pi (edges : (pi (position : Nat) (Fin edgeCount)))
                (pi (edgeLaw : (SpernerBoundaryPathEdgeLaw triangleCount
                  edgeCount vertexCount pathLength triangleEdges endpoints
                  vertices edges))
                  (pi (binaryPrefix :
                    (SpernerBinaryPrefix
                      (SpernerBoundaryPathColorSequence
                        vertexCount labels vertices)
                      pathLength))
                    (pi (transitionOdd :
                      (SpernerOdd
                        (SpernerTransitionCount
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices)
                          pathLength)))
                      (SpernerOdd
                        (SpernerFiniteSum
                          (SpernerBoundaryPathMarkedEdgeSequence
                            vertexCount edgeCount labels endpoints edges)
                          pathLength))))))))))))))
  (lam (vertexCount : Nat) (lam (edgeCount : Nat) (lam (triangleCount : Nat)
    (lam (pathLength : Nat)
      (lam (labels : (SpernerVertexLabeling vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (vertices : (pi (position : Nat) (Fin vertexCount)))
              (lam (edges : (pi (position : Nat) (Fin edgeCount)))
                (lam (edgeLaw : (SpernerBoundaryPathEdgeLaw triangleCount
                  edgeCount vertexCount pathLength triangleEdges endpoints
                  vertices edges))
                  (lam (binaryPrefix :
                    (SpernerBinaryPrefix
                      (SpernerBoundaryPathColorSequence
                        vertexCount labels vertices)
                      pathLength))
                    (lam (transitionOdd :
                      (SpernerOdd
                        (SpernerTransitionCount
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices)
                          pathLength)))
                      (spernerOddTransport
                        (SpernerTransitionCount
                          (SpernerBoundaryPathColorSequence
                            vertexCount labels vertices)
                          pathLength)
                        (SpernerFiniteSum
                          (SpernerBoundaryPathMarkedEdgeSequence
                            vertexCount edgeCount labels endpoints edges)
                          pathLength)
                        (eqSymm Nat
                          (SpernerFiniteSum
                            (SpernerBoundaryPathMarkedEdgeSequence
                              vertexCount edgeCount labels endpoints edges)
                            pathLength)
                          (SpernerTransitionCount
                            (SpernerBoundaryPathColorSequence
                              vertexCount labels vertices)
                            pathLength)
                          (spernerBoundaryPathMarkedEdgeSumEqualsTransitionCount
                            vertexCount edgeCount triangleCount pathLength
                            labels triangleEdges endpoints vertices edges
                            edgeLaw binaryPrefix))
                        transitionOdd)))))))))))))
)

(def spernerSharedEdgeSidesHaveSameIndicator
  (pi (vertexCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
        (pi (edge : (Fin edgeCount))
          (pi (firstLeft : (Fin vertexCount))
            (pi (firstRight : (Fin vertexCount))
              (pi (firstMatch : (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge firstLeft firstRight))
                (pi (secondLeft : (Fin vertexCount))
                  (pi (secondRight : (Fin vertexCount))
                    (pi (secondMatch : (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge secondLeft secondRight))
                      (Eq Nat
                        (SpernerMarkedIndicator
                          (SpernerVertexColorValue vertexCount labels firstLeft)
                          (SpernerVertexColorValue vertexCount labels firstRight))
                        (SpernerMarkedIndicator
                          (SpernerVertexColorValue vertexCount labels secondLeft)
                          (SpernerVertexColorValue vertexCount labels secondRight))))))))))))))
  (lam (vertexCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
        (lam (edge : (Fin edgeCount))
          (lam (firstLeft : (Fin vertexCount))
            (lam (firstRight : (Fin vertexCount))
              (lam (firstMatch : (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge firstLeft firstRight))
                (lam (secondLeft : (Fin vertexCount))
                  (lam (secondRight : (Fin vertexCount))
                    (lam (secondMatch : (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge secondLeft secondRight))
                      (eqTrans Nat
                        (SpernerMarkedIndicator
                          (SpernerVertexColorValue vertexCount labels firstLeft)
                          (SpernerVertexColorValue vertexCount labels firstRight))
                        (SpernerMarkedIndicator
                          (SpernerVertexColorValue vertexCount labels
                            (app (endpoints edge) spernerEndpointZero))
                          (SpernerVertexColorValue vertexCount labels
                            (app (endpoints edge) spernerEndpointOne)))
                        (SpernerMarkedIndicator
                          (SpernerVertexColorValue vertexCount labels secondLeft)
                          (SpernerVertexColorValue vertexCount labels secondRight))
                        (spernerEdgeMarkedIndicatorMatchesVertices
                          vertexCount edgeCount labels endpoints edge
                          firstLeft firstRight firstMatch)
                        (eqSymm Nat
                          (SpernerMarkedIndicator
                            (SpernerVertexColorValue vertexCount labels secondLeft)
                            (SpernerVertexColorValue vertexCount labels secondRight))
                          (SpernerMarkedIndicator
                            (SpernerVertexColorValue vertexCount labels
                              (app (endpoints edge) spernerEndpointZero))
                            (SpernerVertexColorValue vertexCount labels
                              (app (endpoints edge) spernerEndpointOne)))
                          (spernerEdgeMarkedIndicatorMatchesVertices
                            vertexCount edgeCount labels endpoints edge
                            secondLeft secondRight secondMatch)))))))))))))))

(def spernerSharedEdgeSidesEven
  (pi (vertexCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
        (pi (edge : (Fin edgeCount))
          (pi (firstLeft : (Fin vertexCount))
            (pi (firstRight : (Fin vertexCount))
              (pi (firstMatch : (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge firstLeft firstRight))
                (pi (secondLeft : (Fin vertexCount))
                  (pi (secondRight : (Fin vertexCount))
                    (pi (secondMatch : (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge secondLeft secondRight))
                      (SpernerEven
                        (add
                          (SpernerMarkedIndicator
                            (SpernerVertexColorValue vertexCount labels firstLeft)
                            (SpernerVertexColorValue vertexCount labels firstRight))
                          (SpernerMarkedIndicator
                            (SpernerVertexColorValue vertexCount labels secondLeft)
                            (SpernerVertexColorValue vertexCount labels secondRight)))))))))))))))
  (lam (vertexCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
        (lam (edge : (Fin edgeCount))
          (lam (firstLeft : (Fin vertexCount))
            (lam (firstRight : (Fin vertexCount))
              (lam (firstMatch : (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge firstLeft firstRight))
                (lam (secondLeft : (Fin vertexCount))
                  (lam (secondRight : (Fin vertexCount))
                    (lam (secondMatch : (SpernerEdgeEndpointsMatch edgeCount vertexCount endpoints edge secondLeft secondRight))
                      (spernerEqualMarkedIndicatorsEven
                        (SpernerVertexColorValue vertexCount labels firstLeft)
                        (SpernerVertexColorValue vertexCount labels firstRight)
                        (SpernerVertexColorValue vertexCount labels secondLeft)
                        (SpernerVertexColorValue vertexCount labels secondRight)
                        (spernerSharedEdgeSidesHaveSameIndicator
                          vertexCount edgeCount labels endpoints edge
                          firstLeft firstRight firstMatch
                          secondLeft secondRight secondMatch))))))))))))))

; A finite mesh skeleton records all triangle corners, triangle edge slots,
; and edge endpoints. Geometric and incidence laws are separate propositions.
(def SpernerFiniteMesh
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat) (Type 0))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (Sigma (triangleVertices :
      (SpernerTriangleVertexSystem triangleCount vertexCount))
      (Sigma (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (Sigma (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (SpernerMeshEdgeIncidenceLaw triangleCount edgeCount triangleEdges)))))))
)

; Pull a global vertex labeling back to the three corners of every triangle.
(def SpernerInducedTriangleLabels
  (pi (vertexCount : Nat) (pi (triangleCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (triangle : (Fin triangleCount)) SpernerTriangleLabels)))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (triangle : (Fin triangleCount))
          (lam (corner : (Fin (succ (succ (succ zero)))))
            (app labels
              (finValue vertexCount
                (app (triangleVertices triangle) corner))))))))
)
)

; The first triangle-side marked status agrees with its mesh edge.
(def spernerTriangleFirstSideIndicatorMatchesMeshEdge
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (pi (triangle : (Fin triangleCount))
                (Eq Nat
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerZero))
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerOne)))
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerZero)) spernerEndpointZero))
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerZero)) spernerEndpointOne)))))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (lam (triangle : (Fin triangleCount))
                (spernerEdgeMarkedIndicatorMatchesVertices
                  vertexCount edgeCount labels endpoints
                  (app (triangleEdges triangle) spernerCornerZero)
                  (app (triangleVertices triangle) spernerCornerZero)
                  (app (triangleVertices triangle) spernerCornerOne)
                  (fst (consistent triangle))))))))))))
)

; The second triangle-side marked status agrees with its mesh edge.
(def spernerTriangleSecondSideIndicatorMatchesMeshEdge
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (pi (triangle : (Fin triangleCount))
                (Eq Nat
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerOne))
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerTwo)))
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerOne)) spernerEndpointZero))
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerOne)) spernerEndpointOne)))))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (lam (triangle : (Fin triangleCount))
                (spernerEdgeMarkedIndicatorMatchesVertices
                  vertexCount edgeCount labels endpoints
                  (app (triangleEdges triangle) spernerCornerOne)
                  (app (triangleVertices triangle) spernerCornerOne)
                  (app (triangleVertices triangle) spernerCornerTwo)
                  (fst (snd (consistent triangle)))))))))))))
)

; The third triangle-side marked status agrees with its mesh edge.
(def spernerTriangleThirdSideIndicatorMatchesMeshEdge
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (pi (triangle : (Fin triangleCount))
                (Eq Nat
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerTwo))
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerZero)))
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerTwo)) spernerEndpointZero))
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerTwo)) spernerEndpointOne)))))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (lam (triangle : (Fin triangleCount))
                (spernerEdgeMarkedIndicatorMatchesVertices
                  vertexCount edgeCount labels endpoints
                  (app (triangleEdges triangle) spernerCornerTwo)
                  (app (triangleVertices triangle) spernerCornerTwo)
                  (app (triangleVertices triangle) spernerCornerZero)
                  (snd (snd (consistent triangle)))))))))))))
)

; Sum the marked endpoint indicators on all three edge slots of a triangle.
(def SpernerMeshTriangleEdgeMarkedCount
  (pi (vertexCount : Nat)
    (pi (triangleCount : Nat)
      (pi (edgeCount : Nat)
        (pi (labels : (SpernerVertexLabeling vertexCount))
          (pi (triangleEdges :
            (SpernerTriangleEdgeSystem triangleCount edgeCount))
            (pi (endpoints :
              (SpernerEdgeEndpointSystem edgeCount vertexCount))
              (pi (triangle : (Fin triangleCount)) Nat)))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (triangle : (Fin triangleCount))
            (add
              (SpernerMarkedIndicator
                (SpernerVertexColorValue vertexCount labels
                  (app (endpoints (app (triangleEdges triangle)
                    spernerCornerZero)) spernerEndpointZero))
                (SpernerVertexColorValue vertexCount labels
                  (app (endpoints (app (triangleEdges triangle)
                    spernerCornerZero)) spernerEndpointOne)))
              (add
                (SpernerMarkedIndicator
                  (SpernerVertexColorValue vertexCount labels
                    (app (endpoints (app (triangleEdges triangle)
                      spernerCornerOne)) spernerEndpointZero))
                  (SpernerVertexColorValue vertexCount labels
                    (app (endpoints (app (triangleEdges triangle)
                      spernerCornerOne)) spernerEndpointOne)))
                (SpernerMarkedIndicator
                  (SpernerVertexColorValue vertexCount labels
                    (app (endpoints (app (triangleEdges triangle)
                      spernerCornerTwo)) spernerEndpointZero))
                  (SpernerVertexColorValue vertexCount labels
                    (app (endpoints (app (triangleEdges triangle)
                      spernerCornerTwo)) spernerEndpointOne))))))))))))
)

; The marked status carried by one triangle-side mesh-edge slot.
(def SpernerMeshTriangleSideEndpointMarkedIndicator
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges : (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (triangle : (Fin triangleCount))
            (pi (side : (Fin (succ (succ (succ zero))))) Nat))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (triangle : (Fin triangleCount))
            (lam (side : (Fin (succ (succ (succ zero)))))
              (SpernerMarkedIndicator
                (SpernerVertexColorValue vertexCount labels
                  (app (endpoints (app (triangleEdges triangle) side))
                    spernerEndpointZero))
                (SpernerVertexColorValue vertexCount labels
                  (app (endpoints (app (triangleEdges triangle) side))
                    spernerEndpointOne))))))))))
))

; Summing one side's marked contribution over every mesh edge recovers it.
(def spernerMeshTriangleSideMarkedSumOverEdges
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (triangle : (Fin triangleCount))
            (pi (side : (Fin (succ (succ (succ zero)))))
              (Eq Nat
                (SpernerFiniteSum
                  (lam (edgeIndex : Nat)
                    (mul
                      (SpernerMeshTriangleSideEndpointMarkedIndicator
                        vertexCount triangleCount edgeCount labels
                        triangleEdges endpoints triangle side)
                      (spernerIndicator
                        (Eq Nat edgeIndex
                          (finValue edgeCount
                            (app (triangleEdges triangle) side)))
                        (eqDec edgeIndex
                          (finValue edgeCount
                            (app (triangleEdges triangle) side))))))
                  edgeCount)
                (SpernerMeshTriangleSideEndpointMarkedIndicator
                  vertexCount triangleCount edgeCount labels triangleEdges
                  endpoints triangle side))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (triangle : (Fin triangleCount))
            (lam (side : (Fin (succ (succ (succ zero)))))
              (spernerFiniteSumWeightedEqIndicatorInRange
                (SpernerMeshTriangleSideEndpointMarkedIndicator
                  vertexCount triangleCount edgeCount labels triangleEdges
                  endpoints triangle side)
                (finValue edgeCount (app (triangleEdges triangle) side))
                edgeCount
                (finBelow edgeCount (app (triangleEdges triangle) side)))))))))))
)

; One triangle side's marked contribution, selected at its assigned edge.
(def SpernerMeshTriangleSideEdgeContribution
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (triangle : (Fin triangleCount))
            (pi (side : (Fin (succ (succ (succ zero)))))
              (pi (edgeIndex : Nat) Nat)))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (triangle : (Fin triangleCount))
            (lam (side : (Fin (succ (succ (succ zero)))))
              (lam (edgeIndex : Nat)
                (mul
                  (SpernerMeshTriangleSideEndpointMarkedIndicator
                    vertexCount triangleCount edgeCount labels triangleEdges
                    endpoints triangle side)
                  (spernerIndicator
                    (Eq Nat edgeIndex
                      (finValue edgeCount
                        (app (triangleEdges triangle) side)))
                    (eqDec edgeIndex
                      (finValue edgeCount
                        (app (triangleEdges triangle) side))))))))))))
)))

; Group the selected side contributions for one triangle at one edge number.
(def SpernerMeshTriangleEdgeContributionAt
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (triangle : (Fin triangleCount))
            (pi (edgeIndex : Nat) Nat))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (triangle : (Fin triangleCount))
            (lam (edgeIndex : Nat)
              (add
                (SpernerMeshTriangleSideEdgeContribution vertexCount
                  triangleCount edgeCount labels triangleEdges endpoints
                  triangle spernerCornerZero edgeIndex)
                (add
                  (SpernerMeshTriangleSideEdgeContribution vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    triangle spernerCornerOne edgeIndex)
                  (SpernerMeshTriangleSideEdgeContribution vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    triangle spernerCornerTwo edgeIndex)))))))))))
)

; Summing over all edge numbers recovers all three marked sides of a triangle.
(def spernerMeshTriangleEdgeContributionSum
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (triangle : (Fin triangleCount))
            (Eq Nat
              (SpernerFiniteSum
                (lam (edgeIndex : Nat)
                  (SpernerMeshTriangleEdgeContributionAt vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    triangle edgeIndex))
                edgeCount)
              (SpernerMeshTriangleEdgeMarkedCount vertexCount triangleCount
                edgeCount labels triangleEdges endpoints triangle)))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (triangle : (Fin triangleCount))
            (eqTrans Nat
              (SpernerFiniteSum
                (lam (edgeIndex : Nat)
                  (SpernerMeshTriangleEdgeContributionAt vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    triangle edgeIndex))
                edgeCount)
              (add
                (SpernerFiniteSum
                  (lam (edgeIndex : Nat)
                    (SpernerMeshTriangleSideEdgeContribution vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      triangle spernerCornerZero edgeIndex))
                  edgeCount)
                (add
                  (SpernerFiniteSum
                    (lam (edgeIndex : Nat)
                      (SpernerMeshTriangleSideEdgeContribution vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        triangle spernerCornerOne edgeIndex))
                    edgeCount)
                  (SpernerFiniteSum
                    (lam (edgeIndex : Nat)
                      (SpernerMeshTriangleSideEdgeContribution vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        triangle spernerCornerTwo edgeIndex))
                    edgeCount)))
              (SpernerMeshTriangleEdgeMarkedCount vertexCount triangleCount
                edgeCount labels triangleEdges endpoints triangle)
              (spernerFiniteSumThreeTermAdd
                (lam (edgeIndex : Nat)
                  (SpernerMeshTriangleSideEdgeContribution vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    triangle spernerCornerZero edgeIndex))
                (lam (edgeIndex : Nat)
                  (SpernerMeshTriangleSideEdgeContribution vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    triangle spernerCornerOne edgeIndex))
                (lam (edgeIndex : Nat)
                  (SpernerMeshTriangleSideEdgeContribution vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    triangle spernerCornerTwo edgeIndex))
                edgeCount)
              (spernerThreeTermSumCongruence
                (SpernerFiniteSum
                  (lam (edgeIndex : Nat)
                    (SpernerMeshTriangleSideEdgeContribution vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      triangle spernerCornerZero edgeIndex))
                  edgeCount)
                (SpernerFiniteSum
                  (lam (edgeIndex : Nat)
                    (SpernerMeshTriangleSideEdgeContribution vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      triangle spernerCornerOne edgeIndex))
                  edgeCount)
                (SpernerFiniteSum
                  (lam (edgeIndex : Nat)
                    (SpernerMeshTriangleSideEdgeContribution vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      triangle spernerCornerTwo edgeIndex))
                  edgeCount)
                (SpernerMeshTriangleSideEndpointMarkedIndicator
                  vertexCount triangleCount edgeCount labels triangleEdges
                  endpoints triangle spernerCornerZero)
                (SpernerMeshTriangleSideEndpointMarkedIndicator
                  vertexCount triangleCount edgeCount labels triangleEdges
                  endpoints triangle spernerCornerOne)
                (SpernerMeshTriangleSideEndpointMarkedIndicator
                  vertexCount triangleCount edgeCount labels triangleEdges
                  endpoints triangle spernerCornerTwo)
                (spernerMeshTriangleSideMarkedSumOverEdges
                  vertexCount triangleCount edgeCount labels triangleEdges
                  endpoints triangle spernerCornerZero)
                (spernerMeshTriangleSideMarkedSumOverEdges
                  vertexCount triangleCount edgeCount labels triangleEdges
                  endpoints triangle spernerCornerOne)
                (spernerMeshTriangleSideMarkedSumOverEdges
                  vertexCount triangleCount edgeCount labels triangleEdges
                  endpoints triangle spernerCornerTwo)))))))))))

; Each triangle's local marked count equals the sum on its mesh edges.
(def spernerTriangleMarkedCountEqualsMeshEdgeCount
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (pi (triangle : (Fin triangleCount))
                (Eq Nat
                  (spernerTriangleMarkedEdgeCount
                    (SpernerInducedTriangleLabels vertexCount triangleCount
                      labels triangleVertices triangle))
                  (SpernerMeshTriangleEdgeMarkedCount vertexCount triangleCount
                    edgeCount labels triangleEdges endpoints triangle)))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (lam (triangle : (Fin triangleCount))
                (spernerThreeTermSumCongruence
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerZero))
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerOne)))
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerOne))
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerTwo)))
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerTwo))
                    (SpernerVertexColorValue vertexCount labels
                      (app (triangleVertices triangle) spernerCornerZero)))
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerZero)) spernerEndpointZero))
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerZero)) spernerEndpointOne)))
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerOne)) spernerEndpointZero))
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerOne)) spernerEndpointOne)))
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerTwo)) spernerEndpointZero))
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints (app (triangleEdges triangle)
                        spernerCornerTwo)) spernerEndpointOne)))
                  (spernerTriangleFirstSideIndicatorMatchesMeshEdge
                    vertexCount triangleCount edgeCount labels triangleVertices
                    triangleEdges endpoints consistent triangle)
                  (spernerTriangleSecondSideIndicatorMatchesMeshEdge
                    vertexCount triangleCount edgeCount labels triangleVertices
                    triangleEdges endpoints consistent triangle)
                  (spernerTriangleThirdSideIndicatorMatchesMeshEdge
                    vertexCount triangleCount edgeCount labels triangleVertices
                    triangleEdges endpoints consistent triangle)))))))))))
)

; Count marked edges of an in-range triangle, and use zero past the range.
(def SpernerTriangleMarkedCountAt
  (pi (vertexCount : Nat) (pi (triangleCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (index : Nat)
          (pi (decision : (Sum (Le (succ index) triangleCount)
            (Lt triangleCount (succ index)))) Nat))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (index : Nat) (lam (decision :
          (Sum (Le (succ index) triangleCount)
            (Lt triangleCount (succ index))))
          (sumRec
            (lam (_ : (Sum (Le (succ index) triangleCount)
              (Lt triangleCount (succ index)))) Nat)
            (lam (bound : (Le (succ index) triangleCount))
              (spernerTriangleMarkedEdgeCount
                (SpernerInducedTriangleLabels vertexCount triangleCount
                  labels triangleVertices
                  (finIntro triangleCount index bound))))
            (lam (_ : (Lt triangleCount (succ index))) zero)
            decision))))))))

; Bounded mesh triangle count, with zero for an out-of-range index.
(def SpernerMeshTriangleMarkedCountAt
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (index : Nat)
            (pi (decision : (Sum (Le (succ index) triangleCount)
              (Lt triangleCount (succ index)))) Nat))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (index : Nat) (lam (decision :
            (Sum (Le (succ index) triangleCount)
              (Lt triangleCount (succ index))))
            (sumRec
              (lam (_ : (Sum (Le (succ index) triangleCount)
                (Lt triangleCount (succ index)))) Nat)
              (lam (bound : (Le (succ index) triangleCount))
                (SpernerMeshTriangleEdgeMarkedCount vertexCount triangleCount
                  edgeCount labels triangleEdges endpoints
                  (finIntro triangleCount index bound)))
              (lam (_ : (Lt triangleCount (succ index))) zero)
              decision))))))))))

; Count the marked indicator on one chosen side slot of a triangle.
(def SpernerMeshTriangleSideMarkedCountAt
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (side : (Fin (succ (succ (succ zero)))))
            (pi (index : Nat)
              (pi (decision : (Sum (Le (succ index) triangleCount)
                (Lt triangleCount (succ index)))) Nat)))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (side : (Fin (succ (succ (succ zero)))))
            (lam (index : Nat) (lam (decision :
              (Sum (Le (succ index) triangleCount)
                (Lt triangleCount (succ index))))
              (sumRec
                (lam (_ : (Sum (Le (succ index) triangleCount)
                  (Lt triangleCount (succ index)))) Nat)
                (lam (bound : (Le (succ index) triangleCount))
                  (SpernerMarkedIndicator
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints
                        (app (triangleEdges
                          (finIntro triangleCount index bound)) side))
                        spernerEndpointZero))
                    (SpernerVertexColorValue vertexCount labels
                      (app (endpoints
                        (app (triangleEdges
                          (finIntro triangleCount index bound)) side))
                        spernerEndpointOne))))
                (lam (_ : (Lt triangleCount (succ index))) zero)
                decision)))))))))))

; A triangle's mesh count is the sum of its three bounded side-slot counts.
(def spernerMeshTriangleMarkedCountAtIsThreeSideSum
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (index : Nat)
            (pi (decision : (Sum (Le (succ index) triangleCount)
              (Lt triangleCount (succ index))))
              (Eq Nat
                (SpernerMeshTriangleMarkedCountAt vertexCount triangleCount
                  edgeCount labels triangleEdges endpoints index decision)
                (add
                  (SpernerMeshTriangleSideMarkedCountAt vertexCount triangleCount
                    edgeCount labels triangleEdges endpoints spernerCornerZero
                    index decision)
                  (add
                    (SpernerMeshTriangleSideMarkedCountAt vertexCount triangleCount
                      edgeCount labels triangleEdges endpoints spernerCornerOne
                      index decision)
                    (SpernerMeshTriangleSideMarkedCountAt vertexCount triangleCount
                      edgeCount labels triangleEdges endpoints spernerCornerTwo
                      index decision))))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (index : Nat) (lam (decision :
            (Sum (Le (succ index) triangleCount)
              (Lt triangleCount (succ index))))
            (sumRec
              (lam (caseDecision : (Sum (Le (succ index) triangleCount)
                (Lt triangleCount (succ index))))
                (Eq Nat
                  (SpernerMeshTriangleMarkedCountAt vertexCount triangleCount
                    edgeCount labels triangleEdges endpoints index caseDecision)
                  (add
                    (SpernerMeshTriangleSideMarkedCountAt vertexCount triangleCount
                      edgeCount labels triangleEdges endpoints spernerCornerZero
                      index caseDecision)
                    (add
                      (SpernerMeshTriangleSideMarkedCountAt vertexCount triangleCount
                        edgeCount labels triangleEdges endpoints spernerCornerOne
                        index caseDecision)
                      (SpernerMeshTriangleSideMarkedCountAt vertexCount triangleCount
                        edgeCount labels triangleEdges endpoints spernerCornerTwo
                        index caseDecision)))))
              (lam (bound : (Le (succ index) triangleCount))
                (refl Nat
                  (SpernerMeshTriangleEdgeMarkedCount vertexCount triangleCount
                    edgeCount labels triangleEdges endpoints
                    (finIntro triangleCount index bound))))
              (lam (_ : (Lt triangleCount (succ index)))
                (refl Nat zero))
              decision))))))))))

; At the same finite-index decision, triangle and mesh-side counts agree.
(def spernerTriangleMarkedCountAtEqualsMeshSideCountAt
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (pi (index : Nat)
                (pi (decision : (Sum (Le (succ index) triangleCount)
                  (Lt triangleCount (succ index))))
                  (Eq Nat
                    (SpernerTriangleMarkedCountAt vertexCount triangleCount
                      labels triangleVertices index decision)
                    (SpernerMeshTriangleMarkedCountAt vertexCount triangleCount
                      edgeCount labels triangleEdges endpoints index decision))))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (lam (index : Nat)
                (lam (decision : (Sum (Le (succ index) triangleCount)
                  (Lt triangleCount (succ index))))
                  (sumRec
                    (lam (caseDecision : (Sum (Le (succ index) triangleCount)
                      (Lt triangleCount (succ index))))
                      (Eq Nat
                        (SpernerTriangleMarkedCountAt vertexCount triangleCount
                          labels triangleVertices index caseDecision)
                        (SpernerMeshTriangleMarkedCountAt vertexCount triangleCount
                          edgeCount labels triangleEdges endpoints index caseDecision)))
                    (lam (bound : (Le (succ index) triangleCount))
                      (spernerTriangleMarkedCountEqualsMeshEdgeCount
                        vertexCount triangleCount edgeCount labels
                        triangleVertices triangleEdges endpoints consistent
                        (finIntro triangleCount index bound)))
                    (lam (_ : (Lt triangleCount (succ index)))
                      (refl Nat zero))
                    decision))))))))))))

(def SpernerTriangleMarkedCountSequence
  (pi (vertexCount : Nat) (pi (triangleCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (index : Nat) Nat)))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (index : Nat)
          (SpernerTriangleMarkedCountAt vertexCount triangleCount labels
            triangleVertices index (leOrGt (succ index) triangleCount)))))))
)

; Mesh-edge slot counts with the same explicit finite range decision.
(def SpernerMeshTriangleMarkedCountSequence
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (index : Nat) Nat)))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (index : Nat)
            (SpernerMeshTriangleMarkedCountAt vertexCount triangleCount
              edgeCount labels triangleEdges endpoints index
              (leOrGt (succ index) triangleCount))))))))))

; Sum one fixed side slot over all triangle indices.
(def SpernerMeshTriangleSideMarkedCountSequence
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (side : (Fin (succ (succ (succ zero)))))
            (pi (index : Nat) Nat))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (side : (Fin (succ (succ (succ zero)))))
            (lam (index : Nat)
              (SpernerMeshTriangleSideMarkedCountAt vertexCount triangleCount
                edgeCount labels triangleEdges endpoints side index
                (leOrGt (succ index) triangleCount)))))))))))

; A rectangular table used to regroup triangle-side contributions by edge.
(def SpernerMeshTriangleEdgeContributionTableAt
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges : (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (triangleIndex : Nat)
            (pi (decision : (Sum (Le (succ triangleIndex) triangleCount)
              (Lt triangleCount (succ triangleIndex))))
              (pi (edgeIndex : Nat) Nat)))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges : (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (triangleIndex : Nat) (lam (decision :
            (Sum (Le (succ triangleIndex) triangleCount)
              (Lt triangleCount (succ triangleIndex))))
            (lam (edgeIndex : Nat)
            (sumRec
              (lam (_ : (Sum (Le (succ triangleIndex) triangleCount)
                (Lt triangleCount (succ triangleIndex)))) Nat)
              (lam (bound : (Le (succ triangleIndex) triangleCount))
                (SpernerMeshTriangleEdgeContributionAt vertexCount triangleCount
                  edgeCount labels triangleEdges endpoints
                  (finIntro triangleCount triangleIndex bound) edgeIndex))
              (lam (_ : (Lt triangleCount (succ triangleIndex))) zero)
              decision)))))))))))

; Summing a row gives its triangle's marked count; invalid rows are zero.
(def spernerMeshTriangleEdgeContributionTableRowSum
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges : (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (pi (triangleIndex : Nat)
            (pi (decision : (Sum (Le (succ triangleIndex) triangleCount)
              (Lt triangleCount (succ triangleIndex))))
              (Eq Nat
                (SpernerFiniteSum
                  (lam (edgeIndex : Nat)
                    (SpernerMeshTriangleEdgeContributionTableAt vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      triangleIndex decision edgeIndex)) edgeCount)
                (SpernerMeshTriangleMarkedCountAt vertexCount triangleCount
                  edgeCount labels triangleEdges endpoints triangleIndex
                  decision))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges : (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (lam (triangleIndex : Nat) (lam (decision :
            (Sum (Le (succ triangleIndex) triangleCount)
              (Lt triangleCount (succ triangleIndex))))
            (sumRec
              (lam (which : (Sum (Le (succ triangleIndex) triangleCount)
                (Lt triangleCount (succ triangleIndex))))
                (Eq Nat
                  (SpernerFiniteSum
                    (lam (edgeIndex : Nat)
                      (SpernerMeshTriangleEdgeContributionTableAt vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        triangleIndex which edgeIndex)) edgeCount)
                  (SpernerMeshTriangleMarkedCountAt vertexCount triangleCount
                    edgeCount labels triangleEdges endpoints triangleIndex which)))
              (lam (bound : (Le (succ triangleIndex) triangleCount))
                (spernerMeshTriangleEdgeContributionSum vertexCount triangleCount
                  edgeCount labels triangleEdges endpoints
                  (finIntro triangleCount triangleIndex bound)))
              (lam (_ : (Lt triangleCount (succ triangleIndex)))
                (spernerFiniteSumZero edgeCount))
              decision))))))))))

; The total triangle count is the same rectangular sum with its axes swapped.
(def spernerMeshTotalTriangleMarkedCountEqualsEdgeContributionTotal
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges : (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (Eq Nat
            (SpernerFiniteSum
              (SpernerMeshTriangleMarkedCountSequence vertexCount triangleCount
                edgeCount labels triangleEdges endpoints) triangleCount)
            (SpernerFiniteSum
              (lam (edgeIndex : Nat)
                (SpernerFiniteSum
                  (lam (triangleIndex : Nat)
                    (SpernerMeshTriangleEdgeContributionTableAt vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      triangleIndex (leOrGt (succ triangleIndex) triangleCount) edgeIndex)) triangleCount))
              edgeCount))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges : (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints : (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (eqTrans Nat
            (SpernerFiniteSum
              (SpernerMeshTriangleMarkedCountSequence vertexCount triangleCount
                edgeCount labels triangleEdges endpoints) triangleCount)
            (SpernerFiniteSum
              (lam (triangleIndex : Nat)
                (SpernerFiniteSum
                  (lam (edgeIndex : Nat)
                    (SpernerMeshTriangleEdgeContributionTableAt vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      triangleIndex (leOrGt (succ triangleIndex) triangleCount) edgeIndex)) edgeCount)) triangleCount)
            (SpernerFiniteSum
              (lam (edgeIndex : Nat)
                (SpernerFiniteSum
                  (lam (triangleIndex : Nat)
                    (SpernerMeshTriangleEdgeContributionTableAt vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      triangleIndex (leOrGt (succ triangleIndex) triangleCount) edgeIndex)) triangleCount)) edgeCount)
            (spernerFiniteSumCongruence
              (SpernerMeshTriangleMarkedCountSequence vertexCount triangleCount
                edgeCount labels triangleEdges endpoints)
              (lam (triangleIndex : Nat)
                (SpernerFiniteSum
                  (lam (edgeIndex : Nat)
                    (SpernerMeshTriangleEdgeContributionTableAt vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      triangleIndex (leOrGt (succ triangleIndex) triangleCount) edgeIndex)) edgeCount))
              (lam (triangleIndex : Nat)
                (eqSymm Nat
                  (SpernerFiniteSum
                    (lam (edgeIndex : Nat)
                      (SpernerMeshTriangleEdgeContributionTableAt vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        triangleIndex
                        (leOrGt (succ triangleIndex) triangleCount) edgeIndex))
                    edgeCount)
                  (SpernerMeshTriangleMarkedCountAt vertexCount triangleCount
                    edgeCount labels triangleEdges endpoints triangleIndex
                    (leOrGt (succ triangleIndex) triangleCount))
                  (spernerMeshTriangleEdgeContributionTableRowSum vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    triangleIndex (leOrGt (succ triangleIndex) triangleCount))))
              triangleCount)
            (spernerFiniteSumFubini
              (lam (triangleIndex : Nat)
                (lam (edgeIndex : Nat)
                  (SpernerMeshTriangleEdgeContributionTableAt vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    triangleIndex (leOrGt (succ triangleIndex) triangleCount) edgeIndex))) triangleCount edgeCount)))))))))


; Split the all-side total into the three separate triangle-side slot sums.
(def spernerMeshSideTotalEqualsThreeSlotSums
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (pi (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (Eq Nat
            (SpernerFiniteSum
              (SpernerMeshTriangleMarkedCountSequence vertexCount triangleCount
                edgeCount labels triangleEdges endpoints)
              triangleCount)
            (add
              (SpernerFiniteSum
                (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                  triangleCount edgeCount labels triangleEdges endpoints
                  spernerCornerZero)
                triangleCount)
              (add
                (SpernerFiniteSum
                  (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    spernerCornerOne)
                  triangleCount)
                (SpernerFiniteSum
                  (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    spernerCornerTwo)
                  triangleCount))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleEdges :
        (SpernerTriangleEdgeSystem triangleCount edgeCount))
        (lam (endpoints :
          (SpernerEdgeEndpointSystem edgeCount vertexCount))
          (eqTrans Nat
            (SpernerFiniteSum
              (SpernerMeshTriangleMarkedCountSequence vertexCount triangleCount
                edgeCount labels triangleEdges endpoints)
              triangleCount)
            (add
              (SpernerFiniteSum
                (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                  triangleCount edgeCount labels triangleEdges endpoints
                  spernerCornerZero)
                triangleCount)
              (SpernerFiniteSum
                (lam (index : Nat)
                  (add
                    (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      spernerCornerOne index)
                    (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      spernerCornerTwo index)))
                triangleCount))
            (add
              (SpernerFiniteSum
                (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                  triangleCount edgeCount labels triangleEdges endpoints
                  spernerCornerZero)
                triangleCount)
              (add
                (SpernerFiniteSum
                  (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    spernerCornerOne)
                  triangleCount)
                (SpernerFiniteSum
                  (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    spernerCornerTwo)
                  triangleCount)))
            (eqTrans Nat
              (SpernerFiniteSum
                (SpernerMeshTriangleMarkedCountSequence vertexCount triangleCount
                  edgeCount labels triangleEdges endpoints)
                triangleCount)
              (SpernerFiniteSum
                (lam (index : Nat)
                  (add
                    (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      spernerCornerZero index)
                    (add
                      (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        spernerCornerOne index)
                      (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        spernerCornerTwo index))))
                triangleCount)
              (add
                (SpernerFiniteSum
                  (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    spernerCornerZero)
                  triangleCount)
                (SpernerFiniteSum
                  (lam (index : Nat)
                    (add
                      (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        spernerCornerOne index)
                      (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        spernerCornerTwo index)))
                  triangleCount))
              (spernerFiniteSumCongruence
                (SpernerMeshTriangleMarkedCountSequence vertexCount triangleCount
                  edgeCount labels triangleEdges endpoints)
                (lam (index : Nat)
                  (add
                    (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      spernerCornerZero index)
                    (add
                      (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        spernerCornerOne index)
                      (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                        triangleCount edgeCount labels triangleEdges endpoints
                        spernerCornerTwo index))))
                (lam (index : Nat)
                  (spernerMeshTriangleMarkedCountAtIsThreeSideSum
                    vertexCount triangleCount edgeCount labels triangleEdges
                    endpoints index (leOrGt (succ index) triangleCount)))
                triangleCount)
              (spernerFiniteSumAdd
                (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                  triangleCount edgeCount labels triangleEdges endpoints
                  spernerCornerZero)
                (lam (index : Nat)
                  (add
                    (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      spernerCornerOne index)
                    (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      spernerCornerTwo index)))
                triangleCount))
            (addCongRight
              (SpernerFiniteSum
                (lam (index : Nat)
                  (add
                    (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      spernerCornerOne index)
                    (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                      triangleCount edgeCount labels triangleEdges endpoints
                      spernerCornerTwo index)))
                triangleCount)
              (add
                (SpernerFiniteSum
                  (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    spernerCornerOne)
                  triangleCount)
                (SpernerFiniteSum
                  (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints
                    spernerCornerTwo)
                  triangleCount))
              (SpernerFiniteSum
                (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                  triangleCount edgeCount labels triangleEdges endpoints
                  spernerCornerZero)
                triangleCount)
              (spernerFiniteSumAdd
                (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                  triangleCount edgeCount labels triangleEdges endpoints
                  spernerCornerOne)
                (SpernerMeshTriangleSideMarkedCountSequence vertexCount
                  triangleCount edgeCount labels triangleEdges endpoints
                  spernerCornerTwo)
                triangleCount))))))))
))

; The total triangle count equals its total sum over triangle-side mesh slots.
(def spernerTotalTriangleCountEqualsTotalMeshSideCount
  (pi (vertexCount : Nat) (pi (triangleCount : Nat) (pi (edgeCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (pi (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (pi (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (Eq Nat
                (SpernerFiniteSum
                  (SpernerTriangleMarkedCountSequence vertexCount triangleCount
                    labels triangleVertices)
                  triangleCount)
                (SpernerFiniteSum
                  (SpernerMeshTriangleMarkedCountSequence vertexCount
                    triangleCount edgeCount labels triangleEdges endpoints)
                  triangleCount))))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat) (lam (edgeCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (triangleEdges :
          (SpernerTriangleEdgeSystem triangleCount edgeCount))
          (lam (endpoints :
            (SpernerEdgeEndpointSystem edgeCount vertexCount))
            (lam (consistent : (SpernerTriangleEdgeConsistency
              vertexCount triangleCount edgeCount triangleVertices
              triangleEdges endpoints))
              (spernerFiniteSumCongruence
                (SpernerTriangleMarkedCountSequence vertexCount triangleCount
                  labels triangleVertices)
                (SpernerMeshTriangleMarkedCountSequence vertexCount
                  triangleCount edgeCount labels triangleEdges endpoints)
                (lam (index : Nat)
                  (spernerTriangleMarkedCountAtEqualsMeshSideCountAt
                    vertexCount triangleCount edgeCount labels triangleVertices
                    triangleEdges endpoints consistent index
                    (leOrGt (succ index) triangleCount)))
                triangleCount))))))))))

; If no triangle is rainbow, every entry of this sequence is even.
(def spernerTriangleMarkedCountsEvenIfNoRainbow
  (pi (vertexCount : Nat) (pi (triangleCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (noRainbow : (pi (triangle : (Fin triangleCount))
          (Not (SpernerRainbow
            (SpernerInducedTriangleLabels vertexCount triangleCount
              labels triangleVertices triangle)))))
          (pi (index : Nat)
            (SpernerEven
              (SpernerTriangleMarkedCountAt vertexCount triangleCount
                labels triangleVertices index
                (leOrGt (succ index) triangleCount)))))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (noRainbow : (pi (triangle : (Fin triangleCount))
          (Not (SpernerRainbow
            (SpernerInducedTriangleLabels vertexCount triangleCount
              labels triangleVertices triangle)))))
          (lam (index : Nat)
            (sumRec
              (lam (caseDecision : (Sum (Le (succ index) triangleCount)
                (Lt triangleCount (succ index))))
                (SpernerEven
                  (SpernerTriangleMarkedCountAt vertexCount triangleCount
                    labels triangleVertices index caseDecision)))
              (lam (bound : (Le (succ index) triangleCount))
                (spernerNonRainbowTriangleMarkedCountEven
                  (SpernerInducedTriangleLabels vertexCount triangleCount
                    labels triangleVertices
                    (finIntro triangleCount index bound))
                  (noRainbow
                    (finIntro triangleCount index bound))))
              (lam (_ : (Lt triangleCount (succ index)))
                (pair (SpernerEven zero) zero (refl Nat zero)))
              (leOrGt (succ index) triangleCount))))))))
)

; No rainbow triangle would make the sum of all triangle counts even.
(def spernerNoRainbowImpliesTotalTriangleCountEven
  (pi (vertexCount : Nat) (pi (triangleCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (pi (noRainbow : (pi (triangle : (Fin triangleCount))
          (Not (SpernerRainbow
            (SpernerInducedTriangleLabels vertexCount triangleCount
              labels triangleVertices triangle)))))
          (SpernerEven
            (SpernerFiniteSum
              (SpernerTriangleMarkedCountSequence vertexCount triangleCount
                labels triangleVertices)
              triangleCount)))))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (lam (noRainbow : (pi (triangle : (Fin triangleCount))
          (Not (SpernerRainbow
            (SpernerInducedTriangleLabels vertexCount triangleCount
              labels triangleVertices triangle)))))
          (spernerFiniteSumEven
            (SpernerTriangleMarkedCountSequence vertexCount triangleCount
              labels triangleVertices)
            (spernerTriangleMarkedCountsEvenIfNoRainbow
              vertexCount triangleCount labels triangleVertices noRainbow)
            triangleCount)))))))

(def SpernerMeshHasRainbowTriangle
  (pi (vertexCount : Nat) (pi (triangleCount : Nat)
    (pi (labels : (SpernerVertexLabeling vertexCount))
      (pi (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount)) (Type 0)))))
  (lam (vertexCount : Nat) (lam (triangleCount : Nat)
    (lam (labels : (SpernerVertexLabeling vertexCount))
      (lam (triangleVertices :
        (SpernerTriangleVertexSystem triangleCount vertexCount))
        (Sigma (triangle : (Fin triangleCount))
          (SpernerRainbow
            (SpernerInducedTriangleLabels vertexCount triangleCount
              labels triangleVertices triangle)))))))
)
