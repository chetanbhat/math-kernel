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
