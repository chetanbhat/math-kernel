; A graph relation on the vertices in Fin n.
(def GraphAdjacency
  (pi (n : Nat) (Type 0))
  (lam (n : Nat)
    (pi (i : (Fin n)) (pi (j : (Fin n)) Prop))))

; Graph axioms are explicit inputs to theorem statements.
(def GraphIrreflexive
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) Prop))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (pi (i : (Fin n)) (Not (G i i)))))
)

(def GraphSymmetric
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) Prop))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (pi (i : (Fin n)) (pi (j : (Fin n))
      (pi (edge : (G i j)) (G j i))))))
)

(def GraphSimple
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) Prop))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (Sigma (irreflexive : (GraphIrreflexive n G))
      (GraphSymmetric n G))))
)

; A clique is an injective choice of vertices with every distinct pair adjacent.
(def GraphClique
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (Type 0))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat)
    (Sigma (vertices : (FinFunction k (Fin n)))
      (Sigma (injective : (FinInjective k n vertices))
        (pi (i : (Fin k)) (pi (j : (Fin k))
          (pi (different : (Not (Eq Nat
            (finValue k i) (finValue k j))))
            (G (vertices i) (vertices j)))))))))
)
)

; An independent set is an injective choice with no edges between distinct vertices.
(def GraphIndependentSet
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (Type 0))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat)
    (Sigma (vertices : (FinFunction k (Fin n)))
      (Sigma (injective : (FinInjective k n vertices))
        (pi (i : (Fin k)) (pi (j : (Fin k))
          (pi (different : (Not (Eq Nat
            (finValue k i) (finValue k j))))
            (Not (G (vertices i) (vertices j))))))))))
)
)

; The finite Ramsey conclusion for one graph and two target sizes.
(def GraphRamseyConclusion
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G))
      (pi (r : Nat) (pi (s : Nat) (Type 0))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (r : Nat) (lam (s : Nat)
      (Sum (GraphClique n G r) (GraphIndependentSet n G s))))))
)
)


; The finite Ramsey theorem statement for positive clique and independent sizes.
(def FiniteRamseyStatement
  (pi (r : Nat) (pi (s : Nat) (Type 0)))
  (lam (r : Nat) (lam (s : Nat)
    (pi (rPositive : (Lt zero r))
      (pi (sPositive : (Lt zero s))
        (Sigma (N : Nat)
          (pi (G : (GraphAdjacency N))
            (pi (simple : (GraphSimple N G))
              (GraphRamseyConclusion N G simple r s))))))))
)



; Expose the two laws stored by GraphSimple for later graph arguments.
(def graphSimpleIrreflexive
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (GraphIrreflexive n G))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (fst simple))))
)

(def graphSimpleSymmetric
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (GraphSymmetric n G))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (snd simple))))
)

; The empty finite vertex type always forms a clique.
(def graphCliqueZero
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (GraphClique n G zero)))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (pair (GraphClique n G zero)
      (lam (i : (Fin zero))
        (emptyRec (Fin n) (finZeroEmpty i)))
      (pair
        (Sigma (injective :
          (FinInjective zero n (lam (i : (Fin zero))
            (emptyRec (Fin n) (finZeroEmpty i)))))
          (pi (i : (Fin zero)) (pi (j : (Fin zero))
            (pi (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
              (G (emptyRec (Fin n) (finZeroEmpty i))
                 (emptyRec (Fin n) (finZeroEmpty j)))))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (same : (Eq Nat
            (finValue n (emptyRec (Fin n) (finZeroEmpty i)))
            (finValue n (emptyRec (Fin n) (finZeroEmpty j)))))
            (emptyRec (Eq Nat (finValue zero i) (finValue zero j))
              (finZeroEmpty i)))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
            (emptyRec
              (G (emptyRec (Fin n) (finZeroEmpty i))
                 (emptyRec (Fin n) (finZeroEmpty j)))
              (finZeroEmpty i))))))))
)
)

(def graphIndependentZero
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (GraphIndependentSet n G zero)))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (pair (GraphIndependentSet n G zero)
      (lam (i : (Fin zero))
        (emptyRec (Fin n) (finZeroEmpty i)))
      (pair
        (Sigma (injective :
          (FinInjective zero n (lam (i : (Fin zero))
            (emptyRec (Fin n) (finZeroEmpty i)))))
          (pi (i : (Fin zero)) (pi (j : (Fin zero))
            (pi (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
              (Not (G (emptyRec (Fin n) (finZeroEmpty i))
                 (emptyRec (Fin n) (finZeroEmpty j))))))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (same : (Eq Nat
            (finValue n (emptyRec (Fin n) (finZeroEmpty i)))
            (finValue n (emptyRec (Fin n) (finZeroEmpty j)))))
            (emptyRec (Eq Nat (finValue zero i) (finValue zero j))
              (finZeroEmpty i)))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
            (emptyRec
              (Not (G (emptyRec (Fin n) (finZeroEmpty i))
                 (emptyRec (Fin n) (finZeroEmpty j))))
              (finZeroEmpty i))))))))
)
)


; At clique target size zero, the Ramsey disjunction holds by the empty clique.
(def graphRamseyZeroClique
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (s : Nat)
      (GraphRamseyConclusion n G simple zero s)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (s : Nat)
      (inl (Sum (GraphClique n G zero) (GraphIndependentSet n G s))
        (graphCliqueZero n G))))))
)

; At independent target size zero, the Ramsey disjunction holds by the empty set.
(def graphRamseyZeroIndependent
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (r : Nat)
      (GraphRamseyConclusion n G simple r zero)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (r : Nat)
      (inr (Sum (GraphClique n G r) (GraphIndependentSet n G zero))
        (graphIndependentZero n G))))))
)
