; A graph relation on numeric vertex labels below n.
; Edges depend only on vertex values, not on proof witnesses in Fin.
(def GraphAdjacency
  (pi (n : Nat) (Type 0))
  (lam (n : Nat) (pi (i : Nat) (pi (j : Nat) Prop))))

; Graph axioms are explicit inputs to theorem statements.
(def GraphIrreflexive
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) Prop))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (pi (i : (Fin n)) (Not (G (finValue n i) (finValue n i))))))
)
(def GraphSymmetric
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) Prop))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (pi (i : (Fin n)) (pi (j : (Fin n))
      (pi (edge : (G (finValue n i) (finValue n j)))
        (G (finValue n j) (finValue n i)))))))
)

(def GraphSimple
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) Prop))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (Sigma (irreflexive : (GraphIrreflexive n G))
      (GraphSymmetric n G))))
)

; A finite graph includes a decision for every in-range adjacency question.
(def GraphAdjacencyDecision
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) Prop))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (pi (i : (Fin n)) (pi (j : (Fin n))
      (Sum
        (G (finValue n i) (finValue n j))
        (Not (G (finValue n i) (finValue n j))))))))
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
            (G (finValue n (vertices i)) (finValue n (vertices j))))))))))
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
            (Not (G (finValue n (vertices i)) (finValue n (vertices j)))))))))))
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

; A deliberately generous finite Ramsey bound.  Each recursive step adds two
; spare vertices so the neighbor/non-neighbor pigeonhole split is strict.
(def finiteRamseyBound
  (pi (r : Nat) (pi (s : Nat) Nat))
  (lam (r : Nat) (lam (s : Nat)
    (app
      (natRec
        (lam (i : Nat) (pi (j : Nat) Nat))
        (lam (j : Nat) (succ zero))
        (lam (i : Nat)
          (lam (previousRow : (pi (j : Nat) Nat))
            (lam (j : Nat)
              (natRec
                (lam (k : Nat) Nat)
                (succ zero)
                (lam (k : Nat)
                  (lam (previousValue : Nat)
                    (add (succ (succ zero))
                      (add (previousRow (succ k)) previousValue))))
                j))))
        r)
      s)))
)

; The recursive bound equation is definitional computation of the two Nat recursors.
(def finiteRamseyBoundStep
  (pi (r : Nat) (pi (s : Nat)
    (Eq Nat
      (finiteRamseyBound (succ r) (succ s))
      (add (succ (succ zero))
        (add (finiteRamseyBound r (succ s))
          (finiteRamseyBound (succ r) s))))))
  (lam (r : Nat) (lam (s : Nat)
    (refl Nat
      (add (succ (succ zero))
        (add (finiteRamseyBound r (succ s))
          (finiteRamseyBound (succ r) s))))))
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
              (pi (decision : (GraphAdjacencyDecision N G))
                (GraphRamseyConclusion N G simple r s)))))))))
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
              (G (finValue n (emptyRec (Fin n) (finZeroEmpty i)))
                 (finValue n (emptyRec (Fin n) (finZeroEmpty j))))))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (same : (Eq Nat
            (finValue n (emptyRec (Fin n) (finZeroEmpty i)))
            (finValue n (emptyRec (Fin n) (finZeroEmpty j)))))
            (emptyRec (Eq Nat (finValue zero i) (finValue zero j))
              (finZeroEmpty i)))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
            (emptyRec
              (G (finValue n (emptyRec (Fin n) (finZeroEmpty i)))
                 (finValue n (emptyRec (Fin n) (finZeroEmpty j))))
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
              (Not (G (finValue n (emptyRec (Fin n) (finZeroEmpty i)))
                 (finValue n (emptyRec (Fin n) (finZeroEmpty j)))))))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (same : (Eq Nat
            (finValue n (emptyRec (Fin n) (finZeroEmpty i)))
            (finValue n (emptyRec (Fin n) (finZeroEmpty j)))))
            (emptyRec (Eq Nat (finValue zero i) (finValue zero j))
              (finZeroEmpty i)))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
            (emptyRec
              (Not (G (finValue n (emptyRec (Fin n) (finZeroEmpty i)))
                 (finValue n (emptyRec (Fin n) (finZeroEmpty j)))))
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

; Restrict the chosen vertices of a clique along the finite initial embedding.
(def graphCliqueRestrictVertices
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (pi (r : Nat)
    (pi (bound : (Le r k))
      (pi (clique : (GraphClique n G k)) (FinFunction r (Fin n))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat) (lam (r : Nat)
    (lam (bound : (Le r k)) (lam (clique : (GraphClique n G k))
      (lam (i : (Fin r))
        (app (fst clique) (finEmbed r k bound i)))))))))
)

; The restricted vertex choice remains injective.
(def graphCliqueRestrictInjective
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (pi (r : Nat)
    (pi (bound : (Le r k)) (pi (clique : (GraphClique n G k))
      (FinInjective r n (graphCliqueRestrictVertices n G k r bound clique))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat) (lam (r : Nat)
    (lam (bound : (Le r k)) (lam (clique : (GraphClique n G k))
      (lam (i : (Fin r)) (lam (j : (Fin r))
        (lam (same : (Eq Nat
          (finValue n (graphCliqueRestrictVertices n G k r bound clique i))
          (finValue n (graphCliqueRestrictVertices n G k r bound clique j))))
          (finEmbedInjective r k bound i j
            (app (app (fst (snd clique)) (finEmbed r k bound i))
              (finEmbed r k bound j) same))))))))))
)
 )

; Distinct selected indices still have adjacent images in the original clique.
(def graphCliqueRestrictEdges
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (pi (r : Nat)
    (pi (bound : (Le r k)) (pi (clique : (GraphClique n G k))
      (pi (i : (Fin r)) (pi (j : (Fin r))
        (pi (different : (Not (Eq Nat (finValue r i) (finValue r j))))
          (G (finValue n (graphCliqueRestrictVertices n G k r bound clique i))
             (finValue n (graphCliqueRestrictVertices n G k r bound clique j))))))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat) (lam (r : Nat)
    (lam (bound : (Le r k)) (lam (clique : (GraphClique n G k))
      (lam (i : (Fin r)) (lam (j : (Fin r)) (lam (different :
        (Not (Eq Nat (finValue r i) (finValue r j))))
        (app (app (app (snd (snd clique)) (finEmbed r k bound i))
          (finEmbed r k bound j))
          (lam (same : (Eq Nat (finValue k (finEmbed r k bound i))
            (finValue k (finEmbed r k bound j))))
            (different (finEmbedInjective r k bound i j same)))))))))))
)
)
)


; A clique on k vertices contains one on every size r <= k.
(def graphCliqueRestrict
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (pi (r : Nat)
    (pi (bound : (Le r k))
      (pi (clique : (GraphClique n G k)) (GraphClique n G r)))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat) (lam (r : Nat)
    (lam (bound : (Le r k)) (lam (clique : (GraphClique n G k))
      (pair (GraphClique n G r)
        (graphCliqueRestrictVertices n G k r bound clique)
        (pair
          (Sigma (injective :
            (FinInjective r n (graphCliqueRestrictVertices n G k r bound clique)) )
            (pi (i : (Fin r)) (pi (j : (Fin r))
              (pi (different : (Not (Eq Nat (finValue r i) (finValue r j))))
                (G (finValue n (graphCliqueRestrictVertices n G k r bound clique i))
                   (finValue n (graphCliqueRestrictVertices n G k r bound clique j)))))))
          (graphCliqueRestrictInjective n G k r bound clique)
          (graphCliqueRestrictEdges n G k r bound clique))))))))))

; Restrict an independent set's vertex choice along a finite initial segment.
(def graphIndependentRestrictVertices
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (pi (r : Nat)
    (pi (bound : (Le r k))
      (pi (independent : (GraphIndependentSet n G k)) (FinFunction r (Fin n))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat) (lam (r : Nat)
    (lam (bound : (Le r k)) (lam (independent : (GraphIndependentSet n G k))
      (lam (i : (Fin r))
        (app (fst independent) (finEmbed r k bound i)))))))))
)

; The restricted independent-set vertex choice remains injective.
(def graphIndependentRestrictInjective
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (pi (r : Nat)
    (pi (bound : (Le r k)) (pi (independent : (GraphIndependentSet n G k))
      (FinInjective r n
        (graphIndependentRestrictVertices n G k r bound independent))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat) (lam (r : Nat)
    (lam (bound : (Le r k)) (lam (independent : (GraphIndependentSet n G k))
      (lam (i : (Fin r)) (lam (j : (Fin r))
        (lam (same : (Eq Nat
          (finValue n (graphIndependentRestrictVertices n G k r bound independent i))
          (finValue n (graphIndependentRestrictVertices n G k r bound independent j))))
          (finEmbedInjective r k bound i j
            (app (app (fst (snd independent)) (finEmbed r k bound i))
              (finEmbed r k bound j) same))))))))))
)
)

; Distinct selected indices remain nonadjacent in the original independent set.
(def graphIndependentRestrictNonadjacent
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (pi (r : Nat)
    (pi (bound : (Le r k)) (pi (independent : (GraphIndependentSet n G k))
      (pi (i : (Fin r)) (pi (j : (Fin r))
        (pi (different : (Not (Eq Nat (finValue r i) (finValue r j))))
          (Not (G (finValue n (graphIndependentRestrictVertices n G k r bound independent i))
                  (finValue n (graphIndependentRestrictVertices n G k r bound independent j)))))))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat) (lam (r : Nat)
    (lam (bound : (Le r k)) (lam (independent : (GraphIndependentSet n G k))
      (lam (i : (Fin r)) (lam (j : (Fin r)) (lam (different :
        (Not (Eq Nat (finValue r i) (finValue r j))))
        (app (app (app (snd (snd independent)) (finEmbed r k bound i))
          (finEmbed r k bound j))
          (lam (same : (Eq Nat (finValue k (finEmbed r k bound i))
            (finValue k (finEmbed r k bound j))))
            (different (finEmbedInjective r k bound i j same)))))))))))
)
)
)

; An independent set on k vertices contains one on every size r <= k.
(def graphIndependentRestrict
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (pi (r : Nat)
    (pi (bound : (Le r k))
      (pi (independent : (GraphIndependentSet n G k))
        (GraphIndependentSet n G r)))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat) (lam (r : Nat)
    (lam (bound : (Le r k))
      (lam (independent : (GraphIndependentSet n G k))
        (pair (GraphIndependentSet n G r)
          (graphIndependentRestrictVertices n G k r bound independent)
          (pair
            (Sigma (injective :
              (FinInjective r n
                (graphIndependentRestrictVertices n G k r bound independent)))
              (pi (i : (Fin r)) (pi (j : (Fin r))
                (pi (different : (Not (Eq Nat (finValue r i) (finValue r j))))
                  (Not (G
                    (finValue n (graphIndependentRestrictVertices n G k r bound independent i))
                    (finValue n (graphIndependentRestrictVertices n G k r bound independent j))))))))
            (graphIndependentRestrictInjective n G k r bound independent)
            (graphIndependentRestrictNonadjacent n G k r bound independent))))))))))


; Every index below one has value zero.
(def finOneValue
  (pi (i : (Fin (succ zero)))
    (Eq Nat (finValue (succ zero) i) zero))
  (lam (i : (Fin (succ zero)))
    (sumRec
      (lam (split :
        (Sum
          (Sigma (j : (Fin zero))
            (Eq Nat (finValue zero j) (finValue (succ zero) i)))
          (Eq Nat (finValue (succ zero) i) zero)))
        (Eq Nat (finValue (succ zero) i) zero))
      (lam (below :
        (Sigma (j : (Fin zero))
          (Eq Nat (finValue zero j) (finValue (succ zero) i))))
        (emptyRec
          (Eq Nat (finValue (succ zero) i) zero)
          (finZeroEmpty (fst below))))
      (lam (last : (Eq Nat (finValue (succ zero) i) zero)) last)
      (finSuccSplit zero i))))

; Any two indices below one have equal numeric values.
(def finOneEqual
  (pi (i : (Fin (succ zero))) (pi (j : (Fin (succ zero)))
    (Eq Nat (finValue (succ zero) i) (finValue (succ zero) j))))
  (lam (i : (Fin (succ zero))) (lam (j : (Fin (succ zero)))
    (eqTrans Nat (finValue (succ zero) i) zero
      (finValue (succ zero) j)
      (finOneValue i)
      (eqSymm Nat (finValue (succ zero) j) zero (finOneValue j)))))
)

; The constant vertex choice supplies the one-index function.
(def graphCliqueOneVertices
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (v : (Fin n))
    (FinFunction (succ zero) (Fin n)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (v : (Fin n))
    (lam (i : (Fin (succ zero))) v))))
)

; The one-index constant choice is injective because its domain has one value.
(def graphCliqueOneInjective
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (v : (Fin n))
    (FinInjective (succ zero) n (graphCliqueOneVertices n G v)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (v : (Fin n))
    (lam (i : (Fin (succ zero))) (lam (j : (Fin (succ zero)))
      (lam (same : (Eq Nat
        (finValue n (graphCliqueOneVertices n G v i))
        (finValue n (graphCliqueOneVertices n G v j))))
        (finOneEqual i j)))))))
)

; Distinct indices cannot occur among the one chosen vertex.
(def graphCliqueOneEdges
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (v : (Fin n))
    (pi (i : (Fin (succ zero))) (pi (j : (Fin (succ zero)))
      (pi (different : (Not (Eq Nat
        (finValue (succ zero) i) (finValue (succ zero) j))))
        (G (finValue n (graphCliqueOneVertices n G v i))
           (finValue n (graphCliqueOneVertices n G v j)))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (v : (Fin n))
    (lam (i : (Fin (succ zero))) (lam (j : (Fin (succ zero)))
      (lam (different : (Not (Eq Nat
        (finValue (succ zero) i) (finValue (succ zero) j))))
        (emptyRec (G (finValue n v) (finValue n v))
          (different (finOneEqual i j))))))))))

; The one-vertex injection and clique condition packaged together.
(def GraphCliqueOneCertificate
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (v : (Fin n)) (Prop))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (v : (Fin n))
    (Sigma (injective :
      (FinInjective (succ zero) n (graphCliqueOneVertices n G v)))
      (pi (i : (Fin (succ zero))) (pi (j : (Fin (succ zero)))
        (pi (different : (Not (Eq Nat
          (finValue (succ zero) i) (finValue (succ zero) j))))
          (G (finValue n (graphCliqueOneVertices n G v i))
             (finValue n (graphCliqueOneVertices n G v j))))))))))
)

(def graphCliqueOne
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (v : (Fin n))
    (GraphClique n G (succ zero)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (v : (Fin n))
    (pair (GraphClique n G (succ zero))
      (graphCliqueOneVertices n G v)
      (pair (GraphCliqueOneCertificate n G v)
        (graphCliqueOneInjective n G v)
        (graphCliqueOneEdges n G v))))))
)

; A chosen vertex forms an independent set on one index.
(def graphIndependentOne
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (v : (Fin n))
    (GraphIndependentSet n G (succ zero)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (v : (Fin n))
    (pair (GraphIndependentSet n G (succ zero))
      (graphCliqueOneVertices n G v)
      (pair
        (Sigma (injective :
          (FinInjective (succ zero) n (graphCliqueOneVertices n G v)))
          (pi (i : (Fin (succ zero))) (pi (j : (Fin (succ zero)))
            (pi (different : (Not (Eq Nat
              (finValue (succ zero) i) (finValue (succ zero) j))))
              (Not (G (finValue n (graphCliqueOneVertices n G v i))
                      (finValue n (graphCliqueOneVertices n G v j))))))))
        (graphCliqueOneInjective n G v)
        (lam (i : (Fin (succ zero))) (lam (j : (Fin (succ zero)))
          (lam (different : (Not (Eq Nat
            (finValue (succ zero) i) (finValue (succ zero) j))))
            (emptyRec (Not (G (finValue n v) (finValue n v)))
              (different (finOneEqual i j))))))))))
))

; A chosen vertex proves the Ramsey conclusion when the clique target is one.
(def graphRamseyOneClique
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (s : Nat) (pi (v : (Fin n))
      (GraphRamseyConclusion n G simple (succ zero) s))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (s : Nat) (lam (v : (Fin n))
      (inl (Sum (GraphClique n G (succ zero))
                (GraphIndependentSet n G s))
        (graphCliqueOne n G v)))))))
)

; A chosen vertex proves the Ramsey conclusion when the independent target is one.
(def graphRamseyOneIndependent
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (r : Nat) (pi (v : (Fin n))
      (GraphRamseyConclusion n G simple r (succ zero)))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (r : Nat) (lam (v : (Fin n))
      (inr (Sum (GraphClique n G r)
                (GraphIndependentSet n G (succ zero)))
        (graphIndependentOne n G v)))))))
)

; Positive vertex count supplies the vertex needed for a size-one clique case.
(def graphRamseyPositiveOneClique
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (s : Nat)
      (pi (positive : (Lt zero n))
        (GraphRamseyConclusion n G simple (succ zero) s))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (s : Nat)
      (lam (positive : (Lt zero n))
        (graphRamseyOneClique n G simple s
          (finIntro n zero positive)))))))
)

; Positive vertex count supplies the vertex needed for a size-one independent case.
(def graphRamseyPositiveOneIndependent
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (r : Nat)
      (pi (positive : (Lt zero n))
        (GraphRamseyConclusion n G simple r (succ zero)))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (r : Nat)
      (lam (positive : (Lt zero n))
        (graphRamseyOneIndependent n G simple r
          (finIntro n zero positive)))))))
)

; The graph induced on vertices adjacent to a chosen center.
; The relation uses numeric labels, so Fin proof witnesses cannot alter edges.
(def GraphNeighborhoodAdjacency
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n)) (GraphAdjacency n))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (center : (Fin n))
    (lam (i : Nat) (lam (j : Nat)
      (And (G i j)
        (And (G (finValue n center) i) (G (finValue n center) j))))))))
)

; A neighborhood inherits simplicity from the original simple graph.
(def graphNeighborhoodSimple
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (center : (Fin n))
      (GraphSimple n (GraphNeighborhoodAdjacency n G center))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (center : (Fin n))
      (pair (GraphSimple n (GraphNeighborhoodAdjacency n G center))
        (lam (i : (Fin n))
          (lam (edge :
            (GraphNeighborhoodAdjacency n G center
              (finValue n i) (finValue n i)))
            ((fst simple) i (fst edge))))
        (lam (i : (Fin n)) (lam (j : (Fin n))
          (lam (edge :
            (GraphNeighborhoodAdjacency n G center
              (finValue n i) (finValue n j)))
            (pair
              (GraphNeighborhoodAdjacency n G center
                (finValue n j) (finValue n i))
              ((snd simple) i j (fst edge))
              (pair
                (And (G (finValue n center) (finValue n j))
                     (G (finValue n center) (finValue n i)))
                (snd (snd edge))
                (fst (snd edge)))))))))))
))

; In a simple graph, a neighbor cannot have the center's numeric vertex value.
(def graphNeighborhoodAvoidsCenter
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (center : (Fin n))
      (pi (neighbor : (Fin n))
        (pi (edge : (G (finValue n center) (finValue n neighbor)))
          (pi (same : (Eq Nat (finValue n center) (finValue n neighbor)))
            Empty)))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (center : (Fin n))
      (lam (neighbor : (Fin n)) (lam (edge :
        (G (finValue n center) (finValue n neighbor)))
        (lam (same : (Eq Nat
          (finValue n center) (finValue n neighbor)))
          ((fst simple) center
            (transport
              (lam (x : Nat) (G (finValue n center) x))
              (finValue n neighbor) (finValue n center)
              (eqSymm Nat (finValue n center) (finValue n neighbor) same)
              edge)))))))))
)

; A finite vertex selection respects equality of numeric input labels.
(def GraphValueSelection
  (pi (k : Nat) (pi (n : Nat) (Type 0)))
  (lam (k : Nat) (lam (n : Nat)
    (Sigma (vertices : (FinFunction k (Fin n)))
      (pi (i : (Fin k)) (pi (j : (Fin k))
        (pi (same : (Eq Nat (finValue k i) (finValue k j)))
          (Eq Nat (finValue n (vertices i)) (finValue n (vertices j)))))))))
)

(def graphValueSelectionFunction
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n))
      (FinFunction k (Fin n)))))
  (lam (k : Nat) (lam (n : Nat) (lam (selection : (GraphValueSelection k n))
    (fst selection))))
)

(def graphValueSelectionRespectsValues
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n))
      (pi (i : (Fin k)) (pi (j : (Fin k))
        (pi (same : (Eq Nat (finValue k i) (finValue k j)))
          (Eq Nat
            (finValue n (graphValueSelectionFunction k n selection i))
            (finValue n (graphValueSelectionFunction k n selection j)))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (selection : (GraphValueSelection k n))
    (lam (i : (Fin k)) (lam (j : (Fin k)) (lam (same : (Eq Nat
      (finValue k i) (finValue k j)))
      (app (app (app (snd selection) i) j) same)))))))
)

; Compose two finite vertex selections while preserving value-respect.
(def graphValueSelectionCompose
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (outer : (GraphValueSelection a b))
      (pi (inner : (GraphValueSelection b c))
        (GraphValueSelection a c))))))
  (lam (a : Nat) (lam (b : Nat) (lam (c : Nat)
    (lam (outer : (GraphValueSelection a b))
      (lam (inner : (GraphValueSelection b c))
        (pair (GraphValueSelection a c)
          (lam (i : (Fin a))
            (graphValueSelectionFunction b c inner
              (graphValueSelectionFunction a b outer i)))
          (lam (i : (Fin a)) (lam (j : (Fin a))
            (lam (same : (Eq Nat (finValue a i) (finValue a j)))
              (graphValueSelectionRespectsValues b c inner
                (graphValueSelectionFunction a b outer i)
                (graphValueSelectionFunction a b outer j)
                (graphValueSelectionRespectsValues a b outer i j same)))))))))))
)

; If both component selections are injective, their composition is injective.
(def graphValueSelectionComposeInjective
  (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
    (pi (outer : (GraphValueSelection a b))
      (pi (inner : (GraphValueSelection b c))
        (pi (outerInjective : (FinInjective a b
          (graphValueSelectionFunction a b outer)))
          (pi (innerInjective : (FinInjective b c
            (graphValueSelectionFunction b c inner)))
            (FinInjective a c
              (graphValueSelectionFunction a c
                (graphValueSelectionCompose a b c outer inner))))))))))
  (lam (a : Nat) (lam (b : Nat) (lam (c : Nat)
    (lam (outer : (GraphValueSelection a b))
      (lam (inner : (GraphValueSelection b c))
        (lam (outerInjective : (FinInjective a b
          (graphValueSelectionFunction a b outer)))
          (lam (innerInjective : (FinInjective b c
            (graphValueSelectionFunction b c inner)))
            (lam (i : (Fin a)) (lam (j : (Fin a))
              (lam (same : (Eq Nat
                (finValue c (graphValueSelectionFunction a c
                  (graphValueSelectionCompose a b c outer inner) i))
                (finValue c (graphValueSelectionFunction a c
                  (graphValueSelectionCompose a b c outer inner) j))))
                (outerInjective i j
                  (innerInjective
                    (graphValueSelectionFunction a b outer i)
                    (graphValueSelectionFunction a b outer j) same))))))))))))
)

; Map any natural label to a vertex of a nonempty finite range.
; Labels inside the range are unchanged; labels above it map to the final vertex.
(def graphSelectionTotalizeSuccessor
  (pi (m : Nat) (pi (label : Nat)
    (pi (decision : (Sum (Le label m) (Lt m label))) (Fin (succ m)))))
  (lam (m : Nat) (lam (label : Nat) (lam (decision : (Sum (Le label m) (Lt m label)))
    (sumRec
      (lam (_case : (Sum (Le label m) (Lt m label))) (Fin (succ m)))
      (lam (within : (Le label m))
        (finIntro (succ m) label (leSucc label m within)))
      (lam (above : (Lt m label)) (finLast m))
      decision))))
)

; On an in-range label, totalization returns that exact label.
(def graphSelectionTotalizeSuccessorValue
  (pi (m : Nat) (pi (label : Nat)
    (pi (decision : (Sum (Le label m) (Lt m label)))
      (pi (within : (Lt label (succ m)))
        (Eq Nat
          (finValue (succ m) (graphSelectionTotalizeSuccessor m label decision))
          label)))))
  (intro (intro (intro (intro
    (cases decision
      (intro rfl)
      (intro above
        (absurd (finNoSuccLeSelf m
          (leTrans (succ m) label m
            above (lePred label m within))))))))))
)

; Pull a graph back along a selected finite vertex map.
; For arbitrary labels outside Fin m, totalization picks the last vertex.
; The zero-size case is the empty relation because it has no valid vertices.
(def graphValueSelectionInducedAdjacency
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection m n)) (GraphAdjacency m)))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection m n))
    (app (natRec
      (lam (k : Nat)
        (pi (chosen : (GraphValueSelection k n)) (GraphAdjacency k)))
      (lam (chosen : (GraphValueSelection zero n))
        (lam (i : Nat) (lam (j : Nat) Empty)))
      (lam (k : Nat)
        (lam (previous :
          (pi (chosen : (GraphValueSelection k n)) (GraphAdjacency k)))
          (lam (chosen : (GraphValueSelection (succ k) n))
            (lam (i : Nat) (lam (j : Nat)
              (G
                (finValue n (graphValueSelectionFunction (succ k) n chosen
                  (graphSelectionTotalizeSuccessor k i (leOrGt i k))))
                (finValue n (graphValueSelectionFunction (succ k) n chosen
                  (graphSelectionTotalizeSuccessor k j (leOrGt j k))))))))))
      m) selection)
))))
)

; The selected image of a valid index is unchanged by totalization.
(def graphValueSelectionInducedVertexValue
  (pi (m : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection (succ m) n))
      (pi (vertex : (Fin (succ m)))
        (Eq Nat
          (finValue n (graphValueSelectionFunction (succ m) n selection
            (graphSelectionTotalizeSuccessor m (finValue (succ m) vertex)
              (leOrGt (finValue (succ m) vertex) m))))
          (finValue n (graphValueSelectionFunction (succ m) n selection vertex)))))))
  (lam (m : Nat) (lam (n : Nat) (lam (selection : (GraphValueSelection (succ m) n))
    (lam (vertex : (Fin (succ m)))
      (graphValueSelectionRespectsValues (succ m) n selection
        (graphSelectionTotalizeSuccessor m (finValue (succ m) vertex)
          (leOrGt (finValue (succ m) vertex) m))
        vertex
        (graphSelectionTotalizeSuccessorValue m (finValue (succ m) vertex)
          (leOrGt (finValue (succ m) vertex) m)
          (finBelow (succ m) vertex)))))))
)

; On two valid indices, the induced relation is the original edge test.
(def graphValueSelectionInducedAdjacencyValueSucc
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection (succ m) n))
      (pi (i : (Fin (succ m))) (pi (j : (Fin (succ m)))
        (Eq Prop
          (graphValueSelectionInducedAdjacency (succ m) n G selection
            (finValue (succ m) i) (finValue (succ m) j))
          (G
            (finValue n (graphValueSelectionFunction (succ m) n selection i))
            (finValue n (graphValueSelectionFunction (succ m) n selection j))))))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection (succ m) n))
      (lam (i : (Fin (succ m))) (lam (j : (Fin (succ m)))
        (eqTrans Prop
          (graphValueSelectionInducedAdjacency (succ m) n G selection
            (finValue (succ m) i) (finValue (succ m) j))
          (G
            (finValue n (graphValueSelectionFunction (succ m) n selection i))
            (finValue n (graphValueSelectionFunction (succ m) n selection
              (graphSelectionTotalizeSuccessor m (finValue (succ m) j)
                (leOrGt (finValue (succ m) j) m)))))
          (G
            (finValue n (graphValueSelectionFunction (succ m) n selection i))
            (finValue n (graphValueSelectionFunction (succ m) n selection j)))
          (congr Nat Prop
            (lam (x : Nat)
              (G x
                (finValue n (graphValueSelectionFunction (succ m) n selection
                  (graphSelectionTotalizeSuccessor m (finValue (succ m) j)
                    (leOrGt (finValue (succ m) j) m))))))
            (finValue n (graphValueSelectionFunction (succ m) n selection
              (graphSelectionTotalizeSuccessor m (finValue (succ m) i)
                (leOrGt (finValue (succ m) i) m))))
            (finValue n (graphValueSelectionFunction (succ m) n selection i))
            (graphValueSelectionInducedVertexValue m n selection i))
          (congr Nat Prop
            (lam (y : Nat)
              (G
                (finValue n (graphValueSelectionFunction (succ m) n selection i))
                y))
            (finValue n (graphValueSelectionFunction (succ m) n selection
              (graphSelectionTotalizeSuccessor m (finValue (succ m) j)
                (leOrGt (finValue (succ m) j) m))))
            (finValue n (graphValueSelectionFunction (succ m) n selection j))
            (graphValueSelectionInducedVertexValue m n selection j)))))))))
)

; The induced edge relation agrees with the original on every selected pair.
(def graphValueSelectionInducedAdjacencyValue
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection m n))
      (pi (i : (Fin m)) (pi (j : (Fin m))
        (Eq Prop
          (graphValueSelectionInducedAdjacency m n G selection
            (finValue m i) (finValue m j))
          (G
            (finValue n (graphValueSelectionFunction m n selection i))
            (finValue n (graphValueSelectionFunction m n selection j))))))))))
  (induction
    (intro (intro (intro (intro (intro
      (absurd (finZeroEmpty i)))))))
    (intro (intro ih
      (intro (intro G
        (intro selection (intro i (intro j
          (apply graphValueSelectionInducedAdjacencyValueSucc)))))))))
)

; Transport a proof along equality between propositions.
(def graphTransportProp
  (pi (P : Prop) (pi (Q : Prop)
    (pi (same : (Eq Prop P Q)) (pi (proof : P) Q))))
  (lam (P : Prop) (lam (Q : Prop) (lam (same : (Eq Prop P Q))
    (lam (proof : P)
      (eqRec Prop P
        (lam (R : Prop) (lam (e : (Eq Prop P R)) R))
        proof Q same)))))
)

; A selected finite graph inherits irreflexivity and symmetry.
(def graphValueSelectionInducedSimple
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G))
      (pi (selection : (GraphValueSelection m n))
        (GraphSimple m (graphValueSelectionInducedAdjacency m n G selection)))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (selection : (GraphValueSelection m n))
      (pair (GraphSimple m (graphValueSelectionInducedAdjacency m n G selection))
        (lam (i : (Fin m))
          (lam (edge :
            (graphValueSelectionInducedAdjacency m n G selection
              (finValue m i) (finValue m i)))
            ((fst simple)
              (graphValueSelectionFunction m n selection i)
              (graphTransportProp
                (graphValueSelectionInducedAdjacency m n G selection
                  (finValue m i) (finValue m i))
                (G
                  (finValue n (graphValueSelectionFunction m n selection i))
                  (finValue n (graphValueSelectionFunction m n selection i)))
                (graphValueSelectionInducedAdjacencyValue m n G selection i i)
                edge))))
        (lam (i : (Fin m)) (lam (j : (Fin m))
          (lam (edge :
            (graphValueSelectionInducedAdjacency m n G selection
              (finValue m i) (finValue m j)))
            (graphTransportProp
              (G
                (finValue n (graphValueSelectionFunction m n selection j))
                (finValue n (graphValueSelectionFunction m n selection i)))
              (graphValueSelectionInducedAdjacency m n G selection
                (finValue m j) (finValue m i))
              (eqSymm Prop
                (graphValueSelectionInducedAdjacency m n G selection
                  (finValue m j) (finValue m i))
                (G
                  (finValue n (graphValueSelectionFunction m n selection j))
                  (finValue n (graphValueSelectionFunction m n selection i)))
                (graphValueSelectionInducedAdjacencyValue m n G selection j i))
              ((snd simple)
                (graphValueSelectionFunction m n selection i)
                (graphValueSelectionFunction m n selection j)
                (graphTransportProp
                  (graphValueSelectionInducedAdjacency m n G selection
                    (finValue m i) (finValue m j))
                  (G
                    (finValue n (graphValueSelectionFunction m n selection i))
                    (finValue n (graphValueSelectionFunction m n selection j)))
                  (graphValueSelectionInducedAdjacencyValue m n G selection i j)
                  edge))))))))))))
)

; Map a proof-level sum through checked maps on both alternatives.
(def graphMapSum
  (pi (A : Prop) (pi (B : Prop) (pi (C : Prop) (pi (D : Prop)
    (pi (leftMap : (pi (a : A) (Sum C D)))
      (pi (rightMap : (pi (b : B) (Sum C D)))
        (pi (choice : (Sum A B)) (Sum C D))))))))
  (lam (A : Prop) (lam (B : Prop) (lam (C : Prop) (lam (D : Prop)
    (lam (leftMap : (pi (a : A) (Sum C D)))
      (lam (rightMap : (pi (b : B) (Sum C D)))
        (lam (choice : (Sum A B))
          (sumRec
            (lam (_ : (Sum A B)) (Sum C D))
            leftMap rightMap choice))))))))
)

; The same checked eliminator for data-valued sums, such as graph witnesses.
(def graphMapTypeSum
  (pi (A : (Type 0)) (pi (B : (Type 0))
    (pi (C : (Type 0)) (pi (D : (Type 0))
      (pi (leftMap : (pi (a : A) (Sum C D)))
        (pi (rightMap : (pi (b : B) (Sum C D)))
          (pi (choice : (Sum A B)) (Sum C D))))))))
  (lam (A : (Type 0)) (lam (B : (Type 0))
    (lam (C : (Type 0)) (lam (D : (Type 0))
      (lam (leftMap : (pi (a : A) (Sum C D)))
        (lam (rightMap : (pi (b : B) (Sum C D)))
          (lam (choice : (Sum A B))
            (sumRec
              (lam (_ : (Sum A B)) (Sum C D))
              leftMap rightMap choice))))))))
)

; A selected graph inherits decisions for all its finite edges.
(def graphValueSelectionInducedDecision
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (decision : (GraphAdjacencyDecision n G))
      (pi (selection : (GraphValueSelection m n))
        (GraphAdjacencyDecision m
          (graphValueSelectionInducedAdjacency m n G selection)))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (decision : (GraphAdjacencyDecision n G))
      (lam (selection : (GraphValueSelection m n))
        (lam (a : (Fin m)) (lam (b : (Fin m))
(graphMapSum
            (G
              (finValue n (graphValueSelectionFunction m n selection a))
              (finValue n (graphValueSelectionFunction m n selection b)))
            (Not (G
              (finValue n (graphValueSelectionFunction m n selection a))
              (finValue n (graphValueSelectionFunction m n selection b))))
            (graphValueSelectionInducedAdjacency m n G selection
              (finValue m a) (finValue m b))
            (Not (graphValueSelectionInducedAdjacency m n G selection
              (finValue m a) (finValue m b)))
            (lam (edge :
              (G
                (finValue n (graphValueSelectionFunction m n selection a))
                (finValue n (graphValueSelectionFunction m n selection b))))
              (inl
                (Sum
                  (graphValueSelectionInducedAdjacency m n G selection
                    (finValue m a) (finValue m b))
                  (Not (graphValueSelectionInducedAdjacency m n G selection
                    (finValue m a) (finValue m b))))
                (graphTransportProp
                  (G
                    (finValue n (graphValueSelectionFunction m n selection a))
                    (finValue n (graphValueSelectionFunction m n selection b)))
                  (graphValueSelectionInducedAdjacency m n G selection
                    (finValue m a) (finValue m b))
                  (eqSymm Prop
                    (graphValueSelectionInducedAdjacency m n G selection
                      (finValue m a) (finValue m b))
                    (G
                      (finValue n (graphValueSelectionFunction m n selection a))
                      (finValue n (graphValueSelectionFunction m n selection b)))
                    (graphValueSelectionInducedAdjacencyValue m n G selection a b))
                  edge)))
            (lam (nonedge : (Not
              (G
                (finValue n (graphValueSelectionFunction m n selection a))
                (finValue n (graphValueSelectionFunction m n selection b)))))
              (inr
                (Sum
                  (graphValueSelectionInducedAdjacency m n G selection
                    (finValue m a) (finValue m b))
                  (Not (graphValueSelectionInducedAdjacency m n G selection
                    (finValue m a) (finValue m b))))
                (lam (edge :
                  (graphValueSelectionInducedAdjacency m n G selection
                    (finValue m a) (finValue m b)))
                  (nonedge
                    (graphTransportProp
                      (graphValueSelectionInducedAdjacency m n G selection
                        (finValue m a) (finValue m b))
                      (G
                        (finValue n (graphValueSelectionFunction m n selection a))
                        (finValue n (graphValueSelectionFunction m n selection b)))
                      (graphValueSelectionInducedAdjacencyValue m n G selection a b)
                      edge)))))
            (decision
              (graphValueSelectionFunction m n selection a)
              (graphValueSelectionFunction m n selection b))))))))))
)

; The neighborhood predicate on a nonempty finite graph.
(def GraphCenterNeighborPredicate
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m))) NatPredicate)))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m)))
      (lam (label : Nat)
        (G
          (finValue (succ m) center)
          (finValue (succ m)
            (graphSelectionTotalizeSuccessor m label (leOrGt label m))))))))
)

; A finite graph's edge decision decides every neighborhood label.
(def graphCenterNeighborPredicateDecision
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m)))
      (pi (decision : (GraphAdjacencyDecision (succ m) G))
        (NatPredicateDecision
          (GraphCenterNeighborPredicate m G center))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m))) (lam (decision : (GraphAdjacencyDecision (succ m) G))
      (lam (label : Nat)
        (decision center
          (graphSelectionTotalizeSuccessor m label (leOrGt label m))))))))
)

; On valid vertices, the totalized neighborhood predicate is the graph edge.
(def graphCenterNeighborPredicateValue
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m))) (pi (vertex : (Fin (succ m)))
      (Eq Prop
        (GraphCenterNeighborPredicate m G center
          (finValue (succ m) vertex))
        (G (finValue (succ m) center) (finValue (succ m) vertex)))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m))) (lam (vertex : (Fin (succ m)))
      (congr Nat Prop
        (lam (label : Nat) (G (finValue (succ m) center) label))
        (finValue (succ m)
          (graphSelectionTotalizeSuccessor m (finValue (succ m) vertex)
            (leOrGt (finValue (succ m) vertex) m)))
        (finValue (succ m) vertex)
        (graphSelectionTotalizeSuccessorValue m (finValue (succ m) vertex)
          (leOrGt (finValue (succ m) vertex) m)
          (finBelow (succ m) vertex)))))))
)

; The non-neighborhood excludes the center as well as its neighbors. This is
; the class whose vertices can safely be added to an independent set.
(def GraphCenterNonNeighborPredicate
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m))) NatPredicate)))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m)))
      (lam (label : Nat)
        (And
          (Not (G
            (finValue (succ m) center)
            (finValue (succ m)
              (graphSelectionTotalizeSuccessor m label (leOrGt label m)))))
          (Not (Eq Nat
            (finValue (succ m) center)
            (finValue (succ m)
              (graphSelectionTotalizeSuccessor m label (leOrGt label m))))))))))
)

; Every valid non-neighbor label has a constructive membership decision.
(def graphCenterNonNeighborPredicateDecision
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m)))
      (pi (decision : (GraphAdjacencyDecision (succ m) G))
        (NatPredicateDecision
          (GraphCenterNonNeighborPredicate m G center))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m))) (lam (decision : (GraphAdjacencyDecision (succ m) G))
      (natPredicateAndDecision
        (lam (label : Nat)
          (Not (G (finValue (succ m) center)
            (finValue (succ m)
              (graphSelectionTotalizeSuccessor m label (leOrGt label m))))) )
        (lam (label : Nat)
          (Not (Eq Nat (finValue (succ m) center)
            (finValue (succ m)
              (graphSelectionTotalizeSuccessor m label (leOrGt label m)))) ))
        (natPredicateComplementDecision
          (GraphCenterNeighborPredicate m G center)
          (graphCenterNeighborPredicateDecision m G center decision))
        (natPredicateComplementDecision
          (lam (label : Nat)
            (Eq Nat (finValue (succ m) center)
              (finValue (succ m)
                (graphSelectionTotalizeSuccessor m label (leOrGt label m)))) )
          (lam (label : Nat)
            (eqDec (finValue (succ m) center)
              (finValue (succ m)
                (graphSelectionTotalizeSuccessor m label (leOrGt label m))))))))))
))

; Transfer edges and non-edges between the selected graph and its source.
(def graphValueSelectionInducedMapsEdges
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection m n))
      (pi (a : (Fin m)) (pi (b : (Fin m))
        (pi (edge :
          (graphValueSelectionInducedAdjacency m n G selection
            (finValue m a) (finValue m b)))
          (G
            (finValue n (graphValueSelectionFunction m n selection a))
            (finValue n (graphValueSelectionFunction m n selection b))))))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection m n))
      (lam (a : (Fin m)) (lam (b : (Fin m))
        (lam (edge :
          (graphValueSelectionInducedAdjacency m n G selection
            (finValue m a) (finValue m b)))
          (graphTransportProp
            (graphValueSelectionInducedAdjacency m n G selection
              (finValue m a) (finValue m b))
            (G
              (finValue n (graphValueSelectionFunction m n selection a))
              (finValue n (graphValueSelectionFunction m n selection b)))
            (graphValueSelectionInducedAdjacencyValue m n G selection a b)
            edge))))))))
)

(def graphValueSelectionInducedMapsNonedges
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection m n))
      (pi (a : (Fin m)) (pi (b : (Fin m))
        (pi (nonedge : (Not
          (graphValueSelectionInducedAdjacency m n G selection
            (finValue m a) (finValue m b))))
          (Not (G
            (finValue n (graphValueSelectionFunction m n selection a))
            (finValue n (graphValueSelectionFunction m n selection b)))))))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection m n))
      (lam (a : (Fin m)) (lam (b : (Fin m))
        (lam (nonedge : (Not
          (graphValueSelectionInducedAdjacency m n G selection
            (finValue m a) (finValue m b))))
          (lam (edge :
            (G
              (finValue n (graphValueSelectionFunction m n selection a))
              (finValue n (graphValueSelectionFunction m n selection b))))
            (nonedge
              (graphTransportProp
                (G
                  (finValue n (graphValueSelectionFunction m n selection a))
                  (finValue n (graphValueSelectionFunction m n selection b)))
                (graphValueSelectionInducedAdjacency m n G selection
                  (finValue m a) (finValue m b))
                (eqSymm Prop
                  (graphValueSelectionInducedAdjacency m n G selection
                    (finValue m a) (finValue m b))
                  (G
                    (finValue n (graphValueSelectionFunction m n selection a))
                    (finValue n (graphValueSelectionFunction m n selection b)))
                  (graphValueSelectionInducedAdjacencyValue m n G selection a b))
                edge))))))))))
)

; A finite predicate selection is injective and every chosen label satisfies P.
(def GraphValuePredicateSelection
  (pi (k : Nat) (pi (n : Nat) (pi (P : NatPredicate) (Type 0))))
  (lam (k : Nat) (lam (n : Nat) (lam (P : NatPredicate)
    (Sigma (selection : (GraphValueSelection k n))
      (Sigma (injective : (FinInjective k n
        (graphValueSelectionFunction k n selection)))
        (pi (i : (Fin k))
          (P (finValue n (graphValueSelectionFunction k n selection i)))))))))
)

; Lift a predicate selection into the next larger finite range.
(def graphValuePredicateSelectionWeaken
  (pi (k : Nat) (pi (n : Nat) (pi (P : NatPredicate)
    (pi (chosen : (GraphValuePredicateSelection k n P))
      (GraphValuePredicateSelection k (succ n) P)))))
  (lam (k : Nat) (lam (n : Nat) (lam (P : NatPredicate)
    (lam (chosen : (GraphValuePredicateSelection k n P))
      (let (lifted : (GraphValueSelection k (succ n)) :=
        (pair (GraphValueSelection k (succ n))
          (lam (i : (Fin k))
            (finWeaken n
              (graphValueSelectionFunction k n (fst chosen) i)))
          (lam (i : (Fin k)) (lam (j : (Fin k))
            (lam (same : (Eq Nat (finValue k i) (finValue k j)))
              (eqTrans Nat
                (finValue (succ n) (finWeaken n
                  (graphValueSelectionFunction k n (fst chosen) i)))
                (finValue n (graphValueSelectionFunction k n (fst chosen) i))
                (finValue (succ n) (finWeaken n
                  (graphValueSelectionFunction k n (fst chosen) j)))
                (finWeakenValue n
                  (graphValueSelectionFunction k n (fst chosen) i))
                (eqTrans Nat
                  (finValue n (graphValueSelectionFunction k n (fst chosen) i))
                  (finValue n (graphValueSelectionFunction k n (fst chosen) j))
                  (finValue (succ n) (finWeaken n
                    (graphValueSelectionFunction k n (fst chosen) j)))
                  (graphValueSelectionRespectsValues k n (fst chosen) i j same)
                  (eqSymm Nat
                    (finValue (succ n) (finWeaken n
                      (graphValueSelectionFunction k n (fst chosen) j)))
                    (finValue n (graphValueSelectionFunction k n (fst chosen) j))
                    (finWeakenValue n
                      (graphValueSelectionFunction k n (fst chosen) j))))))))))
        (pair (GraphValuePredicateSelection k (succ n) P)
          lifted
          (pair
            (Sigma (injective : (FinInjective k (succ n)
              (graphValueSelectionFunction k (succ n) lifted)))
              (pi (i : (Fin k))
                (P (finValue (succ n)
                  (graphValueSelectionFunction k (succ n) lifted i)))))
            (lam (i : (Fin k)) (lam (j : (Fin k))
              (lam (same : (Eq Nat
                (finValue (succ n)
                  (graphValueSelectionFunction k (succ n) lifted i))
                (finValue (succ n)
                  (graphValueSelectionFunction k (succ n) lifted j))))
                (app
                  (app (app (fst (snd chosen)) i) j)
                  (finWeakenInjective n
                    (graphValueSelectionFunction k n (fst chosen) i)
                    (graphValueSelectionFunction k n (fst chosen) j) same)))))
            (lam (i : (Fin k))
              (transport
                (lam (x : Nat) (P x))
                (finValue n (graphValueSelectionFunction k n (fst chosen) i))
                (finValue (succ n) (finWeaken n
                  (graphValueSelectionFunction k n (fst chosen) i)))
                (eqSymm Nat
                  (finValue (succ n) (finWeaken n
                    (graphValueSelectionFunction k n (fst chosen) i)))
                  (finValue n (graphValueSelectionFunction k n (fst chosen) i))
                  (finWeakenValue n
                    (graphValueSelectionFunction k n (fst chosen) i)))
                (app (snd (snd chosen)) i))))))))
)))

; A clique whose selection is invariant under numeric equality of input indices.
(def GraphValueClique
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (Type 0))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat)
    (Sigma (vertices : (GraphValueSelection k n))
      (Sigma (injective :
        (FinInjective k n (graphValueSelectionFunction k n vertices)))
        (pi (i : (Fin k)) (pi (j : (Fin k))
          (pi (different : (Not (Eq Nat
            (finValue k i) (finValue k j))))
            (G
              (finValue n (graphValueSelectionFunction k n vertices i))
              (finValue n (graphValueSelectionFunction k n vertices j)))))))))))
)

; An independent set with an input-value-respecting vertex selection.
(def GraphValueIndependentSet
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat) (Type 0))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat)
    (Sigma (vertices : (GraphValueSelection k n))
      (Sigma (injective :
        (FinInjective k n (graphValueSelectionFunction k n vertices)))
        (pi (i : (Fin k)) (pi (j : (Fin k))
          (pi (different : (Not (Eq Nat
            (finValue k i) (finValue k j))))
            (Not (G
              (finValue n (graphValueSelectionFunction k n vertices i))
              (finValue n (graphValueSelectionFunction k n vertices j))))))))))))
)

; A clique or independent set together with evidence that its vertices satisfy P.
(def GraphValuePredicateClique
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (P : NatPredicate) (pi (k : Nat) (Type 0)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (P : NatPredicate) (lam (k : Nat)
      (Sigma (clique : (GraphValueClique n G k))
        (pi (i : (Fin k))
          (P (finValue n
            (graphValueSelectionFunction k n (fst clique) i)))))))))
)

(def GraphValuePredicateIndependentSet
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (P : NatPredicate) (pi (k : Nat) (Type 0)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (P : NatPredicate) (lam (k : Nat)
      (Sigma (independent : (GraphValueIndependentSet n G k))
        (pi (i : (Fin k))
          (P (finValue n
            (graphValueSelectionFunction k n (fst independent) i)))))))))
)

; The recursive Ramsey proof keeps value-respecting witnesses until its final boundary.
(def GraphValueRamseyConclusion
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G))
      (pi (r : Nat) (pi (s : Nat) (Type 0))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (r : Nat) (lam (s : Nat)
      (Sum (GraphValueClique n G r) (GraphValueIndependentSet n G s)))))))
)


; Map a clique through an injective, edge-preserving finite vertex selection.
(def graphValueCliqueMap
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (H : (GraphAdjacency m)) (pi (r : Nat)
      (pi (clique : (GraphValueClique m H r))
        (pi (selection : (GraphValueSelection m n))
          (pi (selectionInjective : (FinInjective m n
            (graphValueSelectionFunction m n selection)))
            (pi (mapsEdges : (pi (a : (Fin m)) (pi (b : (Fin m))
              (pi (edge : (H (finValue m a) (finValue m b)))
                (G
                  (finValue n (graphValueSelectionFunction m n selection a))
                  (finValue n (graphValueSelectionFunction m n selection b)))))))
              (GraphValueClique n G r))))))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (H : (GraphAdjacency m)) (lam (r : Nat)
      (lam (clique : (GraphValueClique m H r))
        (lam (selection : (GraphValueSelection m n))
          (lam (selectionInjective : (FinInjective m n
            (graphValueSelectionFunction m n selection)))
            (lam (mapsEdges : (pi (a : (Fin m)) (pi (b : (Fin m))
              (pi (edge : (H (finValue m a) (finValue m b)))
                (G
                  (finValue n (graphValueSelectionFunction m n selection a))
                  (finValue n (graphValueSelectionFunction m n selection b)))))))
              (let (mapped : (GraphValueSelection r n) :=
                (graphValueSelectionCompose r m n (fst clique) selection))
                (pair (GraphValueClique n G r)
                  mapped
                  (pair
                    (Sigma (injective : (FinInjective r n
                      (graphValueSelectionFunction r n mapped)))
                      (pi (i : (Fin r)) (pi (j : (Fin r))
                        (pi (different : (Not (Eq Nat
                          (finValue r i) (finValue r j))))
                          (G
                            (finValue n (graphValueSelectionFunction r n mapped i))
                            (finValue n (graphValueSelectionFunction r n mapped j)))))))
                    (graphValueSelectionComposeInjective r m n (fst clique) selection
                      (fst (snd clique)) selectionInjective)
                    (lam (i : (Fin r)) (lam (j : (Fin r))
                      (lam (different : (Not (Eq Nat (finValue r i) (finValue r j))))
                        (mapsEdges
                          (graphValueSelectionFunction r m (fst clique) i)
                          (graphValueSelectionFunction r m (fst clique) j)
                          (app (app (app (snd (snd clique)) i) j) different)))))))))))))))))
)

; Map an independent set through an injective, nonedge-preserving finite vertex selection.
(def graphValueIndependentMap
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (H : (GraphAdjacency m)) (pi (r : Nat)
      (pi (independent : (GraphValueIndependentSet m H r))
        (pi (selection : (GraphValueSelection m n))
          (pi (selectionInjective : (FinInjective m n
            (graphValueSelectionFunction m n selection)))
            (pi (mapsNonedges : (pi (a : (Fin m)) (pi (b : (Fin m))
              (pi (nonedge : (Not (H (finValue m a) (finValue m b))))
                (Not (G
                  (finValue n (graphValueSelectionFunction m n selection a))
                  (finValue n (graphValueSelectionFunction m n selection b))))))))
              (GraphValueIndependentSet n G r))))))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (H : (GraphAdjacency m)) (lam (r : Nat)
      (lam (independent : (GraphValueIndependentSet m H r))
        (lam (selection : (GraphValueSelection m n))
          (lam (selectionInjective : (FinInjective m n
            (graphValueSelectionFunction m n selection)))
            (lam (mapsNonedges : (pi (a : (Fin m)) (pi (b : (Fin m))
              (pi (nonedge : (Not (H (finValue m a) (finValue m b))))
                (Not (G
                  (finValue n (graphValueSelectionFunction m n selection a))
                  (finValue n (graphValueSelectionFunction m n selection b))))))))
              (let (mapped : (GraphValueSelection r n) :=
                (graphValueSelectionCompose r m n (fst independent) selection))
                (pair (GraphValueIndependentSet n G r)
                  mapped
                  (pair
                    (Sigma (injective : (FinInjective r n
                      (graphValueSelectionFunction r n mapped)))
                      (pi (i : (Fin r)) (pi (j : (Fin r))
                        (pi (different : (Not (Eq Nat
                          (finValue r i) (finValue r j))))
                          (Not (G
                            (finValue n (graphValueSelectionFunction r n mapped i))
                            (finValue n (graphValueSelectionFunction r n mapped j))))))))
                    (graphValueSelectionComposeInjective r m n (fst independent) selection
                      (fst (snd independent)) selectionInjective)
                    (lam (i : (Fin r)) (lam (j : (Fin r))
                      (lam (different : (Not (Eq Nat (finValue r i) (finValue r j))))
                        (mapsNonedges
                          (graphValueSelectionFunction r m (fst independent) i)
                          (graphValueSelectionFunction r m (fst independent) j)
                          (app (app (app (snd (snd independent)) i) j) different)))))))))))))))))
)

; A clique in the induced graph maps to a clique in the original graph.
(def graphValueSelectionInducedCliqueMap
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection m n))
      (pi (injective : (FinInjective m n
        (graphValueSelectionFunction m n selection)))
        (pi (r : Nat)
          (pi (clique : (GraphValueClique m
            (graphValueSelectionInducedAdjacency m n G selection) r))
            (GraphValueClique n G r))))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection m n))
      (lam (injective : (FinInjective m n
        (graphValueSelectionFunction m n selection)))
        (lam (r : Nat) (lam (clique : (GraphValueClique m
          (graphValueSelectionInducedAdjacency m n G selection) r))
          (graphValueCliqueMap m n G
            (graphValueSelectionInducedAdjacency m n G selection) r
            clique selection injective
            (graphValueSelectionInducedMapsEdges m n G selection))))))))))

; An independent set in the induced graph maps to the original graph.
(def graphValueSelectionInducedIndependentMap
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection m n))
      (pi (injective : (FinInjective m n
        (graphValueSelectionFunction m n selection)))
        (pi (r : Nat)
          (pi (independent : (GraphValueIndependentSet m
            (graphValueSelectionInducedAdjacency m n G selection) r))
            (GraphValueIndependentSet n G r))))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection m n))
      (lam (injective : (FinInjective m n
        (graphValueSelectionFunction m n selection)))
        (lam (r : Nat) (lam (independent : (GraphValueIndependentSet m
          (graphValueSelectionInducedAdjacency m n G selection) r))
          (graphValueIndependentMap m n G
            (graphValueSelectionInducedAdjacency m n G selection) r
            independent selection injective
            (graphValueSelectionInducedMapsNonedges m n G selection))))))))))

; Transfer a selected clique and its predicate membership back to the source.
(def graphValuePredicateSelectionInducedCliqueMap
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (P : NatPredicate)
      (pi (selection : (GraphValuePredicateSelection m n P))
        (pi (r : Nat)
          (pi (clique : (GraphValueClique m
            (graphValueSelectionInducedAdjacency m n G (fst selection)) r))
            (GraphValuePredicateClique n G P r))))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (P : NatPredicate)
      (lam (selection : (GraphValuePredicateSelection m n P))
        (lam (r : Nat)
          (lam (clique : (GraphValueClique m
            (graphValueSelectionInducedAdjacency m n G (fst selection)) r))
            (pair (GraphValuePredicateClique n G P r)
              (graphValueSelectionInducedCliqueMap m n G (fst selection)
                (fst (snd selection)) r clique)
              (lam (i : (Fin r))
                (app (snd (snd selection))
                  (graphValueSelectionFunction r m (fst clique) i)))))))))))
)

; Transfer a selected independent set and its predicate membership back too.
(def graphValuePredicateSelectionInducedIndependentMap
  (pi (m : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (P : NatPredicate)
      (pi (selection : (GraphValuePredicateSelection m n P))
        (pi (r : Nat)
          (pi (independent : (GraphValueIndependentSet m
            (graphValueSelectionInducedAdjacency m n G (fst selection)) r))
            (GraphValuePredicateIndependentSet n G P r))))))))
  (lam (m : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (P : NatPredicate)
      (lam (selection : (GraphValuePredicateSelection m n P))
        (lam (r : Nat)
          (lam (independent : (GraphValueIndependentSet m
            (graphValueSelectionInducedAdjacency m n G (fst selection)) r))
            (pair (GraphValuePredicateIndependentSet n G P r)
              (graphValueSelectionInducedIndependentMap m n G (fst selection)
                (fst (snd selection)) r independent)
              (lam (i : (Fin r))
                (app (snd (snd selection))
                  (graphValueSelectionFunction r m (fst independent) i)))))))))))
)

; Vertex membership is separate from pairwise adjacency in a neighborhood.
(def GraphNeighborhoodVertex
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n)) (pi (vertex : (Fin n)) Prop))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (center : (Fin n)) (lam (vertex : (Fin n))
      (G (finValue n center) (finValue n vertex))))))
)

; A neighborhood clique carries membership evidence for each selected vertex.
(def GraphNeighborhoodClique
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n)) (pi (k : Nat) (Type 0)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (center : (Fin n)) (lam (k : Nat)
      (Sigma (clique :
        (GraphValueClique n (GraphNeighborhoodAdjacency n G center) k))
        (pi (i : (Fin k))
          (GraphNeighborhoodVertex n G center
            (graphValueSelectionFunction k n (fst clique) i))))))))
)

; A non-neighbor is neither adjacent to the center nor the center itself.
(def GraphNonNeighborhoodVertex
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n)) (pi (vertex : (Fin n)) Prop))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (center : (Fin n)) (lam (vertex : (Fin n))
      (And
        (Not (G (finValue n center) (finValue n vertex)))
        (Not (Eq Nat (finValue n center) (finValue n vertex))))))))
)

; An independent set in the non-neighborhood carries membership at every index.
(def GraphNonNeighborhoodIndependent
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n)) (pi (k : Nat) (Type 0)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (center : (Fin n)) (lam (k : Nat)
      (Sigma (independent : (GraphValueIndependentSet n G k))
        (pi (i : (Fin k))
          (GraphNonNeighborhoodVertex n G center
            (graphValueSelectionFunction k n (fst independent) i))))))))
)

; The empty index range has a value-respecting vertex selection.
(def graphValueSelectionZero
  (pi (n : Nat) (GraphValueSelection zero n))
  (lam (n : Nat)
    (pair (GraphValueSelection zero n)
      (lam (i : (Fin zero)) (emptyRec (Fin n) (finZeroEmpty i)))
      (lam (i : (Fin zero)) (lam (j : (Fin zero))
        (lam (same : (Eq Nat (finValue zero i) (finValue zero j)))
          (emptyRec
            (Eq Nat
              (finValue n (emptyRec (Fin n) (finZeroEmpty i)))
              (finValue n (emptyRec (Fin n) (finZeroEmpty j))))
            (finZeroEmpty i)))))))
)

; The empty finite range has an empty predicate selection.
(def graphValuePredicateSelectionZero
  (pi (P : NatPredicate) (GraphValuePredicateSelection zero zero P))
  (lam (P : NatPredicate)
    (pair
      (GraphValuePredicateSelection zero zero P)
      (graphValueSelectionZero zero)
      (pair
        (Sigma (injective : (FinInjective zero zero
          (graphValueSelectionFunction zero zero (graphValueSelectionZero zero))))
          (pi (i : (Fin zero))
            (P (finValue zero
              (graphValueSelectionFunction zero zero
                (graphValueSelectionZero zero) i)))))
        (lam (i : (Fin zero))
          (lam (j : (Fin zero))
            (lam (same : (Eq Nat
              (finValue zero (graphValueSelectionFunction zero zero
                (graphValueSelectionZero zero) i))
              (finValue zero (graphValueSelectionFunction zero zero
                (graphValueSelectionZero zero) j))))
              (emptyRec (Eq Nat (finValue zero i) (finValue zero j))
                (finZeroEmpty i)))))
        (lam (i : (Fin zero))
          (emptyRec
            (P (finValue zero
              (graphValueSelectionFunction zero zero
                (graphValueSelectionZero zero) i)))
                (finZeroEmpty i))))))
)

; A constant one-index selection respects numeric input equality.
(def graphValueSelectionOne
  (pi (n : Nat) (pi (v : (Fin n)) (GraphValueSelection (succ zero) n)))
  (lam (n : Nat) (lam (v : (Fin n))
    (pair (GraphValueSelection (succ zero) n)
      (lam (i : (Fin (succ zero))) v)
      (lam (i : (Fin (succ zero))) (lam (j : (Fin (succ zero)))
        (lam (same : (Eq Nat (finValue (succ zero) i)
                            (finValue (succ zero) j)))
          (refl Nat (finValue n v))))))))
)

; Restrict a value-respecting finite vertex selection to an initial segment.
(def graphValueSelectionRestrict
  (pi (k : Nat) (pi (n : Nat) (pi (r : Nat)
    (pi (bound : (Le r k))
      (pi (selection : (GraphValueSelection k n))
        (GraphValueSelection r n))))))
  (lam (k : Nat) (lam (n : Nat) (lam (r : Nat)
    (lam (bound : (Le r k)) (lam (selection : (GraphValueSelection k n))
      (pair (GraphValueSelection r n)
        (lam (i : (Fin r))
          (graphValueSelectionFunction k n selection
            (finEmbed r k bound i)))
        (lam (i : (Fin r)) (lam (j : (Fin r))
          (lam (same : (Eq Nat (finValue r i) (finValue r j)))
            (graphValueSelectionRespectsValues k n selection
              (finEmbed r k bound i) (finEmbed r k bound j)
              (eqTrans Nat
                (finValue k (finEmbed r k bound i))
                (finValue r i) (finValue k (finEmbed r k bound j))
                (finEmbedValue r k bound i)
                (eqTrans Nat (finValue r i) (finValue r j)
                  (finValue k (finEmbed r k bound j))
                  same
                  (eqSymm Nat (finValue k (finEmbed r k bound j))
                    (finValue r j) (finEmbedValue r k bound j))))))))))))))
)

; Case data for an index in Fin (k+1).
(def GraphAppendSplit
  (pi (k : Nat) (pi (i : (Fin (succ k))) (Type 0)))
  (lam (k : Nat) (lam (i : (Fin (succ k)))
    (Sum
      (Sigma (j : (Fin k))
        (Eq Nat (finValue k j) (finValue (succ k) i)))
      (Eq Nat (finValue (succ k) i) k))))
)

; Select an earlier vertex or the appended center from explicit split data.
(def graphAppendVertexFromSplit
  (pi (k : Nat) (pi (n : Nat)
    (pi (vertices : (FinFunction k (Fin n)))
      (pi (center : (Fin n)) (pi (i : (Fin (succ k)))
        (pi (split : (GraphAppendSplit k i)) (Fin n)))))))
  (lam (k : Nat) (lam (n : Nat) (lam (vertices : (FinFunction k (Fin n)))
    (lam (center : (Fin n)) (lam (i : (Fin (succ k)))
      (lam (split : (GraphAppendSplit k i))
        (sumRec
          (lam (_ : (GraphAppendSplit k i)) (Fin n))
          (lam (earlier :
            (Sigma (j : (Fin k))
              (Eq Nat (finValue k j) (finValue (succ k) i))))
            (app vertices (fst earlier)))
          (lam (last : (Eq Nat (finValue (succ k) i) k)) center)
          split)))))))
)

; Earlier cases preserve output-value equality from the original selection.
(def graphValueAppendEarlierEarlier
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n))
      (pi (center : (Fin n)) (pi (i : (Fin (succ k)))
        (pi (j : (Fin (succ k)))
          (pi (earlierI :
            (Sigma (a : (Fin k))
              (Eq Nat (finValue k a) (finValue (succ k) i))))
            (pi (earlierJ :
              (Sigma (b : (Fin k))
                (Eq Nat (finValue k b) (finValue (succ k) j))))
              (pi (same : (Eq Nat (finValue (succ k) i)
                                      (finValue (succ k) j)))
                (Eq Nat
                  (finValue n (app (graphValueSelectionFunction k n selection)
                    (fst earlierI)))
                  (finValue n (app (graphValueSelectionFunction k n selection)
                    (fst earlierJ)))))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (selection : (GraphValueSelection k n))
    (lam (center : (Fin n)) (lam (i : (Fin (succ k)))
      (lam (j : (Fin (succ k))) (lam (earlierI :
        (Sigma (a : (Fin k))
          (Eq Nat (finValue k a) (finValue (succ k) i))))
        (lam (earlierJ :
          (Sigma (b : (Fin k))
            (Eq Nat (finValue k b) (finValue (succ k) j))))
          (lam (same : (Eq Nat (finValue (succ k) i)
                                  (finValue (succ k) j)))
            (graphValueSelectionRespectsValues k n selection
              (fst earlierI) (fst earlierJ)
              (eqTrans Nat (finValue k (fst earlierI))
                (finValue (succ k) i) (finValue k (fst earlierJ))
                (snd earlierI)
                (eqTrans Nat (finValue (succ k) i)
                  (finValue (succ k) j) (finValue k (fst earlierJ))
                  same
                  (eqSymm Nat (finValue k (fst earlierJ))
                    (finValue (succ k) j) (snd earlierJ))))))))))))))
)

; A value below k cannot equal the final value k.
(def finEarlierLastValueImpossible
  (pi (k : Nat)
    (pi (i : (Fin (succ k)))
      (pi (j : (Fin (succ k)))
        (pi (earlier :
          (Sigma (a : (Fin k))
            (Eq Nat (finValue k a) (finValue (succ k) i))))
          (pi (last : (Eq Nat (finValue (succ k) j) k))
            (pi (same : (Eq Nat
              (finValue (succ k) i) (finValue (succ k) j)))
              Empty))))))
  (lam (k : Nat)
    (lam (i : (Fin (succ k)))
      (lam (j : (Fin (succ k)))
        (lam (earlier :
          (Sigma (a : (Fin k))
            (Eq Nat (finValue k a) (finValue (succ k) i))))
          (lam (last : (Eq Nat (finValue (succ k) j) k))
            (lam (same : (Eq Nat
              (finValue (succ k) i) (finValue (succ k) j)))
              (ltIrrefl k
                (transportData (lam (x : Nat) (Lt x k))
                  (finValue k (fst earlier)) k
                  (eqTrans Nat (finValue k (fst earlier))
                    (finValue (succ k) i) k
                    (snd earlier)
                    (eqTrans Nat (finValue (succ k) i)
                      (finValue (succ k) j) k same last))
                  (finBelow k (fst earlier))))))))))
)

; The final index cannot share a numeric value with an earlier index.
(def finLastEarlierValueImpossible
  (pi (k : Nat)
    (pi (i : (Fin (succ k)))
      (pi (j : (Fin (succ k)))
        (pi (last : (Eq Nat (finValue (succ k) i) k))
          (pi (earlier :
            (Sigma (b : (Fin k))
              (Eq Nat (finValue k b) (finValue (succ k) j))))
            (pi (same : (Eq Nat (finValue (succ k) i)
                                    (finValue (succ k) j)))
              Empty))))))
  (lam (k : Nat) (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
    (lam (last : (Eq Nat (finValue (succ k) i) k))
      (lam (earlier :
        (Sigma (b : (Fin k))
          (Eq Nat (finValue k b) (finValue (succ k) j))))
        (lam (same : (Eq Nat (finValue (succ k) i)
                                (finValue (succ k) j)))
          (finEarlierLastValueImpossible k j i earlier last
            (eqSymm Nat (finValue (succ k) i)
              (finValue (succ k) j) same))))))))
)

; Numeric label returned by a split-driven append operation.
(def graphAppendVertexLabel
  (pi (k : Nat) (pi (n : Nat)
    (pi (vertices : (FinFunction k (Fin n)))
      (pi (center : (Fin n)) (pi (i : (Fin (succ k)))
        (pi (split : (GraphAppendSplit k i)) Nat))))))
  (lam (k : Nat) (lam (n : Nat) (lam (vertices : (FinFunction k (Fin n)))
    (lam (center : (Fin n)) (lam (i : (Fin (succ k)))
      (lam (split : (GraphAppendSplit k i))
        (finValue n (graphAppendVertexFromSplit k n vertices center i split))))))))
)

; The appended labels respect equal numeric input labels in every split case.
(def graphValueAppendRespectsFromSplits
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n)) (pi (center : (Fin n))
      (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
        (pi (splitI : (GraphAppendSplit k i))
          (pi (splitJ : (GraphAppendSplit k j))
            (pi (same : (Eq Nat (finValue (succ k) i)
                                    (finValue (succ k) j)))
              (Eq Nat
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection)
                  center i splitI)
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection)
                  center j splitJ)))))))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
        (lam (splitI : (GraphAppendSplit k i))
          (lam (splitJ : (GraphAppendSplit k j))
            (lam (same : (Eq Nat (finValue (succ k) i)
                                    (finValue (succ k) j)))
              (app (sumRec
                (lam (si : (GraphAppendSplit k i))
                  (pi (sj : (GraphAppendSplit k j))
                    (Eq Nat
                      (graphAppendVertexLabel k n
                        (graphValueSelectionFunction k n selection)
                        center i si)
                      (graphAppendVertexLabel k n
                        (graphValueSelectionFunction k n selection)
                        center j sj))))
                (lam (earlierI :
                  (Sigma (a : (Fin k))
                    (Eq Nat (finValue k a) (finValue (succ k) i))))
                  (lam (sj : (GraphAppendSplit k j))
                    (sumRec
                      (lam (sjCase : (GraphAppendSplit k j))
                        (Eq Nat
                          (finValue n (app
                            (graphValueSelectionFunction k n selection)
                            (fst earlierI)))
                          (graphAppendVertexLabel k n
                            (graphValueSelectionFunction k n selection)
                            center j sjCase)))
                      (lam (earlierJ :
                        (Sigma (b : (Fin k))
                          (Eq Nat (finValue k b) (finValue (succ k) j))))
                        (graphValueAppendEarlierEarlier k n selection center
                          i j earlierI earlierJ same))
                      (lam (lastJ :
                        (Eq Nat (finValue (succ k) j) k))
                        (emptyRec
                          (Eq Nat
                            (finValue n (app
                              (graphValueSelectionFunction k n selection)
                              (fst earlierI)))
                            (finValue n center))
                          (finEarlierLastValueImpossible k i j
                            earlierI lastJ same)))
                      sj)))
                (lam (lastI :
                  (Eq Nat (finValue (succ k) i) k))
                  (lam (sj : (GraphAppendSplit k j))
                    (sumRec
                      (lam (sjCase : (GraphAppendSplit k j))
                        (Eq Nat (finValue n center)
                          (graphAppendVertexLabel k n
                            (graphValueSelectionFunction k n selection)
                            center j sjCase)))
                      (lam (earlierJ :
                        (Sigma (b : (Fin k))
                          (Eq Nat (finValue k b) (finValue (succ k) j))))
                        (emptyRec
                          (Eq Nat (finValue n center)
                            (finValue n (app
                              (graphValueSelectionFunction k n selection)
                              (fst earlierJ))))
                          (finLastEarlierValueImpossible k i j
                            lastI earlierJ same)))
                      (lam (lastJ :
                        (Eq Nat (finValue (succ k) j) k))
                        (refl Nat (finValue n center)))
                      sj)))
                splitI) splitJ))))))))))
)

; Append a center while preserving the value-respecting selection contract.
(def graphValueSelectionAppend
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n))
      (pi (center : (Fin n)) (GraphValueSelection (succ k) n)))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (pair (GraphValueSelection (succ k) n)
        (lam (i : (Fin (succ k)))
          (graphAppendVertexFromSplit k n
            (graphValueSelectionFunction k n selection) center i
            (finSuccSplit k i)))
        (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
          (lam (same : (Eq Nat (finValue (succ k) i)
                              (finValue (succ k) j)))
            (graphValueAppendRespectsFromSplits k n selection center i j
              (finSuccSplit k i) (finSuccSplit k j) same)))))))))
)


; The appended selection sends the final index to the chosen center.
(def graphValueSelectionAppendLastValue
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n))
      (pi (center : (Fin n))
        (Eq Nat
          (finValue n
            (graphValueSelectionFunction (succ k) n
              (graphValueSelectionAppend k n selection center)
              (finLast k)))
          (finValue n center))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (selection : (GraphValueSelection k n))
      (lam (center : (Fin n))
        (refl Nat (finValue n center))))))
)

; Restrict a value-respecting clique to an initial index segment.
(def graphValueCliqueRestrict
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (k : Nat) (pi (r : Nat) (pi (bound : (Le r k))
      (pi (clique : (GraphValueClique n G k))
        (GraphValueClique n G r)))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (k : Nat) (lam (r : Nat) (lam (bound : (Le r k))
      (lam (clique : (GraphValueClique n G k))
        (pair (GraphValueClique n G r)
          (graphValueSelectionRestrict k n r bound (fst clique))
          (pair
            (Sigma (injective :
              (FinInjective r n
                (graphValueSelectionFunction r n
                  (graphValueSelectionRestrict k n r bound (fst clique)))))
              (pi (i : (Fin r)) (pi (j : (Fin r))
                (pi (different : (Not (Eq Nat (finValue r i) (finValue r j))))
                  (G
                    (finValue n (graphValueSelectionFunction r n
                      (graphValueSelectionRestrict k n r bound (fst clique)) i))
                    (finValue n (graphValueSelectionFunction r n
                      (graphValueSelectionRestrict k n r bound (fst clique)) j)))))))
            (lam (i : (Fin r)) (lam (j : (Fin r))
              (lam (same : (Eq Nat
                (finValue n (graphValueSelectionFunction r n
                  (graphValueSelectionRestrict k n r bound (fst clique)) i))
                (finValue n (graphValueSelectionFunction r n
                  (graphValueSelectionRestrict k n r bound (fst clique)) j))))
                (finEmbedInjective r k bound i j
                  (app (app (fst (snd clique))
                    (finEmbed r k bound i))
                    (finEmbed r k bound j) same)))))
            (lam (i : (Fin r)) (lam (j : (Fin r))
              (lam (different : (Not (Eq Nat (finValue r i) (finValue r j))))
                (app (app (app (snd (snd clique))
                  (finEmbed r k bound i))
                  (finEmbed r k bound j))
                  (lam (same : (Eq Nat
                    (finValue k (finEmbed r k bound i))
                    (finValue k (finEmbed r k bound j))))
                    (different (finEmbedInjective r k bound i j same)))))))))))))))
)


; Restrict a value-respecting independent set to an initial index segment.
(def graphValueIndependentRestrict
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (k : Nat) (pi (r : Nat) (pi (bound : (Le r k))
      (pi (clique : (GraphValueIndependentSet n G k))
        (GraphValueIndependentSet n G r)))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (k : Nat) (lam (r : Nat) (lam (bound : (Le r k))
      (lam (clique : (GraphValueIndependentSet n G k))
        (pair (GraphValueIndependentSet n G r)
          (graphValueSelectionRestrict k n r bound (fst clique))
          (pair
            (Sigma (injective :
              (FinInjective r n
                (graphValueSelectionFunction r n
                  (graphValueSelectionRestrict k n r bound (fst clique)))))
              (pi (i : (Fin r)) (pi (j : (Fin r))
                (pi (different : (Not (Eq Nat (finValue r i) (finValue r j))))
                  (Not (G
                    (finValue n (graphValueSelectionFunction r n
                      (graphValueSelectionRestrict k n r bound (fst clique)) i))
                    (finValue n (graphValueSelectionFunction r n
                      (graphValueSelectionRestrict k n r bound (fst clique)) j))))))))
            (lam (i : (Fin r)) (lam (j : (Fin r))
              (lam (same : (Eq Nat
                (finValue n (graphValueSelectionFunction r n
                  (graphValueSelectionRestrict k n r bound (fst clique)) i))
                (finValue n (graphValueSelectionFunction r n
                  (graphValueSelectionRestrict k n r bound (fst clique)) j))))
                (finEmbedInjective r k bound i j
                  (app (app (fst (snd clique))
                    (finEmbed r k bound i))
                    (finEmbed r k bound j) same)))))
            (lam (i : (Fin r)) (lam (j : (Fin r))
              (lam (different : (Not (Eq Nat (finValue r i) (finValue r j))))
                (app (app (app (snd (snd clique))
                  (finEmbed r k bound i))
                  (finEmbed r k bound j))
                  (lam (same : (Eq Nat
                    (finValue k (finEmbed r k bound i))
                    (finValue k (finEmbed r k bound j))))
                    (different (finEmbedInjective r k bound i j same)))))))))))))))
)

; Restrict a neighborhood clique while retaining every vertex's membership.
(def graphNeighborhoodCliqueRestrict
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (center : (Fin n))
    (pi (k : Nat) (pi (r : Nat) (pi (bound : (Le r k))
      (pi (clique : (GraphNeighborhoodClique n G center k))
        (GraphNeighborhoodClique n G center r))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (center : (Fin n))
    (lam (k : Nat) (lam (r : Nat) (lam (bound : (Le r k))
      (lam (clique : (GraphNeighborhoodClique n G center k))
        (pair (GraphNeighborhoodClique n G center r)
          (graphValueCliqueRestrict n
            (GraphNeighborhoodAdjacency n G center) k r bound (fst clique))
          (lam (i : (Fin r))
            (app (snd clique) (finEmbed r k bound i))))))))))
))

; Restrict a non-neighborhood independent set and preserve its membership data.
(def graphNonNeighborhoodIndependentRestrict
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (center : (Fin n))
    (pi (k : Nat) (pi (r : Nat) (pi (bound : (Le r k))
      (pi (independent : (GraphNonNeighborhoodIndependent n G center k))
        (GraphNonNeighborhoodIndependent n G center r))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (center : (Fin n))
    (lam (k : Nat) (lam (r : Nat) (lam (bound : (Le r k))
      (lam (independent : (GraphNonNeighborhoodIndependent n G center k))
        (pair (GraphNonNeighborhoodIndependent n G center r)
          (graphValueIndependentRestrict n G k r bound (fst independent))
          (lam (i : (Fin r))
            (app (snd independent) (finEmbed r k bound i))))))))))
))


; A selected neighbor in a simple graph cannot be the center.
(def graphNeighborhoodCliqueAvoidsCenter
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (center : (Fin n))
      (pi (k : Nat) (pi (clique : (GraphNeighborhoodClique n G center k))
        (pi (i : (Fin k))
          (Not (Eq Nat (finValue n center)
            (finValue n (graphValueSelectionFunction k n (fst (fst clique)) i)))))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (center : (Fin n))
      (lam (k : Nat) (lam (clique : (GraphNeighborhoodClique n G center k))
        (lam (i : (Fin k))
          (graphNeighborhoodAvoidsCenter n G simple center
            (graphValueSelectionFunction k n (fst (fst clique)) i)
            (app (snd clique) i))))))))
))

; A selected non-neighbor is explicitly different from the center.
(def graphNonNeighborhoodIndependentAvoidsCenter
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n))
      (pi (k : Nat)
        (pi (independent : (GraphNonNeighborhoodIndependent n G center k))
          (pi (i : (Fin k))
            (Not (Eq Nat (finValue n center)
              (finValue n (graphValueSelectionFunction k n
                (fst (fst independent)) i))))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (center : (Fin n))
    (lam (k : Nat)
      (lam (independent : (GraphNonNeighborhoodIndependent n G center k))
        (lam (i : (Fin k))
          (snd (app (snd independent) i)))))))
))


; Every neighborhood-clique edge is also an edge of the original graph.
(def graphNeighborhoodCliqueOriginalEdges
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (center : (Fin n))
    (pi (k : Nat) (pi (clique : (GraphNeighborhoodClique n G center k))
      (pi (i : (Fin k)) (pi (j : (Fin k))
        (pi (different : (Not (Eq Nat (finValue k i) (finValue k j))))
          (G
            (finValue n (graphValueSelectionFunction k n (fst (fst clique)) i))
            (finValue n (graphValueSelectionFunction k n (fst (fst clique)) j)))))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (center : (Fin n))
    (lam (k : Nat) (lam (clique : (GraphNeighborhoodClique n G center k))
      (lam (i : (Fin k)) (lam (j : (Fin k))
        (lam (different : (Not (Eq Nat (finValue k i) (finValue k j))))
          (fst (app (app (snd (snd (fst clique))) i) j different)))))))))
))

; Each chosen neighborhood vertex is joined to its center in the original graph.
(def graphNeighborhoodCliqueCenterEdge
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n)) (pi (k : Nat)
      (pi (clique : (GraphNeighborhoodClique n G center k))
        (pi (i : (Fin k))
          (G (finValue n center)
            (finValue n (graphValueSelectionFunction k n (fst (fst clique)) i)))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (center : (Fin n))
    (lam (k : Nat) (lam (clique : (GraphNeighborhoodClique n G center k))
      (lam (i : (Fin k)) (app (snd clique) i))))))
))

; Symmetry reverses the center edge when the appended index is first.
(def graphNeighborhoodCliqueSelectedCenterEdge
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G))
      (pi (center : (Fin n)) (pi (k : Nat)
        (pi (clique : (GraphNeighborhoodClique n G center k))
          (pi (i : (Fin k))
            (G (finValue n
                (graphValueSelectionFunction k n (fst (fst clique)) i))
              (finValue n center)))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (simple : (GraphSimple n G))
    (lam (center : (Fin n)) (lam (k : Nat)
      (lam (clique : (GraphNeighborhoodClique n G center k)) (lam (i : (Fin k))
        ((snd simple) center
          (graphValueSelectionFunction k n (fst (fst clique)) i)
          (graphNeighborhoodCliqueCenterEdge n G center k clique i)))))))
)))

; A non-neighborhood witness has no edge from the center to a selected vertex.
(def graphNonNeighborhoodIndependentNoCenterEdge
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (center : (Fin n))
    (pi (k : Nat)
      (pi (independent : (GraphNonNeighborhoodIndependent n G center k))
        (pi (i : (Fin k))
          (Not (G (finValue n center)
            (finValue n (graphValueSelectionFunction k n
              (fst (fst independent)) i))))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (center : (Fin n))
    (lam (k : Nat)
      (lam (independent : (GraphNonNeighborhoodIndependent n G center k))
        (lam (i : (Fin k)) (fst (app (snd independent) i)))))))
))

; Graph symmetry also rules out an edge from a selected vertex back to center.
(def graphNonNeighborhoodIndependentNoSelectedCenterEdge
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (center : (Fin n))
      (pi (k : Nat)
        (pi (independent : (GraphNonNeighborhoodIndependent n G center k))
          (pi (i : (Fin k))
            (Not (G
              (finValue n (graphValueSelectionFunction k n
                (fst (fst independent)) i))
              (finValue n center))))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (center : (Fin n))
      (lam (k : Nat)
        (lam (independent : (GraphNonNeighborhoodIndependent n G center k))
          (lam (i : (Fin k))
            (lam (edge : (G
              (finValue n (graphValueSelectionFunction k n
                (fst (fst independent)) i))
              (finValue n center)))
              (graphNonNeighborhoodIndependentNoCenterEdge n G center k
                independent i
                ((snd simple)
                  (graphValueSelectionFunction k n (fst (fst independent)) i)
                  center edge)))))))))))

; In the old/old append case, injectivity of the old selection gives input equality.
(def graphValueAppendInjectiveEarlierEarlier
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n))
      (pi (injective : (FinInjective k n
        (graphValueSelectionFunction k n selection)))
        (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
          (pi (earlierI : (Sigma (a : (Fin k))
            (Eq Nat (finValue k a) (finValue (succ k) i))))
            (pi (earlierJ : (Sigma (b : (Fin k))
              (Eq Nat (finValue k b) (finValue (succ k) j))))
              (pi (same : (Eq Nat
                (finValue n (graphValueSelectionFunction k n selection
                  (fst earlierI)))
                (finValue n (graphValueSelectionFunction k n selection
                  (fst earlierJ)))))
                (Eq Nat (finValue (succ k) i) (finValue (succ k) j)))))))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (selection : (GraphValueSelection k n))
      (lam (injective : (FinInjective k n
        (graphValueSelectionFunction k n selection)))
        (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
          (lam (earlierI : (Sigma (a : (Fin k))
            (Eq Nat (finValue k a) (finValue (succ k) i))))
            (lam (earlierJ : (Sigma (b : (Fin k))
              (Eq Nat (finValue k b) (finValue (succ k) j))))
              (lam (same : (Eq Nat
                (finValue n (graphValueSelectionFunction k n selection
                  (fst earlierI)))
                (finValue n (graphValueSelectionFunction k n selection
                  (fst earlierJ)))))
                (eqTrans Nat (finValue (succ k) i)
                  (finValue k (fst earlierJ))
                  (finValue (succ k) j)
                  (eqTrans Nat (finValue (succ k) i)
                    (finValue k (fst earlierI))
                    (finValue k (fst earlierJ))
                    (eqSymm Nat (finValue k (fst earlierI))
                      (finValue (succ k) i) (snd earlierI))
                    (app (app injective (fst earlierI) (fst earlierJ)) same))
                  (snd earlierJ))))))))))
))

; An old selected vertex cannot share its output label with the new center.
(def graphValueAppendInjectiveEarlierLastImpossible
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n))
      (pi (center : (Fin n))
        (pi (avoidsCenter : (pi (a : (Fin k))
          (Not (Eq Nat
            (finValue n (graphValueSelectionFunction k n selection a))
            (finValue n center)))))
          (pi (a : (Fin k))
            (Not (Eq Nat
              (finValue n (graphValueSelectionFunction k n selection a))
              (finValue n center)))))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (avoidsCenter : (pi (a : (Fin k))
        (Not (Eq Nat
          (finValue n (graphValueSelectionFunction k n selection a))
          (finValue n center)))))
        (lam (a : (Fin k)) (avoidsCenter a)))))))
)

; Equality in the reverse mixed case is refuted by symmetry of equality.
(def graphValueAppendInjectiveLastEarlierImpossible
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n))
      (pi (center : (Fin n))
        (pi (avoidsCenter : (pi (a : (Fin k))
          (Not (Eq Nat
            (finValue n (graphValueSelectionFunction k n selection a))
            (finValue n center)))))
          (pi (a : (Fin k))
            (Not (Eq Nat
              (finValue n center)
              (finValue n (graphValueSelectionFunction k n selection a))))))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (avoidsCenter : (pi (a : (Fin k))
        (Not (Eq Nat
          (finValue n (graphValueSelectionFunction k n selection a))
          (finValue n center)))))
        (lam (a : (Fin k)) (lam (same : (Eq Nat
          (finValue n center)
          (finValue n (graphValueSelectionFunction k n selection a))))
          (avoidsCenter a
            (eqSymm Nat
              (finValue n center)
              (finValue n (graphValueSelectionFunction k n selection a)) same))))))))))

; If both indices are final, their input labels are equal to k.
(def graphValueAppendInjectiveLastLast
  (pi (k : Nat) (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
    (pi (lastI : (Eq Nat (finValue (succ k) i) k))
      (pi (lastJ : (Eq Nat (finValue (succ k) j) k))
        (Eq Nat (finValue (succ k) i) (finValue (succ k) j)))))))
  (lam (k : Nat) (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
    (lam (lastI : (Eq Nat (finValue (succ k) i) k))
      (lam (lastJ : (Eq Nat (finValue (succ k) j) k))
        (eqTrans Nat (finValue (succ k) i) k (finValue (succ k) j)
          lastI (eqSymm Nat (finValue (succ k) j) k lastJ))))))
))

; Appending a center outside the old image preserves selection injectivity.
(def graphValueSelectionAppendInjective
  (pi (k : Nat) (pi (n : Nat)
    (pi (selection : (GraphValueSelection k n))
      (pi (center : (Fin n))
        (pi (injective : (FinInjective k n
          (graphValueSelectionFunction k n selection)))
          (pi (avoidsCenter : (pi (a : (Fin k))
            (Not (Eq Nat
              (finValue n (graphValueSelectionFunction k n selection a))
              (finValue n center)))))
            (FinInjective (succ k) n
              (graphValueSelectionFunction (succ k) n
                (graphValueSelectionAppend k n selection center)))))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (injective : (FinInjective k n
        (graphValueSelectionFunction k n selection)))
        (lam (avoidsCenter : (pi (a : (Fin k))
          (Not (Eq Nat
            (finValue n (graphValueSelectionFunction k n selection a))
            (finValue n center)))))
          (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
            (lam (same : (Eq Nat
              (finValue n (graphValueSelectionFunction (succ k) n
                (graphValueSelectionAppend k n selection center) i))
              (finValue n (graphValueSelectionFunction (succ k) n
                (graphValueSelectionAppend k n selection center) j))))
              (app
                (app
                  (sumRec
                    (lam (splitI : (GraphAppendSplit k i))
                      (pi (splitJ : (GraphAppendSplit k j))
                        (pi (sameCase : (Eq Nat
                          (finValue n (graphAppendVertexFromSplit k n
                            (graphValueSelectionFunction k n selection) center i splitI))
                          (finValue n (graphAppendVertexFromSplit k n
                            (graphValueSelectionFunction k n selection) center j splitJ))))
                          (Eq Nat (finValue (succ k) i) (finValue (succ k) j)))))
                    (lam (earlierI : (Sigma (a : (Fin k))
                      (Eq Nat (finValue k a) (finValue (succ k) i))))
                      (lam (splitJ : (GraphAppendSplit k j))
                        (lam (outputEq : (Eq Nat
                          (finValue n (graphAppendVertexFromSplit k n
                            (graphValueSelectionFunction k n selection) center i
                            (inl (GraphAppendSplit k i) earlierI)))
                          (finValue n (graphAppendVertexFromSplit k n
                            (graphValueSelectionFunction k n selection) center j splitJ))))
                          (app
                            (sumRec
                            (lam (splitJCase : (GraphAppendSplit k j))
                              (pi (sameCase : (Eq Nat
                                (finValue n (graphValueSelectionFunction k n selection
                                  (fst earlierI)))
                                (finValue n (graphAppendVertexFromSplit k n
                                  (graphValueSelectionFunction k n selection) center j splitJCase))))
                                (Eq Nat (finValue (succ k) i) (finValue (succ k) j))))
                            (lam (earlierJ : (Sigma (b : (Fin k))
                              (Eq Nat (finValue k b) (finValue (succ k) j))))
                              (lam (sameCase : (Eq Nat
                                (finValue n (graphValueSelectionFunction k n selection
                                  (fst earlierI)))
                                (finValue n (graphValueSelectionFunction k n selection
                                  (fst earlierJ)))))
                                (graphValueAppendInjectiveEarlierEarlier k n selection
                                  injective i j earlierI earlierJ sameCase)))
                            (lam (lastJ : (Eq Nat (finValue (succ k) j) k))
                              (lam (sameCase : (Eq Nat
                                (finValue n (graphValueSelectionFunction k n selection
                                  (fst earlierI)))
                                (finValue n center)))
                                (emptyRec
                                  (Eq Nat (finValue (succ k) i) (finValue (succ k) j))
                                  (graphValueAppendInjectiveEarlierLastImpossible k n
                                    selection center avoidsCenter (fst earlierI) sameCase))))
                            splitJ)
                          outputEq))))
                    (lam (lastI : (Eq Nat (finValue (succ k) i) k))
                      (lam (splitJ : (GraphAppendSplit k j))
                        (lam (outputEq : (Eq Nat
                          (finValue n (graphAppendVertexFromSplit k n
                            (graphValueSelectionFunction k n selection) center i
                            (inr (GraphAppendSplit k i) lastI)))
                          (finValue n (graphAppendVertexFromSplit k n
                            (graphValueSelectionFunction k n selection) center j splitJ))))
                          (app
                            (sumRec
                            (lam (splitJCase : (GraphAppendSplit k j))
                              (pi (sameCase : (Eq Nat
                                (finValue n center)
                                (finValue n (graphAppendVertexFromSplit k n
                                  (graphValueSelectionFunction k n selection) center j splitJCase))))
                                (Eq Nat (finValue (succ k) i) (finValue (succ k) j))))
                            (lam (earlierJ : (Sigma (b : (Fin k))
                              (Eq Nat (finValue k b) (finValue (succ k) j))))
                              (lam (sameCase : (Eq Nat
                                (finValue n center)
                                (finValue n (graphValueSelectionFunction k n selection
                                  (fst earlierJ)))))
                                (emptyRec
                                  (Eq Nat (finValue (succ k) i) (finValue (succ k) j))
                                  (graphValueAppendInjectiveLastEarlierImpossible k n
                                    selection center avoidsCenter (fst earlierJ) sameCase))))
                            (lam (lastJ : (Eq Nat (finValue (succ k) j) k))
                              (lam (sameCase : (Eq Nat (finValue n center)
                                                             (finValue n center)))
                                (graphValueAppendInjectiveLastLast k i j lastI lastJ)))
                            splitJ)
                          outputEq))))
                    (finSuccSplit k i))
                  (finSuccSplit k j))
                same))))))))))
)


; Distinct appended indices cannot both be the final index.
(def graphValueAppendLastLastImpossible
  (pi (k : Nat) (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
    (pi (lastI : (Eq Nat (finValue (succ k) i) k))
      (pi (lastJ : (Eq Nat (finValue (succ k) j) k))
        (pi (different : (Not (Eq Nat
          (finValue (succ k) i) (finValue (succ k) j)))) Empty))))))
  (lam (k : Nat) (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
    (lam (lastI : (Eq Nat (finValue (succ k) i) k))
      (lam (lastJ : (Eq Nat (finValue (succ k) j) k))
        (lam (different : (Not (Eq Nat
          (finValue (succ k) i) (finValue (succ k) j))))
          (different
            (eqTrans Nat (finValue (succ k) i) k (finValue (succ k) j)
              lastI (eqSymm Nat (finValue (succ k) j) k lastJ)))))))))
)

; The append map selects the old vertex in an earlier split case.
(def graphAppendVertexEarlierEquation
  (pi (k : Nat) (pi (n : Nat)
    (pi (vertices : (FinFunction k (Fin n))) (pi (center : (Fin n))
      (pi (i : (Fin (succ k)))
        (pi (earlier : (Sigma (j : (Fin k))
          (Eq Nat (finValue k j) (finValue (succ k) i))))
          (Eq (Fin n)
            (graphAppendVertexFromSplit k n vertices center i
              (inl (GraphAppendSplit k i) earlier))
            (app vertices (fst earlier)))))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (vertices : (FinFunction k (Fin n))) (lam (center : (Fin n))
      (lam (i : (Fin (succ k)))
        (lam (earlier : (Sigma (j : (Fin k))
          (Eq Nat (finValue k j) (finValue (succ k) i))))
          (refl (Fin n) (app vertices (fst earlier)))))))))
)

; The append map selects the center in the final split case.
(def graphAppendVertexLastEquation
  (pi (k : Nat) (pi (n : Nat)
    (pi (vertices : (FinFunction k (Fin n))) (pi (center : (Fin n))
      (pi (i : (Fin (succ k)))
        (pi (last : (Eq Nat (finValue (succ k) i) k))
          (Eq (Fin n)
            (graphAppendVertexFromSplit k n vertices center i
              (inr (GraphAppendSplit k i) last))
            center)))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (vertices : (FinFunction k (Fin n))) (lam (center : (Fin n))
      (lam (i : (Fin (succ k)))
        (lam (last : (Eq Nat (finValue (succ k) i) k))
          (refl (Fin n) center)))))))
)

; The earlier case equation also gives equality of numeric vertex labels.
(def graphAppendVertexEarlierLabelEquation
  (pi (k : Nat) (pi (n : Nat)
    (pi (vertices : (FinFunction k (Fin n))) (pi (center : (Fin n))
      (pi (i : (Fin (succ k)))
        (pi (earlier : (Sigma (j : (Fin k))
          (Eq Nat (finValue k j) (finValue (succ k) i))))
          (Eq Nat
            (finValue n (graphAppendVertexFromSplit k n vertices center i
              (inl (GraphAppendSplit k i) earlier)))
            (finValue n (app vertices (fst earlier))))))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (vertices : (FinFunction k (Fin n))) (lam (center : (Fin n))
      (lam (i : (Fin (succ k)))
        (lam (earlier : (Sigma (j : (Fin k))
          (Eq Nat (finValue k j) (finValue (succ k) i))))
          (congr (Fin n) Nat (lam (v : (Fin n)) (finValue n v))
            (graphAppendVertexFromSplit k n vertices center i
              (inl (GraphAppendSplit k i) earlier))
            (app vertices (fst earlier))
            (graphAppendVertexEarlierEquation k n vertices center i earlier))))))))
)

; The final case equation also gives equality of numeric vertex labels.
(def graphAppendVertexLastLabelEquation
  (pi (k : Nat) (pi (n : Nat)
    (pi (vertices : (FinFunction k (Fin n))) (pi (center : (Fin n))
      (pi (i : (Fin (succ k)))
        (pi (last : (Eq Nat (finValue (succ k) i) k))
          (Eq Nat
            (finValue n (graphAppendVertexFromSplit k n vertices center i
              (inr (GraphAppendSplit k i) last)))
            (finValue n center))))))))
  (lam (k : Nat) (lam (n : Nat)
    (lam (vertices : (FinFunction k (Fin n))) (lam (center : (Fin n))
      (lam (i : (Fin (succ k)))
        (lam (last : (Eq Nat (finValue (succ k) i) k))
          (congr (Fin n) Nat (lam (v : (Fin n)) (finValue n v))
            (graphAppendVertexFromSplit k n vertices center i
              (inr (GraphAppendSplit k i) last))
            center
            (graphAppendVertexLastEquation k n vertices center i last))))))))
)

; Appending a center preserves a predicate on old vertices and the center.
(def graphValueSelectionAppendPredicate
  (pi (k : Nat) (pi (n : Nat) (pi (P : NatPredicate)
    (pi (selection : (GraphValueSelection k n))
      (pi (center : (Fin n))
        (pi (old : (pi (i : (Fin k))
          (P (finValue n (graphValueSelectionFunction k n selection i)))))
          (pi (atCenter : (P (finValue n center)))
            (pi (i : (Fin (succ k)))
              (P (finValue n
                (graphValueSelectionFunction (succ k) n
                  (graphValueSelectionAppend k n selection center) i)))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (P : NatPredicate)
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (old : (pi (i : (Fin k))
        (P (finValue n (graphValueSelectionFunction k n selection i)))))
        (lam (atCenter : (P (finValue n center)))
          (lam (i : (Fin (succ k)))
          (sumRec
            (lam (split : (GraphAppendSplit k i))
              (P (finValue n
                (graphAppendVertexFromSplit k n
                  (graphValueSelectionFunction k n selection) center i split))))
            (lam (earlier : (Sigma (j : (Fin k))
              (Eq Nat (finValue k j) (finValue (succ k) i))))
              (transport (lam (x : Nat) (P x))
                (finValue n (graphValueSelectionFunction k n selection (fst earlier)))
                (finValue n
                  (graphAppendVertexFromSplit k n
                    (graphValueSelectionFunction k n selection) center i
                    (inl (GraphAppendSplit k i) earlier)))
                (eqSymm Nat
                  (finValue n
                    (graphAppendVertexFromSplit k n
                      (graphValueSelectionFunction k n selection) center i
                      (inl (GraphAppendSplit k i) earlier)))
                  (finValue n (graphValueSelectionFunction k n selection (fst earlier)))
                  (graphAppendVertexEarlierLabelEquation k n
                    (graphValueSelectionFunction k n selection) center i earlier))
                (old (fst earlier))))
            (lam (last : (Eq Nat (finValue (succ k) i) k))
              (transport (lam (x : Nat) (P x))
                (finValue n center)
                (finValue n
                  (graphAppendVertexFromSplit k n
                    (graphValueSelectionFunction k n selection) center i
                    (inr (GraphAppendSplit k i) last)))
                (eqSymm Nat
                  (finValue n
                    (graphAppendVertexFromSplit k n
                      (graphValueSelectionFunction k n selection) center i
                      (inr (GraphAppendSplit k i) last)))
                  (finValue n center)
                  (graphAppendVertexLastLabelEquation k n
                    (graphValueSelectionFunction k n selection) center i last))
                atCenter))
            (finSuccSplit k i)))))))))
))


; Append the new final label to a predicate selection and package both laws.
(def graphValuePredicateSelectionAppendLast
  (pi (m : Nat) (pi (k : Nat) (pi (P : NatPredicate)
    (pi (chosen : (GraphValuePredicateSelection m k P))
      (pi (atLast : (P k))
        (GraphValuePredicateSelection (succ m) (succ k) P))))))
  (lam (m : Nat) (lam (k : Nat) (lam (P : NatPredicate)
    (lam (chosen : (GraphValuePredicateSelection m k P))
      (lam (atLast : (P k))
        (let (lifted : (GraphValuePredicateSelection m (succ k) P) :=
          (graphValuePredicateSelectionWeaken m k P chosen))
          (let (appended : (GraphValueSelection (succ m) (succ k)) :=
            (graphValueSelectionAppend m (succ k) (fst lifted) (finLast k)))
            (pair (GraphValuePredicateSelection (succ m) (succ k) P)
              appended
              (pair
                (Sigma (injective : (FinInjective (succ m) (succ k)
                  (graphValueSelectionFunction (succ m) (succ k) appended)))
                  (pi (i : (Fin (succ m)))
                    (P (finValue (succ k)
                      (graphValueSelectionFunction (succ m) (succ k) appended i)))))
                (graphValueSelectionAppendInjective m (succ k) (fst lifted)
                  (finLast k) (fst (snd lifted))
                  (lam (i : (Fin m))
                    (lam (same : (Eq Nat
                      (finValue (succ k)
                        (graphValueSelectionFunction m (succ k) (fst lifted) i))
                      (finValue (succ k) (finLast k))))
                      (app
                        (finWeakenNotLast k
                          (graphValueSelectionFunction m k (fst chosen) i))
                        (eqTrans Nat
                          (finValue (succ k)
                            (graphValueSelectionFunction m (succ k) (fst lifted) i))
                          (finValue (succ k) (finLast k))
                          k same (finLastValue k))))))
                  (graphValueSelectionAppendPredicate m (succ k) P (fst lifted)
                    (finLast k) (snd (snd lifted))
                    (transport (lam (x : Nat) (P x)) k
                      (finValue (succ k) (finLast k))
                      (eqSymm Nat
                        (finValue (succ k) (finLast k)) k
                        (finLastValue k))
                      atLast))))))))))))

; Equality of the first endpoint transports an edge along any graph relation.
(def graphAdjacencyTransportLeft
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
      (pi (same : (Eq Nat a b))
        (pi (edge : (G a c)) (G b c))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (a : Nat) (lam (b : Nat) (lam (c : Nat)
      (lam (same : (Eq Nat a b)) (lam (edge : (G a c))
        (eqRec Prop (G a c) (lam (P : Prop) (lam (q : (Eq Prop (G a c) P)) P)) edge (G b c)
          (congr Nat Prop (lam (x : Nat) (G x c)) a b same)))))))))
)

; Enumerate exactly the labels satisfying a decidable predicate below n.
(def graphValuePredicateSelectionPrefix
  (pi (P : NatPredicate) (pi (decision : (NatPredicateDecision P))
    (pi (n : Nat)
      (GraphValuePredicateSelection
        (natPredicatePrefixCount P decision n) n P))))
  (lam (P : NatPredicate) (lam (decision : (NatPredicateDecision P))
    (lam (n : Nat)
      (natRec
        (lam (m : Nat)
          (GraphValuePredicateSelection
            (natPredicatePrefixCount P decision m) m P))
        (graphValuePredicateSelectionZero P)
        (lam (k : Nat)
          (lam (previous : (GraphValuePredicateSelection
            (natPredicatePrefixCount P decision k) k P))
            (sumRec
              (lam (choice : (Sum (P k) (Not (P k))))
                (GraphValuePredicateSelection
                  (natPredicatePrefixCountStep P decision k
                    (natPredicatePrefixCount P decision k) choice)
                  (succ k) P))
              (lam (yes : (P k))
                (graphValuePredicateSelectionAppendLast
                  (natPredicatePrefixCount P decision k) k P previous yes))
              (lam (no : (Not (P k)))
                (graphValuePredicateSelectionWeaken
                  (natPredicatePrefixCount P decision k) k P previous))
              (decision k))))
        n))))
)

; Equality of the second endpoint also transports an edge.
(def graphAdjacencyTransportRight
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (a : Nat) (pi (b : Nat) (pi (c : Nat)
      (pi (same : (Eq Nat a b))
        (pi (edge : (G c a)) (G c b))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (a : Nat) (lam (b : Nat) (lam (c : Nat)
      (lam (same : (Eq Nat a b)) (lam (edge : (G c a))
        (eqRec Prop (G c a) (lam (P : Prop) (lam (q : (Eq Prop (G c a) P)) P)) edge (G c b)
          (congr Nat Prop (lam (x : Nat) (G c x)) a b same)))))))))
)

; The earlier/final adjacency case transports a selected edge to the appended map.
(def graphValueAppendEarlierLastEdge
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection k n)) (pi (center : (Fin n))
      (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
        (pi (earlierI : (Sigma (a : (Fin k))
          (Eq Nat (finValue k a) (finValue (succ k) i))))
          (pi (lastJ : (Eq Nat (finValue (succ k) j) k))
            (pi (oldToCenter : (pi (a : (Fin k))
              (G
                (finValue n (graphValueSelectionFunction k n selection a))
                (finValue n center))))
              (G
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection) center i
                  (inl (GraphAppendSplit k i) earlierI))
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection) center j
                  (inr (GraphAppendSplit k j) lastJ)))))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
        (lam (earlierI : (Sigma (a : (Fin k))
          (Eq Nat (finValue k a) (finValue (succ k) i))))
          (lam (lastJ : (Eq Nat (finValue (succ k) j) k))
            (lam (oldToCenter : (pi (a : (Fin k))
              (G
                (finValue n (graphValueSelectionFunction k n selection a))
                (finValue n center))))
              (graphAdjacencyTransportRight n G
                (finValue n center)
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection) center j
                  (inr (GraphAppendSplit k j) lastJ))
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection) center i
                  (inl (GraphAppendSplit k i) earlierI))
                (eqSymm Nat
                  (graphAppendVertexLabel k n
                    (graphValueSelectionFunction k n selection) center j
                    (inr (GraphAppendSplit k j) lastJ))
                  (finValue n center)
                  (graphAppendVertexLastLabelEquation k n
                    (graphValueSelectionFunction k n selection) center j lastJ))
                (graphAdjacencyTransportLeft n G
                  (finValue n
                    (graphValueSelectionFunction k n selection (fst earlierI)))
                  (graphAppendVertexLabel k n
                    (graphValueSelectionFunction k n selection) center i
                    (inl (GraphAppendSplit k i) earlierI))
                  (finValue n center)
                  (eqSymm Nat
                    (graphAppendVertexLabel k n
                      (graphValueSelectionFunction k n selection) center i
                      (inl (GraphAppendSplit k i) earlierI))
                    (finValue n
                      (graphValueSelectionFunction k n selection (fst earlierI)))
                    (graphAppendVertexEarlierLabelEquation k n
                      (graphValueSelectionFunction k n selection) center i earlierI))
                  (oldToCenter (fst earlierI))))))))))))
)
))

; The final/earlier adjacency case uses the center-to-selected edge.
(def graphValueAppendLastEarlierEdge
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection k n)) (pi (center : (Fin n))
      (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
        (pi (lastI : (Eq Nat (finValue (succ k) i) k))
          (pi (earlierJ : (Sigma (b : (Fin k))
            (Eq Nat (finValue k b) (finValue (succ k) j))))
            (pi (centerToOld : (pi (b : (Fin k))
              (G (finValue n center)
                (finValue n (graphValueSelectionFunction k n selection b)))))
              (G
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection) center i
                  (inr (GraphAppendSplit k i) lastI))
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection) center j
                  (inl (GraphAppendSplit k j) earlierJ)))))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
        (lam (lastI : (Eq Nat (finValue (succ k) i) k))
          (lam (earlierJ : (Sigma (b : (Fin k))
            (Eq Nat (finValue k b) (finValue (succ k) j))))
            (lam (centerToOld : (pi (b : (Fin k))
              (G (finValue n center)
                (finValue n (graphValueSelectionFunction k n selection b)))))
              (graphAdjacencyTransportRight n G
                (finValue n
                  (graphValueSelectionFunction k n selection (fst earlierJ)))
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection) center j
                  (inl (GraphAppendSplit k j) earlierJ))
                (graphAppendVertexLabel k n
                  (graphValueSelectionFunction k n selection) center i
                  (inr (GraphAppendSplit k i) lastI))
                (eqSymm Nat
                  (graphAppendVertexLabel k n
                    (graphValueSelectionFunction k n selection) center j
                    (inl (GraphAppendSplit k j) earlierJ))
                  (finValue n
                    (graphValueSelectionFunction k n selection (fst earlierJ)))
                  (graphAppendVertexEarlierLabelEquation k n
                    (graphValueSelectionFunction k n selection) center j earlierJ))
                (graphAdjacencyTransportLeft n G
                  (finValue n center)
                  (graphAppendVertexLabel k n
                    (graphValueSelectionFunction k n selection) center i
                    (inr (GraphAppendSplit k i) lastI))
                  (finValue n
                    (graphValueSelectionFunction k n selection (fst earlierJ)))
                  (eqSymm Nat
                    (graphAppendVertexLabel k n
                      (graphValueSelectionFunction k n selection) center i
                      (inr (GraphAppendSplit k i) lastI))
                    (finValue n center)
                    (graphAppendVertexLastLabelEquation k n
                      (graphValueSelectionFunction k n selection) center i lastI))
                  (centerToOld (fst earlierJ))))))))))))))
)

; Distinct appended inputs remain distinct when both split to earlier indices.
(def graphAppendEarlierIndicesDistinct
  (pi (k : Nat) (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
    (pi (earlierI : (Sigma (a : (Fin k))
      (Eq Nat (finValue k a) (finValue (succ k) i))))
      (pi (earlierJ : (Sigma (b : (Fin k))
        (Eq Nat (finValue k b) (finValue (succ k) j))))
        (pi (different : (Not (Eq Nat
          (finValue (succ k) i) (finValue (succ k) j))))
          (Not (Eq Nat (finValue k (fst earlierI))
                       (finValue k (fst earlierJ))))))))))
  (lam (k : Nat) (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
    (lam (earlierI : (Sigma (a : (Fin k))
      (Eq Nat (finValue k a) (finValue (succ k) i))))
      (lam (earlierJ : (Sigma (b : (Fin k))
        (Eq Nat (finValue k b) (finValue (succ k) j))))
        (lam (different : (Not (Eq Nat
          (finValue (succ k) i) (finValue (succ k) j))))
          (lam (same : (Eq Nat (finValue k (fst earlierI))
                               (finValue k (fst earlierJ))))
            (different
              (eqTrans Nat (finValue (succ k) i) (finValue k (fst earlierI))
                (finValue (succ k) j)
                (eqSymm Nat (finValue k (fst earlierI))
                  (finValue (succ k) i) (snd earlierI))
                (eqTrans Nat (finValue k (fst earlierI))
                  (finValue k (fst earlierJ)) (finValue (succ k) j)
                  same (snd earlierJ)))))))))))
)

; The earlier/earlier adjacency case preserves the old clique edge.
(def graphValueAppendEarlierEarlierEdge
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection k n)) (pi (center : (Fin n))
      (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
        (pi (earlierI : (Sigma (a : (Fin k))
          (Eq Nat (finValue k a) (finValue (succ k) i))))
          (pi (earlierJ : (Sigma (b : (Fin k))
            (Eq Nat (finValue k b) (finValue (succ k) j))))
            (pi (different : (Not (Eq Nat
              (finValue (succ k) i) (finValue (succ k) j))))
              (pi (cliqueEdges : (pi (a : (Fin k)) (pi (b : (Fin k))
                (pi (separate : (Not (Eq Nat (finValue k a) (finValue k b))))
                  (G
                    (finValue n (graphValueSelectionFunction k n selection a))
                    (finValue n (graphValueSelectionFunction k n selection b)))))))
                (G
                  (graphAppendVertexLabel k n
                    (graphValueSelectionFunction k n selection) center i
                    (inl (GraphAppendSplit k i) earlierI))
                  (graphAppendVertexLabel k n
                    (graphValueSelectionFunction k n selection) center j
                    (inl (GraphAppendSplit k j) earlierJ))))))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
        (lam (earlierI : (Sigma (a : (Fin k))
          (Eq Nat (finValue k a) (finValue (succ k) i))))
          (lam (earlierJ : (Sigma (b : (Fin k))
            (Eq Nat (finValue k b) (finValue (succ k) j))))
            (lam (different : (Not (Eq Nat
              (finValue (succ k) i) (finValue (succ k) j))))
              (lam (cliqueEdges : (pi (a : (Fin k)) (pi (b : (Fin k))
                (pi (separate : (Not (Eq Nat (finValue k a) (finValue k b))))
                  (G
                    (finValue n (graphValueSelectionFunction k n selection a))
                    (finValue n (graphValueSelectionFunction k n selection b)))))))
                (graphAdjacencyTransportRight n G
                  (finValue n
                    (graphValueSelectionFunction k n selection (fst earlierJ)))
                  (graphAppendVertexLabel k n
                    (graphValueSelectionFunction k n selection) center j
                    (inl (GraphAppendSplit k j) earlierJ))
                  (graphAppendVertexLabel k n
                    (graphValueSelectionFunction k n selection) center i
                    (inl (GraphAppendSplit k i) earlierI))
                  (eqSymm Nat
                    (graphAppendVertexLabel k n
                      (graphValueSelectionFunction k n selection) center j
                      (inl (GraphAppendSplit k j) earlierJ))
                    (finValue n
                      (graphValueSelectionFunction k n selection (fst earlierJ)))
                    (graphAppendVertexEarlierLabelEquation k n
                      (graphValueSelectionFunction k n selection) center j earlierJ))
                  (graphAdjacencyTransportLeft n G
                    (finValue n
                      (graphValueSelectionFunction k n selection (fst earlierI)))
                    (graphAppendVertexLabel k n
                      (graphValueSelectionFunction k n selection) center i
                      (inl (GraphAppendSplit k i) earlierI))
                    (finValue n
                      (graphValueSelectionFunction k n selection (fst earlierJ)))
                    (eqSymm Nat
                      (graphAppendVertexLabel k n
                        (graphValueSelectionFunction k n selection) center i
                        (inl (GraphAppendSplit k i) earlierI))
                      (finValue n
                        (graphValueSelectionFunction k n selection (fst earlierI)))
                      (graphAppendVertexEarlierLabelEquation k n
                        (graphValueSelectionFunction k n selection) center i earlierI))
                    (cliqueEdges (fst earlierI) (fst earlierJ)
                      (graphAppendEarlierIndicesDistinct k i j earlierI earlierJ
                        different)))))))))))))))
)

; The final/final adjacency case is impossible for distinct indices.
(def graphValueAppendLastLastEdge
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n)) (pi (i : (Fin (succ k)))
      (pi (j : (Fin (succ k)))
        (pi (lastI : (Eq Nat (finValue (succ k) i) k))
          (pi (lastJ : (Eq Nat (finValue (succ k) j) k))
            (pi (different : (Not (Eq Nat
              (finValue (succ k) i) (finValue (succ k) j))))
              (G (finValue n center) (finValue n center)))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (center : (Fin n)) (lam (i : (Fin (succ k)))
      (lam (j : (Fin (succ k)))
        (lam (lastI : (Eq Nat (finValue (succ k) i) k))
          (lam (lastJ : (Eq Nat (finValue (succ k) j) k))
            (lam (different : (Not (Eq Nat
              (finValue (succ k) i) (finValue (succ k) j))))
              (emptyRec (G (finValue n center) (finValue n center))
                (graphValueAppendLastLastImpossible k i j lastI lastJ different)))))))))
)
))

; The adjacency goal represented by two explicit append-split cases.
(def GraphAppendAdjacencyGoal
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection k n)) (pi (center : (Fin n))
      (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
        (pi (splitI : (GraphAppendSplit k i))
          (pi (splitJ : (GraphAppendSplit k j)) Prop)))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
        (lam (splitI : (GraphAppendSplit k i))
          (lam (splitJ : (GraphAppendSplit k j))
            (G
              (graphAppendVertexLabel k n
                (graphValueSelectionFunction k n selection) center i splitI)
              (graphAppendVertexLabel k n
                (graphValueSelectionFunction k n selection) center j splitJ))))))))))
))

; Handle an earlier first index, splitting only the second index.
(def graphValueAppendEdgesEarlierFirst
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection k n)) (pi (center : (Fin n))
      (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
        (pi (earlierI : (Sigma (a : (Fin k))
          (Eq Nat (finValue k a) (finValue (succ k) i))))
          (pi (different : (Not (Eq Nat
            (finValue (succ k) i) (finValue (succ k) j))))
            (pi (oldEdges : (pi (a : (Fin k)) (pi (b : (Fin k))
              (pi (separate : (Not (Eq Nat (finValue k a) (finValue k b))))
                (G (finValue n (graphValueSelectionFunction k n selection a))
                   (finValue n (graphValueSelectionFunction k n selection b)))))))
              (pi (oldToCenter : (pi (a : (Fin k))
                (G (finValue n (graphValueSelectionFunction k n selection a))
                   (finValue n center))))
                (GraphAppendAdjacencyGoal k n G selection center i j
                  (inl (GraphAppendSplit k i) earlierI)
                  (finSuccSplit k j)))))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
        (lam (earlierI : (Sigma (a : (Fin k))
          (Eq Nat (finValue k a) (finValue (succ k) i))))
          (lam (different : (Not (Eq Nat
            (finValue (succ k) i) (finValue (succ k) j))))
            (lam (oldEdges : (pi (a : (Fin k)) (pi (b : (Fin k))
              (pi (separate : (Not (Eq Nat (finValue k a) (finValue k b))))
                (G (finValue n (graphValueSelectionFunction k n selection a))
                   (finValue n (graphValueSelectionFunction k n selection b)))))))
              (lam (oldToCenter : (pi (a : (Fin k))
                (G (finValue n (graphValueSelectionFunction k n selection a))
                   (finValue n center))))
                (sumRec
                  (lam (splitJ : (GraphAppendSplit k j))
                    (GraphAppendAdjacencyGoal k n G selection center i j
                      (inl (GraphAppendSplit k i) earlierI) splitJ))
                  (lam (earlierJ : (Sigma (b : (Fin k))
                    (Eq Nat (finValue k b) (finValue (succ k) j))))
                    (graphValueAppendEarlierEarlierEdge k n G selection center
                      i j earlierI earlierJ different oldEdges))
                  (lam (lastJ : (Eq Nat (finValue (succ k) j) k))
                    (graphValueAppendEarlierLastEdge k n G selection center
                      i j earlierI lastJ oldToCenter))
                  (finSuccSplit k j)))))))))))))
)

; Handle a final first index, splitting only the second index.
(def graphValueAppendEdgesLastFirst
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection k n)) (pi (center : (Fin n))
      (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
        (pi (lastI : (Eq Nat (finValue (succ k) i) k))
          (pi (different : (Not (Eq Nat
            (finValue (succ k) i) (finValue (succ k) j))))
            (pi (centerToOld : (pi (a : (Fin k))
              (G (finValue n center)
                 (finValue n (graphValueSelectionFunction k n selection a)))))
              (GraphAppendAdjacencyGoal k n G selection center i j
                (inr (GraphAppendSplit k i) lastI)
                (finSuccSplit k j))))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
        (lam (lastI : (Eq Nat (finValue (succ k) i) k))
          (lam (different : (Not (Eq Nat
            (finValue (succ k) i) (finValue (succ k) j))))
            (lam (centerToOld : (pi (a : (Fin k))
              (G (finValue n center)
                 (finValue n (graphValueSelectionFunction k n selection a)))))
              (sumRec
                (lam (splitJ : (GraphAppendSplit k j))
                  (GraphAppendAdjacencyGoal k n G selection center i j
                    (inr (GraphAppendSplit k i) lastI) splitJ))
                (lam (earlierJ : (Sigma (b : (Fin k))
                  (Eq Nat (finValue k b) (finValue (succ k) j))))
                  (graphValueAppendLastEarlierEdge k n G selection center
                    i j lastI earlierJ centerToOld))
                (lam (lastJ : (Eq Nat (finValue (succ k) j) k))
                  (emptyRec
                    (GraphAppendAdjacencyGoal k n G selection center i j
                      (inr (GraphAppendSplit k i) lastI)
                      (inr (GraphAppendSplit k j) lastJ))
                    (graphValueAppendLastLastImpossible k i j lastI lastJ
                      different)))
                (finSuccSplit k j))))))))))
)))

; Combine both index splits into the full appended adjacency proof.
(def graphValueAppendEdgesFromSplits
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection k n)) (pi (center : (Fin n))
      (pi (oldEdges : (pi (a : (Fin k)) (pi (b : (Fin k))
        (pi (different : (Not (Eq Nat (finValue k a) (finValue k b))))
          (G (finValue n (graphValueSelectionFunction k n selection a))
             (finValue n (graphValueSelectionFunction k n selection b)))))))
        (pi (oldToCenter : (pi (a : (Fin k))
          (G (finValue n (graphValueSelectionFunction k n selection a))
             (finValue n center))))
          (pi (centerToOld : (pi (a : (Fin k))
            (G (finValue n center)
               (finValue n (graphValueSelectionFunction k n selection a)))))
            (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
              (pi (different : (Not (Eq Nat
                (finValue (succ k) i) (finValue (succ k) j))))
                (GraphAppendAdjacencyGoal k n G selection center i j
                  (finSuccSplit k i) (finSuccSplit k j)))))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (oldEdges : (pi (a : (Fin k)) (pi (b : (Fin k))
        (pi (different : (Not (Eq Nat (finValue k a) (finValue k b))))
          (G (finValue n (graphValueSelectionFunction k n selection a))
             (finValue n (graphValueSelectionFunction k n selection b)))))))
        (lam (oldToCenter : (pi (a : (Fin k))
          (G (finValue n (graphValueSelectionFunction k n selection a))
             (finValue n center))))
          (lam (centerToOld : (pi (a : (Fin k))
            (G (finValue n center)
               (finValue n (graphValueSelectionFunction k n selection a)))))
            (lam (i : (Fin (succ k))) (lam (j : (Fin (succ k)))
              (lam (different : (Not (Eq Nat
                (finValue (succ k) i) (finValue (succ k) j))))
                (sumRec
                  (lam (splitI : (GraphAppendSplit k i))
                    (GraphAppendAdjacencyGoal k n G selection center i j
                      splitI (finSuccSplit k j)))
                  (lam (earlierI : (Sigma (a : (Fin k))
                    (Eq Nat (finValue k a) (finValue (succ k) i))))
                    (graphValueAppendEdgesEarlierFirst k n G selection center
                      i j earlierI different oldEdges oldToCenter))
                  (lam (lastI : (Eq Nat (finValue (succ k) i) k))
                    (graphValueAppendEdgesLastFirst k n G selection center
                      i j lastI different centerToOld))
                  (finSuccSplit k i)))))))))))))
)

; Package checked injectivity and edge proofs as a larger clique certificate.
(def graphValueCliqueAppendFromComponents
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (selection : (GraphValueSelection k n)) (pi (center : (Fin n))
      (pi (injective : (FinInjective k n
        (graphValueSelectionFunction k n selection)))
        (pi (avoidsCenter : (pi (a : (Fin k))
          (Not (Eq Nat
            (finValue n (graphValueSelectionFunction k n selection a))
            (finValue n center)))))
          (pi (edges : (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
            (pi (different : (Not (Eq Nat
              (finValue (succ k) i) (finValue (succ k) j))))
              (G
                (finValue n (graphValueSelectionFunction (succ k) n
                  (graphValueSelectionAppend k n selection center) i))
                (finValue n (graphValueSelectionFunction (succ k) n
                  (graphValueSelectionAppend k n selection center) j)))))))
            (GraphValueClique n G (succ k))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (selection : (GraphValueSelection k n)) (lam (center : (Fin n))
      (lam (injective : (FinInjective k n
        (graphValueSelectionFunction k n selection)))
        (lam (avoidsCenter : (pi (a : (Fin k))
          (Not (Eq Nat
            (finValue n (graphValueSelectionFunction k n selection a))
            (finValue n center)))))
          (lam (edges : (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
            (pi (different : (Not (Eq Nat
              (finValue (succ k) i) (finValue (succ k) j))))
              (G
                (finValue n (graphValueSelectionFunction (succ k) n
                  (graphValueSelectionAppend k n selection center) i))
                (finValue n (graphValueSelectionFunction (succ k) n
                  (graphValueSelectionAppend k n selection center) j)))))))
            (pair (GraphValueClique n G (succ k))
              (graphValueSelectionAppend k n selection center)
              (pair
                (Sigma (appendInjective : (FinInjective (succ k) n
                  (graphValueSelectionFunction (succ k) n
                    (graphValueSelectionAppend k n selection center))))
                  (pi (i : (Fin (succ k))) (pi (j : (Fin (succ k)))
                    (pi (different : (Not (Eq Nat
                      (finValue (succ k) i) (finValue (succ k) j))))
                      (G
                        (finValue n (graphValueSelectionFunction (succ k) n
                          (graphValueSelectionAppend k n selection center) i))
                        (finValue n (graphValueSelectionFunction (succ k) n
                          (graphValueSelectionAppend k n selection center) j)))))))
                (graphValueSelectionAppendInjective k n selection center
                  injective avoidsCenter)
                edges))))))))))
)

; Extend an old clique by a center adjacent to every selected vertex.
(def graphValueCliqueAppendFromCenterEdges
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (clique : (GraphValueClique n G k)) (pi (center : (Fin n))
      (pi (avoidsCenter : (pi (a : (Fin k))
        (Not (Eq Nat
          (finValue n (graphValueSelectionFunction k n (fst clique) a))
          (finValue n center)))))
        (pi (oldToCenter : (pi (a : (Fin k))
          (G (finValue n (graphValueSelectionFunction k n (fst clique) a))
             (finValue n center))))
          (pi (centerToOld : (pi (a : (Fin k))
            (G (finValue n center)
               (finValue n (graphValueSelectionFunction k n (fst clique) a)))))
            (GraphValueClique n G (succ k))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (clique : (GraphValueClique n G k)) (lam (center : (Fin n))
      (lam (avoidsCenter : (pi (a : (Fin k))
        (Not (Eq Nat
          (finValue n (graphValueSelectionFunction k n (fst clique) a))
          (finValue n center)))))
        (lam (oldToCenter : (pi (a : (Fin k))
          (G (finValue n (graphValueSelectionFunction k n (fst clique) a))
             (finValue n center))))
          (lam (centerToOld : (pi (a : (Fin k))
            (G (finValue n center)
               (finValue n (graphValueSelectionFunction k n (fst clique) a)))))
            (graphValueCliqueAppendFromComponents k n G (fst clique) center
              (fst (snd clique)) avoidsCenter
              (graphValueAppendEdgesFromSplits k n G (fst clique) center
                (snd (snd clique)) oldToCenter centerToOld)))))))))))

; Reinterpret the neighborhood clique's edges as edges of the full graph.
(def graphNeighborhoodCliqueToGraphClique
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n)) (pi (k : Nat)
      (pi (clique : (GraphNeighborhoodClique n G center k))
        (GraphValueClique n G k))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (center : (Fin n)) (lam (k : Nat)
      (lam (clique : (GraphNeighborhoodClique n G center k))
        (pair (GraphValueClique n G k)
          (fst (fst clique))
          (pair
            (Sigma (injective : (FinInjective k n
              (graphValueSelectionFunction k n (fst (fst clique)))))
              (pi (i : (Fin k)) (pi (j : (Fin k))
                (pi (different : (Not (Eq Nat
                  (finValue k i) (finValue k j))))
                  (G
                    (finValue n (graphValueSelectionFunction k n
                      (fst (fst clique)) i))
                    (finValue n (graphValueSelectionFunction k n
                      (fst (fst clique)) j)))))))
            (fst (snd (fst clique)))
            (graphNeighborhoodCliqueOriginalEdges n G center k clique))))))))
)

; Add the center to a clique selected from its neighborhood.
(def graphNeighborhoodCliqueExtendCenter
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (center : (Fin n))
      (pi (k : Nat) (pi (clique : (GraphNeighborhoodClique n G center k))
        (GraphValueClique n G (succ k))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (center : (Fin n))
      (lam (k : Nat) (lam (clique : (GraphNeighborhoodClique n G center k))
        (graphValueCliqueAppendFromCenterEdges k n G
          (graphNeighborhoodCliqueToGraphClique n G center k clique)
          center
          (lam (i : (Fin k))
            (lam (same : (Eq Nat
              (finValue n (graphValueSelectionFunction k n
                (fst (fst clique)) i))
              (finValue n center)))
              (graphNeighborhoodCliqueAvoidsCenter n G simple center k clique i
                (eqSymm Nat
                  (finValue n (graphValueSelectionFunction k n
                    (fst (fst clique)) i))
                  (finValue n center) same))))
          (graphNeighborhoodCliqueSelectedCenterEdge n G simple center k clique)
          (graphNeighborhoodCliqueCenterEdge n G center k clique))))))))
)

; The graph whose edges are precisely the original graph's non-edges.
(def graphComplementAdjacency
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (GraphAdjacency n)))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (i : Nat) (lam (j : Nat) (Not (G i j))))))
)

; Append a vertex when it has no edge to or from the selected independent set.
(def graphValueIndependentAppendFromCenterNonedges
  (pi (k : Nat) (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (independent : (GraphValueIndependentSet n G k))
      (pi (center : (Fin n))
        (pi (avoidsCenter : (pi (a : (Fin k))
          (Not (Eq Nat
            (finValue n (graphValueSelectionFunction k n (fst independent) a))
            (finValue n center)))))
          (pi (oldToCenter : (pi (a : (Fin k))
            (Not (G
              (finValue n (graphValueSelectionFunction k n (fst independent) a))
              (finValue n center)))))
            (pi (centerToOld : (pi (a : (Fin k))
              (Not (G (finValue n center)
                (finValue n (graphValueSelectionFunction k n (fst independent) a))))))
              (GraphValueIndependentSet n G (succ k))))))))))
  (lam (k : Nat) (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (independent : (GraphValueIndependentSet n G k))
      (lam (center : (Fin n))
        (lam (avoidsCenter : (pi (a : (Fin k))
          (Not (Eq Nat
            (finValue n (graphValueSelectionFunction k n (fst independent) a))
            (finValue n center)))))
          (lam (oldToCenter : (pi (a : (Fin k))
            (Not (G
              (finValue n (graphValueSelectionFunction k n (fst independent) a))
              (finValue n center)))))
            (lam (centerToOld : (pi (a : (Fin k))
              (Not (G (finValue n center)
                (finValue n (graphValueSelectionFunction k n (fst independent) a))))))
              (graphValueCliqueAppendFromComponents k n
                (graphComplementAdjacency n G) (fst independent) center
                (fst (snd independent)) avoidsCenter
                (graphValueAppendEdgesFromSplits k n
                  (graphComplementAdjacency n G) (fst independent) center
                  (snd (snd independent)) oldToCenter centerToOld))))))))))
)

; Add the chosen non-neighbor to an independent set from the non-neighborhood.
(def graphNonNeighborhoodIndependentExtendCenter
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (center : (Fin n))
      (pi (k : Nat)
        (pi (independent : (GraphNonNeighborhoodIndependent n G center k))
          (GraphValueIndependentSet n G (succ k))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (center : (Fin n))
      (lam (k : Nat)
        (lam (independent : (GraphNonNeighborhoodIndependent n G center k))
          (graphValueIndependentAppendFromCenterNonedges k n G
            (fst independent) center
            (lam (i : (Fin k))
              (lam (same : (Eq Nat
                (finValue n (graphValueSelectionFunction k n
                  (fst (fst independent)) i))
                (finValue n center)))
                (graphNonNeighborhoodIndependentAvoidsCenter n G center k
                  independent i
                  (eqSymm Nat
                    (finValue n (graphValueSelectionFunction k n
                      (fst (fst independent)) i))
                    (finValue n center) same))))
            (graphNonNeighborhoodIndependentNoSelectedCenterEdge n G simple
              center k independent)
            (graphNonNeighborhoodIndependentNoCenterEdge n G center k
              independent))))))))
)

; Count adjacent and nonadjacent labels around a fixed graph vertex.
(def graphCenterNeighborCount
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m)))
      (pi (decision : (GraphAdjacencyDecision (succ m) G)) (pi (n : Nat) Nat)))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m)))
      (lam (decision : (GraphAdjacencyDecision (succ m) G)) (lam (n : Nat)
        (natPredicatePrefixCount
          (GraphCenterNeighborPredicate m G center)
          (graphCenterNeighborPredicateDecision m G center decision) n))))))
)

(def graphCenterNonedgeCount
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m)))
      (pi (decision : (GraphAdjacencyDecision (succ m) G)) (pi (n : Nat) Nat)))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m)))
      (lam (decision : (GraphAdjacencyDecision (succ m) G)) (lam (n : Nat)
        (natPredicatePrefixComplementCount
          (GraphCenterNeighborPredicate m G center)
          (graphCenterNeighborPredicateDecision m G center decision) n))))))
)

; More than twice a threshold many labels yield a large neighbor or nonedge class.
(def graphCenterHasLargeSide
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m)))
      (pi (decision : (GraphAdjacencyDecision (succ m) G))
        (pi (k : Nat) (pi (above : (Lt (add k k) m))
          (Sum
            (Lt k (graphCenterNeighborCount m G center decision m))
            (Lt k (graphCenterNonedgeCount m G center decision m)))))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m)))
      (lam (decision : (GraphAdjacencyDecision (succ m) G))
        (lam (k : Nat) (lam (above : (Lt (add k k) m))
          (natPairPigeonhole
            (graphCenterNeighborCount m G center decision m)
            (graphCenterNonedgeCount m G center decision m)
            k
            (ltTransportRight (add k k) m
              (add
                (graphCenterNeighborCount m G center decision m)
                (graphCenterNonedgeCount m G center decision m))
              (eqSymm Nat
                (add
                  (graphCenterNeighborCount m G center decision m)
                  (graphCenterNonedgeCount m G center decision m))
                m
                (natPredicatePrefixCountsPartition
                  (GraphCenterNeighborPredicate m G center)
                  (graphCenterNeighborPredicateDecision m G center decision)
                  m))
              above)))))))
)
)

; Select every earlier label adjacent to the chosen center.
(def graphCenterNeighborSelection
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m)))
      (pi (decision : (GraphAdjacencyDecision (succ m) G))
        (GraphValuePredicateSelection
          (graphCenterNeighborCount m G center decision m) m
          (GraphCenterNeighborPredicate m G center))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m)))
      (lam (decision : (GraphAdjacencyDecision (succ m) G))
        (graphValuePredicateSelectionPrefix
          (GraphCenterNeighborPredicate m G center)
          (graphCenterNeighborPredicateDecision m G center decision) m))))))

; Select every earlier label that is not adjacent to the chosen center.
(def graphCenterNonedgeSelection
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m)))
      (pi (decision : (GraphAdjacencyDecision (succ m) G))
        (GraphValuePredicateSelection
          (graphCenterNonedgeCount m G center decision m) m
          (lam (label : Nat)
            (Not (GraphCenterNeighborPredicate m G center label))))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m)))
      (lam (decision : (GraphAdjacencyDecision (succ m) G))
        (graphValuePredicateSelectionPrefix
          (lam (label : Nat)
            (Not (GraphCenterNeighborPredicate m G center label)))
          (natPredicateComplementDecision
            (GraphCenterNeighborPredicate m G center)
            (graphCenterNeighborPredicateDecision m G center decision)) m))))))

; A clique in the selected neighbor graph is a clique in the full neighborhood.; A clique in the selected neighbor graph is a clique in the full neighborhood.
(def graphCenterNeighborSelectionClique
  (pi (n : Nat) (pi (G : (GraphAdjacency (succ n)))
    (pi (center : (Fin (succ n))) (pi (k : Nat)
      (pi (selection : (GraphValuePredicateSelection k (succ n)
        (GraphCenterNeighborPredicate n G center)))
        (pi (r : Nat)
          (pi (clique : (GraphValueClique k
            (graphValueSelectionInducedAdjacency k (succ n)
              (GraphNeighborhoodAdjacency (succ n) G center) (fst selection)) r))
            (GraphNeighborhoodClique (succ n) G center r))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency (succ n)))
    (lam (center : (Fin (succ n))) (lam (k : Nat)
      (lam (selection : (GraphValuePredicateSelection k (succ n)
        (GraphCenterNeighborPredicate n G center)))
        (lam (r : Nat)
          (lam (clique : (GraphValueClique k
            (graphValueSelectionInducedAdjacency k (succ n)
              (GraphNeighborhoodAdjacency (succ n) G center) (fst selection)) r))
            (let (mapped : (GraphValuePredicateClique (succ n)
              (GraphNeighborhoodAdjacency (succ n) G center)
              (GraphCenterNeighborPredicate n G center) r) :=
              (graphValuePredicateSelectionInducedCliqueMap k (succ n)
                (GraphNeighborhoodAdjacency (succ n) G center)
                (GraphCenterNeighborPredicate n G center)
                selection r clique))
              (pair (GraphNeighborhoodClique (succ n) G center r)
                (fst mapped)
                (lam (i : (Fin r))
                  (graphTransportProp
                    (GraphCenterNeighborPredicate n G center
                      (finValue (succ n)
                        (graphValueSelectionFunction r (succ n)
                          (fst (fst mapped)) i)))
                    (GraphNeighborhoodVertex (succ n) G center
                      (graphValueSelectionFunction r (succ n)
                        (fst (fst mapped)) i))
                    (graphCenterNeighborPredicateValue n G center
                      (graphValueSelectionFunction r (succ n)
                        (fst (fst mapped)) i))
                    (app (snd mapped) i))))))))))))
)

; A nonedge selection before the last vertex yields a non-neighborhood independent set.; Predicate-selected nonedges and an explicit center-avoidance proof give the target set.; Every selected vertex lifted from Fin n differs from the final vertex n.
(def graphPredicateSelectionWeakenAvoidsLast
  (pi (k : Nat) (pi (n : Nat) (pi (P : NatPredicate)
    (pi (chosen : (GraphValuePredicateSelection k n P))
      (pi (i : (Fin k))
        (Not (Eq Nat
          (finValue (succ n)
            (graphValueSelectionFunction k (succ n)
              (fst (graphValuePredicateSelectionWeaken k n P chosen)) i))
          n)))))))
  (lam (k : Nat) (lam (n : Nat) (lam (P : NatPredicate)
    (lam (chosen : (GraphValuePredicateSelection k n P))
      (lam (i : (Fin k))
        (finWeakenNotLast n
          (graphValueSelectionFunction k n (fst chosen) i)))))))
)

; Package explicit nonedge and center-avoidance facts as a non-neighborhood set.
(def graphPredicateIndependentSetToNonNeighborhood
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (center : (Fin n)) (pi (P : NatPredicate) (pi (r : Nat)
      (pi (chosen : (GraphValuePredicateIndependentSet n G P r))
        (pi (isNonedge : (pi (label : Nat)
          (pi (selected : (P label))
            (Not (G (finValue n center) label)))))
          (pi (avoidsCenter : (pi (i : (Fin r))
            (Not (Eq Nat (finValue n center)
              (finValue n (graphValueSelectionFunction r n
                (fst (fst chosen)) i))))))
            (GraphNonNeighborhoodIndependent n G center r)))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (center : (Fin n)) (lam (P : NatPredicate) (lam (r : Nat)
      (lam (chosen : (GraphValuePredicateIndependentSet n G P r))
        (lam (isNonedge : (pi (label : Nat)
          (pi (selected : (P label))
            (Not (G (finValue n center) label)))))
          (lam (avoidsCenter : (pi (i : (Fin r))
            (Not (Eq Nat (finValue n center)
              (finValue n (graphValueSelectionFunction r n
                (fst (fst chosen)) i))))))
            (pair (GraphNonNeighborhoodIndependent n G center r)
              (fst chosen)
              (lam (i : (Fin r))
                (pair (And
                  (Not (G (finValue n center)
                    (finValue n (graphValueSelectionFunction r n
                      (fst (fst chosen)) i))))
                  (Not (Eq Nat (finValue n center)
                    (finValue n (graphValueSelectionFunction r n
                      (fst (fst chosen)) i)))))
                  (app (app isNonedge
                    (finValue n (graphValueSelectionFunction r n
                      (fst (fst chosen)) i)))
                    (app (snd chosen) i))
                  (avoidsCenter i))))))))))))
)

; A non-neighbor predicate at a vertex rules out an edge to that vertex.
(def graphCenterNonedgePredicateNoEdge
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m))) (pi (vertex : (Fin (succ m)))
      (pi (notNeighbor : (Not (GraphCenterNeighborPredicate m G center
        (finValue (succ m) vertex))))
        (Not (G (finValue (succ m) center) (finValue (succ m) vertex))))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m))) (lam (vertex : (Fin (succ m)))
      (lam (notNeighbor : (Not (GraphCenterNeighborPredicate m G center
        (finValue (succ m) vertex))))
        (lam (edge : (G (finValue (succ m) center)
          (finValue (succ m) vertex)))
          (app notNeighbor
            (graphTransportProp
              (G (finValue (succ m) center) (finValue (succ m) vertex))
              (GraphCenterNeighborPredicate m G center
                (finValue (succ m) vertex))
              (eqSymm Prop
                (GraphCenterNeighborPredicate m G center
                  (finValue (succ m) vertex))
                (G (finValue (succ m) center) (finValue (succ m) vertex))
                (graphCenterNeighborPredicateValue m G center vertex))
              edge))))))))
)

; Predicate-selected non-neighbors with center avoidance form the target set.
(def graphCenterPredicateIndependentToNonNeighborhood
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m))) (pi (k : Nat)
      (pi (chosen : (GraphValuePredicateIndependentSet
        (succ m) G
        (lam (label : Nat)
          (Not (GraphCenterNeighborPredicate m G center label))) k))
        (pi (avoidsCenter : (pi (i : (Fin k))
          (Not (Eq Nat (finValue (succ m) center)
            (finValue (succ m)
              (graphValueSelectionFunction k (succ m)
                (fst (fst chosen)) i))))))
          (GraphNonNeighborhoodIndependent (succ m) G center k)))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m))) (lam (k : Nat)
      (lam (chosen : (GraphValuePredicateIndependentSet
        (succ m) G
        (lam (label : Nat)
          (Not (GraphCenterNeighborPredicate m G center label))) k))
        (lam (avoidsCenter : (pi (i : (Fin k))
          (Not (Eq Nat (finValue (succ m) center)
            (finValue (succ m)
              (graphValueSelectionFunction k (succ m)
                (fst (fst chosen)) i))))))
          (pair (GraphNonNeighborhoodIndependent (succ m) G center k)
            (fst chosen)
            (lam (i : (Fin k))
              (let (vertex : (Fin (succ m)) :=
                (graphValueSelectionFunction k (succ m)
                  (fst (fst chosen)) i))
                (pair (And
                  (Not (G (finValue (succ m) center) (finValue (succ m) vertex)))
                  (Not (Eq Nat (finValue (succ m) center)
                    (finValue (succ m) vertex))))
                  (graphCenterNonedgePredicateNoEdge m G center vertex
                    (app (snd chosen) i))
                  (avoidsCenter i)))))))))))
)

; Mapping an independent set through a weakened prefix selection avoids the last vertex.; Mapping an independent set through a weakened prefix selection avoids the last vertex.
(def graphPredicateIndependentMapAvoidsLast
  (pi (n : Nat) (pi (G : (GraphAdjacency (succ n)))
    (pi (P : NatPredicate) (pi (k : Nat) (pi (chosen :
      (GraphValuePredicateSelection k n P)) (pi (r : Nat)
        (pi (independent : (GraphValueIndependentSet k
          (graphValueSelectionInducedAdjacency k (succ n) G
            (fst (graphValuePredicateSelectionWeaken k n P chosen))) r))
          (pi (i : (Fin r))
            (Not (Eq Nat n
              (finValue (succ n)
                (graphValueSelectionFunction r (succ n)
                  (fst (fst (graphValuePredicateSelectionInducedIndependentMap
                    k (succ n) G P
                    (graphValuePredicateSelectionWeaken k n P chosen)
                    r independent))) i))))))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency (succ n)))
    (lam (P : NatPredicate) (lam (k : Nat) (lam (chosen :
      (GraphValuePredicateSelection k n P)) (lam (r : Nat)
        (lam (independent : (GraphValueIndependentSet k
          (graphValueSelectionInducedAdjacency k (succ n) G
            (fst (graphValuePredicateSelectionWeaken k n P chosen))) r))
          (let (mapped : (GraphValuePredicateIndependentSet (succ n) G P r) :=
            (graphValuePredicateSelectionInducedIndependentMap
              k (succ n) G P
              (graphValuePredicateSelectionWeaken k n P chosen)
              r independent))
            (lam (i : (Fin r))
              (let (old : (Fin n) :=
                (graphValueSelectionFunction k n (fst chosen)
                  (graphValueSelectionFunction r k (fst independent) i)))
                (transport
                  (lam (x : Nat) (Not (Eq Nat n x)))
                  (finValue (succ n) (finWeaken n old))
                  (finValue (succ n)
                    (graphValueSelectionFunction r (succ n)
                      (fst (fst mapped)) i))
                  (refl Nat
                    (finValue (succ n)
                      (graphValueSelectionFunction r (succ n)
                        (fst (fst mapped)) i)))
                  (lam (same : (Eq Nat n
                    (finValue (succ n) (finWeaken n old))))
                    (finWeakenNotLast n old
                      (eqSymm Nat n
                        (finValue (succ n) (finWeaken n old)) same))))))))))))))
)

; A recursive independent set from the nonedge class avoids the last center.
(def graphCenterNonedgeSelectionIndependent
  (pi (n : Nat) (pi (G : (GraphAdjacency (succ n)))
    (pi (decision : (GraphAdjacencyDecision (succ n) G))
      (pi (k : Nat)
        (pi (selection : (GraphValuePredicateSelection k n
          (lam (label : Nat)
            (Not (GraphCenterNeighborPredicate n G (finLast n) label)))))
          (pi (r : Nat)
            (pi (independent : (GraphValueIndependentSet k
              (graphValueSelectionInducedAdjacency k (succ n) G
                (fst (graphValuePredicateSelectionWeaken k n
                  (lam (label : Nat)
                    (Not (GraphCenterNeighborPredicate n G (finLast n) label)))
                  selection))) r))
              (GraphNonNeighborhoodIndependent (succ n) G (finLast n) r))))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency (succ n)))
    (lam (decision : (GraphAdjacencyDecision (succ n) G))
      (lam (k : Nat)
        (lam (selection : (GraphValuePredicateSelection k n
          (lam (label : Nat)
            (Not (GraphCenterNeighborPredicate n G (finLast n) label)))))
          (lam (r : Nat)
            (lam (independent : (GraphValueIndependentSet k
              (graphValueSelectionInducedAdjacency k (succ n) G
                (fst (graphValuePredicateSelectionWeaken k n
                  (lam (label : Nat)
                    (Not (GraphCenterNeighborPredicate n G (finLast n) label)))
                  selection))) r))
              (let (P : NatPredicate :=
                (lam (label : Nat)
                  (Not (GraphCenterNeighborPredicate n G (finLast n) label))))
                (let (lifted : (GraphValuePredicateSelection k (succ n) P) :=
                  (graphValuePredicateSelectionWeaken k n P selection))
                  (let (mapped : (GraphValuePredicateIndependentSet
                    (succ n) G P r) :=
                    (graphValuePredicateSelectionInducedIndependentMap
                      k (succ n) G P lifted r independent))
                    (graphCenterPredicateIndependentToNonNeighborhood
                      n G (finLast n) r mapped
                      (lam (i : (Fin r))
                        (lam (same : (Eq Nat
                          (finValue (succ n) (finLast n))
                          (finValue (succ n)
                            (graphValueSelectionFunction r (succ n)
                              (fst (fst mapped)) i))))
                          (app
                            (graphPredicateIndependentMapAvoidsLast
                              n G P k selection r independent i)
                            (eqTrans Nat n
                              (finValue (succ n) (finLast n))
                              (finValue (succ n)
                                (graphValueSelectionFunction r (succ n)
                                  (fst (fst mapped)) i))
                              (eqSymm Nat
                                (finValue (succ n) (finLast n)) n
                                (finLastValue n))
                              same))))))))))))))))

; Different size targets can be met on either side of the center.
(def graphCenterHasLargeSides
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m)))
      (pi (decision : (GraphAdjacencyDecision (succ m) G))
        (pi (a : Nat) (pi (b : Nat) (pi (above : (Lt (add a b) m))
          (Sum
            (Lt a (graphCenterNeighborCount m G center decision m))
            (Lt b (graphCenterNonedgeCount m G center decision m))))))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m)))
      (lam (decision : (GraphAdjacencyDecision (succ m) G))
        (lam (a : Nat) (lam (b : Nat) (lam (above : (Lt (add a b) m))
          (natPairPigeonholeAsymmetric
            (graphCenterNeighborCount m G center decision m)
            (graphCenterNonedgeCount m G center decision m)
            a b
            (ltTransportRight (add a b) m
              (add
                (graphCenterNeighborCount m G center decision m)
                (graphCenterNonedgeCount m G center decision m))
              (eqSymm Nat
                (add
                  (graphCenterNeighborCount m G center decision m)
                  (graphCenterNonedgeCount m G center decision m))
                m
                (natPredicatePrefixCountsPartition
                  (GraphCenterNeighborPredicate m G center)
                  (graphCenterNeighborPredicateDecision m G center decision)
                  m))
              above))))))))))

; Restrict a finite predicate selection to a smaller initial segment.
(def graphValuePredicateSelectionRestrict
  (pi (k : Nat) (pi (n : Nat) (pi (r : Nat)
    (pi (bound : (Le r k)) (pi (P : NatPredicate)
      (pi (chosen : (GraphValuePredicateSelection k n P))
        (GraphValuePredicateSelection r n P)))))))
  (lam (k : Nat) (lam (n : Nat) (lam (r : Nat)
    (lam (bound : (Le r k)) (lam (P : NatPredicate)
      (lam (chosen : (GraphValuePredicateSelection k n P))
        (let (restricted : (GraphValueSelection r n) :=
          (graphValueSelectionRestrict k n r bound (fst chosen)))
          (pair (GraphValuePredicateSelection r n P)
            restricted
            (pair
              (Sigma (injective : (FinInjective r n
                (graphValueSelectionFunction r n restricted)))
                (pi (i : (Fin r))
                  (P (finValue n
                    (graphValueSelectionFunction r n restricted i)))))
              (lam (i : (Fin r)) (lam (j : (Fin r))
                (lam (same : (Eq Nat
                  (finValue n (graphValueSelectionFunction r n restricted i))
                  (finValue n (graphValueSelectionFunction r n restricted j))))
                  (finEmbedInjective r k bound i j
                    (app (app (app (fst (snd chosen))
                      (finEmbed r k bound i))
                      (finEmbed r k bound j)) same)))))
              (lam (i : (Fin r))
                (app (snd (snd chosen)) (finEmbed r k bound i))))))))))))
)

; Forget numeric-value bookkeeping when a value-respecting clique is complete.
(def graphValueCliqueForget
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat)
    (pi (clique : (GraphValueClique n G k)) (GraphClique n G k)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat)
    (lam (clique : (GraphValueClique n G k))
      (pair (GraphClique n G k)
        (lam (i : (Fin k))
          (graphValueSelectionFunction k n (fst clique) i))
        (pair
          (Sigma (injective : (FinInjective k n
            (graphValueSelectionFunction k n (fst clique))))
            (pi (i : (Fin k)) (pi (j : (Fin k))
              (pi (different : (Not (Eq Nat
                (finValue k i) (finValue k j))))
                (G
                  (finValue n (graphValueSelectionFunction k n
                    (fst clique) i))
                  (finValue n (graphValueSelectionFunction k n
                    (fst clique) j)))))))
          (fst (snd clique))
          (snd (snd clique))))))))
)

; Forget numeric-value bookkeeping when a value-respecting independent set is complete.
(def graphValueIndependentForget
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (pi (k : Nat)
    (pi (independent : (GraphValueIndependentSet n G k))
      (GraphIndependentSet n G k)))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n)) (lam (k : Nat)
    (lam (independent : (GraphValueIndependentSet n G k))
      (pair (GraphIndependentSet n G k)
        (lam (i : (Fin k))
          (graphValueSelectionFunction k n (fst independent) i))
        (pair
          (Sigma (injective : (FinInjective k n
            (graphValueSelectionFunction k n (fst independent))))
            (pi (i : (Fin k)) (pi (j : (Fin k))
              (pi (different : (Not (Eq Nat
                (finValue k i) (finValue k j))))
                (Not (G
                  (finValue n (graphValueSelectionFunction k n
                    (fst independent) i))
                  (finValue n (graphValueSelectionFunction k n
                    (fst independent) j))))))))
          (fst (snd independent))
          (snd (snd independent))))))))
)

; A predicate clique of neighbors is a clique in the neighborhood relation.
(def graphValuePredicateCliqueToNeighborhood
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (center : (Fin (succ m))) (pi (k : Nat)
      (pi (chosen : (GraphValuePredicateClique (succ m) G
        (GraphCenterNeighborPredicate m G center) k))
        (GraphNeighborhoodClique (succ m) G center k))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (center : (Fin (succ m))) (lam (k : Nat)
      (lam (chosen : (GraphValuePredicateClique (succ m) G
        (GraphCenterNeighborPredicate m G center) k))
        (let (clique : (GraphValueClique (succ m) G k) := (fst chosen))
          (pair (GraphNeighborhoodClique (succ m) G center k)
            (pair (GraphValueClique (succ m)
              (GraphNeighborhoodAdjacency (succ m) G center) k)
              (fst clique)
              (pair
                (Sigma (injective : (FinInjective k (succ m)
                  (graphValueSelectionFunction k (succ m) (fst clique))))
                  (pi (i : (Fin k)) (pi (j : (Fin k))
                    (pi (different : (Not (Eq Nat
                      (finValue k i) (finValue k j))))
                      (GraphNeighborhoodAdjacency (succ m) G center
                        (finValue (succ m)
                          (graphValueSelectionFunction k (succ m)
                            (fst clique) i))
                        (finValue (succ m)
                          (graphValueSelectionFunction k (succ m)
                            (fst clique) j)))))))
                (fst (snd clique))
                (lam (i : (Fin k)) (lam (j : (Fin k))
                  (lam (different : (Not (Eq Nat
                    (finValue k i) (finValue k j))))
                    (pair (GraphNeighborhoodAdjacency (succ m) G center
                      (finValue (succ m)
                        (graphValueSelectionFunction k (succ m)
                          (fst clique) i))
                      (finValue (succ m)
                        (graphValueSelectionFunction k (succ m)
                          (fst clique) j)))
                      (app (app (app (snd (snd clique)) i) j) different)
                      (pair (And
                        (G (finValue (succ m) center)
                          (finValue (succ m)
                            (graphValueSelectionFunction k (succ m)
                              (fst clique) i)))
                        (G (finValue (succ m) center)
                          (finValue (succ m)
                            (graphValueSelectionFunction k (succ m)
                              (fst clique) j))))
                        (graphTransportProp
                          (GraphCenterNeighborPredicate m G center
                            (finValue (succ m)
                              (graphValueSelectionFunction k (succ m)
                                (fst clique) i)))
                          (G (finValue (succ m) center)
                            (finValue (succ m)
                              (graphValueSelectionFunction k (succ m)
                                (fst clique) i)))
                          (graphCenterNeighborPredicateValue m G center
                            (graphValueSelectionFunction k (succ m)
                              (fst clique) i))
                          (app (snd chosen) i))
                        (graphTransportProp
                          (GraphCenterNeighborPredicate m G center
                            (finValue (succ m)
                              (graphValueSelectionFunction k (succ m)
                                (fst clique) j)))
                          (G (finValue (succ m) center)
                            (finValue (succ m)
                              (graphValueSelectionFunction k (succ m)
                                (fst clique) j)))
                          (graphCenterNeighborPredicateValue m G center
                            (graphValueSelectionFunction k (succ m)
                              (fst clique) j))
                          (app (snd chosen) j)))))))))
            (lam (i : (Fin k))
              (graphTransportProp
                (GraphCenterNeighborPredicate m G center
                  (finValue (succ m)
                    (graphValueSelectionFunction k (succ m)
                      (fst clique) i)))
                (GraphNeighborhoodVertex (succ m) G center
                  (graphValueSelectionFunction k (succ m) (fst clique) i))
                (graphCenterNeighborPredicateValue m G center
                  (graphValueSelectionFunction k (succ m) (fst clique) i))
                (app (snd chosen) i))))))))))
)

; Recursive results in a selected neighbor class either extend or transfer.
(def graphRamseyNeighborBranch
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (simple : (GraphSimple (succ m) G))
      (pi (center : (Fin (succ m))) (pi (k : Nat)
        (pi (selection : (GraphValuePredicateSelection k m
          (GraphCenterNeighborPredicate m G center)))
          (pi (r : Nat) (pi (s : Nat)
            (pi (result : (GraphValueRamseyConclusion k
              (graphValueSelectionInducedAdjacency k (succ m) G
                (fst (graphValuePredicateSelectionWeaken k m
                  (GraphCenterNeighborPredicate m G center) selection)))
              (graphValueSelectionInducedSimple k (succ m) G simple
                (fst (graphValuePredicateSelectionWeaken k m
                  (GraphCenterNeighborPredicate m G center) selection)))
              r (succ s)))
              (GraphValueRamseyConclusion (succ m) G simple (succ r) (succ s)))))))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (simple : (GraphSimple (succ m) G))
      (lam (center : (Fin (succ m))) (lam (k : Nat)
        (lam (selection : (GraphValuePredicateSelection k m
          (GraphCenterNeighborPredicate m G center)))
          (lam (r : Nat) (lam (s : Nat)
            (lam (result : (GraphValueRamseyConclusion k
              (graphValueSelectionInducedAdjacency k (succ m) G
                (fst (graphValuePredicateSelectionWeaken k m
                  (GraphCenterNeighborPredicate m G center) selection)))
              (graphValueSelectionInducedSimple k (succ m) G simple
                (fst (graphValuePredicateSelectionWeaken k m
                  (GraphCenterNeighborPredicate m G center) selection)))
              r (succ s)))
              (let (lifted : (GraphValuePredicateSelection k (succ m)
                (GraphCenterNeighborPredicate m G center)) :=
                (graphValuePredicateSelectionWeaken k m
                  (GraphCenterNeighborPredicate m G center) selection))
(graphMapTypeSum
                  (GraphValueClique k
                    (graphValueSelectionInducedAdjacency k (succ m) G
                      (fst lifted)) r)
                  (GraphValueIndependentSet k
                    (graphValueSelectionInducedAdjacency k (succ m) G
                      (fst lifted)) (succ s))
                  (GraphValueClique (succ m) G (succ r))
                  (GraphValueIndependentSet (succ m) G (succ s))
                  (lam (clique : (GraphValueClique k
                    (graphValueSelectionInducedAdjacency k (succ m) G
                      (fst lifted)) r))
                    (inl (Sum (GraphValueClique (succ m) G (succ r))
                      (GraphValueIndependentSet (succ m) G (succ s)))
                      (graphNeighborhoodCliqueExtendCenter (succ m) G
                          simple center r
                          (graphValuePredicateCliqueToNeighborhood m G center r
                            (graphValuePredicateSelectionInducedCliqueMap
                              k (succ m) G
                              (GraphCenterNeighborPredicate m G center)
                              lifted r clique)))))
                  (lam (independent : (GraphValueIndependentSet k
                    (graphValueSelectionInducedAdjacency k (succ m) G
                      (fst lifted)) (succ s)))
                    (inr (Sum (GraphValueClique (succ m) G (succ r))
                      (GraphValueIndependentSet (succ m) G (succ s)))
                      (graphValueSelectionInducedIndependentMap
                          k (succ m) G (fst lifted) (fst (snd lifted))
                          (succ s) independent)))
                  result)))))))))))
)

; Recursive results in a selected non-neighbor class either transfer or extend.
(def graphRamseyNonedgeBranch
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (simple : (GraphSimple (succ m) G))
      (pi (decision : (GraphAdjacencyDecision (succ m) G))
        (pi (center : (Fin (succ m))) (pi (k : Nat)
          (pi (selection : (GraphValuePredicateSelection k m
            (lam (label : Nat)
              (Not (GraphCenterNeighborPredicate m G (finLast m) label)))))
            (pi (r : Nat) (pi (s : Nat)
              (pi (result : (GraphValueRamseyConclusion k
                (graphValueSelectionInducedAdjacency k (succ m) G
                  (fst (graphValuePredicateSelectionWeaken k m
                    (lam (label : Nat)
                      (Not (GraphCenterNeighborPredicate m G (finLast m) label)))
                    selection)))
                (graphValueSelectionInducedSimple k (succ m) G simple
                  (fst (graphValuePredicateSelectionWeaken k m
                    (lam (label : Nat)
                      (Not (GraphCenterNeighborPredicate m G (finLast m) label)))
                    selection)))
                (succ r) s))
                (GraphValueRamseyConclusion (succ m) G simple
                  (succ r) (succ s))))))))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (simple : (GraphSimple (succ m) G))
      (lam (decision : (GraphAdjacencyDecision (succ m) G))
        (lam (center : (Fin (succ m))) (lam (k : Nat)
          (lam (selection : (GraphValuePredicateSelection k m
            (lam (label : Nat)
              (Not (GraphCenterNeighborPredicate m G (finLast m) label)))))
            (lam (r : Nat) (lam (s : Nat)
              (lam (result : (GraphValueRamseyConclusion k
                (graphValueSelectionInducedAdjacency k (succ m) G
                  (fst (graphValuePredicateSelectionWeaken k m
                    (lam (label : Nat)
                      (Not (GraphCenterNeighborPredicate m G (finLast m) label)))
                    selection)))
                (graphValueSelectionInducedSimple k (succ m) G simple
                  (fst (graphValuePredicateSelectionWeaken k m
                    (lam (label : Nat)
                      (Not (GraphCenterNeighborPredicate m G (finLast m) label)))
                    selection)))
                (succ r) s))
                (let (P : NatPredicate :=
                  (lam (label : Nat)
                    (Not (GraphCenterNeighborPredicate m G (finLast m) label))))
                  (let (lifted : (GraphValuePredicateSelection k (succ m) P) :=
                    (graphValuePredicateSelectionWeaken k m P selection))
                    (graphMapTypeSum
                      (GraphValueClique k
                        (graphValueSelectionInducedAdjacency k (succ m) G
                          (fst lifted)) (succ r))
                      (GraphValueIndependentSet k
                        (graphValueSelectionInducedAdjacency k (succ m) G
                          (fst lifted)) s)
                      (GraphValueClique (succ m) G (succ r))
                      (GraphValueIndependentSet (succ m) G (succ s))
                      (lam (clique : (GraphValueClique k
                        (graphValueSelectionInducedAdjacency k (succ m) G
                          (fst lifted)) (succ r)))
                        (inl (Sum (GraphValueClique (succ m) G (succ r))
                          (GraphValueIndependentSet (succ m) G (succ s)))
                          (graphValueSelectionInducedCliqueMap k (succ m) G
                              (fst lifted) (fst (snd lifted)) (succ r) clique)))
                      (lam (independent : (GraphValueIndependentSet k
                        (graphValueSelectionInducedAdjacency k (succ m) G
                          (fst lifted)) s))
                        (inr (Sum (GraphValueClique (succ m) G (succ r))
                          (GraphValueIndependentSet (succ m) G (succ s)))
                          (graphNonNeighborhoodIndependentExtendCenter
                              (succ m) G simple (finLast m) s
                              (graphCenterNonedgeSelectionIndependent m G
                                decision k selection s independent))))
                      result)))))))))))))
)

; A value-respecting empty selection is both a zero-size clique and set.
(def graphValueCliqueZero
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (GraphValueClique n G zero)))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (pair (GraphValueClique n G zero)
      (graphValueSelectionZero n)
      (pair
        (Sigma (injective : (FinInjective zero n
          (graphValueSelectionFunction zero n (graphValueSelectionZero n))))
          (pi (i : (Fin zero)) (pi (j : (Fin zero))
            (pi (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
              (G
                (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) i))
                (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) j)))))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (same : (Eq Nat
            (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) i))
            (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) j))))
            (emptyRec (Eq Nat (finValue zero i) (finValue zero j))
              (finZeroEmpty i)))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
            (emptyRec
              (G
                (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) i))
                (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) j)))
              (finZeroEmpty i)))))))))
)

(def graphValueIndependentZero
  (pi (n : Nat) (pi (G : (GraphAdjacency n)) (GraphValueIndependentSet n G zero)))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (pair (GraphValueIndependentSet n G zero)
      (graphValueSelectionZero n)
      (pair
        (Sigma (injective : (FinInjective zero n
          (graphValueSelectionFunction zero n (graphValueSelectionZero n))))
          (pi (i : (Fin zero)) (pi (j : (Fin zero))
            (pi (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
              (Not (G
                (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) i))
                (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) j))))))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (same : (Eq Nat
            (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) i))
            (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) j))))
            (emptyRec (Eq Nat (finValue zero i) (finValue zero j))
              (finZeroEmpty i)))))
        (lam (i : (Fin zero)) (lam (j : (Fin zero))
          (lam (different : (Not (Eq Nat (finValue zero i) (finValue zero j))))
            (emptyRec
              (Not (G
                (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) i))
                (finValue n (graphValueSelectionFunction zero n (graphValueSelectionZero n) j))))
              (finZeroEmpty i)))))))))
)

; Apply the two recursive hypotheses after splitting the vertices at the last center.
(def graphRamseyCenterStep
  (pi (m : Nat) (pi (G : (GraphAdjacency (succ m)))
    (pi (simple : (GraphSimple (succ m) G))
      (pi (decision : (GraphAdjacencyDecision (succ m) G))
        (pi (r : Nat) (pi (s : Nat)
          (pi (a : Nat) (pi (b : Nat)
            (pi (above : (Lt (add a b) m))
              (pi (neighborIH :
                (pi (H : (GraphAdjacency a))
                  (pi (hSimple : (GraphSimple a H))
                    (pi (hDecision : (GraphAdjacencyDecision a H))
                      (GraphValueRamseyConclusion a H hSimple r (succ s))))))
                (pi (nonedgeIH :
                  (pi (H : (GraphAdjacency b))
                    (pi (hSimple : (GraphSimple b H))
                      (pi (hDecision : (GraphAdjacencyDecision b H))
                        (GraphValueRamseyConclusion b H hSimple (succ r) s)))))
                  (GraphValueRamseyConclusion (succ m) G simple
                    (succ r) (succ s)))))))))))))
  (lam (m : Nat) (lam (G : (GraphAdjacency (succ m)))
    (lam (simple : (GraphSimple (succ m) G))
      (lam (decision : (GraphAdjacencyDecision (succ m) G))
        (lam (r : Nat) (lam (s : Nat)
          (lam (a : Nat) (lam (b : Nat)
            (lam (above : (Lt (add a b) m))
              (lam (neighborIH :
                (pi (H : (GraphAdjacency a))
                  (pi (hSimple : (GraphSimple a H))
                    (pi (hDecision : (GraphAdjacencyDecision a H))
                      (GraphValueRamseyConclusion a H hSimple r (succ s))))))
                (lam (nonedgeIH :
                  (pi (H : (GraphAdjacency b))
                    (pi (hSimple : (GraphSimple b H))
                      (pi (hDecision : (GraphAdjacencyDecision b H))
                        (GraphValueRamseyConclusion b H hSimple (succ r) s)))))
                  (graphMapTypeSum
                    (Lt a (graphCenterNeighborCount m G (finLast m) decision m))
                    (Lt b (graphCenterNonedgeCount m G (finLast m) decision m))
                    (GraphValueClique (succ m) G (succ r))
                    (GraphValueIndependentSet (succ m) G (succ s))
                    (lam (neighborLarge : (Lt a
                      (graphCenterNeighborCount m G (finLast m) decision m)))
                      (let (P : NatPredicate :=
                        (GraphCenterNeighborPredicate m G (finLast m)))
                        (let (selected : (GraphValuePredicateSelection a m P) :=
                          (graphValuePredicateSelectionRestrict
                            (graphCenterNeighborCount m G (finLast m) decision m)
                            m a
                            (leTrans a (succ a)
                              (graphCenterNeighborCount m G (finLast m) decision m)
                              (leSelfSucc a) neighborLarge)
                            P
                            (graphCenterNeighborSelection m G (finLast m) decision)))
                          (graphRamseyNeighborBranch m G simple (finLast m) a
                            selected r s
                            (neighborIH
                              (graphValueSelectionInducedAdjacency a (succ m) G
                                (fst (graphValuePredicateSelectionWeaken a m P selected)))
                              (graphValueSelectionInducedSimple a (succ m) G simple
                                (fst (graphValuePredicateSelectionWeaken a m P selected)))
                              (graphValueSelectionInducedDecision a (succ m) G decision
                                (fst (graphValuePredicateSelectionWeaken a m P selected))))))))
                    (lam (nonedgeLarge : (Lt b
                      (graphCenterNonedgeCount m G (finLast m) decision m)))
                      (let (P : NatPredicate :=
                        (lam (label : Nat)
                          (Not (GraphCenterNeighborPredicate m G (finLast m) label))))
                        (let (selected : (GraphValuePredicateSelection b m P) :=
                          (graphValuePredicateSelectionRestrict
                            (graphCenterNonedgeCount m G (finLast m) decision m)
                            m b
                            (leTrans b (succ b)
                              (graphCenterNonedgeCount m G (finLast m) decision m)
                              (leSelfSucc b) nonedgeLarge)
                            P
                            (graphCenterNonedgeSelection m G (finLast m) decision)))
                          (graphRamseyNonedgeBranch m G simple decision (finLast m) b
                            selected r s
                            (nonedgeIH
                              (graphValueSelectionInducedAdjacency b (succ m) G
                                (fst (graphValuePredicateSelectionWeaken b m P selected)))
                              (graphValueSelectionInducedSimple b (succ m) G simple
                                (fst (graphValuePredicateSelectionWeaken b m P selected)))
                              (graphValueSelectionInducedDecision b (succ m) G decision
                                (fst (graphValuePredicateSelectionWeaken b m P selected))))))))
                    (graphCenterHasLargeSides m G (finLast m) decision a b above))))))))))))))

; Transport one center-splitting step across the recursive bound equation.
(def addTwoLeft
  (pi (n : Nat) (Eq Nat
    (add (succ (succ zero)) n)
    (succ (succ n))))
  (lam (n : Nat)
    (natRec
      (lam (k : Nat) (Eq Nat
        (add (succ (succ zero)) k)
        (succ (succ k))))
      (refl Nat (succ (succ zero)))
      (lam (k : Nat) (lam (ih : (Eq Nat
        (add (succ (succ zero)) k)
        (succ (succ k))))
        (succCong (add (succ (succ zero)) k) (succ (succ k)) ih)))
      n)))

(def graphValueRamseyBoundStep
  (pi (i : Nat) (pi (j : Nat)
    (pi (neighborIH :
      (pi (H : (GraphAdjacency (finiteRamseyBound i (succ j))))
        (pi (hSimple : (GraphSimple (finiteRamseyBound i (succ j)) H))
          (pi (hDecision : (GraphAdjacencyDecision (finiteRamseyBound i (succ j)) H))
            (GraphValueRamseyConclusion (finiteRamseyBound i (succ j)) H hSimple i (succ j))))))
      (pi (nonedgeIH :
        (pi (H : (GraphAdjacency (finiteRamseyBound (succ i) j)))
          (pi (hSimple : (GraphSimple (finiteRamseyBound (succ i) j) H))
            (pi (hDecision : (GraphAdjacencyDecision (finiteRamseyBound (succ i) j) H))
              (GraphValueRamseyConclusion (finiteRamseyBound (succ i) j) H hSimple (succ i) j)))))
        (pi (G : (GraphAdjacency (finiteRamseyBound (succ i) (succ j))))
          (pi (simple : (GraphSimple (finiteRamseyBound (succ i) (succ j)) G))
            (pi (decision : (GraphAdjacencyDecision (finiteRamseyBound (succ i) (succ j)) G))
              (GraphValueRamseyConclusion (finiteRamseyBound (succ i) (succ j)) G simple (succ i) (succ j)))))))))
  (lam (i : Nat) (lam (j : Nat)
    (lam (neighborIH :
      (pi (H : (GraphAdjacency (finiteRamseyBound i (succ j))))
        (pi (hSimple : (GraphSimple (finiteRamseyBound i (succ j)) H))
          (pi (hDecision : (GraphAdjacencyDecision (finiteRamseyBound i (succ j)) H))
            (GraphValueRamseyConclusion (finiteRamseyBound i (succ j)) H hSimple i (succ j))))))
      (lam (nonedgeIH :
        (pi (H : (GraphAdjacency (finiteRamseyBound (succ i) j)))
          (pi (hSimple : (GraphSimple (finiteRamseyBound (succ i) j) H))
            (pi (hDecision : (GraphAdjacencyDecision (finiteRamseyBound (succ i) j) H))
              (GraphValueRamseyConclusion (finiteRamseyBound (succ i) j) H hSimple (succ i) j)))))
        (lam (G : (GraphAdjacency (finiteRamseyBound (succ i) (succ j))))
          (lam (simple : (GraphSimple (finiteRamseyBound (succ i) (succ j)) G))
            (lam (decision : (GraphAdjacencyDecision (finiteRamseyBound (succ i) (succ j)) G))
              (let (a : Nat := (finiteRamseyBound i (succ j)))
                (let (b : Nat := (finiteRamseyBound (succ i) j))
                  (let (centerSize : Nat := (succ (succ (add a b))))
                    (let (P : (pi (n : Nat) (Type 0)) :=
                      (lam (n : Nat)
                        (pi (H : (GraphAdjacency n))
                          (pi (hSimple : (GraphSimple n H))
                            (pi (hDecision : (GraphAdjacencyDecision n H))
                              (GraphValueRamseyConclusion n H hSimple (succ i) (succ j)))))))
                      (transportData P centerSize
                        (finiteRamseyBound (succ i) (succ j))
                        (eqSymm Nat
                          (finiteRamseyBound (succ i) (succ j)) centerSize
                          (eqTrans Nat
                            (finiteRamseyBound (succ i) (succ j))
                            (add (succ (succ zero)) (add a b))
                            centerSize
                            (finiteRamseyBoundStep i j)
                            (addTwoLeft (add a b))))
                        (lam (H : (GraphAdjacency centerSize))
                          (lam (hSimple : (GraphSimple centerSize H))
                            (lam (hDecision : (GraphAdjacencyDecision centerSize H))
                              (graphRamseyCenterStep
                                (succ (add a b)) H hSimple hDecision i j a b
                                (leRefl (succ (add a b))) neighborIH nonedgeIH))))
                        G simple decision)))))))))))))

; Remove the internal value-respect proofs after the Ramsey construction ends.
(def graphValueRamseyForget
  (pi (n : Nat) (pi (G : (GraphAdjacency n))
    (pi (simple : (GraphSimple n G)) (pi (r : Nat) (pi (s : Nat)
      (pi (result : (GraphValueRamseyConclusion n G simple r s))
        (GraphRamseyConclusion n G simple r s)))))))
  (lam (n : Nat) (lam (G : (GraphAdjacency n))
    (lam (simple : (GraphSimple n G)) (lam (r : Nat) (lam (s : Nat)
      (lam (result : (GraphValueRamseyConclusion n G simple r s))
        (graphMapTypeSum
          (GraphValueClique n G r)
          (GraphValueIndependentSet n G s)
          (GraphClique n G r)
          (GraphIndependentSet n G s)
          (lam (clique : (GraphValueClique n G r))
            (inl (Sum (GraphClique n G r) (GraphIndependentSet n G s))
              (graphValueCliqueForget n G r clique)))
          (lam (independent : (GraphValueIndependentSet n G s))
            (inr (Sum (GraphClique n G r) (GraphIndependentSet n G s))
              (graphValueIndependentForget n G s independent)))
          result))))))))

; The recursive property at the bound chosen for each pair of target sizes.
(def GraphValueRamseyAtBound
  (pi (r : Nat) (pi (s : Nat) (Type 0)))
  (lam (r : Nat) (lam (s : Nat)
    (pi (G : (GraphAdjacency (finiteRamseyBound r s)))
      (pi (simple : (GraphSimple (finiteRamseyBound r s) G))
        (pi (decision : (GraphAdjacencyDecision (finiteRamseyBound r s) G))
          (GraphValueRamseyConclusion (finiteRamseyBound r s) G simple r s))))))
)

; The zero clique target makes the entire first row of the recursion immediate.
(def graphValueRamseyZeroRow
  (pi (s : Nat) (GraphValueRamseyAtBound zero s))
  (lam (s : Nat)
    (lam (G : (GraphAdjacency (finiteRamseyBound zero s)))
      (lam (simple : (GraphSimple (finiteRamseyBound zero s) G))
        (lam (decision : (GraphAdjacencyDecision (finiteRamseyBound zero s) G))
          (inl (Sum
            (GraphValueClique (finiteRamseyBound zero s) G zero)
            (GraphValueIndependentSet (finiteRamseyBound zero s) G s))
            (graphValueCliqueZero (finiteRamseyBound zero s) G))))))
)

; For a successor clique target, recurse on the independent target size.
(def graphValueRamseySuccessorRow
  (pi (i : Nat)
    (pi (previousRow : (pi (s : Nat) (GraphValueRamseyAtBound i s)))
      (pi (s : Nat) (GraphValueRamseyAtBound (succ i) s))))
  (lam (i : Nat) (lam (previousRow : (pi (s : Nat) (GraphValueRamseyAtBound i s)))
    (lam (s : Nat)
      (natRec
        (lam (j : Nat) (GraphValueRamseyAtBound (succ i) j))
        (lam (G : (GraphAdjacency (finiteRamseyBound (succ i) zero)))
          (lam (simple : (GraphSimple (finiteRamseyBound (succ i) zero) G))
            (lam (decision : (GraphAdjacencyDecision (finiteRamseyBound (succ i) zero) G))
              (inr (Sum
                (GraphValueClique (finiteRamseyBound (succ i) zero) G (succ i))
                (GraphValueIndependentSet (finiteRamseyBound (succ i) zero) G zero))
                (graphValueIndependentZero (finiteRamseyBound (succ i) zero) G)))))
        (lam (j : Nat) (lam (previousValue : (GraphValueRamseyAtBound (succ i) j))
          (lam (G : (GraphAdjacency (finiteRamseyBound (succ i) (succ j))))
            (lam (simple : (GraphSimple (finiteRamseyBound (succ i) (succ j)) G))
              (lam (decision : (GraphAdjacencyDecision (finiteRamseyBound (succ i) (succ j)) G))
                (graphValueRamseyBoundStep i j
                  (lam (H : (GraphAdjacency (finiteRamseyBound i (succ j))))
                    (lam (hSimple : (GraphSimple (finiteRamseyBound i (succ j)) H))
                      (lam (hDecision : (GraphAdjacencyDecision (finiteRamseyBound i (succ j)) H))
                        (previousRow (succ j) H hSimple hDecision))))
                  (lam (H : (GraphAdjacency (finiteRamseyBound (succ i) j)))
                    (lam (hSimple : (GraphSimple (finiteRamseyBound (succ i) j) H))
                      (lam (hDecision : (GraphAdjacencyDecision (finiteRamseyBound (succ i) j) H))
                        (previousValue H hSimple hDecision))))
                  G simple decision))))))
        s)))
)
)

; The outer induction combines the zero row and every successor row.
(def graphValueRamseyBound
  (pi (r : Nat) (pi (s : Nat) (GraphValueRamseyAtBound r s)))
  (lam (r : Nat) (lam (s : Nat)
    (app
      (natRec
        (lam (i : Nat) (pi (j : Nat) (GraphValueRamseyAtBound i j)))
        graphValueRamseyZeroRow
        (lam (i : Nat)
          (lam (previousRow : (pi (j : Nat) (GraphValueRamseyAtBound i j)))
            (graphValueRamseySuccessorRow i previousRow)))
        r)
      s)))
)

; The finite Ramsey theorem with the recursive bound as its witness N.
(def finiteRamseyTheorem
  (pi (r : Nat) (pi (s : Nat) (FiniteRamseyStatement r s)))
  (lam (r : Nat) (lam (s : Nat)
    (lam (rPositive : (Lt zero r))
      (lam (sPositive : (Lt zero s))
        (pair (Sigma (N : Nat)
          (pi (G : (GraphAdjacency N))
            (pi (simple : (GraphSimple N G))
              (pi (decision : (GraphAdjacencyDecision N G))
                (GraphRamseyConclusion N G simple r s)))))
          (finiteRamseyBound r s)
          (lam (G : (GraphAdjacency (finiteRamseyBound r s)))
            (lam (simple : (GraphSimple (finiteRamseyBound r s) G))
              (lam (decision : (GraphAdjacencyDecision (finiteRamseyBound r s) G))
                (graphValueRamseyForget
                  (finiteRamseyBound r s) G simple r s
                  (graphValueRamseyBound r s G simple decision))))))))))
)
