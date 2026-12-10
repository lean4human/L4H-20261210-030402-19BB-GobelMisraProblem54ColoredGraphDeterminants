import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Relation

/-- Off-diagonal edges are undirected. The diagonal colors encode the vertex loops. -/
structure GobelMisraColoredGraph (V E : Type) (n : ℕ) where
  vertexColor : Fin n → V
  edgeColor : Fin n → Fin n → Option E
  edgeColor_symm : ∀ i j, edgeColor i j = edgeColor j i
  edgeColor_diag : ∀ i, edgeColor i i = none

/-- Entries in the shared polynomial ring on the disjoint vertex and edge palettes. -/
noncomputable def GobelMisraColoredGraph.concentration {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (V ⊕ E) ℤ) :=
  fun i j =>
    if i = j then MvPolynomial.X (Sum.inl (G.vertexColor i))
    else match G.edgeColor i j with
      | none => 0
      | some color => MvPolynomial.X (Sum.inr color)

/-- Each selected edge is represented once by its increasing pair of endpoints. -/
def GobelMisraColoredGraph.coverAdj {n : ℕ} (edges : Finset (Fin n × Fin n))
    (i j : Fin n) : Prop :=
  (i, j) ∈ edges ∨ (j, i) ∈ edges

noncomputable def GobelMisraColoredGraph.coverDegree {n : ℕ}
    (edges : Finset (Fin n × Fin n)) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (GobelMisraColoredGraph.coverAdj edges i)).card

/-- The spanning subgraph has only isolated vertices, single edges, and simple cycles. -/
def GobelMisraColoredGraph.IsCover {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (edges : Finset (Fin n × Fin n)) : Prop :=
  (∀ edge ∈ edges, edge.1 < edge.2 ∧ (G.edgeColor edge.1 edge.2).isSome = true) ∧
  (∀ i, GobelMisraColoredGraph.coverDegree edges i ≤ 2) ∧
  (∀ edge ∈ edges, GobelMisraColoredGraph.coverDegree edges edge.1 = 1 ↔
    GobelMisraColoredGraph.coverDegree edges edge.2 = 1)

/-- The least vertex of each connected component, including isolated vertices. -/
noncomputable def GobelMisraColoredGraph.componentRoots {n : ℕ}
    (edges : Finset (Fin n × Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    ∀ j, Relation.ReflTransGen (GobelMisraColoredGraph.coverAdj edges) i j → i ≤ j

/-- Isolated vertices contribute one vertex variable, single edges contribute their edge
variable twice, and edges on cycles contribute their edge variable once. -/
noncomputable def GobelMisraColoredGraph.coverExponent {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (edges : Finset (Fin n × Fin n)) :
    (V ⊕ E) → ℕ := by
  classical
  exact fun
    | Sum.inl color => (Finset.univ.filter fun i =>
        GobelMisraColoredGraph.coverDegree edges i = 0 ∧ G.vertexColor i = color).card
    | Sum.inr color => edges.sum fun edge =>
        if G.edgeColor edge.1 edge.2 = some color then
          if GobelMisraColoredGraph.coverDegree edges edge.1 = 1 then 2 else 1
        else 0

/-- Signed count of covers with a prescribed color exponent profile. -/
noncomputable def GobelMisraColoredGraph.coverCount {V E : Type} {n : ℕ}
    (G : GobelMisraColoredGraph V E n) (exponent : (V ⊕ E) → ℕ) : ℤ := by
  classical
  let covers := (Finset.univ : Finset (Fin n × Fin n)).powerset.filter fun edges =>
    G.IsCover edges ∧ G.coverExponent edges = exponent
  exact covers.sum fun edges =>
    let roots := GobelMisraColoredGraph.componentRoots edges
    let cycleRoots := roots.filter fun i => GobelMisraColoredGraph.coverDegree edges i = 2
    (-1 : ℤ) ^ (n - roots.card) * (2 : ℤ) ^ cycleRoots.card

/-- A structural and coloring criterion for the general question in Problem 5.4. -/
def wishpool_target_prop : Prop :=
  ∀ (V E : Type) (n₁ n₂ : ℕ) (G₁ : GobelMisraColoredGraph V E n₁)
    (G₂ : GobelMisraColoredGraph V E n₂),
    ((G₁.concentration).det = (G₂.concentration).det ↔
      ∀ exponent : (V ⊕ E) → ℕ, G₁.coverCount exponent = G₂.coverCount exponent)
