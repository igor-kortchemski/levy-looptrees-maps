module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Statements.MapDefinitions
public import LevyMaps.Proofs.Theorem12.TreeCode
public import LevyMaps.Proofs.Theorem12.GridPath
public import LevyMaps.Proofs.Theorem12.WordPath

/-!
# The code of a map: path, labels and distances

A map with `n` edges is coded by a labelled tree with `n + 1` vertices. This file defines the rescaled path, labels and graph
distances of a map, and the limits in law of these three objects along subsequences.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
  BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

/-! ### The code of a map -/

/-- A map has at least one edge, since it has a distinguished vertex and a vertex is an orbit of half-edges. -/
theorem PointedMap.one_le_edges {n : ℕ} (m : PointedMap n) : 1 ≤ n := by
  obtain ⟨R, _⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective m
  cases n with
  | zero => exact Quotient.inductionOn R.point fun d => Fin.elim0 d
  | succ n => omega

/-- A map has at least one vertex. -/
theorem PointedMap.one_le_vertexCount {n : ℕ} (m : PointedMap n) : 1 ≤ orientedVertexCount m := by
  classical
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective m
  rw [← hR, orientedVertexCount_ofRaw]
  exact Nat.card_pos_iff.mpr ⟨⟨R.point⟩, inferInstance⟩

/-- The map, with its number of vertices recorded in the type. -/
def PointedMap.cell {n : ℕ} (m : PointedMap n) : OrientedPointedMapCell (n + 1) (orientedVertexCount m - 1) :=
  ⟨m, (Nat.sub_add_cancel m.one_le_vertexCount).symm⟩

/-- The labelled tree with `n + 1` vertices, and the sign, that code a map with `n` edges in the bijection of
Section 2.1. The map is recovered from them by `bdgjsMap`. -/
def PointedMap.treeCode {n : ℕ} (m : PointedMap n) : TreeCode :=
  ⟨(bdgjsTree (Nat.succ_le_succ m.one_le_edges) m.cell).1, bdgjsSign (Nat.succ_le_succ m.one_le_edges) m.cell⟩

/-- A representative of the map by permutations of the half-edges. The distances defined below do not depend on
its choice. -/
def PointedMap.raw {n : ℕ} (m : PointedMap n) : RawOrientedPointedMap n :=
  Classical.choose (OrientedRootedPointedBipartiteMap.ofRaw_surjective m)

/-- The vertex of the map at the position `i` of the tree in depth-first order: the origin of the edge that the
bijection draws from the `i`-th corner. The tree with `n + 1` vertices has the positions `0, …, n`; the position
`n`, and every later one, is sent to the vertex of the position `0`, where the contour closes. The distinguished
vertex of the map is the vertex of no position. -/
def PointedMap.cornerVertex {n : ℕ} (m : PointedMap n) (i : ℕ) : OrbitClass m.raw.rotation.vertex :=
  orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw
    ⟨if i < n then i else 0, by have := m.one_le_edges; split <;> omega⟩)

/-- The graph distance in the map between the vertices of the positions `i` and `j`. -/
def PointedMap.cornerDist {n : ℕ} (m : PointedMap n) (i j : ℕ) : ℕ :=
  (mapSimpleGraph m.raw.rotation).dist (m.cornerVertex i) (m.cornerVertex j)

/-- A path, labels, and a function on the square. -/
abbrev MapCode : Type := (D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)

/-- The rescaled code of a map with `n` edges: the path of its tree divided by `r`, the labels divided by `√(2 r)`,
and the graph distances of the map divided by `√(2 r)`. The position `i` is at the time `i / (n + 1)`; the labels and
the distances are interpolated between these times. -/
def PointedMap.code {n : ℕ} (r : ℝ) (m : PointedMap n) : MapCode :=
  ((wordPath (n + 1) r m.treeCode.word, gridPath (n + 1) fun i => (m.treeCode.label i : ℝ) / √(2 * r)),
    gridMatrix (n + 1) fun i j => (m.cornerDist i j : ℝ) / √(2 * r))

/-- The law of the rescaled code of a random map. -/
def mapCodeLaw {n : ℕ} (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ] (r : ℝ) : ProbabilityMeasure MapCode :=
  ⟨μ.map (PointedMap.code r), inferInstance⟩

/-- `Λ` is the limit in law, along the subsequence `φ`, of the rescaled path, labels and distances of the maps with
laws `μ k`. The distances are the graph distances of the maps themselves. This is the convergence of Theorem 2.3(2),
jointly with the path and the labels, with a correction. In the paper each vertex is listed once and the distinguished
vertex comes first. The distances then have no continuous limit near time `0` in general, since the distinguished vertex
is far from the root of the tree. Here the vertices are listed by the positions of the tree, as the labels are, so with
repetitions, and the distinguished vertex is not in the list.

The definition alone does not require `r` to be positive or to tend to infinity; the theorems below assume it. -/
def IsJointMapLimit {N : ℕ → ℕ} (μ : ∀ k, Measure (PointedMap (N k))) [∀ k, IsProbabilityMeasure (μ k)] (r : ℕ → ℝ)
    (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode) : Prop :=
  StrictMono φ ∧ Tendsto (fun j => mapCodeLaw (μ (φ j)) (r (φ j))) atTop (𝓝 Λ)

end LevyMaps
