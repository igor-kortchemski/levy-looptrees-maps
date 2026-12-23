module

public import LevyMaps.Proofs.Theorem12.CodeSpace
public import LevyMaps.Proofs.Theorem12.MapCorners
public import LevyMaps.Proofs.Theorem12.Separation

/-!
# Labelled trees as codes of maps
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

/-- A labelled tree and a sign: the data that code a map. -/
structure TreeCode where
  /-- The labelled tree. -/
  tree : WellLabelledPlaneTree
  /-- The sign. -/
  sign : Bool

instance TreeCode.measurableSpace : MeasurableSpace TreeCode := ⊤

instance TreeCode.measurableSingletonClass : MeasurableSingletonClass TreeCode := ⟨fun _ => trivial⟩

/-- The number of vertices of the tree. -/
def TreeCode.size (t : TreeCode) : ℕ := t.tree.tree.size

/-- The word of the tree: the numbers of children in depth-first order. -/
def TreeCode.word (t : TreeCode) : ℕ → ℕ := treeWord t.tree.tree

/-- The labels of the vertices in depth-first order, and `0` after the last one. -/
noncomputable def TreeCode.label (t : TreeCode) (i : ℕ) : ℤ :=
  if h : i < t.tree.tree.size then t.tree.label (t.tree.tree.dfsEquiv ⟨i, h⟩) else 0

open scoped Classical in
/-- The map coded by a labelled tree, with distances divided by `√(2 r)`. -/
noncomputable def TreeCode.space (r : ℝ) (t : TreeCode) : MeasuredGHSpace.{0} :=
  if h : 2 ≤ t.tree.tree.size ∧ 0 < r then
    MeasuredGHSpace.scale (√(2 * r))⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos h.2)))
      (mapSpace (bdgjsMap h.1 ⟨t.tree, rfl, rfl⟩ t.sign).1)
  else codeSpace 0

/-- The numbers `d i j` are distances in the map between vertices listed by the positions of the tree: they satisfy
the usual upper bound in terms of the labels and the lower bound outside closed intervals, and the map is close to
the space coded by a pseudo-distance close to `d`. -/
structure TreeCode.IsCornerDist (t : TreeCode) (d : ℕ → ℕ → ℕ) : Prop where
  self : ∀ i, d i i = 0
  comm : ∀ i j, d i j = d j i
  triangle : ∀ i j l, d i l ≤ d i j + d j l
  le_label : ∀ i j, i ≤ j → j ≤ t.size → ∀ m : ℤ, (∀ l, i ≤ l → l ≤ j → m ≤ t.label l) →
    (d i j : ℤ) ≤ t.label i + t.label j - 2 * m + 2
  label_le : ∀ p q, p ≤ q → q < t.size → ClosedInterval (wordWalk t.word) t.size p q →
    ∀ i l, p ≤ i → i ≤ q → l < t.size → (l < p ∨ q < l) → t.label i - max (t.label p) (t.label q) ≤ (d i l : ℤ)
  dist_codeSpace_le : ∀ r : ℝ, 0 < r → ∀ δ κ : ℝ, 0 < κ →
    (∀ b ≤ t.size, |(zeroCount t.word b : ℝ) / zeroCount t.word t.size - b / t.size| ≤ κ) →
    ∀ c ∈ pseudometricCodes, (∀ s u : I, |(s : ℝ) - u| ≤ 2 * κ + 2 / t.size → c (s, u) ≤ δ) →
      (∀ i < t.size, ∀ l < t.size, ∀ s u : I, (s : ℝ) = i / t.size → (u : ℝ) = l / t.size →
        |(d i l : ℝ) / √(2 * r) - c (s, u)| ≤ δ) →
      dist (t.space r) (codeSpace c) ≤ 10 * (δ + (√(2 * r))⁻¹ + 1 / zeroCount t.word t.size)

end LevyMaps
