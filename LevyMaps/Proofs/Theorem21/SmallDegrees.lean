module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Theorem12.RotatedCosts
public import LevyMaps.Proofs.Theorem12.RecordErrors

/-!
# Small degrees: energy, bias and errors
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

/-- The sum of `k (k - 1)` over the letters at most `B`. -/
def smallDegreeEnergy {m : ℕ} (B : ℕ) (x : Fin m → ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => x i ≤ B), (x i : ℝ) * ((x i : ℝ) - 1)

/-- The sum over the child slots, for the letters at most `B`, of the excess of the distance over its linear mean. -/
def smallSlotBias {m : ℕ} (a : ℝ) (B : ℕ) (x : Fin m → ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => x i ≤ B),
    ((x i : ℝ) - (if Odd (x i) then 1 else 0) - a * (x i : ℝ) * ((x i : ℝ) - 1)) / 4

/-- The error in replacing the distance at a slot by its linear mean with parity parameter `a`. -/
def slotError (a : ℝ) (q : ℕ × ℕ) : ℝ :=
  distanceTerm q.1 (q.2 : ℝ) - (a / 2) * q.2

/-- The total error of the letters at most `B` between two positions of a word. -/
def smallParityError (a : ℝ) (B : ℕ) (w : ℕ → ℕ) (s t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, if w i ≤ B then
    distanceTerm (w i) (residualGap w s t i) - (a / 2) * residualGap w s t i else 0

end LevyMaps
