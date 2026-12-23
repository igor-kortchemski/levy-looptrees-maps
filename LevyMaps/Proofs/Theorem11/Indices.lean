module

public import LevyMaps.Statements.Definitions
public import LevyMaps.Analysis.BlumenthalGetoorBounds

/-!
# Proof of the bounds on the indices
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory

/-- The Lévy measure of an admissible triple is carried by the positive numbers. -/
theorem LevyTriple.Admissible.ae_pos {T : LevyTriple} (hT : T.Admissible) : ∀ᵐ r ∂T.π, 0 < r := by
  have h : ∀ᵐ r ∂T.π, r ∉ Iic (0 : ℝ) := measure_eq_zero_iff_ae_notMem.mp hT.measure_Iic_zero
  filter_upwards [h] with r hr
  exact not_le.mp hr

theorem index_bounds_aux {T : LevyTriple} (hT : T.Admissible) :
    1 ≤ BlumenthalGetoor.lowerIndex T.psi ∧
      BlumenthalGetoor.lowerIndex T.psi ≤ BlumenthalGetoor.upperIndex T.psi ∧
      BlumenthalGetoor.upperIndex T.psi ≤ 2 :=
  _root_.LevyMaps.BlumenthalGetoorBounds.triplet_indices_bounds (hT.ae_pos.mono fun _ h => h.le) hT.integrable_min T.d
    hT.beta_nonneg hT.infinite_variation

end LevyMaps
