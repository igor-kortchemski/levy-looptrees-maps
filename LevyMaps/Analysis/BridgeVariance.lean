module

public import LevyMaps.Geometry.CycleDistance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Deterministic Brownian-bridge covariance arithmetic

These are the algebraic identities and inequalities on the variance of the labels
used in Section 2.2 of the paper. They do not construct a Gaussian process or assert an
expectation identity. The duration-zero formulas below are explicit algebraic
conventions; the probabilistic duration-scaling interpretation requires a
strictly positive duration.
-/

@[expose] public section

namespace LevyMaps.BridgeVariance

/-- Covariance kernel of the standard unit-duration bridge, as a real formula. -/
def unitBridgeCovariance (s t : ℝ) : ℝ := min s t - s * t

/-- The kernel obtained by diffusive rescaling to duration `ℓ`. At `ℓ = 0`
this algebraic formula is zero; no duration-zero Gaussian construction is inferred. -/
noncomputable def bridgeCovariance (ℓ s t : ℝ) : ℝ :=
  ℓ * unitBridgeCovariance (s / ℓ) (t / ℓ)

/-- The variance formula, totalized to zero at duration zero. -/
noncomputable def bridgeVariance (ℓ r : ℝ) : ℝ := r * (ℓ - r) / ℓ

@[simp]
theorem bridgeCovariance_zero_duration (s t : ℝ) : bridgeCovariance 0 s t = 0 := by
  simp [bridgeCovariance]

@[simp]
theorem bridgeVariance_zero_duration (r : ℝ) : bridgeVariance 0 r = 0 := by
  simp [bridgeVariance]

/-- Rescaling the unit bridge kernel gives its standard duration-`ℓ` form. -/
theorem bridgeCovariance_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (s t : ℝ) :
    bridgeCovariance ℓ s t = min s t - s * t / ℓ := by
  rw [bridgeCovariance, unitBridgeCovariance, min_div_div_right hℓ.le]
  field_simp [ne_of_gt hℓ]

/-- Multiplying both bridge values by `sqrt ℓ` has covariance multiplier `ℓ`. -/
theorem sqrt_scaled_covariance {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (s t : ℝ) :
    (Real.sqrt ℓ * Real.sqrt ℓ) * unitBridgeCovariance (s / ℓ) (t / ℓ) =
      bridgeCovariance ℓ s t := by
  rw [Real.mul_self_sqrt hℓ]
  rfl

/-- On the diagonal, the covariance formula is the displayed variance formula. -/
theorem bridgeCovariance_self {ℓ : ℝ} (hℓ : 0 < ℓ) (r : ℝ) :
    bridgeCovariance ℓ r r = bridgeVariance ℓ r := by
  rw [bridgeCovariance_eq hℓ, min_self, bridgeVariance]
  field_simp [ne_of_gt hℓ]

@[simp]
theorem bridgeVariance_zero (ℓ : ℝ) : bridgeVariance ℓ 0 = 0 := by
  simp [bridgeVariance]

@[simp]
theorem bridgeVariance_endpoint (ℓ : ℝ) : bridgeVariance ℓ ℓ = 0 := by
  simp [bridgeVariance]

/-- Reversing a bridge coordinate preserves its variance. -/
theorem bridgeVariance_reverse (ℓ r : ℝ) :
    bridgeVariance ℓ (ℓ - r) = bridgeVariance ℓ r := by
  simp only [bridgeVariance, sub_sub_cancel]
  ring

theorem bridgeVariance_nonneg {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : r ∈ Set.Icc 0 ℓ) :
    0 ≤ bridgeVariance ℓ r :=
  div_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) hℓ.le

theorem bridgeVariance_le_left {ℓ r : ℝ} (hℓ : 0 < ℓ) :
    bridgeVariance ℓ r ≤ r := by
  apply (div_le_iff₀ hℓ).2
  nlinarith [sq_nonneg r]

theorem bridgeVariance_le_right {ℓ r : ℝ} (hℓ : 0 < ℓ) :
    bridgeVariance ℓ r ≤ ℓ - r := by
  apply (div_le_iff₀ hℓ).2
  nlinarith [sq_nonneg (ℓ - r)]

/-- The deterministic variance bound in the paper, with both short-arc bounds. -/
theorem bridgeVariance_bounds {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : r ∈ Set.Icc 0 ℓ) :
    0 ≤ bridgeVariance ℓ r ∧ bridgeVariance ℓ r ≤ min r (ℓ - r) :=
  ⟨bridgeVariance_nonneg hℓ hr,
    le_min (bridgeVariance_le_left hℓ) (bridgeVariance_le_right hℓ)⟩

/-- The displayed minimum is exactly the cycle distance from the root coordinate. -/
theorem cycleDist_zero_eq {ℓ r : ℝ} (hr : r ∈ Set.Icc 0 ℓ) :
    CycleDistance.cycleDist ℓ 0 r = min r (ℓ - r) := by
  simp [CycleDistance.cycleDist, abs_of_nonneg hr.1]

/-- The algebraic variance is bounded by the cycle distance used in the labels. -/
theorem bridgeVariance_le_cycleDist {ℓ r : ℝ} (hℓ : 0 < ℓ)
    (hr : r ∈ Set.Icc 0 ℓ) :
    bridgeVariance ℓ r ≤ CycleDistance.cycleDist ℓ 0 r := by
  rw [cycleDist_zero_eq hr]
  exact (bridgeVariance_bounds hℓ hr).2

/-- For coordinates in the bridge interval the covariance is nonnegative. -/
theorem bridgeCovariance_nonneg {ℓ s t : ℝ} (hℓ : 0 < ℓ)
    (hs : s ∈ Set.Icc 0 ℓ) (ht : t ∈ Set.Icc 0 ℓ) :
    0 ≤ bridgeCovariance ℓ s t := by
  rw [bridgeCovariance_eq hℓ]
  apply sub_nonneg.mpr
  apply le_min
  · apply (div_le_iff₀ hℓ).2
    exact mul_le_mul_of_nonneg_left ht.2 hs.1
  · apply (div_le_iff₀ hℓ).2
    nlinarith [mul_le_mul_of_nonneg_left hs.2 ht.1]

/-- The covariance is at most the smaller coordinate. -/
theorem bridgeCovariance_le_min {ℓ s t : ℝ} (hℓ : 0 < ℓ)
    (hs : s ∈ Set.Icc 0 ℓ) (ht : t ∈ Set.Icc 0 ℓ) :
    bridgeCovariance ℓ s t ≤ min s t := by
  rw [bridgeCovariance_eq hℓ]
  exact sub_le_self _ (div_nonneg (mul_nonneg hs.1 ht.1) hℓ.le)

end LevyMaps.BridgeVariance
