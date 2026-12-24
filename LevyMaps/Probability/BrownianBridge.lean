module

public import LevyMaps.Analysis.BridgeVariance
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# A bridge obtained from a Brownian motion

Given an actual Brownian motion `B`, the process `B t - t * B 1` on `[0,1]`
is the standard bridge used for the labels in Section 2.2 of the paper. These results
construct the bridge from a given Brownian motion.
-/

@[expose] public section

namespace LevyMaps.BrownianBridge

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The pinned process; the bridge interpretation concerns times between zero and one. -/
def bridge (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := B t ω - (t : ℝ) * B 1 ω

omit [MeasurableSpace Ω] in
@[simp]
theorem bridge_one (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : bridge B 1 ω = 0 := by
  simp [bridge]

theorem bridge_zero_ae (hB : IsPreBrownianReal B P) : ∀ᵐ ω ∂P, bridge B 0 ω = 0 := by
  simpa only [bridge, NNReal.coe_zero, zero_mul, sub_zero] using hB.eval_zero_ae_eq_zero

/-- Gaussianity is obtained from linear combinations of the same Brownian evaluations. -/
theorem isGaussianProcess_bridge (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (bridge B) P := by
  apply hB.isGaussianProcess.of_isGaussianProcess
  intro t
  refine ⟨{t, 1},
    { toFun := fun x => x ⟨t, by simp⟩ - (t : ℝ) * x ⟨1, by simp⟩
      map_add' := ?_
      map_smul' := ?_ }, ?_⟩
  · intro x y
    simp only [Pi.add_apply]
    ring
  · intro c x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  · simp [bridge]

/-- Every bridge coordinate has mean zero. -/
theorem integral_bridge (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, bridge B t ω ∂P = 0 := by
  unfold bridge
  rw [integral_sub (hB.integrable_eval t) ((hB.integrable_eval 1).const_mul (t : ℝ)),
    integral_const_mul, hB.integral_eval, hB.integral_eval, mul_zero, sub_zero]

/-- The actual covariance is the standard unit-bridge kernel. -/
theorem covariance_bridge (hB : IsPreBrownianReal B P) {s t : ℝ≥0}
    (hs : s ≤ 1) (ht : t ≤ 1) :
    cov[bridge B s, bridge B t; P] =
      BridgeVariance.unitBridgeCovariance (s : ℝ) (t : ℝ) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hmem (u : ℝ≥0) := (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  unfold bridge
  rw [covariance_fun_sub_fun_sub (hmem s) ((hmem 1).const_mul (s : ℝ))
    (hmem t) ((hmem 1).const_mul (t : ℝ))]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    hB.covariance_fun_eval, NNReal.coe_min, NNReal.coe_one,
    BridgeVariance.unitBridgeCovariance]
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  rw [min_eq_left hs', min_eq_right ht', min_self]
  ring

/-- The variance is precisely the deterministic duration-one formula. -/
theorem variance_bridge (hB : IsPreBrownianReal B P) {t : ℝ≥0} (ht : t ≤ 1) :
    Var[bridge B t; P] = BridgeVariance.bridgeVariance 1 (t : ℝ) := by
  rw [← covariance_self ((isGaussianProcess_bridge hB).hasGaussianLaw_eval t).aemeasurable,
    covariance_bridge hB ht ht]
  simp only [BridgeVariance.unitBridgeCovariance, min_self, BridgeVariance.bridgeVariance,
    div_one]
  ring

/-- A Brownian motion with continuous paths gives a bridge with continuous paths. -/
theorem continuous_bridge_ae (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => bridge B t ω) := by
  filter_upwards [hB.cont] with ω hω
  exact hω.sub (continuous_subtype_val.mul continuous_const)

/-- Diffusive duration scaling, extended algebraically by zero at duration zero. -/
noncomputable def scaledBridge (B : ℝ≥0 → Ω → ℝ) (ell r : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (ell : ℝ) * bridge B (r / ell) ω

omit [MeasurableSpace Ω] in
@[simp]
theorem scaledBridge_zero_duration (B : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) :
    scaledBridge B 0 r ω = 0 := by
  simp [scaledBridge]

/-- Deterministic duration scaling preserves joint Gaussianity. -/
theorem isGaussianProcess_scaledBridge (hB : IsPreBrownianReal B P) (ell : ℝ≥0) :
    IsGaussianProcess (scaledBridge B ell) P := by
  apply (isGaussianProcess_bridge hB).of_isGaussianProcess
  intro r
  refine ⟨{r / ell},
    { toFun := fun x => Real.sqrt (ell : ℝ) * x ⟨r / ell, by simp⟩
      map_add' := ?_
      map_smul' := ?_ }, ?_⟩
  · intro x y
    simp only [Pi.add_apply]
    ring
  · intro c x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  · simp [scaledBridge]

/-- The scaled bridge of duration `ell` has variance `r (ell - r) / ell` at time `r`. -/
theorem variance_scaledBridge (hB : IsPreBrownianReal B P) {ell r : ℝ≥0}
    (hell : 0 < ell) (hr : r ≤ ell) :
    Var[scaledBridge B ell r; P] = BridgeVariance.bridgeVariance (ell : ℝ) (r : ℝ) := by
  have hratio : r / ell ≤ 1 := (div_le_one₀ hell).mpr hr
  unfold scaledBridge
  rw [variance_const_mul, variance_bridge hB hratio]
  change (Real.sqrt (ell : ℝ)) ^ 2 * BridgeVariance.bridgeVariance 1 (r / ell : ℝ≥0) = _
  calc
    _ = (ell : ℝ) * BridgeVariance.bridgeVariance 1 (r / ell : ℝ≥0) :=
      congrArg (fun z : ℝ => z * BridgeVariance.bridgeVariance 1 (r / ell : ℝ≥0))
        (Real.sq_sqrt ell.property)
    _ = _ := by
      simp only [BridgeVariance.bridgeVariance, NNReal.coe_div, div_one]
      have hell' : (ell : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hell)
      field_simp [hell']

/-- The variance of the scaled bridge is at most the distance from `0` to `r` on the cycle of length `ell`. -/
theorem variance_scaledBridge_le_cycleDist (hB : IsPreBrownianReal B P) {ell r : ℝ≥0}
    (hell : 0 < ell) (hr : r ≤ ell) :
    Var[scaledBridge B ell r; P] ≤ CycleDistance.cycleDist (ell : ℝ) 0 (r : ℝ) := by
  rw [variance_scaledBridge hB hell hr]
  apply BridgeVariance.bridgeVariance_le_cycleDist
  · exact_mod_cast hell
  · exact ⟨r.property, by exact_mod_cast hr⟩

end LevyMaps.BrownianBridge
