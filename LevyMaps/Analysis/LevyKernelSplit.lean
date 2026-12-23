module

public import LevyMaps.Analysis.LaplaceExponent
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp

/-!
# Small-jump and tail decomposition of the Lévy control integral

This identifies the integral of the linear-quadratic truncation with the two
restricted moments used in the proof of Lemma 5.2. The measures may be
infinite and need only be almost everywhere nonnegative with the original
weighted integrability condition. Restricted moment integrability is proved.
-/

@[expose] public section

namespace LevyMaps.LevyKernelSplit

open MeasureTheory Set LevyKernel LaplaceExponent

/-- Below the cutoff, the truncation is the squared scaled jump size. -/
theorem truncation_div_of_le {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (hrx : r ≤ x) :
    truncation (r / x) = r ^ 2 / x ^ 2 := by
  have hu0 : 0 ≤ r / x := div_nonneg hr hx.le
  have hu1 : r / x ≤ 1 := (div_le_one hx).2 hrx
  have hs : (r / x) ^ 2 ≤ r / x := by
    have h := mul_nonneg hu0 (sub_nonneg.mpr hu1)
    nlinarith
  rw [truncation, min_eq_right hs, div_pow]

/-- Above the cutoff, the truncation is the linearly scaled jump size. -/
theorem truncation_div_of_ge {x r : ℝ} (hx : 0 < x) (hxr : x ≤ r) :
    truncation (r / x) = r / x := by
  have hu1 : 1 ≤ r / x := (one_le_div hx).2 hxr
  have hs : r / x ≤ (r / x) ^ 2 := by
    have h := mul_nonneg (show 0 ≤ r / x by linarith) (show 0 ≤ r / x - 1 by linarith)
    nlinarith
  rw [truncation, min_eq_left hs]

/-- Pointwise cutoff decomposition, also valid at jump size zero. -/
theorem truncation_div_eq_split {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) :
    truncation (r / x) =
      (Ioc 0 x).indicator (fun r : ℝ => r ^ 2 / x ^ 2) r +
        (Ioi x).indicator (fun r : ℝ => r / x) r := by
  by_cases hr0 : r = 0
  · subst r
    simp [truncation, Set.indicator]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    by_cases hrx : r ≤ x
    · have hsmall : r ∈ Ioc 0 x := ⟨hrpos, hrx⟩
      have hlarge : r ∉ Ioi x := not_lt.mpr hrx
      rw [indicator_of_mem hsmall, indicator_of_notMem hlarge, add_zero]
      exact truncation_div_of_le hx hr hrx
    · have hlarge : r ∈ Ioi x := lt_of_not_ge hrx
      have hsmall : r ∉ Ioc 0 x := fun h => hrx h.2
      rw [indicator_of_notMem hsmall, indicator_of_mem hlarge, zero_add]
      exact truncation_div_of_ge hx hlarge.le

/-- The scaled truncation remains integrable for every positive cutoff. -/
theorem integrable_truncation_div {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    Integrable (fun r => truncation (r / x)) μ := by
  simpa only [div_eq_mul_inv, mul_comm] using
    integrable_truncation_mul (inv_nonneg.mpr hx.le) hsupport hint

/-- Weighted Lévy integrability supplies the full small-jump second moment. -/
theorem integrableOn_sq_small {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    IntegrableOn (fun r : ℝ => r ^ 2) (Ioc 0 x) μ := by
  have hq := integrable_truncation_div hx hsupport hint
  have hs : IntegrableOn (fun r : ℝ => x ^ 2 * truncation (r / x)) (Ioc 0 x) μ :=
    hq.integrableOn.const_mul (x ^ 2)
  apply hs.congr_fun ?_ measurableSet_Ioc
  intro r hr
  change x ^ 2 * truncation (r / x) = r ^ 2
  rw [truncation_div_of_le hx hr.1.le hr.2]
  field_simp [ne_of_gt hx]

/-- Weighted Lévy integrability supplies the full large-jump first moment. -/
theorem integrableOn_id_tail {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    IntegrableOn (fun r : ℝ => r) (Ioi x) μ := by
  have hq := integrable_truncation_div hx hsupport hint
  have hs : IntegrableOn (fun r : ℝ => x * truncation (r / x)) (Ioi x) μ :=
    hq.integrableOn.const_mul x
  apply hs.congr_fun ?_ measurableSet_Ioi
  intro r hr
  change x * truncation (r / x) = r
  rw [truncation_div_of_ge hx hr.le]
  field_simp [ne_of_gt hx]

/-- Exact identification of the two restricted moments in the paper's analytic control. -/
theorem integral_truncation_div_split {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    (∫ r, truncation (r / x) ∂μ) =
      (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) +
        x⁻¹ * (∫ r in Ioi x, r ∂μ) := by
  have hsmallOn : IntegrableOn (fun r : ℝ => r ^ 2 / x ^ 2) (Ioc 0 x) μ :=
    (integrableOn_sq_small hx hsupport hint).div_const (x ^ 2)
  have hlargeOn : IntegrableOn (fun r : ℝ => r / x) (Ioi x) μ :=
    (integrableOn_id_tail hx hsupport hint).div_const x
  calc
    (∫ r, truncation (r / x) ∂μ) =
        ∫ r, (Ioc 0 x).indicator (fun r : ℝ => r ^ 2 / x ^ 2) r +
          (Ioi x).indicator (fun r : ℝ => r / x) r ∂μ := by
      apply integral_congr_ae
      filter_upwards [hsupport] with r hr
      exact truncation_div_eq_split hx hr
    _ = (∫ r, (Ioc 0 x).indicator (fun r : ℝ => r ^ 2 / x ^ 2) r ∂μ) +
        (∫ r, (Ioi x).indicator (fun r : ℝ => r / x) r ∂μ) :=
      integral_add (hsmallOn.integrable_indicator measurableSet_Ioc)
        (hlargeOn.integrable_indicator measurableSet_Ioi)
    _ = (∫ r in Ioc 0 x, r ^ 2 / x ^ 2 ∂μ) +
        (∫ r in Ioi x, r / x ∂μ) := by
      rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi]
    _ = (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) +
        x⁻¹ * (∫ r in Ioi x, r ∂μ) := by
      rw [integral_div, integral_div]
      simp only [div_eq_mul_inv, mul_comm]

/-- The pointwise kernel constants also control the paper's exact restricted-moment sum. -/
theorem jumpPart_control_split {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    (1 / 3 : ℝ) *
        ((x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) +
          x⁻¹ * (∫ r in Ioi x, r ∂μ)) ≤ jumpPart μ x⁻¹ ∧
      jumpPart μ x⁻¹ ≤ (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) +
        x⁻¹ * (∫ r in Ioi x, r ∂μ) := by
  have hsplit : (∫ r, truncation (x⁻¹ * r) ∂μ) =
      (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) +
        x⁻¹ * (∫ r in Ioi x, r ∂μ) := by
    simpa only [div_eq_mul_inv, mul_comm] using integral_truncation_div_split hx hsupport hint
  have hlow := third_integral_truncation_le (inv_nonneg.mpr hx.le) hsupport hint
  have hupp := integral_kernel_le_truncation (inv_nonneg.mpr hx.le) hsupport hint
  rw [hsplit] at hlow hupp
  exact ⟨hlow, hupp⟩

/-- Identification of the complete analytic control, including drift and Gaussian terms. -/
theorem truncationControl_split {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) (d beta : ℝ) :
    truncationControl μ d beta x⁻¹ =
      (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) +
        x⁻¹ * (∫ r in Ioi x, r ∂μ) + |d| * x⁻¹ + beta * (x ^ 2)⁻¹ := by
  unfold truncationControl
  have hsplit : (∫ r, truncation (x⁻¹ * r) ∂μ) =
      (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) +
        x⁻¹ * (∫ r in Ioi x, r ∂μ) := by
    simpa only [div_eq_mul_inv, mul_comm] using integral_truncation_div_split hx hsupport hint
  rw [hsplit, inv_pow]
  ring

end LevyMaps.LevyKernelSplit
