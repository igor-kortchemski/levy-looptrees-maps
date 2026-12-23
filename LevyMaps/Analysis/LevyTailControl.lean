module

public import LevyMaps.Analysis.LevyKernelSplit

/-!
# Tail mass and the deterministic Pruitt control

The analytic estimates in the proof of Lemma 5.2 bound the tail mass and
the compensated drift by the small-jump/tail moment control. Tail finiteness is
proved before interpreting its real-valued measure. The final constant six
compares the analytic Pruitt/Gaussian control with the positively corrected
triplet expression; it is not a stochastic maximal probability bound.
-/

@[expose] public section

namespace LevyMaps.LevyTailControl

open Filter MeasureTheory Set LevyKernel LevyKernelSplit LaplaceExponent
open scoped ENNReal

/-- The first tail moment is nonnegative at a nonnegative cutoff. -/
theorem tailMoment_nonneg {μ : Measure ℝ} {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∫ r in Ioi x, r ∂μ := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact hx.trans hr.le

/-- Markov's inequality controls the actual extended tail mass by its scaled first moment. -/
theorem tailMeasure_le_ofReal {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    μ (Ioi x) ≤ ENNReal.ofReal (x⁻¹ * (∫ r in Ioi x, r ∂μ)) := by
  have hOn : IntegrableOn (fun r : ℝ => r / x) (Ioi x) μ :=
    (integrableOn_id_tail hx hsupport hint).div_const x
  have hInt := hOn.integrable_indicator measurableSet_Ioi
  have hNonneg : 0 ≤ᵐ[μ] (Ioi x).indicator (fun r : ℝ => r / x) :=
    Eventually.of_forall (indicator_nonneg (fun r hr =>
      div_nonneg (hx.le.trans hr.le) hx.le))
  have h := hInt.measure_le_integral hNonneg (s := Ioi x) (by
    intro r hr
    rw [indicator_of_mem hr]
    exact (one_le_div hx).2 hr.le)
  rw [integral_indicator measurableSet_Ioi, integral_div] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

/-- In particular every positive tail has finite mass, even when the whole measure is infinite. -/
theorem tailMeasure_lt_top {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    μ (Ioi x) < ∞ :=
  (tailMeasure_le_ofReal hx hsupport hint).trans_lt ENNReal.ofReal_lt_top

/-- The source's real tail mass is bounded by the scaled tail first moment. -/
theorem tailReal_le {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    μ.real (Ioi x) ≤ x⁻¹ * (∫ r in Ioi x, r ∂μ) := by
  have hfinite : μ (Ioi x) ≠ ∞ := ne_of_lt (tailMeasure_lt_top hx hsupport hint)
  have h := (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).2
    (tailMeasure_le_ofReal hx hsupport hint)
  have hnonneg : 0 ≤ x⁻¹ * (∫ r in Ioi x, r ∂μ) :=
    mul_nonneg (inv_nonneg.mpr hx.le) (tailMoment_nonneg hx.le)
  change (μ (Ioi x)).toReal ≤ _
  simpa only [ENNReal.toReal_ofReal hnonneg] using h

/-- The moment-and-absolute-drift control appearing in the source proof. -/
noncomputable def momentControl (μ : Measure ℝ) (d x : ℝ) : ℝ :=
  (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) +
    x⁻¹ * (∫ r in Ioi x, r ∂μ) + |d| * x⁻¹

/-- The analytic expression supplied by the cited Pruitt bound, without Gaussian variance. -/
noncomputable def pruittControl (μ : Measure ℝ) (d x : ℝ) : ℝ :=
  μ.real (Ioi x) + (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) +
    x⁻¹ * |d - (∫ r in Ioi x, r ∂μ)|

/-- The deterministic estimate immediately following the Pruitt inequality in the paper. -/
theorem pruittControl_le_twice {μ : Measure ℝ} {x : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) (d : ℝ) :
    pruittControl μ d x ≤ 2 * momentControl μ d x := by
  have htail := tailMoment_nonneg (μ := μ) hx.le
  have hbar := tailReal_le hx hsupport hint
  have hfac : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  have habs : |d - (∫ r in Ioi x, r ∂μ)| ≤ |d| + (∫ r in Ioi x, r ∂μ) := by
    simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg htail] using
      (abs_sub_le d 0 (∫ r in Ioi x, r ∂μ))
  have hscaled := mul_le_mul_of_nonneg_left habs hfac
  have hsmall : 0 ≤ (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂μ) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg x)) (integral_nonneg (fun r => sq_nonneg r))
  have hdrift : 0 ≤ |d| * x⁻¹ := mul_nonneg (abs_nonneg d) hfac
  unfold pruittControl momentControl
  linarith

/-- Adding a nonnegative Gaussian control preserves a factor-two bound by the full control. -/
theorem pruittControl_add_gaussian_le_twice {μ : Measure ℝ} {x beta : ℝ} (hx : 0 < x)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ)
    (hbeta : 0 ≤ beta) (d : ℝ) :
    pruittControl μ d x + beta * (x ^ 2)⁻¹ ≤
      2 * truncationControl μ d beta x⁻¹ := by
  have h := pruittControl_le_twice hx hsupport hint d
  have hg : 0 ≤ beta * (x ^ 2)⁻¹ := mul_nonneg hbeta (inv_nonneg.mpr (sq_nonneg x))
  rw [truncationControl_split hx hsupport hint d beta]
  unfold momentControl at h
  linarith

/-- Explicit universal comparison with the positive-drift-corrected triplet expression. -/
theorem pruittControl_add_gaussian_le_six_corrected {μ : Measure ℝ} {x beta : ℝ}
    (hx : 0 < x) (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ)
    (hbeta : 0 ≤ beta) (d : ℝ) :
    pruittControl μ d x + beta * (x ^ 2)⁻¹ ≤
      6 * (tripletExponent μ d beta x⁻¹ + 2 * max d 0 * x⁻¹) := by
  have hupper := pruittControl_add_gaussian_le_twice hx hsupport hint hbeta d
  have hlower := third_truncationControl_le (inv_nonneg.mpr hx.le) hbeta hsupport hint d
  linarith

end LevyMaps.LevyTailControl
