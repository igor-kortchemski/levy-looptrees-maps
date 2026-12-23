module

public import LevyMaps.Analysis.LaplaceAsymptotics
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Superlinear growth of the analytic triplet exponent

The triplet expression of Section 1.2 of the paper grows faster than its parameter when its Gaussian
coefficient is positive or its nonnegative jump measure has infinite first
moment near zero. Fatou's lemma supplies the jump case without imposing a
finite first moment on the original measure.
-/

@[expose] public section

namespace LevyMaps.LaplaceLinearGrowth

open Filter MeasureTheory LevyKernel LaplaceExponent
open scoped Topology ENNReal

/-- The lower normalized-kernel bound needs only a positive parameter. -/
theorem linear_lower_bound {lam r : ℝ} (hlam : 0 < lam) :
    r - 1 / lam ≤ kernel (lam * r) / lam := by
  apply (le_div_iff₀ hlam).2
  rw [sub_mul, div_mul_cancel₀ 1 (ne_of_gt hlam)]
  unfold kernel
  nlinarith [Real.exp_pos (-(lam * r))]

/-- At nonnegative jump sizes the linear normalized kernel is bounded by the jump size. -/
theorem linear_upper_bound {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    kernel (lam * r) / lam ≤ r := by
  apply (div_le_iff₀ hlam).2
  simpa only [mul_comm] using kernel_le_linear (mul_nonneg hlam.le hr)

/-- Pointwise linear normalization converges to the nonnegative jump size. -/
theorem tendsto_kernel_div {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun lam : ℝ => kernel (lam * r) / lam) atTop (𝓝 r) := by
  have hinv : Tendsto (fun lam : ℝ => (1 : ℝ) / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlow : Tendsto (fun lam : ℝ => r - 1 / lam) atTop (𝓝 r) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hinv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact linear_lower_bound hlam
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact linear_upper_bound hlam hr

/-- Fatou's lemma forces divergence when the nonnegative jump first moment is infinite. -/
theorem tendsto_jumpPart_div_atTop {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ)
    (hinfinite : (∫⁻ r, ENNReal.ofReal r ∂μ) = ∞) :
    Tendsto (fun lam : ℝ => jumpPart μ lam / lam) atTop atTop := by
  have hmeas (lam : ℝ) :
      Measurable (fun r : ℝ => ENNReal.ofReal (kernel (lam * r) / lam)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_kernel.comp (continuous_const.mul continuous_id)).div_const lam).measurable
  have hfat := lintegral_liminf_le (μ := μ)
    (u := (atTop : Filter ℝ)) hmeas
  have hpoint : ∀ᵐ r ∂μ,
      liminf (fun lam : ℝ => ENNReal.ofReal (kernel (lam * r) / lam)) atTop =
        ENNReal.ofReal r := by
    filter_upwards [hsupport] with r hr
    exact (ENNReal.tendsto_ofReal (tendsto_kernel_div hr)).liminf_eq
  have hleft : (∫⁻ r,
      liminf (fun lam : ℝ => ENNReal.ofReal (kernel (lam * r) / lam)) atTop ∂μ) = ∞ :=
    (lintegral_congr_ae hpoint).trans hinfinite
  rw [hleft] at hfat
  have hlim := tendsto_of_le_liminf_of_limsup_le hfat le_top
  have heq : ∀ᶠ lam : ℝ in atTop,
      (∫⁻ r, ENNReal.ofReal (kernel (lam * r) / lam) ∂μ) =
        ENNReal.ofReal (jumpPart μ lam / lam) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have h := ofReal_integral_eq_lintegral_ofReal
      ((integrable_kernel_mul hlam.le hsupport hint).div_const lam)
      (Eventually.of_forall (fun r => div_nonneg (kernel_nonneg _) hlam.le))
    simpa only [integral_div, jumpPart] using h.symm
  exact ENNReal.tendsto_ofReal_nhds_top.mp (hlim.congr' heq)

/-- The paper's infinite small-jump first moment implies infinity of the whole first moment. -/
theorem infinite_firstMoment_of_near_zero {μ : Measure ℝ}
    (hinfinite : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂μ) = ∞) :
    (∫⁻ r, ENNReal.ofReal r ∂μ) = ∞ := by
  have hle := lintegral_mono'
    (Measure.restrict_le_self : μ.restrict (Set.Ioo (0 : ℝ) 1) ≤ μ)
    (le_refl (fun r : ℝ => ENNReal.ofReal r))
  rw [hinfinite] at hle
  exact le_antisymm le_top hle

/-- Linear normalization of the triplet expression, at a nonzero parameter. -/
theorem tripletExponent_div {μ : Measure ℝ} {d beta lam : ℝ} (hlam : lam ≠ 0) :
    tripletExponent μ d beta lam / lam = -d + beta * lam + jumpPart μ lam / lam := by
  unfold tripletExponent
  field_simp [hlam]

/-- A positive Gaussian coefficient alone forces superlinear growth. -/
theorem tendsto_tripletExponent_div_atTop_of_gaussian (μ : Measure ℝ)
    (d : ℝ) {beta : ℝ} (hbeta : 0 < beta) :
    Tendsto (fun lam : ℝ => tripletExponent μ d beta lam / lam) atTop atTop := by
  have hbase : Tendsto (fun lam : ℝ => -d + beta * lam) atTop atTop :=
    tendsto_atTop_add_const_left atTop (-d) (tendsto_id.const_mul_atTop hbeta)
  apply tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [tripletExponent_div (ne_of_gt hlam)]
  exact le_add_of_nonneg_right (div_nonneg (jumpPart_nonneg μ lam) hlam.le)

/-- Infinite first moment forces superlinear growth for any nonnegative Gaussian coefficient. -/
theorem tendsto_tripletExponent_div_atTop_of_infinite_firstMoment {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ)
    (hinfinite : (∫⁻ r, ENNReal.ofReal r ∂μ) = ∞) (d : ℝ)
    {beta : ℝ} (hbeta : 0 ≤ beta) :
    Tendsto (fun lam : ℝ => tripletExponent μ d beta lam / lam) atTop atTop := by
  have hj := tendsto_jumpPart_div_atTop hsupport hint hinfinite
  have hbase : Tendsto (fun lam : ℝ => -d + jumpPart μ lam / lam) atTop atTop :=
    tendsto_atTop_add_const_left atTop (-d) hj
  apply tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  rw [tripletExponent_div (ne_of_gt hlam)]
  have hnonneg := mul_nonneg hbeta hlam.le
  linarith

/-- The exact small-jump divergence assumption used in the source suffices. -/
theorem tendsto_tripletExponent_div_atTop_of_small_jumps {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ)
    (hinfinite : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂μ) = ∞) (d : ℝ)
    {beta : ℝ} (hbeta : 0 ≤ beta) :
    Tendsto (fun lam : ℝ => tripletExponent μ d beta lam / lam) atTop atTop :=
  tendsto_tripletExponent_div_atTop_of_infinite_firstMoment hsupport hint
    (infinite_firstMoment_of_near_zero hinfinite) d hbeta

/-- Either source triplet criterion for infinite variation gives superlinear analytic growth. -/
theorem tendsto_tripletExponent_div_atTop {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) (d : ℝ)
    {beta : ℝ} (hbeta : 0 ≤ beta)
    (hvariation : 0 < beta ∨
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂μ) = ∞) :
    Tendsto (fun lam : ℝ => tripletExponent μ d beta lam / lam) atTop atTop := by
  rcases hvariation with hgaussian | hsmall
  · exact tendsto_tripletExponent_div_atTop_of_gaussian μ d hgaussian
  · exact tendsto_tripletExponent_div_atTop_of_small_jumps hsupport hint hsmall d hbeta

end LevyMaps.LaplaceLinearGrowth
