module

public import LevyMaps.Analysis.LaplaceExponent
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.FieldSimp

/-!
# Quadratic asymptotics of an analytic triplet exponent

Under the weighted Lévy integrability condition, the compensated jump integral
is negligible compared with the square of the Laplace parameter. Thus the
analytic triplet expression divided by that square converges to its Gaussian
coefficient, an assertion used in Section 1.2 of the paper.
-/

@[expose] public section

namespace LevyMaps.LaplaceAsymptotics

open Filter MeasureTheory LevyKernel LaplaceExponent
open scoped Topology

/-- The normalized compensated kernel is nonnegative, including at parameter zero. -/
theorem kernel_div_sq_nonneg (lam r : ℝ) : 0 ≤ kernel (lam * r) / lam ^ 2 :=
  div_nonneg (kernel_nonneg _) (sq_nonneg _)

/-- A linear bound sufficient for the pointwise quadratic-normalization limit. -/
theorem kernel_div_sq_le_linear {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    kernel (lam * r) / lam ^ 2 ≤ r / lam := by
  apply (div_le_div_iff₀ (sq_pos_of_pos hlam) hlam).2
  have h := mul_le_mul_of_nonneg_right (kernel_le_linear (mul_nonneg hlam.le hr)) hlam.le
  nlinarith

/-- The same fixed Lévy weight dominates all parameters at least one. -/
theorem kernel_div_sq_le_truncation {lam r : ℝ} (hlam : 1 ≤ lam) (hr : 0 ≤ r) :
    kernel (lam * r) / lam ^ 2 ≤ truncation r := by
  have hpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hsq : lam ≤ lam ^ 2 := by
    have h := mul_nonneg hpos.le (sub_nonneg.mpr hlam)
    nlinarith
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
  have h := (kernel_le_truncation (mul_nonneg hpos.le hr)).trans (truncation_mul_le hr)
  rw [max_eq_right hsq] at h
  simpa only [mul_comm] using h

/-- Each fixed nonnegative jump size contributes negligibly after quadratic scaling. -/
theorem tendsto_kernel_div_sq {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun lam : ℝ => kernel (lam * r) / lam ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun lam : ℝ => r / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero' (Eventually.of_forall (fun lam => kernel_div_sq_nonneg lam r)) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact kernel_div_sq_le_linear hlam hr

/-- Dominated convergence for the compensated jump part under the actual Lévy weight. -/
theorem tendsto_jumpPart_div_sq {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    Tendsto (fun lam : ℝ => jumpPart μ lam / lam ^ 2) atTop (𝓝 0) := by
  have hmeas : ∀ᶠ lam : ℝ in atTop,
      AEStronglyMeasurable (fun r : ℝ => kernel (lam * r) / lam ^ 2) μ :=
    Eventually.of_forall (fun lam =>
      ((continuous_kernel.comp (continuous_const.mul continuous_id)).div_const
        (lam ^ 2)).aestronglyMeasurable)
  have hbound : ∀ᶠ lam : ℝ in atTop, ∀ᵐ r ∂μ,
      ‖kernel (lam * r) / lam ^ 2‖ ≤ truncation r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    filter_upwards [hsupport] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_div_sq_nonneg lam r)]
    exact kernel_div_sq_le_truncation hlam hr
  have hpoint : ∀ᵐ r ∂μ,
      Tendsto (fun lam : ℝ => kernel (lam * r) / lam ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hsupport] with r hr
    exact tendsto_kernel_div_sq hr
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := (atTop : Filter ℝ))
    (F := fun lam r : ℝ => kernel (lam * r) / lam ^ 2)
    (f := fun _ : ℝ => (0 : ℝ)) truncation hmeas hbound hint hpoint
  simpa only [integral_zero, integral_div, jumpPart] using h

/-- The quadratic asymptotic equals the Gaussian coefficient of the analytic triplet. -/
theorem tendsto_tripletExponent_div_sq {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) (d beta : ℝ) :
    Tendsto (fun lam : ℝ => tripletExponent μ d beta lam / lam ^ 2) atTop (𝓝 beta) := by
  have hd : Tendsto (fun lam : ℝ => -d / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hj := tendsto_jumpPart_div_sq hsupport hint
  have htotal : Tendsto (fun lam : ℝ => -d / lam + beta + jumpPart μ lam / lam ^ 2)
      atTop (𝓝 beta) := by
    simpa only [zero_add, add_zero] using
      (hd.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => beta) atTop (𝓝 beta))).add hj
  apply htotal.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  unfold tripletExponent
  field_simp [ne_of_gt hlam]

end LevyMaps.LaplaceAsymptotics
