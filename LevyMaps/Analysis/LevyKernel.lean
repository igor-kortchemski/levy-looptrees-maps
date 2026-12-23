module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The compensated exponential kernel

The jump part of the Laplace exponent in Section 1.2 of the paper uses
`kernel u = exp (-u) - 1 + u`. Its comparison with `min u (u^2)` supplies the
analytic integral comparison in the proof of Lemma 5.2. Measures below are allowed to
be infinite; their support and weighted integrability are stated explicitly.
-/

@[expose] public section

namespace LevyMaps.LevyKernel

open MeasureTheory

/-- The compensated exponential kernel in the Lévy–Khintchine formula. -/
noncomputable def kernel (u : ℝ) : ℝ := Real.exp (-u) - 1 + u

/-- The linear-quadratic truncation controlling the Lévy integrability condition. -/
def truncation (u : ℝ) : ℝ := min u (u ^ 2)

@[simp]
theorem kernel_zero : kernel 0 = 0 := by simp [kernel]

@[simp]
theorem truncation_zero : truncation 0 = 0 := by simp [truncation]

theorem kernel_nonneg (u : ℝ) : 0 ≤ kernel u := by
  have h := Real.one_sub_le_exp_neg u
  unfold kernel
  linarith

theorem truncation_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ truncation u :=
  le_min hu (sq_nonneg u)

/-- The compensated exponential is no larger than the linear truncation. -/
theorem kernel_le_linear {u : ℝ} (hu : 0 ≤ u) : kernel u ≤ u := by
  have h : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  unfold kernel
  linarith

/-- The quadratic bound, proved locally by the exponential remainder estimate. -/
theorem kernel_le_quadratic {u : ℝ} (hu : 0 ≤ u) : kernel u ≤ u ^ 2 := by
  by_cases hu1 : u ≤ 1
  · have habs : |-u| ≤ 1 := by simpa [abs_of_nonneg hu] using hu1
    have h := (le_abs_self (Real.exp (-u) - 1 - (-u))).trans
      (Real.abs_exp_sub_one_sub_id_le habs)
    simpa [kernel] using h
  · have hsq : u ≤ u ^ 2 := by
      have hmul := mul_nonneg hu (show 0 ≤ u - 1 by linarith)
      nlinarith
    exact (kernel_le_linear hu).trans hsq

theorem kernel_le_truncation {u : ℝ} (hu : 0 ≤ u) : kernel u ≤ truncation u :=
  le_min (kernel_le_linear hu) (kernel_le_quadratic hu)

/-- A denominator-free lower estimate, valid uniformly on the nonnegative half-line. -/
theorem sq_le_add_two_mul_kernel {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 ≤ (u + 2) * kernel u := by
  by_cases hu2 : u < 2
  · have h := (le_div_iff₀ (show 0 < 2 - u by linarith)).mp
      (Real.exp_le_two_add_div_two_sub hu hu2)
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-u)).le
    have hexp : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add]
      simp
    rw [← mul_assoc, hexp, one_mul] at hm
    unfold kernel
    nlinarith
  · have hmul := mul_nonneg (show 0 ≤ u + 2 by linarith) (Real.exp_pos (-u)).le
    unfold kernel
    nlinarith

/-- One universal constant controls both small and large arguments. -/
theorem third_truncation_le_kernel {u : ℝ} (hu : 0 ≤ u) :
    (1 / 3 : ℝ) * truncation u ≤ kernel u := by
  have hk := kernel_nonneg u
  have hsq := sq_le_add_two_mul_kernel hu
  by_cases hu1 : u ≤ 1
  · have hsqle : u ^ 2 ≤ u := by
      have hmul := mul_nonneg hu (sub_nonneg.mpr hu1)
      nlinarith
    rw [truncation, min_eq_right hsqle]
    have hmul := mul_nonneg (show 0 ≤ 3 - (u + 2) by linarith) hk
    nlinarith
  · have hupos : 0 < u := by linarith
    have hmul := mul_nonneg (show 0 ≤ 3 * u - (u + 2) by linarith) hk
    have hsq' : u * u ≤ u * (3 * kernel u) := by nlinarith
    have hlinear : u ≤ 3 * kernel u := (mul_le_mul_iff_right₀ hupos).mp hsq'
    have hle : u ≤ u ^ 2 := by
      have hmul' := mul_nonneg hu (show 0 ≤ u - 1 by linarith)
      nlinarith
    rw [truncation, min_eq_left hle]
    linarith

/-- Explicit two-sided comparison for the jump kernel. -/
theorem kernel_comparison {u : ℝ} (hu : 0 ≤ u) :
    (1 / 3 : ℝ) * truncation u ≤ kernel u ∧ kernel u ≤ truncation u :=
  ⟨third_truncation_le_kernel hu, kernel_le_truncation hu⟩

/-- Scaling the argument preserves domination by the original Lévy weight. -/
theorem truncation_mul_le {lam r : ℝ} (hr : 0 ≤ r) :
    truncation (lam * r) ≤ max lam (lam ^ 2) * truncation r := by
  by_cases hr1 : r ≤ 1
  · have hsq : r ^ 2 ≤ r := by
      have hmul := mul_nonneg hr (sub_nonneg.mpr hr1)
      nlinarith
    change min (lam * r) ((lam * r) ^ 2) ≤ max lam (lam ^ 2) * min r (r ^ 2)
    rw [min_eq_right hsq]
    calc
      min (lam * r) ((lam * r) ^ 2) ≤ (lam * r) ^ 2 := min_le_right _ _
      _ = lam ^ 2 * r ^ 2 := by ring
      _ ≤ max lam (lam ^ 2) * r ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)
  · have hsq : r ≤ r ^ 2 := by
      have hmul := mul_nonneg hr (show 0 ≤ r - 1 by linarith)
      nlinarith
    change min (lam * r) ((lam * r) ^ 2) ≤ max lam (lam ^ 2) * min r (r ^ 2)
    rw [min_eq_left hsq]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)

theorem continuous_kernel : Continuous kernel :=
  ((Real.continuous_exp.comp continuous_neg).sub continuous_const).add continuous_id

theorem continuous_truncation : Continuous truncation :=
  continuous_id.min (continuous_id.pow 2)

/-- The scaled truncation is integrable under the source's weighted integrability condition. -/
theorem integrable_truncation_mul {μ : Measure ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    Integrable (fun r => truncation (lam * r)) μ := by
  have hf : Continuous (fun r : ℝ => truncation (lam * r)) :=
    continuous_truncation.comp (continuous_const.mul continuous_id)
  apply (hint.const_mul (max lam (lam ^ 2))).mono' hf.aestronglyMeasurable
  filter_upwards [hsupport] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (truncation_nonneg (mul_nonneg hlam hr))]
  exact truncation_mul_le hr

/-- In particular, the compensated jump integral defining the exponent exists. -/
theorem integrable_kernel_mul {μ : Measure ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    Integrable (fun r => kernel (lam * r)) μ := by
  have hf : Continuous (fun r : ℝ => kernel (lam * r)) :=
    continuous_kernel.comp (continuous_const.mul continuous_id)
  apply (integrable_truncation_mul hlam hsupport hint).mono_nonneg hf.aestronglyMeasurable
  · filter_upwards [hsupport] with r hr
    exact kernel_nonneg (lam * r)
  · filter_upwards [hsupport] with r hr
    exact kernel_le_truncation (mul_nonneg hlam hr)

/-- The deterministic lower integral comparison used in the maximal-inequality proof. -/
theorem third_integral_truncation_le {μ : Measure ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    (1 / 3 : ℝ) * (∫ r, truncation (lam * r) ∂μ) ≤ ∫ r, kernel (lam * r) ∂μ := by
  have hq := integrable_truncation_mul hlam hsupport hint
  have hk := integrable_kernel_mul hlam hsupport hint
  have h := integral_mono_ae (hq.const_mul (1 / 3 : ℝ)) hk (by
    filter_upwards [hsupport] with r hr
    exact third_truncation_le_kernel (mul_nonneg hlam hr))
  simpa only [integral_const_mul] using h

/-- The deterministic upper integral comparison used in the maximal-inequality proof. -/
theorem integral_kernel_le_truncation {μ : Measure ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) :
    (∫ r, kernel (lam * r) ∂μ) ≤ ∫ r, truncation (lam * r) ∂μ := by
  apply integral_mono_ae (integrable_kernel_mul hlam hsupport hint)
    (integrable_truncation_mul hlam hsupport hint)
  filter_upwards [hsupport] with r hr
  exact kernel_le_truncation (mul_nonneg hlam hr)

end LevyMaps.LevyKernel
