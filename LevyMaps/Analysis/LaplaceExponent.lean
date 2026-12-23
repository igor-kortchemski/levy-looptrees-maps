module

public import LevyMaps.Analysis.LevyKernel

/-!
# Analytic triplet exponents and the positive-drift correction

This is the expression of the Laplace exponent in Section 1.2 of the paper. The
integrability hypotheses in the comparison lemmas justify the jump integral.

The proof of Lemma 5.2 compares its analytic control
quantity with `psi(lam) + 2 * max d 0 * lam`. Here the jump-kernel comparison
is supplied directly by `LevyKernel`, with explicit universal constants.
-/

@[expose] public section

namespace LevyMaps.LaplaceExponent

open MeasureTheory LevyKernel

/-- The compensated jump integral; its integrability is proved in `LevyKernel`. -/
noncomputable def jumpPart (μ : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ r, kernel (lam * r) ∂μ

/-- The deterministic fully compensated triplet expression from the paper. -/
noncomputable def tripletExponent (μ : Measure ℝ) (d beta lam : ℝ) : ℝ :=
  -d * lam + beta * lam ^ 2 + jumpPart μ lam

/-- The linear-quadratic integral control together with drift and Gaussian terms. -/
noncomputable def truncationControl (μ : Measure ℝ) (d beta lam : ℝ) : ℝ :=
  |d| * lam + beta * lam ^ 2 + ∫ r, truncation (lam * r) ∂μ

@[simp]
theorem jumpPart_zero (μ : Measure ℝ) : jumpPart μ 0 = 0 := by
  simp [jumpPart]

@[simp]
theorem jumpPart_zero_measure (lam : ℝ) : jumpPart 0 lam = 0 := by
  simp [jumpPart]

@[simp]
theorem tripletExponent_zero (μ : Measure ℝ) (d beta : ℝ) :
    tripletExponent μ d beta 0 = 0 := by
  simp [tripletExponent]

@[simp]
theorem tripletExponent_zero_measure (d beta lam : ℝ) :
    tripletExponent 0 d beta lam = -d * lam + beta * lam ^ 2 := by
  simp [tripletExponent]

/-- Increasing the mean drift subtracts the corresponding linear Laplace term. -/
theorem tripletExponent_add_drift (μ : Measure ℝ) (d delta beta lam : ℝ) :
    tripletExponent μ (d + delta) beta lam =
      tripletExponent μ d beta lam - delta * lam := by
  unfold tripletExponent
  ring

/-- The Gaussian coefficient multiplies the quadratic term. -/
theorem tripletExponent_add_gaussian (μ : Measure ℝ) (d beta gamma lam : ℝ) :
    tripletExponent μ d (beta + gamma) lam =
      tripletExponent μ d beta lam + gamma * lam ^ 2 := by
  unfold tripletExponent
  ring

/-- The positive-drift correction is exactly the absolute-drift expression. -/
theorem positive_drift_correction (μ : Measure ℝ) (d beta lam : ℝ) :
    tripletExponent μ d beta lam + 2 * max d 0 * lam =
      |d| * lam + beta * lam ^ 2 + jumpPart μ lam := by
  unfold tripletExponent
  rcases le_total d 0 with hd | hd
  · rw [max_eq_right hd, abs_of_nonpos hd]
    ring
  · rw [max_eq_left hd, abs_of_nonneg hd]
    ring

theorem jumpPart_nonneg (μ : Measure ℝ) (lam : ℝ) : 0 ≤ jumpPart μ lam :=
  integral_nonneg (fun r => kernel_nonneg (lam * r))

/-- One explicit lower comparison, uniform in the entire triplet and measure. -/
theorem third_truncationControl_le {μ : Measure ℝ} {lam beta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) (d : ℝ) :
    (1 / 3 : ℝ) * truncationControl μ d beta lam ≤
      tripletExponent μ d beta lam + 2 * max d 0 * lam := by
  have hA : 0 ≤ |d| * lam + beta * lam ^ 2 :=
    add_nonneg (mul_nonneg (abs_nonneg d) hlam) (mul_nonneg hbeta (sq_nonneg lam))
  have h := third_integral_truncation_le hlam hsupport hint
  rw [positive_drift_correction]
  unfold truncationControl jumpPart
  linarith

/-- The upper comparison does not require a sign condition on the Gaussian coefficient. -/
theorem corrected_exponent_le_truncationControl {μ : Measure ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hsupport : ∀ᵐ r ∂μ, 0 ≤ r)
    (hint : Integrable truncation μ) (d beta : ℝ) :
    tripletExponent μ d beta lam + 2 * max d 0 * lam ≤
      truncationControl μ d beta lam := by
  have h := integral_kernel_le_truncation hlam hsupport hint
  rw [positive_drift_correction]
  unfold truncationControl jumpPart
  linarith

/-- The analytic comparison behind the source's corrected maximal-bound denominator. -/
theorem truncationControl_comparison {μ : Measure ℝ} {lam beta : ℝ}
    (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta)
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) (d : ℝ) :
    (1 / 3 : ℝ) * truncationControl μ d beta lam ≤
        tripletExponent μ d beta lam + 2 * max d 0 * lam ∧
      tripletExponent μ d beta lam + 2 * max d 0 * lam ≤
        truncationControl μ d beta lam :=
  ⟨third_truncationControl_le hlam hbeta hsupport hint d,
    corrected_exponent_le_truncationControl hlam hsupport hint d beta⟩

end LevyMaps.LaplaceExponent
