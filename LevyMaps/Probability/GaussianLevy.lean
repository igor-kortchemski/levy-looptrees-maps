module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LevyMaps.Analysis.LaplaceExponent
public import LevyMaps.Probability.BrownianBridge

/-!
# The Gaussian normalization in the Lévy exponent

For a given standard Brownian motion, Gaussian coefficient `beta` in
`psi(lam) = -d*lam + beta*lam²` means amplitude `sqrt (2*beta)`, with variance
rate `2*beta`.
-/

@[expose] public section

namespace LevyMaps.GaussianLevy

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The actual Gaussian process with mean drift `d` and exponent coefficient `beta`. -/
noncomputable def gaussianPart (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (beta t : ℝ≥0) (ω : Ω) : ℝ :=
  d * (t : ℝ) + (NNReal.sqrt (2 * beta) : ℝ) * B t ω

/-- Its actual marginal law has variance rate twice the exponent coefficient. -/
theorem hasLaw_gaussianPart (hB : IsPreBrownianReal B P) (d : ℝ) (beta t : ℝ≥0) :
    HasLaw (gaussianPart B d beta t) (gaussianReal (d * (t : ℝ)) ((2 * beta) * t)) P := by
  have h := gaussianReal_const_add
    (gaussianReal_const_mul (hB.hasLaw_eval t) (NNReal.sqrt (2 * beta) : ℝ))
    (d * (t : ℝ))
  have hsquare : NNReal.mk ((NNReal.sqrt ((2 : ℝ≥0) * beta) : ℝ) ^ 2) (sq_nonneg _) =
      (2 : ℝ≥0) * beta := by
    apply NNReal.eq
    exact_mod_cast NNReal.sq_sqrt (2 * beta)
  change HasLaw (fun ω => d * (t : ℝ) + (NNReal.sqrt (2 * beta) : ℝ) * B t ω)
    (gaussianReal (d * (t : ℝ)) ((2 * beta) * t)) P
  simpa only [gaussianPart, mul_zero, zero_add, hsquare] using h

theorem variance_gaussianPart (hB : IsPreBrownianReal B P) (d : ℝ) (beta t : ℝ≥0) :
    Var[gaussianPart B d beta t; P] = 2 * (beta : ℝ) * (t : ℝ) := by
  rw [(hasLaw_gaussianPart hB d beta t).variance_eq, variance_id_gaussianReal]
  push_cast
  rfl

/-- The finite Gaussian MGF identifies the normalization, including both zero cases. -/
theorem mgf_gaussianPart (hB : IsPreBrownianReal B P) (d : ℝ) (beta t : ℝ≥0) (lam : ℝ) :
    mgf (gaussianPart B d beta t) P (-lam) =
      Real.exp ((t : ℝ) * (-d * lam + (beta : ℝ) * lam ^ 2)) := by
  rw [mgf_gaussianReal (hasLaw_gaussianPart hB d beta t) (-lam)]
  congr 1
  push_cast
  ring

/-- The cumulant generating function is exactly the Gaussian triplet expression. -/
theorem cgf_gaussianPart (hB : IsPreBrownianReal B P) (d : ℝ) (beta t : ℝ≥0) (lam : ℝ) :
    cgf (gaussianPart B d beta t) P (-lam) =
      (t : ℝ) * (-d * lam + (beta : ℝ) * lam ^ 2) := by
  rw [cgf_gaussianReal (hasLaw_gaussianPart hB d beta t) (-lam)]
  push_cast
  ring

/-- At time one, its log-Laplace transform is the Lévy exponent with zero Lévy measure. -/
theorem log_laplace_gaussianPart (hB : IsPreBrownianReal B P)
    (d : ℝ) (beta : ℝ≥0) (lam : ℝ) :
    Real.log (∫ ω, Real.exp (-lam * gaussianPart B d beta 1 ω) ∂P) =
      LaplaceExponent.tripletExponent 0 d (beta : ℝ) lam := by
  change cgf (gaussianPart B d beta 1) P (-lam) = _
  rw [cgf_gaussianPart hB, LaplaceExponent.tripletExponent_zero_measure]
  simp

theorem continuous_gaussianPart_ae (hB : IsBrownianReal B P) (d : ℝ) (beta : ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 => gaussianPart B d beta t ω) := by
  filter_upwards [hB.cont] with ω hω
  exact (continuous_const.mul continuous_subtype_val).add (continuous_const.mul hω)

omit [MeasurableSpace Ω] in
/-- Pinning the endpoint cancels the deterministic drift pathwise. This algebra
alone does not identify a regular conditional law at a null endpoint event. -/
theorem pin_gaussianPart (B : ℝ≥0 → Ω → ℝ) (d : ℝ) (beta t : ℝ≥0) (ω : Ω) :
    gaussianPart B d beta t ω - (t : ℝ) * gaussianPart B d beta 1 ω =
      (NNReal.sqrt (2 * beta) : ℝ) * BrownianBridge.bridge B t ω := by
  simp only [gaussianPart, BrownianBridge.bridge, NNReal.coe_one, mul_one]
  ring

end LevyMaps.GaussianLevy
