module

public import LevyMaps.Probability.PoissonTail
public import Mathlib.Probability.Moments.Basic

/-!
# Poisson generating functions and exponential integrability

The probability-generating function is proved for every nonnegative real
argument, including zero, by tilting the actual Poisson mass series. This gives
exponential integrability and a closed-form MGF for every real parameter.
These supply the distribution-specific input for the Chernoff bound
quoted in the proof of Corollary 5.3.
-/

@[expose] public section

namespace LevyMaps.PoissonMGF

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- Multiplying a nonnegative Poisson rate by a nonnegative generating-function argument. -/
noncomputable def tiltedRate (r : ℝ≥0) (z : ℝ) (hz : 0 ≤ z) : ℝ≥0 :=
  ⟨(r : ℝ) * z, mul_nonneg r.coe_nonneg hz⟩

@[simp]
theorem coe_tiltedRate (r : ℝ≥0) (z : ℝ) (hz : 0 ≤ z) :
    (tiltedRate r z hz : ℝ) = (r : ℝ) * z := rfl

/-- The exact single-mass tilting identity, also at argument and rate zero. -/
theorem tilted_mass_identity (r : ℝ≥0) (z : ℝ) (hz : 0 ≤ z) (n : ℕ) :
    (exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * z ^ n =
      exp ((r : ℝ) * (z - 1)) *
        (exp (-(tiltedRate r z hz : ℝ)) * (tiltedRate r z hz : ℝ) ^ n /
          (n.factorial : ℝ)) := by
  have hconst : exp ((r : ℝ) * (z - 1)) * exp (-(tiltedRate r z hz : ℝ)) =
      exp (-(r : ℝ)) := by
    rw [← exp_add, coe_tiltedRate]
    congr 1
    ring
  calc
    (exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * z ^ n =
        exp (-(r : ℝ)) * (r : ℝ) ^ n * z ^ n / (n.factorial : ℝ) := by ring
    _ = (exp ((r : ℝ) * (z - 1)) * exp (-(tiltedRate r z hz : ℝ))) *
        (r : ℝ) ^ n * z ^ n / (n.factorial : ℝ) := by rw [hconst]
    _ = exp ((r : ℝ) * (z - 1)) *
        (exp (-(tiltedRate r z hz : ℝ)) * (tiltedRate r z hz : ℝ) ^ n /
          (n.factorial : ℝ)) := by
      simp only [coe_tiltedRate, mul_pow]
      ring

/-- Summation of the tilted mass series gives the generating function directly. -/
theorem hasSum_weighted_power (r : ℝ≥0) (z : ℝ) (hz : 0 ≤ z) :
    HasSum (fun n : ℕ => (exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * z ^ n)
      (exp ((r : ℝ) * (z - 1))) := by
  have h := (hasSum_one_poissonMeasure (tiltedRate r z hz)).mul_left
    (exp ((r : ℝ) * (z - 1)))
  have h' := h.congr_fun (fun n => tilted_mass_identity r z hz n)
  simpa only [mul_one] using h'

/-- Every nonnegative real generating-function argument is integrable under the Poisson law. -/
theorem integrable_power (r : ℝ≥0) (z : ℝ) (hz : 0 ≤ z) :
    Integrable (fun n : ℕ => z ^ n) (poissonMeasure r) := by
  apply integrable_poissonMeasure_iff.mpr
  simpa only [Real.norm_eq_abs, abs_pow, abs_of_nonneg hz] using
    (hasSum_weighted_power r z hz).summable

/-- The actual Poisson probability-generating function, including argument zero. -/
theorem integral_power (r : ℝ≥0) (z : ℝ) (hz : 0 ≤ z) :
    (∫ n : ℕ, z ^ n ∂poissonMeasure r) = exp ((r : ℝ) * (z - 1)) := by
  have hInt := hasSum_integral_poissonMeasure (integrable_power r z hz)
  have hInt' : HasSum
      (fun n : ℕ => (exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) * z ^ n)
      (∫ n : ℕ, z ^ n ∂poissonMeasure r) := by
    simpa only [smul_eq_mul] using hInt
  exact hInt'.unique (hasSum_weighted_power r z hz)

/-- Powers of `exp s` give the exponential tilt of the natural-valued count. -/
theorem exp_count_eq_power (s : ℝ) (n : ℕ) : exp (s * (n : ℝ)) = exp s ^ n := by
  simpa only [mul_comm] using exp_nat_mul s n

/-- Poisson exponential integrability holds for every real tilt. -/
theorem integrable_exp_count (r : ℝ≥0) (s : ℝ) :
    Integrable (fun n : ℕ => exp (s * (n : ℝ))) (poissonMeasure r) := by
  have hfun : (fun n : ℕ => exp (s * (n : ℝ))) = (fun n : ℕ => exp s ^ n) :=
    funext (exp_count_eq_power s)
  rw [hfun]
  exact integrable_power r (exp s) (exp_pos s).le

/-- The moment-generating function of the genuine Poisson count distribution. -/
theorem mgf_poisson (r : ℝ≥0) (s : ℝ) :
    mgf (fun n : ℕ => (n : ℝ)) (poissonMeasure r) s = exp ((r : ℝ) * (exp s - 1)) := by
  have hfun : (fun n : ℕ => exp (s * (n : ℝ))) = (fun n : ℕ => exp s ^ n) :=
    funext (exp_count_eq_power s)
  unfold mgf
  rw [hfun]
  exact integral_power r (exp s) (exp_pos s).le

end LevyMaps.PoissonMGF
