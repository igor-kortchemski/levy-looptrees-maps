module

public import LevyMaps.Analysis.BlumenthalGetoorBounds

/-!
# Quantitative power estimates from the analytic growth indices

These estimates supply the large-parameter power controls used with the
indices of Section 1.2 of the paper, notably in the proof of Corollary 5.3. They follow
from the actual power-limit sets, with nonempty and boundedness conditions
explicit wherever conditional suprema and infima are used.

No stochastic maximal, path regularity or dimensional assertion is proved here.
-/

@[expose] public section

namespace LevyMaps.BlumenthalGetoorEstimates

open Filter Set MeasureTheory BlumenthalGetoor BlumenthalGetoorBounds
open LaplaceExponent LaplaceAsymptotics LaplaceLinearGrowth LevyKernel
open scoped Topology ENNReal

/-- Normalization by a negative power is division by the corresponding positive power. -/
theorem normalized_eq_div {x : ℝ} (hx : 0 ≤ x) (psi : ℝ → ℝ) (c : ℝ) :
    x ^ (-c) * psi x = psi x / x ^ c := by
  rw [Real.rpow_neg hx c, div_eq_mul_inv, mul_comm]

/-- Vanishing exponents remain vanishing when the normalization power increases. -/
theorem upperExponents_upward {psi : ℝ → ℝ} {c d : ℝ}
    (hc : c ∈ upperExponents psi) (hcd : c ≤ d) : d ∈ upperExponents psi := by
  refine ⟨hc.1.trans hcd, ?_⟩
  rcases lt_or_eq_of_le hcd with hstrict | rfl
  · have hp := tendsto_rpow_neg_atTop (sub_pos.mpr hstrict)
    have hprod := hp.mul hc.2
    rw [mul_zero] at hprod
    apply hprod.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [show -(d - c) = c - d by ring]
    exact (normalized_reweight hx psi c d).symm
  · exact hc.2

/-- Divergent exponents remain divergent when the normalization power decreases. -/
theorem lowerExponents_downward {psi : ℝ → ℝ} {c d : ℝ}
    (hc : c ∈ lowerExponents psi) (hd : 0 ≤ d) (hdc : d ≤ c) :
    d ∈ lowerExponents psi := by
  refine ⟨hd, ?_⟩
  apply tendsto_atTop_mono' atTop ?_ hc.2
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hc.2.eventually (eventually_ge_atTop (0 : ℝ))] with x hx hnonneg
  have hpow := Real.one_le_rpow hx (sub_nonneg.mpr hdc)
  have hmul := mul_le_mul_of_nonneg_right hpow hnonneg
  calc
    x ^ (-c) * psi x ≤ x ^ (c - d) * (x ^ (-c) * psi x) := by
      simpa only [one_mul] using hmul
    _ = x ^ (-d) * psi x := (normalized_reweight (by linarith) psi c d).symm

/-- Every strictly larger exponent than the upper index is genuinely in its limit set. -/
theorem mem_upperExponents_of_upperIndex_lt {psi : ℝ → ℝ} {p : ℝ}
    (hupper : (upperExponents psi).Nonempty) (hp : upperIndex psi < p) :
    p ∈ upperExponents psi := by
  obtain ⟨c, hc, hcp⟩ :=
    (csInf_lt_iff (upperExponents_bddBelow psi) hupper).mp hp
  exact upperExponents_upward hc hcp.le

/-- Every nonnegative exponent below a genuine lower index is in its limit set. -/
theorem mem_lowerExponents_of_lt_lowerIndex {psi : ℝ → ℝ} {p : ℝ}
    (hlower : (lowerExponents psi).Nonempty) (hbounded : BddAbove (lowerExponents psi))
    (hp0 : 0 ≤ p) (hp : p < lowerIndex psi) : p ∈ lowerExponents psi := by
  obtain ⟨c, hc, hpc⟩ := (lt_csSup_iff hbounded hlower).mp hp
  exact lowerExponents_downward hc hp0 hpc.le

/-- An upper exponent gives an eventual power upper bound with constant one. -/
theorem eventually_le_power_of_upperExponent {psi : ℝ → ℝ} {p : ℝ}
    (hp : p ∈ upperExponents psi) :
    ∀ᶠ x : ℝ in atTop, psi x ≤ x ^ p := by
  have hsmall := hp.2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with x hx hsmall
  rw [normalized_eq_div hx.le psi p] at hsmall
  have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hx p)).mp hsmall
  exact (by simpa only [one_mul] using h : psi x < x ^ p).le

/-- A lower exponent gives an eventual power lower bound with constant one. -/
theorem eventually_power_le_of_lowerExponent {psi : ℝ → ℝ} {p : ℝ}
    (hp : p ∈ lowerExponents psi) :
    ∀ᶠ x : ℝ in atTop, x ^ p ≤ psi x := by
  have hlarge := hp.2.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlarge] with x hx hlarge
  rw [normalized_eq_div hx.le psi p] at hlarge
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hx p)).mp hlarge
  simpa only [one_mul] using h

/-- The index plus any positive slack yields an actual eventual power bound. -/
theorem eventually_le_power_upperIndex_add {psi : ℝ → ℝ} {delta : ℝ}
    (hupper : (upperExponents psi).Nonempty) (hdelta : 0 < delta) :
    ∀ᶠ x : ℝ in atTop, psi x ≤ x ^ (upperIndex psi + delta) :=
  eventually_le_power_of_upperExponent
    (mem_upperExponents_of_upperIndex_lt hupper (by linarith))

/-- Below the lower index the corresponding eventual lower bound holds. -/
theorem eventually_power_le_of_lt_lowerIndex {psi : ℝ → ℝ} {p : ℝ}
    (hlower : (lowerExponents psi).Nonempty) (hbounded : BddAbove (lowerExponents psi))
    (hp0 : 0 ≤ p) (hp : p < lowerIndex psi) :
    ∀ᶠ x : ℝ in atTop, x ^ p ≤ psi x :=
  eventually_power_le_of_lowerExponent
    (mem_lowerExponents_of_lt_lowerIndex hlower hbounded hp0 hp)

/-- Every analytic triplet has the eventual upper-index power bound. -/
theorem triplet_eventually_le_power_upperIndex_add {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ)
    (d beta : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ x : ℝ in atTop,
      tripletExponent μ d beta x ≤ x ^ (upperIndex (tripletExponent μ d beta) + delta) := by
  have hq := tendsto_tripletExponent_div_sq hsupport hint d beta
  have hupper : (upperExponents (tripletExponent μ d beta)).Nonempty :=
    ⟨3, mem_upperExponents_of_quadratic_limit hq (by norm_num)⟩
  exact eventually_le_power_upperIndex_add hupper hdelta

/-- The infinite-variation analytic triplet has the corresponding lower-index bound. -/
theorem triplet_eventually_power_le_of_lt_lowerIndex {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) (d : ℝ)
    {beta : ℝ} (hbeta : 0 ≤ beta)
    (hvariation : 0 < beta ∨
      (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂μ) = ∞)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < lowerIndex (tripletExponent μ d beta)) :
    ∀ᶠ x : ℝ in atTop, x ^ p ≤ tripletExponent μ d beta x := by
  have hl := one_mem_lowerExponents
    (tendsto_tripletExponent_div_atTop hsupport hint d hbeta hvariation)
  have hq := tendsto_tripletExponent_div_sq hsupport hint d beta
  have hupper : (upperExponents (tripletExponent μ d beta)).Nonempty :=
    ⟨3, mem_upperExponents_of_quadratic_limit hq (by norm_num)⟩
  exact eventually_power_le_of_lt_lowerIndex ⟨1, hl⟩
    (lowerExponents_bddAbove hupper) hp0 hp

end LevyMaps.BlumenthalGetoorEstimates
