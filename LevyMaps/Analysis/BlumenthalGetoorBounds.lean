module

public import LevyMaps.Analysis.BlumenthalGetoor
public import LevyMaps.Analysis.LaplaceLinearGrowth

/-!
# Bounds on analytic Blumenthal–Getoor indices

The growth-set definitions are those of Section 1.2 of the paper. Their
ordering and bounds `1 ≤ gamma ≤ eta ≤ 2` follow from the linear/quadratic
asymptotics of the Laplace exponent.
-/

@[expose] public section

namespace LevyMaps.BlumenthalGetoorBounds

open Filter Set MeasureTheory BlumenthalGetoor
open LaplaceExponent LaplaceAsymptotics LaplaceLinearGrowth LevyKernel
open scoped Topology ENNReal

/-- Reweight a normalized function at any positive parameter. -/
theorem normalized_reweight {x : ℝ} (hx : 0 < x) (psi : ℝ → ℝ) (a c : ℝ) :
    x ^ (-c) * psi x = x ^ (a - c) * (x ^ (-a) * psi x) := by
  rw [← mul_assoc, ← Real.rpow_add hx]
  rw [show a - c + (-a) = -c by ring]

/-- An equivalent expression using a ratio to a power. -/
theorem normalized_eq_power_mul_div {x : ℝ} (hx : 0 < x)
    (psi : ℝ → ℝ) (a c : ℝ) :
    x ^ (-c) * psi x = x ^ (a - c) * (psi x / x ^ a) := by
  rw [normalized_reweight hx psi a c, Real.rpow_neg hx.le a, div_eq_mul_inv]
  rw [mul_comm (psi x) (x ^ a)⁻¹]

/-- A divergent lower exponent is strictly below every vanishing upper exponent. -/
theorem lowerExponent_lt_upperExponent {psi : ℝ → ℝ} {c d : ℝ}
    (hc : c ∈ lowerExponents psi) (hd : d ∈ upperExponents psi) : c < d := by
  by_contra hcd
  have hdc : 0 ≤ c - d := sub_nonneg.mpr (le_of_not_gt hcd)
  have hlarge := hc.2.eventually (eventually_gt_atTop (1 : ℝ))
  have hsmall := hd.2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  obtain ⟨x, hx, hlarge, hsmall⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hlarge.and hsmall)).exists
  have hpow : 1 ≤ x ^ (c - d) := Real.one_le_rpow hx hdc
  have hnonneg : 0 ≤ x ^ (-c) * psi x := by linarith
  have hmul := mul_le_mul_of_nonneg_right hpow hnonneg
  rw [one_mul, ← normalized_reweight (show 0 < x by linarith) psi c d] at hmul
  linarith

/-- Existence of an upper exponent bounds the entire lower-exponent set. -/
theorem lowerExponents_bddAbove {psi : ℝ → ℝ}
    (hupper : (upperExponents psi).Nonempty) : BddAbove (lowerExponents psi) := by
  obtain ⟨d, hd⟩ := hupper
  exact ⟨d, fun c hc => (lowerExponent_lt_upperExponent hc hd).le⟩

/-- Upper exponents are nonnegative by definition. -/
theorem upperExponents_bddBelow (psi : ℝ → ℝ) : BddBelow (upperExponents psi) :=
  ⟨0, fun _ hc => hc.1⟩

/-- Both actual growth sets, rather than default empty suprema, determine the ordering. -/
theorem lowerIndex_le_upperIndex {psi : ℝ → ℝ}
    (hlower : (lowerExponents psi).Nonempty) (hupper : (upperExponents psi).Nonempty) :
    lowerIndex psi ≤ upperIndex psi := by
  unfold lowerIndex upperIndex
  exact le_csInf hupper (fun d hd =>
    csSup_le hlower (fun c hc => (lowerExponent_lt_upperExponent hc hd).le))

/-- Every exponent above a finite-power asymptotic scale is an upper exponent. -/
theorem mem_upperExponents_of_quadratic_limit {psi : ℝ → ℝ} {beta c : ℝ}
    (hlimit : Tendsto (fun x : ℝ => psi x / x ^ 2) atTop (𝓝 beta)) (hc : 2 < c) :
    c ∈ upperExponents psi := by
  refine ⟨by linarith, ?_⟩
  have hp := tendsto_rpow_neg_atTop (sub_pos.mpr hc)
  have hprod := hp.mul hlimit
  have hzero : (0 : ℝ) * beta = 0 := zero_mul _
  rw [hzero] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [show -(c - 2) = 2 - c by ring, ← Real.rpow_two x]
  exact (normalized_eq_power_mul_div hx psi 2 c).symm

/-- A right-hand interval of upper exponents bounds the infimum by its left endpoint. -/
theorem upperIndex_le_of_Ioi_subset {psi : ℝ → ℝ} {a : ℝ}
    (hupper : Ioi a ⊆ upperExponents psi) : upperIndex psi ≤ a := by
  by_contra h
  have ha : a < (a + upperIndex psi) / 2 := by linarith
  have hmem : (a + upperIndex psi) / 2 ∈ upperExponents psi := hupper ha
  have hle := csInf_le (upperExponents_bddBelow psi) hmem
  change upperIndex psi ≤ (a + upperIndex psi) / 2 at hle
  linarith

/-- Linear divergence is exactly membership of one in the lower growth set. -/
theorem one_mem_lowerExponents {psi : ℝ → ℝ}
    (hlinear : Tendsto (fun x : ℝ => psi x / x) atTop atTop) :
    (1 : ℝ) ∈ lowerExponents psi := by
  refine ⟨zero_le_one, ?_⟩
  simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_comm] using hlinear

/-- The two asymptotic facts used by the paper imply all its universal index bounds. -/
theorem indices_bounds_of_limits {psi : ℝ → ℝ} {beta : ℝ}
    (hlinear : Tendsto (fun x : ℝ => psi x / x) atTop atTop)
    (hquadratic : Tendsto (fun x : ℝ => psi x / x ^ 2) atTop (𝓝 beta)) :
    1 ≤ lowerIndex psi ∧ lowerIndex psi ≤ upperIndex psi ∧ upperIndex psi ≤ 2 := by
  have hupper : Ioi (2 : ℝ) ⊆ upperExponents psi :=
    fun _ hc => mem_upperExponents_of_quadratic_limit hquadratic hc
  have hupper_nonempty : (upperExponents psi).Nonempty :=
    ⟨3, hupper (by norm_num)⟩
  have h1 := one_mem_lowerExponents hlinear
  exact ⟨le_csSup (lowerExponents_bddAbove hupper_nonempty) h1,
    lowerIndex_le_upperIndex ⟨1, h1⟩ hupper_nonempty,
    upperIndex_le_of_Ioi_subset hupper⟩

/-- The analytic triplet satisfies the source's index bounds under its variation criterion. -/
theorem triplet_indices_bounds {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) (d : ℝ)
    {beta : ℝ} (hbeta : 0 ≤ beta)
    (hvariation : 0 < beta ∨
      (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂μ) = ∞) :
    1 ≤ lowerIndex (tripletExponent μ d beta) ∧
      lowerIndex (tripletExponent μ d beta) ≤ upperIndex (tripletExponent μ d beta) ∧
      upperIndex (tripletExponent μ d beta) ≤ 2 :=
  indices_bounds_of_limits
    (tendsto_tripletExponent_div_atTop hsupport hint d hbeta hvariation)
    (tendsto_tripletExponent_div_sq hsupport hint d beta)

/-- A positive finite power ratio supplies all strictly smaller lower exponents. -/
theorem mem_lowerExponents_of_power_limit {psi : ℝ → ℝ} {a C c : ℝ}
    (hlimit : Tendsto (fun x : ℝ => psi x / x ^ a) atTop (𝓝 C))
    (hC : 0 < C) (hc : 0 ≤ c) (hca : c < a) : c ∈ lowerExponents psi := by
  refine ⟨hc, ?_⟩
  have hp := tendsto_rpow_atTop (sub_pos.mpr hca)
  have hprod := hp.atTop_mul_pos hC hlimit
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (normalized_eq_power_mul_div hx psi a c).symm

/-- A finite power ratio supplies all strictly larger nonnegative upper exponents. -/
theorem mem_upperExponents_of_power_limit {psi : ℝ → ℝ} {a C c : ℝ}
    (hlimit : Tendsto (fun x : ℝ => psi x / x ^ a) atTop (𝓝 C))
    (hc : 0 ≤ c) (hca : a < c) : c ∈ upperExponents psi := by
  refine ⟨hc, ?_⟩
  have hp := tendsto_rpow_neg_atTop (sub_pos.mpr hca)
  have hprod := hp.mul hlimit
  rw [zero_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [show -(c - a) = a - c by ring]
  exact (normalized_eq_power_mul_div hx psi a c).symm

/-- An asymptotically positive pure-power ratio determines both analytic indices. -/
theorem indices_eq_of_power_limit {psi : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hlimit : Tendsto (fun x : ℝ => psi x / x ^ a) atTop (𝓝 C)) :
    lowerIndex psi = a ∧ upperIndex psi = a := by
  have hlower : Ico (0 : ℝ) a ⊆ lowerExponents psi :=
    fun _ hc => mem_lowerExponents_of_power_limit hlimit hC hc.1 hc.2
  have hupper : Ioi a ⊆ upperExponents psi := by
    intro c hc
    exact mem_upperExponents_of_power_limit hlimit (le_of_lt (ha.trans hc)) hc
  have hupper_nonempty : (upperExponents psi).Nonempty :=
    ⟨a + 1, hupper (by change a < a + 1; linarith)⟩
  have hlower_nonempty : (lowerExponents psi).Nonempty :=
    ⟨0, hlower ⟨le_rfl, ha⟩⟩
  have hge : a ≤ lowerIndex psi := by
    have h := csSup_le_csSup (lowerExponents_bddAbove hupper_nonempty)
      (show (Ico (0 : ℝ) a).Nonempty from ⟨0, le_rfl, ha⟩) hlower
    simpa only [csSup_Ico ha, lowerIndex] using h
  have horder := lowerIndex_le_upperIndex hlower_nonempty hupper_nonempty
  have hle := upperIndex_le_of_Ioi_subset hupper
  exact ⟨le_antisymm (horder.trans hle) hge, le_antisymm hle (hge.trans horder)⟩

/-- A linear drift is negligible relative to a power strictly greater than one. -/
theorem tendsto_power_add_linear_div {a : ℝ} (ha : 1 < a) (theta : ℝ) :
    Tendsto (fun x : ℝ => (x ^ a + theta * x) / x ^ a) atTop (𝓝 1) := by
  have htail := tendsto_rpow_neg_atTop (sub_pos.mpr ha)
  have hlim : Tendsto (fun x : ℝ => 1 + theta * x ^ (-(a - 1))) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.add (htail.const_mul theta))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpow : x ^ (1 - a) = x / x ^ a := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [show -(a - 1) = 1 - a by ring, hpow]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx a)]

/-- In particular, stable-with-drift analytic exponents have both indices equal to the index. -/
theorem indices_power_add_linear {a : ℝ} (ha : 1 < a) (theta : ℝ) :
    lowerIndex (fun x : ℝ => x ^ a + theta * x) = a ∧
      upperIndex (fun x : ℝ => x ^ a + theta * x) = a :=
  indices_eq_of_power_limit (zero_lt_one.trans ha) zero_lt_one
    (tendsto_power_add_linear_div ha theta)

/-- A positive Gaussian coefficient fixes both analytic triplet indices at two. -/
theorem triplet_indices_of_gaussian {μ : Measure ℝ}
    (hsupport : ∀ᵐ r ∂μ, 0 ≤ r) (hint : Integrable truncation μ) (d : ℝ)
    {beta : ℝ} (hbeta : 0 < beta) :
    lowerIndex (tripletExponent μ d beta) = 2 ∧
      upperIndex (tripletExponent μ d beta) = 2 := by
  have hlimit : Tendsto (fun x : ℝ => tripletExponent μ d beta x / x ^ (2 : ℝ))
      atTop (𝓝 beta) := by
    simpa only [Real.rpow_two] using tendsto_tripletExponent_div_sq hsupport hint d beta
  exact indices_eq_of_power_limit (by norm_num) hbeta hlimit

end LevyMaps.BlumenthalGetoorBounds
