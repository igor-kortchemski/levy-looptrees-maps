module

public import LevyMaps.Proofs.Dimension.General
public import LevyMaps.Proofs.Dimension.LowerBounds
public import LevyMaps.Proofs.Dimension.UpperBounds
public import LevyMaps.Proofs.Theorem11.Dimensions

/-!
# Dimensions of a space whose balls of radius `h` have mass of order `1/ψ(h^{-2})`
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW BlumenthalGetoor
open scoped Pointwise unitInterval NNReal ENNReal

private lemma map_sq_atTop : Filter.map (fun x : ℝ => x ^ 2) atTop = atTop := by
  apply le_antisymm
  · exact tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  · intro s hs
    rw [Filter.mem_map, Filter.mem_atTop_sets] at hs
    obtain ⟨a, ha⟩ := hs
    rw [Filter.mem_atTop_sets]
    rcases le_total 0 a with ha0 | ha0
    · refine ⟨a ^ 2, ?_⟩
      intro x hx
      have hx0 : 0 ≤ x := by nlinarith [sq_nonneg a]
      have hsqrt : a ≤ Real.sqrt x := by
        rw [← Real.sq_sqrt hx0] at hx
        exact (sq_le_sq₀ ha0 (Real.sqrt_nonneg x)).mp hx
      simpa [Real.sq_sqrt hx0] using ha (Real.sqrt x) hsqrt
    · refine ⟨a ^ 2, ?_⟩
      intro x hx
      have hx0 : 0 ≤ x := le_trans (sq_nonneg a) hx
      have hsqrt : a ≤ Real.sqrt x := le_trans ha0 (Real.sqrt_nonneg x)
      simpa [Real.sq_sqrt hx0] using ha (Real.sqrt x) hsqrt

private lemma rpow_sq_neg_half {q c : ℝ} (hq : 0 < q) :
    (q ^ 2) ^ (-(c / 2)) = q ^ (-c) := by
  calc
    (q ^ 2) ^ (-(c / 2)) = (q ^ (2 : ℝ)) ^ (-(c / 2)) := by
      exact congrArg (fun y : ℝ => y ^ (-(c / 2))) (Real.rpow_natCast q 2).symm
    _ = q ^ ((2 : ℝ) * (-(c / 2))) := (Real.rpow_mul hq.le (2 : ℝ) (-(c / 2))).symm
    _ = q ^ (-c) := by
      congr 1
      ring

private lemma rpow_sq_neg {q a : ℝ} (hq : 0 < q) :
    (q ^ 2) ^ (-a) = q ^ (-(2 * a)) := by
  have h := rpow_sq_neg_half (q := q) (c := 2 * a) hq
  have hc : -(2 * a / 2) = -a := by ring
  rw [hc] at h
  exact h

private lemma sq_rpow_two {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x ^ a) ^ 2 = x ^ (2 * a) := by
  calc
    (x ^ a) ^ 2 = (x ^ a) ^ (2 : ℝ) := (Real.rpow_natCast (x ^ a) 2).symm
    _ = x ^ (a * 2) := (Real.rpow_mul hx a 2).symm
    _ = x ^ (2 * a) := by
      congr 1
      ring

private lemma tendsto_comp_sq_iff {psi : ℝ → ℝ} {c : ℝ} {L : Filter ℝ} :
    Tendsto (fun q : ℝ => (q ^ 2) ^ (-c) * psi (q ^ 2)) atTop L ↔
      Tendsto (fun x : ℝ => x ^ (-c) * psi x) atTop L := by
  have h : Tendsto ((fun x : ℝ => x ^ (-c) * psi x) ∘ fun q : ℝ => q ^ 2) atTop L ↔
      Tendsto (fun x : ℝ => x ^ (-c) * psi x)
        (Filter.map (fun x : ℝ => x ^ 2) atTop) L :=
    tendsto_map'_iff.symm
  rw [map_sq_atTop] at h
  exact h

private lemma exponents_comp_sq_set (psi : ℝ → ℝ) (P : Filter ℝ) :
    {c : ℝ | 0 ≤ c ∧ Tendsto (fun q : ℝ => q ^ (-c) * psi (q ^ 2)) atTop P} =
      (2 : ℝ) • {c : ℝ | 0 ≤ c ∧ Tendsto (fun x : ℝ => x ^ (-c) * psi x) atTop P} := by
  ext c
  rw [Set.mem_smul_set]
  simp only [Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨hc0, hlim⟩
    have hlim' : Tendsto (fun x : ℝ => x ^ (-(c / 2)) * psi x) atTop P := by
      rw [← tendsto_comp_sq_iff (psi := psi) (c := c / 2) (L := P)]
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      rw [rpow_sq_neg_half (c := c) hq]
    refine ⟨c / 2, ⟨by linarith, hlim'⟩, ?_⟩
    ring
  · rintro ⟨a, ⟨ha0, hlim⟩, hca⟩
    rw [← hca]
    refine ⟨by linarith, ?_⟩
    have hcomp := (tendsto_comp_sq_iff (psi := psi) (c := a) (L := P)).mpr hlim
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    rw [rpow_sq_neg (a := a) hq]

private lemma lowerExponents_comp_sq_set (psi : ℝ → ℝ) :
    lowerExponents (fun q : ℝ => psi (q ^ 2)) = (2 : ℝ) • lowerExponents psi :=
  exponents_comp_sq_set psi atTop

private lemma upperExponents_comp_sq_set (psi : ℝ → ℝ) :
    upperExponents (fun q : ℝ => psi (q ^ 2)) = (2 : ℝ) • upperExponents psi :=
  exponents_comp_sq_set psi (𝓝 0)

/-- The exponents of `q ↦ ψ(q²)` are twice those of `ψ`. -/
theorem lowerIndex_comp_sq {T : LevyTriple} (hT : T.Admissible) :
    lowerIndex (fun q => T.psi (q ^ 2)) = 2 * lowerIndex T.psi := by
  have _ := hT
  rw [lowerIndex, lowerIndex, lowerExponents_comp_sq_set]
  rw [Real.sSup_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [smul_eq_mul]

theorem upperIndex_comp_sq {T : LevyTriple} (hT : T.Admissible) :
    upperIndex (fun q => T.psi (q ^ 2)) = 2 * upperIndex T.psi := by
  have _ := hT
  rw [upperIndex, upperIndex, upperExponents_comp_sq_set]
  rw [Real.sInf_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [smul_eq_mul]

/-- If the right halves of the balls of radius `2⁻ⁿ` have mass at most `1/ψ(2^{2n(1-δ)})` and if
`2^{nδ} ψ(2^{2n})` balls of radius `4·2⁻ⁿ` cover the space, its Hausdorff and lower Minkowski dimensions
are `2 γ`, and its packing and upper Minkowski dimensions are `2 η`. -/
theorem dimensions_eq_two_mul {T : LevyTriple} (hT : T.Admissible)
    (d : CodedMetricMeasure.ContinuousPseudometric I)
    (hball : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop,
      volume (rightBall d n u) ≤ ENNReal.ofReal (T.psi ((2 : ℝ) ^ (2 * n * (1 - δ))))⁻¹)
    (hcover : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) (univ : Set (CodedMetricMeasure.Space d)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ (2 * n)))) :
    (dimH (univ : Set (CodedMetricMeasure.Space d)) : EReal) = (2 * lowerIndex T.psi : ℝ) ∧
      lowerMinkowskiDim (univ : Set (CodedMetricMeasure.Space d)) = (2 * lowerIndex T.psi : ℝ) ∧
      packingDim (univ : Set (CodedMetricMeasure.Space d)) = (2 * upperIndex T.psi : ℝ) ∧
      upperMinkowskiDim (univ : Set (CodedMetricMeasure.Space d)) = (2 * upperIndex T.psi : ℝ) := by
  obtain ⟨L, hL1, hψpos, hψmono⟩ := exists_psi_pos_strictMonoOn hT
  let psi : ℝ → ℝ := fun q => T.psi (q ^ 2)
  have hpsi_pos : ∀ᶠ l in atTop, 0 < psi l := by
    filter_upwards [eventually_ge_atTop L] with l hl
    have hl1 : 1 ≤ l := hL1.trans hl
    have hll : l ≤ l ^ 2 := by
      have hmul : 0 ≤ l * (l - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    exact hψpos (l ^ 2) (hl.trans hll)
  have hmono : MonotoneOn psi (Ici L) := by
    intro a ha b hb hab
    have haL : L ≤ a := ha
    have hbL : L ≤ b := hb
    rcases lt_or_eq_of_le hab with hlt | rfl
    · have ha0 : 0 ≤ a := by linarith [hL1.trans haL]
      have ha2 : L ≤ a ^ 2 := by
        have hmul : 0 ≤ a * (a - 1) := mul_nonneg ha0 (by linarith [hL1.trans haL])
        nlinarith
      have hb2 : L ≤ b ^ 2 := by
        have hb1 : 1 ≤ b := hL1.trans hbL
        have hmul : 0 ≤ b * (b - 1) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have hab2 : a ^ 2 < b ^ 2 := by
        have hprod : 0 < (b - a) * (b + a) :=
          mul_pos (by linarith) (by linarith)
        nlinarith
      exact (hψmono ha2 hb2 hab2).le
    · exact le_rfl
  have hupperψ : (upperExponents T.psi).Nonempty :=
    ⟨3, _root_.LevyMaps.BlumenthalGetoorBounds.mem_upperExponents_of_quadratic_limit
      (LaplaceAsymptotics.tendsto_tripletExponent_div_sq (hT.ae_pos.mono fun _ h => h.le)
        hT.integrable_min T.d T.β) (by norm_num)⟩
  have hlowerψ : BddAbove (lowerExponents T.psi) :=
    _root_.LevyMaps.BlumenthalGetoorBounds.lowerExponents_bddAbove hupperψ
  have hupper_psi : (upperExponents psi).Nonempty := by
    rw [show psi = fun q : ℝ => T.psi (q ^ 2) from rfl, upperExponents_comp_sq_set]
    rcases hupperψ with ⟨a, ha⟩
    exact ⟨2 • a, ⟨a, ha, rfl⟩⟩
  have hbdd_psi : BddAbove (lowerExponents psi) := by
    rw [show psi = fun q : ℝ => T.psi (q ^ 2) from rfl, lowerExponents_comp_sq_set]
    rcases hlowerψ with ⟨M, hM⟩
    refine ⟨2 * M, ?_⟩
    rintro x ⟨a, ha, rfl⟩
    change 2 * a ≤ 2 * M
    exact mul_le_mul_of_nonneg_left (hM ha) (by norm_num)
  have hball_psi : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop,
      volume (rightBall d n u) ≤ ENNReal.ofReal (psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹ := by
    intro δ hδ0 hδ1
    filter_upwards [hball δ hδ0 hδ1] with u hu
    refine hu.mono ?_
    intro n hn
    have hsq : ((2 : ℝ) ^ ((n : ℝ) * (1 - δ))) ^ 2 =
        (2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ)) := by
      rw [sq_rpow_two (by norm_num) ((n : ℝ) * (1 - δ))]
      congr 1
      ring
    simpa only [psi, hsq] using hn
  have hcover_psi : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n)
        (univ : Set (CodedMetricMeasure.Space d)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n * δ) * psi ((2 : ℝ) ^ n)) := by
    intro δ hδ
    filter_upwards [hcover δ hδ] with n hn
    have hsq : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by
      calc
        ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (n * 2) := (pow_mul (2 : ℝ) n 2).symm
        _ = (2 : ℝ) ^ (2 * n) := by rw [mul_comm n 2]
    simpa only [psi, hsq] using hn
  obtain ⟨h_dim_lower, h_pack_upper⟩ :=
    index_le_dim_of_volume_rightBall_le d hmono hpsi_pos hball_psi
  obtain ⟨h_mink_lower, h_mink_upper⟩ := minkowskiDim_le_of_coveringNumber_le
    (univ : Set (CodedMetricMeasure.Space d)) hmono hpsi_pos hupper_psi hbdd_psi hcover_psi
  have hlow_eq : lowerIndex psi = 2 * lowerIndex T.psi := lowerIndex_comp_sq hT
  have hup_eq : upperIndex psi = 2 * upperIndex T.psi := upperIndex_comp_sq hT
  rw [hlow_eq] at h_dim_lower h_mink_lower
  rw [hup_eq] at h_pack_upper h_mink_upper
  have : Nonempty (CodedMetricMeasure.Space d) := ⟨CodedMetricMeasure.project _ 0⟩
  have hd := dimH_le_lowerMinkowskiDim (E := CodedMetricMeasure.Space d)
  have hp := packingDim_le_upperMinkowskiDim (univ : Set (CodedMetricMeasure.Space d))
  exact ⟨le_antisymm (hd.trans h_mink_lower) h_dim_lower,
    le_antisymm h_mink_lower (h_dim_lower.trans hd),
    le_antisymm (hp.trans h_mink_upper) h_pack_upper,
    le_antisymm h_mink_upper (h_pack_upper.trans hp)⟩

end LevyMaps
