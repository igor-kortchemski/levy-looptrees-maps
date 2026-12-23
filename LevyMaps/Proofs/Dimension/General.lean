module

public import LevyMaps.Statements.Definitions
public import BGW.Geometry.Dimension.CoveringBounds

/-! # General inequalities between dimensions -/

@[expose] public section

namespace LevyMaps

open Set

open Filter Topology
open scoped NNReal ENNReal

private lemma coveringNumber_univ_ne_top {E : Type*} [MetricSpace E] [CompactSpace E]
    {ε : ℝ≥0} (hε : ε ≠ 0) : Metric.coveringNumber ε (univ : Set E) ≠ ⊤ := by
  obtain ⟨C, hC, hCfin, hCcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (s := (univ : Set E)) hε isCompact_univ
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hCfin)
    (hCcover.coveringNumber_le_encard hC)

private lemma zero_le_boxRatio_univ {E : Type*} [MetricSpace E] [Nonempty E]
    {ε : ℝ≥0} (hε : ε ≠ 0) (hε1 : ε < 1) :
    0 ≤ boxRatio (univ : Set E) ε := by
  apply EReal.div_nonneg
  · rw [ENNReal.zero_le_log_iff]
    exact_mod_cast (Order.one_le_iff_pos.mpr
      (Metric.coveringNumber_pos_iff.mpr (univ_nonempty : (univ : Set E).Nonempty)))
  · apply EReal.coe_nonneg.mpr
    apply Real.log_nonneg
    exact (one_lt_one_div (by exact_mod_cast (pos_iff_ne_zero.mpr hε))
      (by exact_mod_cast hε1)).le

private lemma coveringNumber_lt_rpow_of_boxRatio_lt {E : Type*} [MetricSpace E]
    {ε : ℝ≥0} (hε : ε ≠ 0) (hε1 : ε < 1) {t : ℝ}
    (h : boxRatio (univ : Set E) ε < (t : EReal)) :
    (Metric.coveringNumber ε (univ : Set E) : ℝ≥0∞) < (ε : ℝ≥0∞)⁻¹ ^ t := by
  have hεpos : (0 : ℝ) < ε := by exact_mod_cast (pos_iff_ne_zero.mpr hε)
  have hε1real : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hden : (0 : EReal) < (Real.log (1 / (ε : ℝ)) : EReal) :=
    EReal.coe_pos.mpr (Real.log_pos (one_lt_one_div hεpos hε1real))
  unfold boxRatio at h
  have hlog := (EReal.div_lt_iff hden (EReal.coe_ne_top _)).mp h
  rw [← ENNReal.log_lt_log_iff, ENNReal.log_rpow]
  simpa only [ENNReal.log_inv, ENNReal.log_of_nnreal hε, one_div, Real.log_inv,
    EReal.coe_mul, EReal.coe_neg] using hlog

theorem packingDim_le_upperMinkowskiDim {E : Type*} [PseudoEMetricSpace E] (A : Set E) :
    packingDim A ≤ upperMinkowskiDim A := by
  unfold packingDim
  refine iInf_le_of_le (fun _ : ℕ => A) ?_
  refine iInf_le_of_le (fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩) ?_
  simp

theorem dimH_le_lowerMinkowskiDim {E : Type*} [MetricSpace E] [CompactSpace E] [Nonempty E] :
    (dimH (univ : Set E) : EReal) ≤ lowerMinkowskiDim (univ : Set E) := by
  by_cases htop : lowerMinkowskiDim (univ : Set E) = ⊤
  · rw [htop]
    exact le_top
  have hnonneg : 0 ≤ lowerMinkowskiDim (univ : Set E) := by
    apply le_liminf_of_le (hf := by isBoundedDefault)
    have hepos : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
    filter_upwards [hepos,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0) < 1))] with ε hε hε1
    exact zero_le_boxRatio_univ (pos_iff_ne_zero.mp hε) hε1
  apply EReal.le_of_forall_lt_iff_le.mp
  intro s hLs
  have hs : 0 < s := by exact_mod_cast hnonneg.trans_lt hLs
  obtain ⟨t, hLt, hts⟩ := exists_between hLs
  lift t to ℝ using ⟨ne_top_of_lt hts,
    ne_bot_of_le_ne_bot (by simp : (0 : EReal) ≠ ⊥) (hnonneg.trans hLt.le)⟩
  have ht : 0 < t := by exact_mod_cast hnonneg.trans_lt hLt
  have hts' : t < s := by exact_mod_cast hts
  have hLt' : lowerMinkowskiDim (univ : Set E) < (t : EReal) := hLt
  let P (ε : ℝ≥0) :=
    (Metric.finite_minimalCover (ε := ε) (A := (univ : Set E))).toFinset
  let cover (ε : ℝ≥0) (i : P ε) : Set E := Metric.closedBall (i : E) (ε : ℝ)
  let cost (ε : ℝ≥0) : ℝ≥0∞ := ∑ i : P ε, Metric.ediam (cover ε i) ^ s
  let upper (ε : ℝ≥0) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ s * (ε : ℝ≥0∞) ^ (s - t)
  have hN (ε : ℝ≥0) (hε : ε ≠ 0) : Metric.coveringNumber ε (univ : Set E) ≠ ⊤ :=
    coveringNumber_univ_ne_top hε
  have hcard (ε : ℝ≥0) (hε : ε ≠ 0) :
      ((P ε).card : ℝ≥0∞) = (Metric.coveringNumber ε (univ : Set E) : ℝ≥0∞) := by
    norm_cast
    rw [← Metric.encard_minimalCover (hN ε hε)]
    simpa only [P] using
      (Metric.finite_minimalCover (ε := ε) (A := (univ : Set E))).encard_eq_coe_toFinset_card.symm
  have hcost_bound : ∃ᶠ ε in 𝓝[>] (0 : ℝ≥0), cost ε ≤ upper ε := by
    have hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ≥0), boxRatio (univ : Set E) ε < (t : EReal) :=
      frequently_lt_of_liminf_lt (hu := by isBoundedDefault) hLt'
    have hepos : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
    refine (hfreq.and_eventually (hepos.and
      (nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0) < 1))))).mono ?_
    rintro ε ⟨hratio, hε, hε1⟩
    have hNlt := coveringNumber_lt_rpow_of_boxRatio_lt (pos_iff_ne_zero.mp hε) hε1 hratio
    dsimp only [cost, upper]
    calc
      (∑ i : P ε, Metric.ediam (cover ε i) ^ s)
          ≤ ∑ _i : P ε, (2 * (ε : ℝ≥0∞)) ^ s := by
            apply Finset.sum_le_sum
            intro i hi
            apply ENNReal.rpow_le_rpow _ hs.le
            simpa only [cover, Metric.closedEBall_coe] using
              (Metric.ediam_closedEBall_le (x := (i : E)) (r := (ε : ℝ≥0∞)))
      _ = ((P ε).card : ℝ≥0∞) * (2 * (ε : ℝ≥0∞)) ^ s := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ε : ℝ≥0∞)⁻¹ ^ t * (2 * (ε : ℝ≥0∞)) ^ s := by
            rw [hcard ε (pos_iff_ne_zero.mp hε)]
            exact mul_le_mul hNlt.le le_rfl (by simp) (by simp)
      _ = (ε : ℝ≥0∞)⁻¹ ^ t * ((2 : ℝ≥0∞) ^ s * (ε : ℝ≥0∞) ^ s) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le]
      _ = (2 : ℝ≥0∞) ^ s * ((ε : ℝ≥0∞) ^ s / (ε : ℝ≥0∞) ^ t) := by
            rw [ENNReal.inv_rpow, div_eq_mul_inv]
            ac_rfl
      _ = (2 : ℝ≥0∞) ^ s * (ε : ℝ≥0∞) ^ (s - t) := by
            rw [ENNReal.rpow_sub s t (ENNReal.coe_ne_zero.mpr (pos_iff_ne_zero.mp hε))
              ENNReal.coe_ne_top]
  have hcoe : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
    ENNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hupper : Tendsto upper (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    exact (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
      (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num))
      (sub_pos.mpr hts')).comp hcoe
  have hcost : Filter.liminf cost (𝓝[>] (0 : ℝ≥0)) = 0 := by
    rw [← nonpos_iff_eq_zero]
    apply le_of_forall_pos_le_add
    intro δ hδ
    simp only [zero_add]
    apply liminf_le_of_frequently_le'
    refine (hcost_bound.and_eventually (hupper.eventually (Iic_mem_nhds hδ))).mono ?_
    exact fun ε h => h.1.trans h.2
  have hr : Tendsto (fun ε : ℝ≥0 => 2 * (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.rpow_one] using
      (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
      (c := (2 : ℝ≥0∞)) (by norm_num) zero_lt_one).comp hcoe
  have hdim : dimH (univ : Set E) ≤ (Real.toNNReal s : ℝ≥0∞) := by
    apply BGW.Geometry.Dimension.dimH_le_of_finite_covering_liminf_ne_top
      (d := Real.toNNReal s) (r := fun ε : ℝ≥0 => 2 * (ε : ℝ≥0∞))
      (t := cover) hr
    · exact Filter.Eventually.of_forall fun ε i => by
        simpa only [cover, Metric.closedEBall_coe] using
          (Metric.ediam_closedEBall_le (x := (i : E)) (r := (ε : ℝ≥0∞)))
    · have hepos : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
      filter_upwards [hepos] with ε hε
      have hc := Metric.isCover_minimalCover (hN ε (pos_iff_ne_zero.mp hε))
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hc
      intro x hx
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hc hx)
      apply Set.mem_iUnion.mpr
      exact ⟨⟨y, (Set.Finite.mem_toFinset Metric.finite_minimalCover).mpr hy⟩, hxy⟩
    · simp only [Real.coe_toNNReal s hs.le]
      change Filter.liminf cost (𝓝[>] (0 : ℝ≥0)) ≠ ⊤
      rw [hcost]
      simp
  calc
    (dimH (univ : Set E) : EReal) ≤ ((Real.toNNReal s : ℝ≥0∞) : EReal) := by exact_mod_cast hdim
    _ = (s : EReal) := by
      change ((Real.toNNReal s : ℝ) : EReal) = (s : EReal)
      rw [Real.coe_toNNReal s hs.le]

end LevyMaps
