module

public import LevyMaps.Statements.Definitions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # A lower bound for the packing dimension from small balls -/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology

private lemma two_rpow_neg_nat_eq_half_pow (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℝ)) = (1 / 2 : ℝ) ^ n := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow]
  norm_num

private lemma coveringNumber_lt_of_boxRatio_lt {E : Type*} [PseudoMetricSpace E]
    {B : Set E} {n : ℕ} {s' : ℝ}
    (hbox : boxRatio B ((1 / 2 : ℝ≥0) ^ (n + 2)) < (s' : EReal)) :
    (Metric.coveringNumber ((1 / 2 : ℝ≥0) ^ (n + 2)) B : ℝ≥0∞) <
      ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s')) := by
  let ε : ℝ≥0 := (1 / 2 : ℝ≥0) ^ (n + 2)
  have hε_coe : (ε : ℝ) = (1 / 2 : ℝ) ^ (n + 2) := by
    simp [ε]
  have hinv : 1 / (ε : ℝ) = (2 : ℝ) ^ (n + 2) := by
    rw [hε_coe, one_div, ← inv_pow]
    norm_num
  have hlog_den : Real.log (1 / (ε : ℝ)) = ((n : ℝ) + 2) * Real.log 2 := by
    rw [hinv, Real.log_pow]
    push_cast
    ring
  have hden_pos : 0 < Real.log (1 / (ε : ℝ)) := by
    rw [hlog_den]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hbox' : boxRatio B ε < (s' : EReal) := hbox
  simp only [boxRatio] at hbox'
  have hdiv := (EReal.div_lt_iff (c := (Real.log (1 / (ε : ℝ)) : EReal))
    (by exact_mod_cast hden_pos) (EReal.coe_ne_top (Real.log (1 / (ε : ℝ))))).1 hbox'
  have hlog_lt : ENNReal.log (Metric.coveringNumber ε B : ℝ≥0∞) <
      ((((n : ℝ) + 2) * s' * Real.log 2 : ℝ) : EReal) := by
    have hmul : (s' : EReal) * (Real.log (1 / (ε : ℝ)) : EReal) =
        ((((n : ℝ) + 2) * s' * Real.log 2 : ℝ) : EReal) := by
      rw [hlog_den, ← EReal.coe_mul]
      congr 1
      ring
    rw [hmul] at hdiv
    exact hdiv
  have hlog_rhs : ENNReal.log (ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s'))) =
      ((((n : ℝ) + 2) * s' * Real.log 2 : ℝ) : EReal) := by
    have hpos : 0 < (2 : ℝ) ^ (((n : ℝ) + 2) * s') :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [ENNReal.log_ofReal_of_pos hpos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hfinal : ENNReal.log (Metric.coveringNumber ε B : ℝ≥0∞) <
      ENNReal.log (ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s'))) := by
    rw [hlog_rhs]
    exact hlog_lt
  exact ENNReal.log_lt_log_iff.mp hfinal

private lemma measure_le_of_cover {E : Type*} [MetricSpace E] [MeasurableSpace E] (μ : Measure E)
    {B S : Set E} {n : ℕ} {s s' : ℝ} {ε : ℝ≥0}
    (hε : (ε : ℝ) = (1 / 2 : ℝ) ^ (n + 2))
    (hSB : S ⊆ B)
    (hSball : ∀ x ∈ S, μ (Metric.closedBall x ((2 : ℝ) ^ (-(n : ℝ)))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(n * s))))
    (hN_lt : (Metric.coveringNumber ε B : ℝ≥0∞) <
      ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s'))) :
    μ S ≤ ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s' - (n : ℝ) * s)) := by
  classical
  have hN_top : Metric.coveringNumber ε B ≠ ⊤ := by
    intro htop
    rw [htop] at hN_lt
    simp only [ENat.toENNReal_top] at hN_lt
    exact not_top_lt hN_lt
  obtain ⟨C, hCB, hCfin, hCcover, hCenc⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hN_top
  let T : Finset E := hCfin.toFinset
  have hTcard_lt : ((T.card : ℕ∞) : ℝ≥0∞) <
      ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s')) := by
    have hcard_eq : ((T.card : ℕ∞) : ℝ≥0∞) = (Metric.coveringNumber ε B : ℝ≥0∞) := by
      rw [← hCenc, hCfin.encard_eq_coe_toFinset_card]
    rw [hcard_eq]
    exact hN_lt
  let T' : Finset E := T.filter fun c => (Metric.closedBall c ε ∩ S).Nonempty
  have hS_subset : S ⊆ ⋃ c ∈ T', Metric.closedBall c ε := by
    intro x hxS
    have hxB : x ∈ B := hSB hxS
    have hxcover := (Metric.isCover_iff_subset_iUnion_closedBall.mp hCcover) hxB
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp hxcover
    have hcT : c ∈ T := hCfin.mem_toFinset.mpr hcC
    have hcT' : c ∈ T' := by
      refine Finset.mem_filter.mpr ⟨hcT, ?_⟩
      exact ⟨x, hxc, hxS⟩
    exact Set.mem_iUnion₂.mpr ⟨c, hcT', hxc⟩
  have hterm_le : ∀ c ∈ T', μ (Metric.closedBall c ε) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(n * s))) := by
    intro c hc
    obtain ⟨hcT, hxne⟩ := Finset.mem_filter.mp hc
    obtain ⟨x, hxc, hxS⟩ := hxne
    have hxc_dist : dist x c ≤ (ε : ℝ) := Metric.mem_closedBall.mp hxc
    have hball_sub : Metric.closedBall c ε ⊆ Metric.closedBall x ((2 : ℝ) ^ (-(n : ℝ))) := by
      intro y hy
      rw [Metric.mem_closedBall] at hy ⊢
      have hyc : dist y c ≤ (ε : ℝ) := hy
      have hcx : dist c x ≤ (ε : ℝ) := by simpa [dist_comm] using hxc_dist
      calc
        dist y x ≤ dist y c + dist c x := dist_triangle y c x
        _ ≤ (ε : ℝ) + (ε : ℝ) := add_le_add hyc hcx
        _ = (1 / 2 : ℝ) ^ (n + 1) := by
              rw [hε]
              have hpow : (1 / 2 : ℝ) ^ (n + 2) =
                  (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) := by
                rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
              rw [hpow]
              ring
        _ ≤ (1 / 2 : ℝ) ^ n := by
              rw [pow_succ]
              exact mul_le_of_le_one_right (pow_nonneg (by norm_num) n) (by norm_num)
        _ = (2 : ℝ) ^ (-(n : ℝ)) := (two_rpow_neg_nat_eq_half_pow n).symm
    exact (measure_mono hball_sub).trans (hSball x hxS)
  calc
    μ S ≤ μ (⋃ c ∈ T', Metric.closedBall c ε) := measure_mono hS_subset
    _ ≤ ∑ c ∈ T', μ (Metric.closedBall c ε) := measure_biUnion_finset_le (μ := μ) T' (fun c => Metric.closedBall c ε)
    _ ≤ ∑ c ∈ T', ENNReal.ofReal ((2 : ℝ) ^ (-(n * s))) := Finset.sum_le_sum hterm_le
    _ = ((T'.card : ℕ∞) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(n * s))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp
    _ ≤ ((T.card : ℕ∞) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-(n * s))) := by
          have hcard_le_nat : T'.card ≤ T.card := Finset.card_filter_le T _
          have hcard_le_cast : ((T'.card : ℕ∞) : ℝ≥0∞) ≤ ((T.card : ℕ∞) : ℝ≥0∞) := by
            exact_mod_cast hcard_le_nat
          exact mul_le_mul_left hcard_le_cast _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s')) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(n * s))) := by
          exact mul_le_mul_left hTcard_lt.le _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s' - (n : ℝ) * s)) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (((n : ℝ) + 2) * s'))]
          congr 1
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1

private lemma summable_two_rpow_sub (s s' : ℝ) (hs' : s' < s) :
    Summable fun n : ℕ => (2 : ℝ) ^ (((n : ℝ) + 2) * s' - (n : ℝ) * s) := by
  let r : ℝ := (2 : ℝ) ^ (-(s - s'))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt_one : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hgeom : Summable fun n : ℕ => r ^ n :=
    summable_geometric_of_lt_one hr_pos.le hr_lt_one
  have hg_eq : ∀ n : ℕ, (2 : ℝ) ^ (((n : ℝ) + 2) * s' - (n : ℝ) * s) =
      (2 : ℝ) ^ (2 * s') * r ^ n := by
    intro n
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-(s - s')) n]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  simpa only [hg_eq] using hgeom.mul_left ((2 : ℝ) ^ (2 * s'))

theorem le_packingDim_of_frequently_small_ball {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) {A : Set E}
    (hA : μ A ≠ 0)
    (hball : ∀ x ∈ A, ∃ᶠ n : ℕ in atTop,
      μ (Metric.closedBall x ((2 : ℝ) ^ (-(n : ℝ)))) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n * s)))) :
    (s : EReal) ≤ packingDim A := by
  classical
  rw [packingDim]
  refine le_iInf fun t => le_iInf fun ht => ?_
  have hcover : A ⊆ ⋃ i, A ∩ t i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  have hex : ∃ i, μ (A ∩ t i) ≠ 0 := by
    by_contra h
    have hzero : ∀ i, μ (A ∩ t i) = 0 := by
      intro i
      by_contra hi
      exact h ⟨i, hi⟩
    have hsum : ∑' i, μ (A ∩ t i) = 0 := by simp [hzero]
    have hle : μ A ≤ ∑' i, μ (A ∩ t i) :=
      (measure_mono hcover).trans (measure_iUnion_le (μ := μ) (fun i => A ∩ t i))
    have hA_le_zero : μ A ≤ 0 := by
      calc μ A ≤ ∑' i, μ (A ∩ t i) := hle
        _ = 0 := hsum
    exact hA (le_antisymm hA_le_zero zero_le)
  obtain ⟨i, hiμ⟩ := hex
  refine le_trans ?_ (le_iSup (fun i => upperMinkowskiDim (t i)) i)
  set B : Set E := t i with hB
  change (s : EReal) ≤ upperMinkowskiDim B
  have hBμ : μ (A ∩ B) ≠ 0 := by simpa only [hB] using hiμ
  by_contra hnot_le
  have hlt : upperMinkowskiDim B < (s : EReal) := not_le.mp hnot_le
  obtain ⟨s0, hs0_upper, hs0_s⟩ := EReal.exists_between_coe_real hlt
  let s' : ℝ := max s0 (s / 2)
  have hs'_lt : s' < s := by
    have : s0 < s := EReal.coe_lt_coe_iff.mp hs0_s
    exact max_lt this (by linarith)
  have hs'_pos : 0 < s' :=
    lt_of_lt_of_le (by linarith : 0 < s / 2) (le_max_right _ _)
  have hlt' : upperMinkowskiDim B < (s' : EReal) := by
    refine hs0_upper.trans_le ?_
    exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
  have hlim : limsup (boxRatio B) (𝓝[>] (0 : ℝ≥0)) < (s' : EReal) := by
    simpa only [upperMinkowskiDim] using hlt'
  have hev : ∀ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), boxRatio B ε < (s' : EReal) :=
    eventually_lt_of_limsup_lt hlim
  let ε : ℕ → ℝ≥0 := fun n => (1 / 2 : ℝ≥0) ^ (n + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n => pow_pos (by norm_num) _
  have hε_coe : ∀ n, (ε n : ℝ) = (1 / 2 : ℝ) ^ (n + 2) := by
    intro n
    simp [ε]
  have hε_tendsto : Tendsto ε atTop (𝓝[>] (0 : ℝ≥0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε ?_ ?_
    · have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
        NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) (by norm_num)
      have hshift := hpow.mul_const ((1 / 2 : ℝ≥0) ^ 2)
      simpa [ε, pow_add] using hshift
    · exact Eventually.of_forall hε_pos
  have hev_seq : ∀ᶠ n : ℕ in atTop, boxRatio B (ε n) < (s' : EReal) :=
    hε_tendsto.eventually hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_seq
  let A' : Set E := A ∩ B
  have hA'μ : μ A' ≠ 0 := by simpa only [A'] using hBμ
  let F : ℕ → Set E := fun n =>
    {x | x ∈ A' ∧ N ≤ n ∧
      μ (Metric.closedBall x ((2 : ℝ) ^ (-(n : ℝ)))) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n * s)))}
  have hA'_subset : A' ⊆ limsup F atTop := by
    intro x hx
    rw [mem_limsup_iff_frequently_mem]
    have hNev : ∀ᶠ n : ℕ in atTop, N ≤ n :=
      eventually_atTop.mpr ⟨N, fun n hn => hn⟩
    have hfreq : ∃ᶠ n : ℕ in atTop,
        (μ (Metric.closedBall x ((2 : ℝ) ^ (-(n : ℝ)))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(n * s)))) ∧ N ≤ n :=
      (hball x hx.1).and_eventually hNev
    refine hfreq.mono ?_
    intro n hn
    exact ⟨hx, hn.2, hn.1⟩
  let g : ℕ → ℝ := fun n => (2 : ℝ) ^ (((n : ℝ) + 2) * s' - (n : ℝ) * s)
  have hg_summable : Summable g := by
    simpa only [g] using summable_two_rpow_sub s s' hs'_lt
  have hterm_bound : ∀ n : ℕ, μ (F n) ≤ ENNReal.ofReal (g n) := by
    intro n
    by_cases hn : N ≤ n
    · have hbox : boxRatio B (ε n) < (s' : EReal) := hN n hn
      have hcover_lt : (Metric.coveringNumber (ε n) B : ℝ≥0∞) <
          ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s')) :=
        coveringNumber_lt_of_boxRatio_lt hbox
      have hSB : F n ⊆ B := by
        intro x hx
        exact hx.1.2
      have hSball : ∀ x ∈ F n,
          μ (Metric.closedBall x ((2 : ℝ) ^ (-(n : ℝ)))) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(n * s))) := by
        intro x hx
        exact hx.2.2
      have hbound : μ (F n) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) + 2) * s' - (n : ℝ) * s)) :=
        measure_le_of_cover (μ := μ) (ε := ε n) (hε := hε_coe n) hSB hSball hcover_lt
      simpa only [g] using hbound
    · have hFempty : F n = ∅ := by
        ext x
        simp [F, hn]
      rw [hFempty, measure_empty]
      exact zero_le
  have htsum_le : ∑' n, μ (F n) ≤ ∑' n, ENNReal.ofReal (g n) :=
    ENNReal.tsum_le_tsum hterm_bound
  have hsum_ne_top : ∑' n, μ (F n) ≠ ⊤ := by
    have hlt_top : ∑' n, μ (F n) < ⊤ :=
      lt_of_le_of_lt htsum_le hg_summable.tsum_ofReal_lt_top
    exact hlt_top.ne
  have hlimsup_zero : μ (limsup F atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum_ne_top
  have hA'_zero : μ A' = 0 := by
    have hA'_le_zero : μ A' ≤ 0 := by
      calc μ A' ≤ μ (limsup F atTop) := measure_mono hA'_subset
        _ = 0 := hlimsup_zero
    exact le_antisymm hA'_le_zero zero_le
  exact hA'μ hA'_zero

end LevyMaps
