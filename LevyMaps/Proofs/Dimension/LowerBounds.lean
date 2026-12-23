module

public import LevyMaps.Proofs.Dimension.PackingDensity
public import LevyMaps.Proofs.Dimension.Symmetrisation
public import BGW.Geometry.Dimension.LocalMassDistribution

/-! # Lower bounds for the dimensions of a coded space from right balls -/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory BlumenthalGetoor
open scoped unitInterval
open scoped NNReal ENNReal Topology

/-- The weight `max 0 (psi (2^(n(1 - δ))))⁻¹`. -/
private noncomputable def rightBallWeight (psi : ℝ → ℝ) (δ : ℝ) (n : ℕ) : ℝ :=
  max 0 (psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹

private lemma two_rpow_neg_add_two (n : ℕ) :
    (2 : ℝ) ^ (-((n : ℝ) + 2)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [show -((n : ℝ) + 2) = (-2 : ℝ) + -(n : ℝ) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hn : (2 : ℝ) ^ (-(n : ℝ)) = (1 / 2 : ℝ) ^ n := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    norm_num
  rw [h2, hn]

private lemma exists_nat_two_rpow_neg_lt {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, (2 : ℝ) ^ (-((n : ℝ) + 2)) < r := by
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hr))
  refine ⟨N, ?_⟩
  have hN' : (1 / 2 : ℝ) ^ N < r := by simpa only [Set.mem_Iio] using hN N le_rfl
  rw [two_rpow_neg_add_two N]
  calc
    (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ N := by
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]
    _ < r := hN'

private lemma exists_two_rpow_dyadic_interval {r : ℝ} (hr : 0 < r) {N0 : ℕ}
    (hrN : r ≤ (2 : ℝ) ^ (-((N0 : ℝ) + 1))) :
    ∃ n : ℕ, N0 ≤ n ∧ r ≤ (2 : ℝ) ^ (-((n : ℝ) + 1)) ∧
      (2 : ℝ) ^ (-((n : ℝ) + 2)) < r := by
  have hex : ∃ n : ℕ, N0 ≤ n ∧ (2 : ℝ) ^ (-((n : ℝ) + 2)) < r := by
    obtain ⟨n, hn⟩ := exists_nat_two_rpow_neg_lt hr
    by_cases h : N0 ≤ n
    · exact ⟨n, h, hn⟩
    · refine ⟨N0, le_rfl, ?_⟩
      have hnN : n ≤ N0 := le_of_not_ge h
      have hcast : (n : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hnN
      have hle : (2 : ℝ) ^ (-((N0 : ℝ) + 2)) ≤ (2 : ℝ) ^ (-((n : ℝ) + 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        linarith
      exact lt_of_le_of_lt hle hn
  set n := Nat.find hex with hn_def
  have hspec : N0 ≤ n ∧ (2 : ℝ) ^ (-((n : ℝ) + 2)) < r := by
    rw [hn_def]
    exact Nat.find_spec hex
  refine ⟨n, hspec.1, ?_, hspec.2⟩
  by_contra hnot
  have hlt : (2 : ℝ) ^ (-((n : ℝ) + 1)) < r := lt_of_not_ge hnot
  rcases eq_or_lt_of_le hspec.1 with hn_eq | hn_gt
  · rw [show n = N0 from hn_eq.symm] at hlt
    exact not_lt_of_ge hrN hlt
  · have hprev : N0 ≤ n - 1 := by omega
    have hnm : n - 1 < Nat.find hex := by rw [← hn_def]; omega
    have hcast : (((n - 1 : ℕ) : ℝ) + 2) = (n : ℝ) + 1 := by
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        norm_num
      rw [hsub]
      ring
    have hPprev : (2 : ℝ) ^ (-((((n - 1 : ℕ) : ℝ)) + 2)) < r := by
      rw [hcast]
      exact hlt
    exact Nat.find_min hex hnm ⟨hprev, hPprev⟩

private lemma measurableSet_eventually_closedBall_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (r : ℕ → ℝ) (c : ℕ → ℝ≥0∞) :
    MeasurableSet {x : X | ∀ᶠ n : ℕ in atTop,
      μ (Metric.closedBall x (r n)) ≤ c n} := by
  have hmeas (n : ℕ) : Measurable (fun x : X => μ (Metric.closedBall x (r n))) := by
    have hset : MeasurableSet {p : X × X | dist p.1 p.2 ≤ r n} :=
      (isClosed_le continuous_dist continuous_const).measurableSet
    simpa only [Metric.closedBall, Set.preimage_ofPred_eq, dist_comm] using
      (measurable_measure_prodMk_left (ν := μ)
        (s := {p : X × X | dist p.1 p.2 ≤ r n}) hset)
  have hEq : {x : X | ∀ᶠ n : ℕ in atTop,
        μ (Metric.closedBall x (r n)) ≤ c n} =
      ⋃ N : ℕ, ⋂ n : ℕ, (if N ≤ n then
        {x : X | μ (Metric.closedBall x (r n)) ≤ c n} else Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_ite_univ_right]
    rw [Filter.eventually_atTop]
  rw [hEq]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => ?_
  by_cases h : N ≤ n
  · simp [h, measurableSet_le (hmeas n) measurable_const]
  · simp [h]

private lemma exists_positive_rightGoodSet
    (d : CodedMetricMeasure.ContinuousPseudometric I) {psi : ℝ → ℝ} {δ : ℝ}
    (hball : ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop,
      volume (rightBall d n u) ≤ ENNReal.ofReal (psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹) :
    ∃ N : ℕ, 0 < volume (rightGoodSet d (rightBallWeight psi δ) N) := by
  let v := rightBallWeight psi δ
  have hv : ∀ n, 0 ≤ v n := fun n => le_max_left _ _
  have hgood : ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop,
      volume (rightBall d n u) ≤ ENNReal.ofReal (v n) := by
    filter_upwards [hball] with u hu
    filter_upwards [hu] with n hn
    have h_eq : ENNReal.ofReal (psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹ =
        ENNReal.ofReal (v n) := by
      dsimp [v, rightBallWeight]
      by_cases h : 0 ≤ (psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹
      · rw [max_eq_right h]
      · rw [max_eq_left (le_of_not_ge h), ENNReal.ofReal_of_nonpos (le_of_not_ge h),
          ENNReal.ofReal_zero]
    rwa [h_eq] at hn
  have hlim := tendsto_volume_rightGoodSet d v hgood
  have hev : ∀ᶠ N in atTop, (0 : ℝ≥0∞) < volume (rightGoodSet d v N) :=
    hlim.eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := hev.exists
  exact ⟨N, by simpa [v] using hN⟩

private lemma ae_closedBall_le_of_rightGoodSet
    (d : CodedMetricMeasure.ContinuousPseudometric I)
    {psi : ℝ → ℝ} {δ : ℝ} (N : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ x ∂(CodedMetricMeasure.codingMeasure d
        (volume.restrict (rightGoodSet d (rightBallWeight psi δ) N))),
      ∀ᶠ n : ℕ in atTop,
        (CodedMetricMeasure.codingMeasure d
          (volume.restrict (rightGoodSet d (rightBallWeight psi δ) N)))
            (Metric.closedBall x ((2 : ℝ) ^ (-((n : ℝ) + 1)))) ≤
          ENNReal.ofReal ((1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * rightBallWeight psi δ n) := by
  let v := rightBallWeight psi δ
  let G := rightGoodSet d v N
  let μ : Measure I := volume.restrict G
  let ν : Measure (CodedMetricMeasure.Space d) := CodedMetricMeasure.codingMeasure d μ
  have : IsFiniteMeasure ν := by
    dsimp only [ν, CodedMetricMeasure.codingMeasure]
    infer_instance
  let r : ℕ → ℝ := fun n => (2 : ℝ) ^ (-((n : ℝ) + 1))
  let c : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal ((1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n)
  have hv : ∀ n, 0 ≤ v n := fun n => le_max_left _ _
  have hμ_ae := ae_restrict_rightGoodSet_ball_le d hv hθ N
  have hQ : MeasurableSet {x : CodedMetricMeasure.Space d |
      ∀ᶠ n : ℕ in atTop, ν (Metric.closedBall x (r n)) ≤ c n} := by
    simpa only [ν, c, r] using
      measurableSet_eventually_closedBall_le ν r c
  have hμQ : ∀ᵐ u ∂μ, {x : CodedMetricMeasure.Space d |
      ∀ᶠ n : ℕ in atTop, ν (Metric.closedBall x (r n)) ≤ c n}
        (CodedMetricMeasure.project d u) := by
    filter_upwards [hμ_ae] with u hu
    filter_upwards [hu] with n hn
    have hclosed : ν (Metric.closedBall (CodedMetricMeasure.project d u) (r n)) =
        μ {t : I | d.distance t u ≤ r n} := by
      simpa only [ν, μ, G, v] using
        (CodedMetricMeasure.codingMeasure_closedBall d μ u (r n))
    rw [hclosed]
    have hru : r n < (2 : ℝ) ^ (-(n : ℝ)) := by
      dsimp only [r]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      linarith
    have hsub : {t : I | d.distance t u ≤ r n} ⊆
        {t : I | d.distance u t < (2 : ℝ) ^ (-(n : ℝ))} := by
      intro t ht
      simpa only [Set.mem_ofPred_eq, d.comm] using lt_of_le_of_lt ht hru
    exact (measure_mono hsub).trans hn
  have hνQ := (MeasureTheory.ae_map_iff (μ := μ)
    (f := CodedMetricMeasure.project d)
    (CodedMetricMeasure.measurable_project d).aemeasurable hQ).2 hμQ
  simpa only [ν, CodedMetricMeasure.codingMeasure] using hνQ

private lemma eventually_rpow_le_of_lt_lowerIndex
    {psi : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α) (hα : α < lowerIndex psi) :
    ∀ᶠ l : ℝ in atTop, l ^ α ≤ psi l := by
  have hbdd : BddAbove (lowerExponents psi) := by
    by_contra h
    have hs : sSup (lowerExponents psi) = 0 := Real.sSup_of_not_bddAbove h
    have hα' : α < 0 := by simpa [lowerIndex, hs] using hα
    linarith
  have hne : (lowerExponents psi).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hs : sSup (lowerExponents psi) = 0 := by rw [h]; simp
    have hα' : α < 0 := by simpa [lowerIndex, hs] using hα
    linarith
  have hlt : α < sSup (lowerExponents psi) := by simpa only [lowerIndex] using hα
  obtain ⟨c, hc_mem, hαc⟩ := (lt_csSup_iff hbdd hne).1 hlt
  have hc_tend : Tendsto (fun x : ℝ => x ^ (-c) * psi x) atTop atTop := hc_mem.2
  have hc_ge_one : ∀ᶠ x : ℝ in atTop, 1 ≤ x ^ (-c) * psi x :=
    hc_tend.eventually (eventually_ge_atTop 1)
  filter_upwards [hc_ge_one, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxpos : 0 < x := by linarith
  have hxneg_pos : 0 < x ^ (-c) := Real.rpow_pos_of_pos hxpos (-c)
  have hxpow : x ^ c ≤ psi x := by
    calc
      x ^ c = (x ^ (-c))⁻¹ := by
        rw [Real.rpow_neg hxpos.le c, inv_inv]
      _ ≤ (x ^ (-c))⁻¹ * (x ^ (-c) * psi x) := by
        nth_rewrite 1 [← mul_one ((x ^ (-c))⁻¹)]
        gcongr
      _ = psi x := by field_simp [hxneg_pos.ne']
  exact (Real.rpow_le_rpow_of_exponent_le hx1 hαc.le).trans hxpow

private lemma eventually_frequently_rpow_le_of_lt_upperIndex
    {psi : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α) (hα : α < upperIndex psi)
    (hpos : ∀ᶠ l : ℝ in atTop, 0 < psi l) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, ∃ l ≥ M, c * l ^ α ≤ psi l := by
  have hbdd : BddBelow (upperExponents psi) := ⟨0, fun c hc => hc.1⟩
  have hnotmem : α ∉ upperExponents psi := by
    intro hmem
    have hle : upperIndex psi ≤ α := csInf_le hbdd hmem
    linarith
  have hnot : ¬ Tendsto (fun x : ℝ => x ^ (-α) * psi x) atTop (𝓝 0) := by
    intro ht
    exact hnotmem ⟨hα0.le, ht⟩
  rw [not_tendsto_iff_exists_frequently_notMem] at hnot
  obtain ⟨s, hs, hfreq⟩ := hnot
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨ε, hεpos, fun M => ?_⟩
  have hev : ∀ᶠ l : ℝ in atTop, 0 < psi l ∧ max M 1 ≤ l :=
    hpos.and (eventually_ge_atTop (max M 1))
  have hfreq' : ∃ᶠ l : ℝ in atTop,
      ε ≤ l ^ (-α) * psi l ∧ 0 < psi l ∧ max M 1 ≤ l := by
    refine (hfreq.and_eventually hev).mono ?_
    intro l hl
    obtain ⟨hl, hposl, hMl⟩ := hl
    have hnot_ball : l ^ (-α) * psi l ∉ Metric.ball (0 : ℝ) ε :=
      fun hmem => hl (hball hmem)
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hnot_ball
    have habs : ε ≤ |l ^ (-α) * psi l| := le_of_not_gt hnot_ball
    have hl1 : 1 ≤ l := le_trans (le_max_right M 1) hMl
    have hlpos : 0 < l := by linarith
    have hposf : 0 < l ^ (-α) * psi l :=
      mul_pos (Real.rpow_pos_of_pos hlpos (-α)) hposl
    rw [abs_of_pos hposf] at habs
    exact ⟨habs, hposl, hMl⟩
  obtain ⟨l, hεf, hposl, hMl⟩ := hfreq'.exists
  have hMl1 : 1 ≤ l := le_trans (le_max_right M 1) hMl
  have hlpos : 0 < l := by linarith
  have hpow : l ^ (-α) * l ^ α = 1 := by
    rw [← Real.rpow_add hlpos]
    simp
  have hpsi_eq : l ^ α * (l ^ (-α) * psi l) = psi l := by
    rw [← mul_assoc, mul_comm (l ^ α) (l ^ (-α)), hpow, one_mul]
  have hmul := mul_le_mul_of_nonneg_left hεf (Real.rpow_pos_of_pos hlpos α).le
  have hmul' : l ^ α * ε ≤ psi l := by
    rwa [hpsi_eq] at hmul
  refine ⟨l, le_trans (le_max_left M 1) hMl, ?_⟩
  calc
    ε * l ^ α = l ^ α * ε := by ring
    _ ≤ psi l := hmul'

private lemma eventually_const_mul_two_rpow_neg_le {C β s : ℝ} (hsβ : s < β) :
    ∀ᶠ n : ℕ in atTop,
      C * (2 : ℝ) ^ (-((n : ℝ) * β)) ≤
        (2 : ℝ) ^ (-(((n : ℝ) + 1) * s)) := by
  let r : ℝ := (2 : ℝ) ^ (-(β - s))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlim : Tendsto (fun n : ℕ => (C * (2 : ℝ) ^ s) * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C * (2 : ℝ) ^ s)
  have hev := hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  filter_upwards [hev] with n hn
  have hpowpos : 0 < (2 : ℝ) ^ (((n : ℝ) + 1) * s) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hscalar : (2 : ℝ) ^ (-((n : ℝ) * β)) * (2 : ℝ) ^ (((n : ℝ) + 1) * s) =
      (2 : ℝ) ^ s * r ^ n := by
    dsimp only [r]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hA : (C * (2 : ℝ) ^ (-((n : ℝ) * β))) * (2 : ℝ) ^ (((n : ℝ) + 1) * s) ≤ 1 := by
    calc
      (C * (2 : ℝ) ^ (-((n : ℝ) * β))) * (2 : ℝ) ^ (((n : ℝ) + 1) * s) =
          C * ((2 : ℝ) ^ (-((n : ℝ) * β)) * (2 : ℝ) ^ (((n : ℝ) + 1) * s)) := by
        rw [mul_assoc]
      _ = (C * (2 : ℝ) ^ s) * r ^ n := by rw [hscalar, mul_assoc]
      _ ≤ 1 := hn.le
  have hpowpos : 0 < (2 : ℝ) ^ (((n : ℝ) + 1) * s) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hright : (2 : ℝ) ^ (-(((n : ℝ) + 1) * s)) * (2 : ℝ) ^ (((n : ℝ) + 1) * s) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  refine (mul_le_mul_iff_of_pos_right hpowpos).mp ?_
  rwa [hright]

private lemma frequently_rightBallWeight_le_of_upperExponents
    {psi : ℝ → ℝ} {L δ α c : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hαpos : 0 < α) (hc : 0 < c)
    (hmono : MonotoneOn psi (Ici L))
    (hl : ∀ M : ℝ, ∃ l ≥ M, c * l ^ α ≤ psi l) :
    ∃ᶠ n : ℕ in atTop,
      rightBallWeight psi δ n ≤
        (c⁻¹ * (2 : ℝ) ^ ((1 - δ) * α)) *
          (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)) := by
  have hpow_tendsto : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * (1 - δ))) atTop atTop := by
    have hbase : (1 : ℝ) < (2 : ℝ) ^ (1 - δ) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have hlim := tendsto_pow_atTop_atTop_of_one_lt hbase
    refine hlim.congr' ?_
    filter_upwards with n
    rw [show (n : ℝ) * (1 - δ) = (1 - δ) * (n : ℝ) by ring]
    rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Filter.frequently_atTop]
  intro N0
  let M0 : ℝ := max ((2 : ℝ) ^ ((N0 : ℝ) * (1 - δ))) (max L 2)
  obtain ⟨l, hlM, hψl⟩ := hl M0
  have hl_ge : (2 : ℝ) ^ ((N0 : ℝ) * (1 - δ)) ≤ l :=
    le_trans (le_max_left _ _) hlM
  have hlL : L ≤ l := le_trans (le_trans (le_max_left L 2) (le_max_right _ _)) hlM
  have hl2 : (2 : ℝ) ≤ l := le_trans (le_trans (le_max_right L 2) (le_max_right _ _)) hlM
  have hexn : ∃ n : ℕ, l ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - δ)) :=
    (hpow_tendsto.eventually (eventually_ge_atTop l)).exists
  let n := Nat.find hexn
  have hspec : l ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - δ)) := Nat.find_spec hexn
  have hn_ge : N0 ≤ n := by
    by_contra h
    have hnN : n < N0 := not_le.mp h
    have hcast : (n : ℝ) < (N0 : ℝ) := by exact_mod_cast hnN
    have hlt : (2 : ℝ) ^ ((n : ℝ) * (1 - δ)) <
        (2 : ℝ) ^ ((N0 : ℝ) * (1 - δ)) := by
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      exact mul_lt_mul_of_pos_right hcast (by linarith : 0 < 1 - δ)
    linarith
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    rw [hn0] at hspec
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero] at hspec
    linarith
  have hmin : (2 : ℝ) ^ ((((n - 1 : ℕ) : ℝ)) * (1 - δ)) < l := by
    have hnotle := Nat.find_min hexn (show n - 1 < n by omega)
    exact lt_of_not_ge hnotle
  have hmono_psi : psi l ≤ psi ((2 : ℝ) ^ ((n : ℝ) * (1 - δ))) := by
    apply hmono (by simpa only [Set.mem_Ici] using hlL)
      (by simpa only [Set.mem_Ici] using le_trans hlL hspec) hspec
  have hlpow_le : ((2 : ℝ) ^ ((((n - 1 : ℕ) : ℝ)) * (1 - δ))) ^ α ≤ l ^ α := by
    apply Real.rpow_le_rpow (by positivity) (le_of_lt hmin) hαpos.le
  have hψ_n : c * ((2 : ℝ) ^ ((((n - 1 : ℕ) : ℝ)) * (1 - δ))) ^ α ≤
      psi ((2 : ℝ) ^ ((n : ℝ) * (1 - δ))) :=
    (mul_le_mul_of_nonneg_left hlpow_le hc.le).trans (hψl.trans hmono_psi)
  have hpsi_pos : 0 < psi ((2 : ℝ) ^ ((n : ℝ) * (1 - δ))) :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) α)) hψ_n
  have hv_eq : rightBallWeight psi δ n =
      (psi ((2 : ℝ) ^ ((n : ℝ) * (1 - δ))))⁻¹ := by
    dsimp only [rightBallWeight]
    rw [max_eq_right (inv_nonneg.mpr hpsi_pos.le)]
  have hv_le_inv : rightBallWeight psi δ n ≤
      (c * ((2 : ℝ) ^ ((((n - 1 : ℕ) : ℝ)) * (1 - δ))) ^ α)⁻¹ := by
    rw [hv_eq]
    exact inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos (by positivity) α)) hψ_n
  have hB_eq : ((2 : ℝ) ^ ((((n - 1 : ℕ) : ℝ)) * (1 - δ))) ^ α =
      (2 : ℝ) ^ ((((n - 1 : ℕ) : ℝ)) * (1 - δ) * α) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hB_inv : (((2 : ℝ) ^ ((((n - 1 : ℕ) : ℝ)) * (1 - δ))) ^ α)⁻¹ =
      (2 : ℝ) ^ ((1 - δ) * α) * (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)) := by
    rw [hB_eq, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsub : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    rw [hsub, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  refine ⟨n, hn_ge, ?_⟩
  calc
    rightBallWeight psi δ n ≤
        (c * ((2 : ℝ) ^ ((((n - 1 : ℕ) : ℝ)) * (1 - δ))) ^ α)⁻¹ := hv_le_inv
    _ = c⁻¹ * (((2 : ℝ) ^ ((((n - 1 : ℕ) : ℝ)) * (1 - δ))) ^ α)⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    _ = c⁻¹ * ((2 : ℝ) ^ ((1 - δ) * α) * (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α))) := by
      rw [hB_inv]
    _ = (c⁻¹ * (2 : ℝ) ^ ((1 - δ) * α)) *
          (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)) := by ring

private lemma frequently_closedBall_le_of_frequently_weight_le
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {x : E} {s δ α θ c : ℝ}
    (hθpos : 0 < θ) (hβ : s < (1 - δ) * α - θ)
    (v : ℕ → ℝ) (hv0 : ∀ n, 0 ≤ v n)
    (hball : ∀ᶠ n : ℕ in atTop,
      μ (Metric.closedBall x ((2 : ℝ) ^ (-((n : ℝ) + 1)))) ≤
        ENNReal.ofReal ((1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n))
    (hv_freq : ∃ᶠ n : ℕ in atTop,
      v n ≤ (c⁻¹ * (2 : ℝ) ^ ((1 - δ) * α)) *
        (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)))
    (hc : 0 < c) :
    ∃ᶠ n : ℕ in atTop,
      μ (Metric.closedBall x ((2 : ℝ) ^ (-(n : ℝ)))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) * s))) := by
  let C0 : ℝ := c⁻¹ * (2 : ℝ) ^ ((1 - δ) * α)
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0]
    positivity
  have hev_coeff : ∀ᶠ n : ℕ in atTop,
      (2 * C0) * (2 : ℝ) ^ (-((n : ℝ) * ((1 - δ) * α - θ))) ≤
        (2 : ℝ) ^ (-(((n : ℝ) + 1) * s)) :=
    eventually_const_mul_two_rpow_neg_le hβ
  have hfreq_all : ∃ᶠ n : ℕ in atTop,
      v n ≤ C0 * (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)) ∧
        μ (Metric.closedBall x ((2 : ℝ) ^ (-((n : ℝ) + 1)))) ≤
          ENNReal.ofReal ((1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n) ∧
        (2 * C0) * (2 : ℝ) ^ (-((n : ℝ) * ((1 - δ) * α - θ))) ≤
          (2 : ℝ) ^ (-(((n : ℝ) + 1) * s)) :=
    hv_freq.and_eventually (hball.and hev_coeff)
  rw [Filter.frequently_atTop] at hfreq_all ⊢
  intro M
  obtain ⟨n, hnM, hvn, hnball, hcoeff⟩ := hfreq_all M
  refine ⟨n + 1, by omega, ?_⟩
  have hstep : μ (Metric.closedBall x ((2 : ℝ) ^ (-((n : ℝ) + 1)))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) + 1) * s))) := by
    calc
      μ (Metric.closedBall x ((2 : ℝ) ^ (-((n : ℝ) + 1)))) ≤
          ENNReal.ofReal ((1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n) := hnball
      _ ≤ ENNReal.ofReal ((2 * C0) * (2 : ℝ) ^ (-((n : ℝ) * ((1 - δ) * α - θ)))) := by
        apply ENNReal.ofReal_le_ofReal
        have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * θ) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have h1 : 1 + (2 : ℝ) ^ ((n : ℝ) * θ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * θ) := by
          linarith [hpow_ge_one]
        have hprod : (1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n ≤
            (2 * (2 : ℝ) ^ ((n : ℝ) * θ)) * (C0 *
              (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α))) := by
          calc
            (1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n ≤
                (2 * (2 : ℝ) ^ ((n : ℝ) * θ)) * v n :=
              mul_le_mul_of_nonneg_right h1 (hv0 n)
            _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * θ)) * (C0 *
                  (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α))) :=
              mul_le_mul_of_nonneg_left hvn (by positivity)
        have hrearr : (2 * (2 : ℝ) ^ ((n : ℝ) * θ)) * (C0 *
              (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α))) =
            (2 * C0) * (2 : ℝ) ^ ((n : ℝ) * θ + -((n : ℝ) * (1 - δ) * α)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring
        have hexp : (n : ℝ) * θ + -((n : ℝ) * (1 - δ) * α) =
            -((n : ℝ) * ((1 - δ) * α - θ)) := by ring
        rw [hrearr, hexp] at hprod
        exact hprod
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(((n : ℝ) + 1) * s))) :=
        ENNReal.ofReal_le_ofReal hcoeff
  simpa only [Nat.cast_add, Nat.cast_one] using hstep

private lemma exists_small_closedBall_mass_bound_of_eventually_dyadic
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {x : X} {s s' : ℝ} (hs : 0 < s) (hss' : s < s')
    (hdy : ∀ᶠ n : ℕ in atTop,
      μ (Metric.closedBall x ((2 : ℝ) ^ (-((n : ℝ) + 1)))) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (-((n : ℝ) + 1))) ^ s')) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ s := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hdy
  let ρ : ℝ := (2 : ℝ) ^ (-((s' + 1) / (s' - s)))
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  let ε : ℝ := min ((2 : ℝ) ^ (-((N0 : ℝ) + 1))) ρ
  have hεpos : 0 < ε := lt_min (Real.rpow_pos_of_pos (by norm_num) _) hρpos
  refine ⟨ε, hεpos, fun r hr hre => ?_⟩
  have hrN : r ≤ (2 : ℝ) ^ (-((N0 : ℝ) + 1)) := le_trans hre (min_le_left _ _)
  have hrρ : r ≤ ρ := le_trans hre (min_le_right _ _)
  obtain ⟨n, hnN, hrR, hRr⟩ := exists_two_rpow_dyadic_interval hr hrN
  let R : ℝ := (2 : ℝ) ^ (-((n : ℝ) + 1))
  have hRpos : 0 < R := Real.rpow_pos_of_pos (by norm_num) _
  have hsub : Metric.closedBall x r ⊆ Metric.closedBall x R :=
    Metric.closedBall_subset_closedBall hrR
  have hle1 : μ (Metric.closedBall x r) ≤ ENNReal.ofReal (R ^ s') :=
    (measure_mono hsub).trans (hN0 n hnN)
  have hR2r : R ≤ 2 * r := by
    have : (2 : ℝ) ^ (-((n : ℝ) + 2)) < r := hRr
    have hdouble : 2 * (2 : ℝ) ^ (-((n : ℝ) + 2)) = R := by
      dsimp only [R]
      rw [show -((n : ℝ) + 2) = -((n : ℝ) + 1) + (-1 : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by
        rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num]
      ring
    rw [← hdouble]
    linarith
  have hrpow_le : R ^ s' ≤ (2 * r) ^ s' :=
    Real.rpow_le_rpow hRpos.le hR2r (by linarith : 0 ≤ s')
  have hrpow_eq : (2 * r) ^ s' = (2 : ℝ) ^ s' * r ^ s' :=
    Real.mul_rpow (by norm_num) hr.le
  have habsorb : (2 : ℝ) ^ s' * r ^ s' ≤ r ^ s := by
    have hrpos' : 0 < r := hr
    have hrpow_le_rho : r ^ (s' - s) ≤ ρ ^ (s' - s) :=
      Real.rpow_le_rpow hr.le hrρ (by linarith)
    have hρpow : ρ ^ (s' - s) = (2 : ℝ) ^ (-(s' + 1)) := by
      dsimp only [ρ]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      field_simp [show s' - s ≠ 0 by linarith]
    have hpow_le : r ^ (s' - s) ≤ (2 : ℝ) ^ (-(s' + 1)) := by
      rw [← hρpow]
      exact hrpow_le_rho
    have hprod_le : (2 : ℝ) ^ s' * r ^ (s' - s) ≤ 1 := by
      calc
        (2 : ℝ) ^ s' * r ^ (s' - s) ≤ (2 : ℝ) ^ s' * (2 : ℝ) ^ (-(s' + 1)) := by
          gcongr
        _ = (2 : ℝ) ^ (s' + -(s' + 1)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = 1 / 2 := by
          rw [show s' + -(s' + 1) = -1 by ring]
          rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
        _ ≤ 1 := by norm_num
    have hsplit : r ^ s' = r ^ s * r ^ (s' - s) := by
      rw [← Real.rpow_add hrpos']
      congr 1
      ring
    calc
      (2 : ℝ) ^ s' * r ^ s' = (r ^ s) * ((2 : ℝ) ^ s' * r ^ (s' - s)) := by
        rw [hsplit]; ring
      _ ≤ (r ^ s) * 1 := by
        gcongr
      _ = r ^ s := mul_one _
  calc
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal (R ^ s') := hle1
    _ ≤ ENNReal.ofReal (r ^ s) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        R ^ s' ≤ (2 * r) ^ s' := hrpow_le
        _ = (2 : ℝ) ^ s' * r ^ s' := hrpow_eq
        _ ≤ r ^ s := habsorb
    _ = ENNReal.ofReal r ^ s := by
      rw [ENNReal.ofReal_rpow_of_nonneg hr.le hs.le]

private lemma packingDim_mono {E : Type*} [PseudoEMetricSpace E] {A B : Set E}
    (hAB : A ⊆ B) : packingDim A ≤ packingDim B := by
  unfold packingDim
  refine le_iInf fun t => le_iInf fun ht => ?_
  refine iInf_le_of_le t ?_
  refine iInf_le_of_le (fun x hx => ht (hAB hx)) ?_
  exact le_rfl

private lemma zero_le_packingDim_univ {E : Type*} [PseudoEMetricSpace E]
    (hE : (univ : Set E).Nonempty) :
    (0 : EReal) ≤ packingDim (univ : Set E) := by
  rw [packingDim]
  refine le_iInf fun s => le_iInf fun hs => ?_
  obtain ⟨x, -⟩ := hE
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  have hne : (s i).Nonempty := ⟨x, hi⟩
  have hbox : ∃ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
      (0 : EReal) ≤ boxRatio (s i) ε := by
    have hepos : ∀ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ε ∈ Ioi 0 := self_mem_nhdsWithin
    have hlt1 : ∀ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ε < (1 : ℝ≥0) :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    exact (hepos.and hlt1).frequently.mono fun ε hε => by
      apply EReal.div_nonneg
      · rw [ENNReal.zero_le_log_iff]
        exact_mod_cast (Order.one_le_iff_pos.mpr
          (Metric.coveringNumber_pos_iff.mpr hne))
      · apply EReal.coe_nonneg.mpr
        apply Real.log_nonneg
        have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε.1
        have hεlt : (ε : ℝ) < 1 := by exact_mod_cast hε.2
        exact (one_lt_one_div hεpos hεlt).le
  have hdim_nonneg : (0 : EReal) ≤ upperMinkowskiDim (s i) :=
    le_limsup_of_frequently_le hbox
  exact hdim_nonneg.trans (le_iSup (fun j => upperMinkowskiDim (s j)) i)

theorem index_le_dim_of_volume_rightBall_le (d : CodedMetricMeasure.ContinuousPseudometric I)
    {psi : ℝ → ℝ} {L : ℝ} (hmono : MonotoneOn psi (Ici L)) (hpos : ∀ᶠ l in atTop, 0 < psi l)
    (hball : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop,
      volume (rightBall d n u) ≤ ENNReal.ofReal (psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹) :
    (lowerIndex psi : EReal) ≤ (dimH (univ : Set (CodedMetricMeasure.Space d)) : EReal) ∧
      (upperIndex psi : EReal) ≤ packingDim (univ : Set (CodedMetricMeasure.Space d)) := by
  constructor
  · have hdim_aux : ∀ s : ℝ, s < lowerIndex psi →
        (s : EReal) ≤ (dimH (univ : Set (CodedMetricMeasure.Space d)) : EReal) := by
      intro s hs
      by_cases hs0 : s ≤ 0
      · exact (EReal.coe_le_coe_iff.mpr hs0).trans (EReal.coe_ennreal_nonneg _)
      have hspos : 0 < s := lt_of_not_ge hs0
      obtain ⟨α, hsα, hαL⟩ := exists_between hs
      have hαpos : 0 < α := lt_trans hspos hsα
      obtain ⟨c, hc_mem, hαc⟩ := by
        have hbdd : BddAbove (lowerExponents psi) := by
          by_contra h
          have hs0' : sSup (lowerExponents psi) = 0 := Real.sSup_of_not_bddAbove h
          have : α < 0 := by simpa [lowerIndex, hs0'] using hαL
          linarith
        have hne : (lowerExponents psi).Nonempty := by
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty] at h
          have hs0' : sSup (lowerExponents psi) = 0 := by rw [h]; simp
          have : α < 0 := by simpa [lowerIndex, hs0'] using hαL
          linarith
        have hlt' : α < sSup (lowerExponents psi) := by simpa only [lowerIndex] using hαL
        exact (lt_csSup_iff hbdd hne).1 hlt'
      have hψ_ge : ∀ᶠ l : ℝ in atTop, l ^ α ≤ psi l :=
        eventually_rpow_le_of_lt_lowerIndex hαpos hαL
      let δ : ℝ := min (1 / 2) ((α - s) / (2 * α))
      have hδ0 : 0 < δ := by
        dsimp only [δ]
        exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hsβ0 : s < (1 - δ) * α := by
        have hδ_le : δ ≤ (α - s) / (2 * α) := min_le_right _ _
        have hmul : δ * α ≤ (α - s) / 2 := by
          have := mul_le_mul_of_nonneg_right hδ_le hαpos.le
          field_simp [hαpos.ne'] at this ⊢
          linarith
        nlinarith
      let θ : ℝ := ((1 - δ) * α - s) / 2
      have hθpos : 0 < θ := by
        dsimp only [θ]
        exact div_pos (by linarith) (by norm_num)
      have hsβ : s < (1 - δ) * α - θ := by
        dsimp only [θ]
        linarith
      let s' : ℝ := (s + ((1 - δ) * α - θ)) / 2
      have hss' : s < s' := by
        dsimp only [s']
        linarith
      have hs'β : s' < (1 - δ) * α - θ := by
        dsimp only [s']
        linarith
      obtain ⟨N, hNpos⟩ := exists_positive_rightGoodSet d (hball δ hδ0 hδ1)
      let v := rightBallWeight psi δ
      let G := rightGoodSet d v N
      let μ : Measure I := volume.restrict G
      let ν : Measure (CodedMetricMeasure.Space d) := CodedMetricMeasure.codingMeasure d μ
      have : IsFiniteMeasure ν := by
        dsimp only [ν, CodedMetricMeasure.codingMeasure]
        infer_instance
      have hν_univ_pos : 0 < ν (univ : Set (CodedMetricMeasure.Space d)) := by
        rw [show ν = CodedMetricMeasure.codingMeasure d μ from rfl]
        rw [CodedMetricMeasure.codingMeasure_apply d μ MeasurableSet.univ]
        simpa only [μ, G, Set.preimage_univ, Measure.restrict_apply_univ] using hNpos
      have hν_ae := ae_closedBall_le_of_rightGoodSet d N (psi := psi) (δ := δ) (θ := θ) hθpos
      have hpow_tendsto : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * (1 - δ))) atTop atTop := by
        have hbase : (1 : ℝ) < (2 : ℝ) ^ (1 - δ) :=
          Real.one_lt_rpow (by norm_num) (by linarith)
        have hlim := tendsto_pow_atTop_atTop_of_one_lt hbase
        refine hlim.congr' ?_
        filter_upwards with n
        rw [show (n : ℝ) * (1 - δ) = (1 - δ) * (n : ℝ) by ring]
        rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      have hv_le : ∀ᶠ n : ℕ in atTop,
          v n ≤ (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)) := by
        filter_upwards [hpow_tendsto.eventually hψ_ge] with n hn
        let l : ℝ := (2 : ℝ) ^ ((n : ℝ) * (1 - δ))
        have hlpos : 0 < l := Real.rpow_pos_of_pos (by norm_num) _
        have hpsi_pos : 0 < psi l := lt_of_lt_of_le (Real.rpow_pos_of_pos hlpos α) hn
        have hv_eq : v n = (psi l)⁻¹ := by
          dsimp only [v, rightBallWeight, l]
          rw [max_eq_right (inv_nonneg.mpr hpsi_pos.le)]
        rw [hv_eq]
        have h1 : (psi l)⁻¹ ≤ (l ^ α)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hlpos α) hn
        refine h1.trans_eq ?_
        rw [← Real.rpow_neg hlpos.le α]
        dsimp only [l]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      have hcoeff_ev : ∀ᶠ n : ℕ in atTop,
          (2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * ((1 - δ) * α - θ))) ≤
            (2 : ℝ) ^ (-(((n : ℝ) + 1) * s')) :=
        eventually_const_mul_two_rpow_neg_le hs'β
      have hdy_s' : ∀ᵐ x ∂ν, ∀ᶠ n : ℕ in atTop,
          ν (Metric.closedBall x ((2 : ℝ) ^ (-((n : ℝ) + 1)))) ≤
            ENNReal.ofReal (((2 : ℝ) ^ (-((n : ℝ) + 1))) ^ s') := by
        filter_upwards [hν_ae] with x hx
        filter_upwards [hx, hv_le, hcoeff_ev] with n hn hvn hcoeff
        calc
          ν (Metric.closedBall x ((2 : ℝ) ^ (-((n : ℝ) + 1)))) ≤
              ENNReal.ofReal ((1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n) := hn
          _ ≤ ENNReal.ofReal ((2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * ((1 - δ) * α - θ)))) := by
            apply ENNReal.ofReal_le_ofReal
            have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * θ) :=
              Real.one_le_rpow (by norm_num) (by positivity)
            have h1 : 1 + (2 : ℝ) ^ ((n : ℝ) * θ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * θ) := by
              linarith [hpow_ge_one]
            have hprod : (1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n ≤
                (2 * (2 : ℝ) ^ ((n : ℝ) * θ)) *
                  (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)) := by
              calc
                (1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n ≤
                    (2 * (2 : ℝ) ^ ((n : ℝ) * θ)) * v n :=
                  mul_le_mul_of_nonneg_right h1 (le_max_left _ _)
                _ ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * θ)) *
                      (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)) :=
                  mul_le_mul_of_nonneg_left hvn (by positivity)
            have hrearr : (2 * (2 : ℝ) ^ ((n : ℝ) * θ)) *
                  (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)) =
                (2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * θ + -((n : ℝ) * (1 - δ) * α)) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              ring
            have hexp : (n : ℝ) * θ + -((n : ℝ) * (1 - δ) * α) =
                -((n : ℝ) * ((1 - δ) * α - θ)) := by ring
            rw [hrearr, hexp] at hprod
            exact hprod
          _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (-((n : ℝ) + 1))) ^ s') := by
            apply ENNReal.ofReal_le_ofReal
            calc
              (2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * ((1 - δ) * α - θ))) ≤
                  (2 : ℝ) ^ (-(((n : ℝ) + 1) * s')) := hcoeff
              _ = ((2 : ℝ) ^ (-((n : ℝ) + 1))) ^ s' := by
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                congr 1
                ring
      have hbound : ∀ᵐ x ∂ν, ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
          ν (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ s := by
        filter_upwards [hdy_s'] with x hx
        exact exists_small_closedBall_mass_bound_of_eventually_dyadic ν hspos hss' hx
      have hdim := BGW.Geometry.Dimension.le_dimH_of_ae_small_closedBall_mass_bound
        (μ := ν) (d := Real.toNNReal s) (s := (univ : Set (CodedMetricMeasure.Space d)))
        (by simpa only [Real.coe_toNNReal s hspos.le, Measure.restrict_univ] using hbound)
        hν_univ_pos
      have hdimE : ((Real.toNNReal s : ℝ≥0∞) : EReal) ≤
          (dimH (univ : Set (CodedMetricMeasure.Space d)) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hdim
      calc
        (s : EReal) = ((Real.toNNReal s : ℝ≥0∞) : EReal) := by
          change (s : EReal) = ((Real.toNNReal s : ℝ) : EReal)
          rw [Real.coe_toNNReal s hspos.le]
        _ ≤ (dimH (univ : Set (CodedMetricMeasure.Space d)) : EReal) := hdimE
    apply EReal.le_of_forall_lt_iff_le.mp
    intro z hz
    by_contra hnot
    have hzl : z < lowerIndex psi := by
      rw [← EReal.coe_lt_coe_iff]
      exact lt_of_not_ge hnot
    exact not_lt_of_ge (hdim_aux z hzl) hz
  · have hpack_aux : ∀ s : ℝ, 0 < s → s < upperIndex psi →
        (s : EReal) ≤ packingDim (univ : Set (CodedMetricMeasure.Space d)) := by
      intro s hspos hsU
      obtain ⟨α, hsα, hαU⟩ := exists_between hsU
      have hαpos : 0 < α := lt_trans hspos hsα
      let δ : ℝ := min (1 / 2) ((α - s) / (2 * α))
      have hδ0 : 0 < δ := by
        dsimp only [δ]
        exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hsβ0 : s < (1 - δ) * α := by
        have hδ_le : δ ≤ (α - s) / (2 * α) := min_le_right _ _
        have hmul : δ * α ≤ (α - s) / 2 := by
          have := mul_le_mul_of_nonneg_right hδ_le hαpos.le
          field_simp [hαpos.ne'] at this ⊢
          linarith
        nlinarith
      let θ : ℝ := ((1 - δ) * α - s) / 2
      have hθpos : 0 < θ := by
        dsimp only [θ]
        exact div_pos (by linarith) (by norm_num)
      have hsβ : s < (1 - δ) * α - θ := by
        dsimp only [θ]
        linarith
      obtain ⟨N, hNpos⟩ := exists_positive_rightGoodSet d (hball δ hδ0 hδ1)
      let v := rightBallWeight psi δ
      let G := rightGoodSet d v N
      let μ : Measure I := volume.restrict G
      let ν : Measure (CodedMetricMeasure.Space d) := CodedMetricMeasure.codingMeasure d μ
      have : IsFiniteMeasure ν := by
        dsimp only [ν, CodedMetricMeasure.codingMeasure]
        infer_instance
      have hν_univ_pos : 0 < ν (univ : Set (CodedMetricMeasure.Space d)) := by
        rw [show ν = CodedMetricMeasure.codingMeasure d μ from rfl]
        rw [CodedMetricMeasure.codingMeasure_apply d μ MeasurableSet.univ]
        simpa only [μ, G, Set.preimage_univ, Measure.restrict_apply_univ] using hNpos
      obtain ⟨c, hcpos, hfreq_l⟩ :=
        eventually_frequently_rpow_le_of_lt_upperIndex hαpos hαU hpos
      have hfreq_v : ∃ᶠ n : ℕ in atTop,
          v n ≤ (c⁻¹ * (2 : ℝ) ^ ((1 - δ) * α)) *
            (2 : ℝ) ^ (-((n : ℝ) * (1 - δ) * α)) :=
        frequently_rightBallWeight_le_of_upperExponents hδ0 hδ1 hαpos hcpos hmono hfreq_l
      let A : Set (CodedMetricMeasure.Space d) :=
        {x | ∀ᶠ n : ℕ in atTop,
          ν (Metric.closedBall x ((2 : ℝ) ^ (-((n : ℝ) + 1)))) ≤
            ENNReal.ofReal ((1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n)}
      have hA_meas : MeasurableSet A := by
        dsimp only [A]
        exact measurableSet_eventually_closedBall_le ν
          (fun n => (2 : ℝ) ^ (-((n : ℝ) + 1)))
          (fun n => ENNReal.ofReal ((1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n))
      have hA_ae : ∀ᵐ x ∂ν, x ∈ A := by
        have h := ae_closedBall_le_of_rightGoodSet d N (psi := psi) (δ := δ) (θ := θ) hθpos
        simpa only [A, ν, μ, G, v, Set.mem_ofPred_eq] using h
      have hA_ne : ν A ≠ 0 := by
        intro hzero
        have hA_mem : A ∈ ae ν := by simpa using hA_ae
        have hcompl : ν Aᶜ = 0 := mem_ae_iff.mp hA_mem
        have hAeq : ν A = ν (univ : Set (CodedMetricMeasure.Space d)) := by
          calc
            ν A = ν (Aᶜ)ᶜ := by rw [compl_compl]
            _ = ν (univ : Set (CodedMetricMeasure.Space d)) - ν Aᶜ := by
              rw [measure_compl hA_meas.compl (measure_ne_top ν Aᶜ)]
            _ = ν (univ : Set (CodedMetricMeasure.Space d)) := by rw [hcompl, tsub_zero]
        rw [hAeq] at hzero
        have hzero' : (0 : ℝ≥0∞) < 0 := by rwa [hzero] at hν_univ_pos
        exact lt_irrefl 0 hzero'
      have hball_freq : ∀ x ∈ A, ∃ᶠ n : ℕ in atTop,
          ν (Metric.closedBall x ((2 : ℝ) ^ (-(n : ℝ)))) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-((n : ℝ) * s))) := by
        intro x hx
        exact frequently_closedBall_le_of_frequently_weight_le ν hθpos hsβ
          v (fun n => le_max_left _ _) hx hfreq_v hcpos
      have hpackA : (s : EReal) ≤ packingDim A :=
        le_packingDim_of_frequently_small_ball ν hspos hA_ne hball_freq
      exact hpackA.trans (packingDim_mono (subset_univ A))
    apply EReal.le_of_forall_lt_iff_le.mp
    intro z hz
    by_contra hnot
    have hzu : z < upperIndex psi := by
      rw [← EReal.coe_lt_coe_iff]
      exact lt_of_not_ge hnot
    by_cases hzpos : 0 < z
    · exact not_lt_of_ge (hpack_aux z hzpos hzu) hz
    · have hz0 : z ≤ 0 := le_of_not_gt hzpos
      have hpack_nonneg : (0 : EReal) ≤ packingDim (univ : Set (CodedMetricMeasure.Space d)) :=
        zero_le_packingDim_univ ⟨CodedMetricMeasure.project d (0 : I), Set.mem_univ _⟩
      have hzle : (z : EReal) ≤ packingDim (univ : Set (CodedMetricMeasure.Space d)) :=
        (EReal.coe_le_coe_iff.mpr hz0).trans hpack_nonneg
      exact not_lt_of_ge hzle hz

end LevyMaps
