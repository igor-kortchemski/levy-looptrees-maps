module

public import LevyMaps.Statements.Definitions
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # From balls to the right of a point to full balls -/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory Topology
open scoped unitInterval ENNReal NNReal

/-- The part of the ball of radius `2⁻ⁿ` around `u` that lies to the right of `u`. -/
def rightBall (d : CodedMetricMeasure.ContinuousPseudometric I) (n : ℕ) (u : I) : Set I :=
  {t | u < t ∧ d.distance u t < (2 : ℝ) ^ (-(n : ℝ))}

/-- The points whose right balls have volume at most `v n` for all `n ≥ N`. -/
def rightGoodSet (d : CodedMetricMeasure.ContinuousPseudometric I) (v : ℕ → ℝ) (N : ℕ) : Set I :=
  {u | ∀ n ≥ N, volume (rightBall d n u) ≤ ENNReal.ofReal (v n)}

theorem measurableSet_rightGoodSet (d : CodedMetricMeasure.ContinuousPseudometric I)
    (v : ℕ → ℝ) (N : ℕ) : MeasurableSet (rightGoodSet d v N) := by
  have hmeas (n : ℕ) : Measurable (fun u : I => volume (rightBall d n u)) := by
    have hopen : IsOpen {p : I × I |
        p.1 < p.2 ∧ d.distance p.1 p.2 < (2 : ℝ) ^ (-(n : ℝ))} :=
      (isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt d.continuous_distance continuous_const)
    simpa only [rightBall, Set.preimage_ofPred_eq] using
      (measurable_measure_prodMk_left (ν := (volume : Measure I)) hopen.measurableSet)
  simp only [rightGoodSet]
  measurability

theorem tendsto_volume_rightGoodSet (d : CodedMetricMeasure.ContinuousPseudometric I) (v : ℕ → ℝ)
    (h : ∀ᵐ u : I, ∀ᶠ n in atTop, volume (rightBall d n u) ≤ ENNReal.ofReal (v n)) :
    Tendsto (fun N => volume (rightGoodSet d v N)) atTop (𝓝 1) := by
  have hmono : Monotone (rightGoodSet d v) := by
    intro N M hNM u hu n hn
    exact hu n (hNM.trans hn)
  have hlim := tendsto_measure_iUnion_atTop (μ := (volume : Measure I)) hmono
  have hunion : volume (⋃ N, rightGoodSet d v N) = 1 := by
    rw [← measure_univ (μ := (volume : Measure I))]
    apply measure_congr
    filter_upwards [h] with u hu
    apply propext
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨N, hN⟩ := eventually_atTop.1 hu
    exact ⟨N, hN⟩
  simpa only [Function.comp_def, hunion] using hlim

/-- The part of an open ball lying strictly to the left of its centre. -/
private def leftPart (d : CodedMetricMeasure.ContinuousPseudometric I) (n : ℕ) (u : I) : Set I :=
  {t | t < u ∧ d.distance u t < (2 : ℝ) ^ (-(n : ℝ))}

private lemma measurable_leftPart (d : CodedMetricMeasure.ContinuousPseudometric I)
    (G : Set I) (n : ℕ) :
    Measurable (fun u => volume.restrict G (leftPart d n u)) := by
  have hopen : IsOpen {p : I × I |
      p.2 < p.1 ∧ d.distance p.1 p.2 < (2 : ℝ) ^ (-(n : ℝ))} :=
    (isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt d.continuous_distance continuous_const)
  simpa only [leftPart, Set.preimage_ofPred_eq] using
    (measurable_measure_prodMk_left (ν := volume.restrict G) hopen.measurableSet)

private lemma lintegral_leftPart_le (d : CodedMetricMeasure.ContinuousPseudometric I)
    (v : ℕ → ℝ) (N n : ℕ) (hn : N ≤ n) :
    ∫⁻ u, volume.restrict (rightGoodSet d v N) (leftPart d n u)
      ∂(volume.restrict (rightGoodSet d v N)) ≤ ENNReal.ofReal (v n) := by
  let G := rightGoodSet d v N
  let μG : Measure I := volume.restrict G
  let A : Set (I × I) := {p |
    p.2 < p.1 ∧ d.distance p.1 p.2 < (2 : ℝ) ^ (-(n : ℝ))}
  have hG : MeasurableSet G := measurableSet_rightGoodSet d v N
  have hA : MeasurableSet A :=
    ((isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt d.continuous_distance continuous_const)).measurableSet
  have hright (u : I) (hu : u ∈ G) :
      μG {t | u < t ∧ d.distance u t < (2 : ℝ) ^ (-(n : ℝ))} ≤ ENNReal.ofReal (v n) := by
    exact (Measure.le_iff'.1 Measure.restrict_le_self _).trans (hu n hn)
  calc
    ∫⁻ u, volume.restrict G (leftPart d n u) ∂(volume.restrict G) =
        (μG.prod μG) A := (Measure.prod_apply hA).symm
    _ = ∫⁻ u, μG {t | u < t ∧ d.distance u t < (2 : ℝ) ^ (-(n : ℝ))} ∂μG := by
      rw [Measure.prod_apply_symm hA]
      apply lintegral_congr_ae
      filter_upwards [] with u
      congr 1
      ext t
      simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, d.comm]
    _ ≤ ∫⁻ _u, ENNReal.ofReal (v n) ∂μG := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hG] with u hu
      exact hright u hu
    _ = ENNReal.ofReal (v n) * μG Set.univ := lintegral_const _
    _ ≤ ENNReal.ofReal (v n) * 1 := by
      gcongr
      calc
        μG Set.univ = volume G := Measure.restrict_apply_univ G
        _ ≤ volume Set.univ := measure_mono (Set.subset_univ G)
        _ = 1 := measure_univ
    _ = ENNReal.ofReal (v n) := mul_one _

private lemma tsum_ofReal_two_pow_neg_mul_ne_top {θ : ℝ} (hθ : 0 < θ) :
    (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ))) ≠ ∞ := by
  let r : ℝ≥0 := ⟨(2 : ℝ) ^ (-θ), by positivity⟩
  have hr : r < 1 := by
    change (2 : ℝ) ^ (-θ) < 1
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hθ)
  have hsum : (∑' n : ℕ, ((r ^ n : ℝ≥0) : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_geometric hr)
  have hrdef : ((2 : ℝ) ^ (-θ)).toNNReal = r := by
    apply NNReal.eq
    simp only [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 ^ (-θ))]
    rfl
  have heq (n : ℕ) : ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) = ((r ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [show -(n : ℝ) * θ = -θ * (n : ℝ) by ring,
      Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 2)]
    change (↑(((2 : ℝ) ^ (-θ)) ^ n).toNNReal : ℝ≥0∞) = ↑(r ^ n)
    rw [Real.toNNReal_pow (by positivity : (0 : ℝ) ≤ 2 ^ (-θ)), hrdef]
  simpa only [heq] using hsum

private lemma measure_leftPart_exception_le (d : CodedMetricMeasure.ContinuousPseudometric I)
    {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) {θ : ℝ} (N n : ℕ) (hn : N ≤ n) :
    volume.restrict (rightGoodSet d v N)
      {u | ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * θ) * v n) <
        volume.restrict (rightGoodSet d v N) (leftPart d n u)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) := by
  let μG : Measure I := volume.restrict (rightGoodSet d v N)
  let f : I → ℝ≥0∞ := fun u => μG (leftPart d n u)
  let a : ℝ := (2 : ℝ) ^ ((n : ℝ) * θ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have hf : Measurable f := measurable_leftPart d _ n
  have hInt : (∫⁻ u, f u ∂μG) ≤ ENNReal.ofReal (v n) := by
    simpa only [f, μG] using lintegral_leftPart_le d v N n hn
  change μG {u | ENNReal.ofReal (a * v n) < f u} ≤ _
  by_cases hvn : v n = 0
  · have hInt0 : (∫⁻ u, f u ∂μG) = 0 := by
      apply le_zero_iff.1
      simpa only [hvn, ENNReal.ofReal_zero] using hInt
    have hzero : f =ᵐ[μG] 0 := (lintegral_eq_zero_iff hf).1 hInt0
    have hnull : μG {u | ENNReal.ofReal (a * v n) < f u} = 0 := by
      rw [← compl_mem_ae_iff]
      filter_upwards [hzero] with u hu
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      simp only [hvn, mul_zero, ENNReal.ofReal_zero, hu, Pi.zero_apply, le_refl]
    rw [hnull]
    exact bot_le
  · have hvpos : 0 < v n := lt_of_le_of_ne (hv n) (Ne.symm hvn)
    let ε : ℝ≥0∞ := ENNReal.ofReal (a * v n)
    have hε0 : ε ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.2 (mul_pos ha hvpos))
    calc
      μG {u | ENNReal.ofReal (a * v n) < f u} ≤ μG {u | ε ≤ f u} := by
        apply measure_mono
        intro u hu
        change ENNReal.ofReal (a * v n) < f u at hu
        change ε ≤ f u
        exact hu.le
      _ ≤ (∫⁻ u, f u ∂μG) / ε :=
        meas_ge_le_lintegral_div hf.aemeasurable hε0 ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (v n) / ε := ENNReal.div_le_div_right hInt _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) := by
        change ENNReal.ofReal (v n) / ENNReal.ofReal (a * v n) = _
        rw [← ENNReal.ofReal_div_of_pos (mul_pos ha hvpos)]
        congr 1
        dsimp only [a]
        rw [show -(n : ℝ) * θ = -((n : ℝ) * θ) by ring,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]
        field_simp [hvn, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']

private lemma ae_leftPart_le (d : CodedMetricMeasure.ContinuousPseudometric I)
    {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    ∀ᵐ u ∂(volume.restrict (rightGoodSet d v N)), ∀ᶠ n : ℕ in atTop,
      volume.restrict (rightGoodSet d v N) (leftPart d n u) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * θ) * v n) := by
  let μG : Measure I := volume.restrict (rightGoodSet d v N)
  let E : ℕ → Set I := fun n => if N ≤ n then
    {u | ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * θ) * v n) < μG (leftPart d n u)} else ∅
  have hE (n : ℕ) : μG (E n) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) := by
    dsimp only [E]
    split_ifs with hn
    · exact measure_leftPart_exception_le d hv N n hn
    · simp
  have hsum : (∑' n, μG (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top (tsum_ofReal_two_pow_neg_mul_ne_top hθ) (ENNReal.tsum_le_tsum hE)
  change ∀ᵐ u ∂μG, _
  filter_upwards [ae_eventually_notMem hsum] with u hu
  filter_upwards [hu, eventually_ge_atTop N] with n hn hnN
  simpa only [E, ite_eq_left hnN, Set.mem_ofPred_eq, not_lt] using hn

theorem ae_restrict_rightGoodSet_ball_le (d : CodedMetricMeasure.ContinuousPseudometric I)
    {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    ∀ᵐ u ∂(volume.restrict (rightGoodSet d v N)), ∀ᶠ n : ℕ in atTop,
      volume.restrict (rightGoodSet d v N) {t | d.distance u t < (2 : ℝ) ^ (-(n : ℝ))} ≤
        ENNReal.ofReal ((1 + (2 : ℝ) ^ (n * θ)) * v n) := by
  let G := rightGoodSet d v N
  let μG : Measure I := volume.restrict G
  have hG : MeasurableSet G := measurableSet_rightGoodSet d v N
  change ∀ᵐ u ∂μG, _
  filter_upwards [ae_leftPart_le d hv hθ N, ae_restrict_mem hG] with u hu huG
  filter_upwards [hu, eventually_ge_atTop N] with n hn hnN
  change μG {t | d.distance u t < (2 : ℝ) ^ (-(n : ℝ))} ≤ _
  have hsub : {t | d.distance u t < (2 : ℝ) ^ (-(n : ℝ))} ⊆
      leftPart d n u ∪ (({u} : Set I) ∪ rightBall d n u) := by
    intro t ht
    rcases lt_trichotomy t u with htu | rfl | hut
    · exact Or.inl ⟨htu, ht⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hut, ht⟩)
  have hsing : μG ({u} : Set I) = 0 := by
    apply le_zero_iff.1
    exact (Measure.le_iff'.1 Measure.restrict_le_self _).trans_eq (measure_singleton u)
  have hR : μG (rightBall d n u) ≤ ENNReal.ofReal (v n) :=
    (Measure.le_iff'.1 Measure.restrict_le_self _).trans (huG n hnN)
  calc
    μG {t | d.distance u t < (2 : ℝ) ^ (-(n : ℝ))} ≤
        μG (leftPart d n u ∪ (({u} : Set I) ∪ rightBall d n u)) := measure_mono hsub
    _ ≤ μG (leftPart d n u) + μG (({u} : Set I) ∪ rightBall d n u) :=
      measure_union_le _ _
    _ ≤ μG (leftPart d n u) + (μG ({u} : Set I) + μG (rightBall d n u)) :=
      add_le_add (le_refl _) (measure_union_le _ _)
    _ = μG (leftPart d n u) + μG (rightBall d n u) := by rw [hsing, zero_add]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * θ) * v n) + ENNReal.ofReal (v n) :=
      add_le_add hn hR
    _ = ENNReal.ofReal ((1 + (2 : ℝ) ^ ((n : ℝ) * θ)) * v n) := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + 2 ^ ((n : ℝ) * θ)),
        ENNReal.ofReal_add (by norm_num) (by positivity : (0 : ℝ) ≤ 2 ^ ((n : ℝ) * θ)),
        ENNReal.ofReal_one, add_mul, one_mul,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ ((n : ℝ) * θ)), add_comm]

end LevyMaps
