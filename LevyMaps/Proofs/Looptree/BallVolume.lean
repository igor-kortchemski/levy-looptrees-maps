module

public import LevyMaps.Proofs.Theorem12.RightBallInterval
public import LevyMaps.Proofs.Theorem12.RegularExcursion
public import LevyMaps.Proofs.Looptree.ZeroDistance
public import LevyMaps.Proofs.Dimension.Symmetrisation
public import LevyMaps.Proofs.Looptree.Pseudometric

/-!
# Volume of the balls around a typical point
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
  {Q : ProbabilityMeasure (D 1 ℝ)}

private lemma ballVolume_tsum_ofReal_two_pow_neg_mul_ne_top {θ : ℝ} (hθ : 0 < θ) :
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

private lemma ballVolume_tendsto_two_rpow_mul {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * b)) atTop atTop := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hb)
  refine h.congr fun n => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]

private lemma ballVolume_tendsto_psi_two_rpow (hT : T.Admissible) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => T.psi ((2 : ℝ) ^ (n * b))) atTop atTop := by
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * b)) atTop atTop :=
    ballVolume_tendsto_two_rpow_mul hb
  refine Tendsto.comp (g := T.psi) ?_ h2
  refine ((tendsto_psi_div_atTop hT).atTop_mul_atTop₀ tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact div_mul_cancel₀ _ hl.ne'

private lemma two_mul_two_rpow_neg_lt (n : ℕ) (hn : 2 ≤ n) :
    2 * (2 : ℝ) ^ (-(n : ℝ)) < (2 : ℝ) ^ (-((n - 2 : ℕ) : ℝ)) := by
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [hcast, show -((n : ℝ) - 2) = -(n : ℝ) + 2 by ring]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hpow : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num [Real.rpow_natCast]
  rw [hpow]
  have hr : 0 < (2 : ℝ) ^ (-(n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

private lemma psi_div_le_of_le (hT : T.Admissible) {L x y : ℝ}
    (hψpos : ∀ l, L ≤ l → 0 < T.psi l) (hxL : L ≤ x) (hx : 0 < x) (hxy : x ≤ y) :
    T.psi x / T.psi y ≤ x / y := by
  have hc : 1 ≤ y / x := (one_le_div hx).2 hxy
  have hpsi := mul_psi_le_psi_mul hT hc hx.le
  have hcancel : y / x * x = y := div_mul_cancel₀ _ hx.ne'
  rw [hcancel] at hpsi
  have hpx : 0 < T.psi x := hψpos x hxL
  have hpy : 0 < T.psi y := hψpos y (hxL.trans hxy)
  have hy : 0 < y := hx.trans_le hxy
  have hxyd : 0 < x / y := div_pos hx hy
  have hm := mul_le_mul_of_nonneg_left hpsi hxyd.le
  have hleft : (x / y) * (y / x * T.psi x) = T.psi x := by field_simp [hx.ne', hy.ne']
  have hright : T.psi x ≤ (x / y) * T.psi y := by
    rw [← hleft]
    exact hm
  rw [div_le_iff₀ hpy]
  exact hright

private def goodSet (D : CodedMetricMeasure.ContinuousPseudometric I) (A : ℕ → ℝ) (m : ℕ) : Set I :=
  {u | ∀ n ≥ m, ∀ t : I, u < t → D.distance u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) → (t : ℝ) - u ≤ A n}

private lemma measurableSet_goodSet (D : CodedMetricMeasure.ContinuousPseudometric I)
    (A : ℕ → ℝ) {m : ℕ} (hA : ∀ n ≥ m, 0 < A n) :
    MeasurableSet (goodSet D A m) := by
  let C : ℕ → ℕ → Set (I × I) := fun n k =>
    {p | A n + ((k : ℝ) + 1)⁻¹ ≤ (p.2 : ℝ) - (p.1 : ℝ) ∧
      D.distance p.1 p.2 ≤ 2 * (2 : ℝ) ^ (-(n : ℝ))}
  have hclosed (n k : ℕ) : IsClosed (C n k) := by
    have hdiff : Continuous (fun p : I × I => (p.2 : ℝ) - (p.1 : ℝ)) :=
      (continuous_subtype_val.comp continuous_snd).sub (continuous_subtype_val.comp continuous_fst)
    exact (isClosed_le continuous_const hdiff).inter
      (isClosed_le D.continuous_distance continuous_const)
  have hproj (n k : ℕ) : MeasurableSet (Prod.fst '' C n k) :=
    ((hclosed n k).isCompact.image continuous_fst).isClosed.measurableSet
  have hmem (u : I) : u ∈ (goodSet D A m)ᶜ ↔
      ∃ n : ℕ, m ≤ n ∧ ∃ t : I, u < t ∧ D.distance u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) ∧
        A n < (t : ℝ) - (u : ℝ) := by
    rw [Set.mem_compl_iff]
    change ¬ (∀ n ≥ m, ∀ t : I, u < t → D.distance u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) →
      (t : ℝ) - (u : ℝ) ≤ A n) ↔ _
    constructor
    · intro hnot
      by_contra hcon
      apply hnot
      intro n hn t hut hdist
      by_contra hle
      exact hcon ⟨n, hn, t, hut, hdist, not_le.mp hle⟩
    · rintro ⟨n, hn, t, hut, hdist, hgt⟩ hmem
      have hle : (t : ℝ) - (u : ℝ) ≤ A n := hmem n hn t hut hdist
      linarith
  let R : Set I := ⋃ n : {n : ℕ // m ≤ n}, ⋃ k : ℕ, Prod.fst '' C n.1 k
  have hcompl : (goodSet D A m)ᶜ = R := by
    ext u
    rw [hmem]
    simp only [R, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨n, hn, t, hut, hdist, hgt⟩
      have hAn : 0 < A n := hA n hn
      have hmargin : 0 < (t : ℝ) - (u : ℝ) - A n := by linarith
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hmargin
      refine ⟨⟨n, hn⟩, k, (u, t), ?_, rfl⟩
      have hk' : ((k : ℝ) + 1)⁻¹ ≤ (t : ℝ) - (u : ℝ) - A n := by
        simpa only [one_div] using hk.le
      exact ⟨by linarith, hdist⟩
    · rintro ⟨n, k, p, hpC, hp1⟩
      rcases p with ⟨u0, t⟩
      subst u
      have hAn : 0 < A n.1 := hA n.1 n.2
      have hkpos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
      have htu : u0 < t := by
        have : (u0 : ℝ) < (t : ℝ) := by linarith [hpC.1, hAn, hkpos]
        exact this
      exact ⟨n.1, n.2, t, htu, hpC.2, by linarith [hpC.1, hkpos]⟩
  have hRmeas : MeasurableSet R :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => hproj n.1 k
  rw [← compl_compl (goodSet D A m), hcompl]
  exact hRmeas.compl

private lemma volume_le_of_diam_le {S : Set I} {A : ℝ}
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |(x : ℝ) - (y : ℝ)| ≤ A) :
    volume S ≤ ENNReal.ofReal A := by
  rw [unitInterval.volume_apply]
  calc
    volume (Subtype.val '' S) ≤ Metric.ediam (Subtype.val '' S) := Real.volume_le_diam _
    _ ≤ ENNReal.ofReal A := by
      apply Metric.ediam_le_iff.mpr
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (hdiam x hx y hy)

private lemma measurable_volume_ball (D : CodedMetricMeasure.ContinuousPseudometric I) (n : ℕ) :
    Measurable (fun u : I => volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))}) := by
  have hclosed : IsClosed {p : I × I | D.distance p.1 p.2 ≤ (2 : ℝ) ^ (-(n : ℝ))} :=
    isClosed_le D.continuous_distance continuous_const
  simpa only [Set.preimage_ofPred_eq] using
    (measurable_measure_prodMk_left (ν := (volume : Measure I)) hclosed.measurableSet)

private lemma lintegral_goodSet_ball_le (D : CodedMetricMeasure.ContinuousPseudometric I)
    (A : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) (hAn : 0 < A n) :
    ∫⁻ u, volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))}
        ∂(volume.restrict (goodSet D A m)) ≤ ENNReal.ofReal (A n) := by
  let G := goodSet D A m
  let μG : Measure I := volume.restrict G
  let S : Set (I × I) := {p | D.distance p.1 p.2 ≤ (2 : ℝ) ^ (-(n : ℝ))}
  have hS : MeasurableSet S :=
    (isClosed_le D.continuous_distance continuous_const).measurableSet
  have hinner : ∀ t : I, μG {u : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} ≤
      ENNReal.ofReal (A n) := by
    intro t
    have hball : MeasurableSet {u : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} := by
      have hcont : Continuous (fun u : I => D.distance u t) :=
        D.continuous_distance.comp (continuous_id.prodMk continuous_const)
      exact (isClosed_le hcont continuous_const).measurableSet
    rw [Measure.restrict_apply hball]
    apply volume_le_of_diam_le
    intro u hu u' hu'
    have huB : D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ)) := hu.1
    have huG : u ∈ G := hu.2
    have hu'B : D.distance u' t ≤ (2 : ℝ) ^ (-(n : ℝ)) := hu'.1
    have hu'G : u' ∈ G := hu'.2
    have htri (x y : I) (hx : D.distance x t ≤ 2 ^ (-(n : ℝ)))
        (hy : D.distance y t ≤ 2 ^ (-(n : ℝ))) :
        D.distance x y ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
      have h1 := D.triangle x t y
      have h2 : D.distance t y = D.distance y t := D.comm t y
      linarith
    rw [abs_sub_le_iff]
    constructor
    · rcases lt_trichotomy u' u with hlt | heq | hgt
      · have hd := htri u' u hu'B huB
        have hle := hu'G n hmn u hlt hd
        linarith
      · subst heq
        linarith [hAn.le]
      · have hleR : (u : ℝ) ≤ (u' : ℝ) := hgt.le
        have : (u : ℝ) - (u' : ℝ) ≤ 0 := by linarith
        linarith [hAn.le]
    · rcases lt_trichotomy u u' with hlt | heq | hgt
      · have hd := htri u u' huB hu'B
        have hle := huG n hmn u' hlt hd
        linarith
      · subst heq
        linarith [hAn.le]
      · have hleR : (u' : ℝ) ≤ (u : ℝ) := hgt.le
        have : (u' : ℝ) - (u : ℝ) ≤ 0 := by linarith
        linarith [hAn.le]
  calc
    ∫⁻ u, volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} ∂μG
        = (μG.prod volume) S := (Measure.prod_apply hS).symm
    _ = ∫⁻ t, μG {u : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} ∂volume :=
      Measure.prod_apply_symm hS
    _ ≤ ∫⁻ _t : I, ENNReal.ofReal (A n) ∂volume := by
      apply lintegral_mono hinner
    _ = ENNReal.ofReal (A n) := by
      rw [lintegral_const, measure_univ, mul_one]

private lemma ae_volume_closedBall_lt_fixed (hT : T.Admissible)
    (D : CodedMetricMeasure.ContinuousPseudometric I) {p : ℝ} (hp : 0 < p)
    (h : ∀ c : ℝ, 0 < c → c < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop, ∀ t : I, u < t →
      D.distance u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) →
        (t : ℝ) - u ≤ (T.psi ((2 : ℝ) ^ (p * (n : ℝ) * c)))⁻¹)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop,
      volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} <
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ (p * (n : ℝ) * (1 - δ))))⁻¹ := by
  let c : ℝ := 1 - δ / 2
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  let θ : ℝ := p * δ / 2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let A : ℕ → ℝ := fun n => (T.psi ((2 : ℝ) ^ (p * (n : ℝ) * c)))⁻¹
  let B : ℕ → ℝ := fun n => (T.psi ((2 : ℝ) ^ (p * (n : ℝ) * (1 - δ))))⁻¹
  obtain ⟨L, hL1, hψpos, hψmono⟩ := exists_psi_pos_strictMonoOn hT
  have hx_top : Tendsto (fun n : ℕ => (2 : ℝ) ^ (p * (n : ℝ) * (1 - δ))) atTop atTop := by
    refine (ballVolume_tendsto_two_rpow_mul (mul_pos hp (sub_pos.2 hδ1))).congr fun n => ?_
    congr 1
    ring
  have hy_top : Tendsto (fun n : ℕ => (2 : ℝ) ^ (p * (n : ℝ) * c)) atTop atTop := by
    refine (ballVolume_tendsto_two_rpow_mul (mul_pos hp hc0)).congr fun n => ?_
    congr 1
    ring
  have hev : ∀ᶠ n : ℕ in atTop,
      L ≤ (2 : ℝ) ^ (p * (n : ℝ) * (1 - δ)) ∧ L ≤ (2 : ℝ) ^ (p * (n : ℝ) * c) :=
    (hx_top.eventually_ge_atTop L).and (hy_top.eventually_ge_atTop L)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
  have hApos : ∀ n ≥ N0, 0 < A n := by
    intro n hn
    dsimp [A]
    exact inv_pos.2 (hψpos _ (hN0 n hn).2)
  have hBpos : ∀ n ≥ N0, 0 < B n := by
    intro n hn
    dsimp [B]
    exact inv_pos.2 (hψpos _ (hN0 n hn).1)
  have hratio : ∀ n ≥ N0, A n / B n ≤ (2 : ℝ) ^ (-(n : ℝ) * θ) := by
    intro n hn
    have hxL : L ≤ (2 : ℝ) ^ (p * (n : ℝ) * (1 - δ)) := (hN0 n hn).1
    have hyL : L ≤ (2 : ℝ) ^ (p * (n : ℝ) * c) := (hN0 n hn).2
    have hxpos : 0 < (2 : ℝ) ^ (p * (n : ℝ) * (1 - δ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hypos : 0 < (2 : ℝ) ^ (p * (n : ℝ) * c) := Real.rpow_pos_of_pos (by norm_num) _
    have hxy : (2 : ℝ) ^ (p * (n : ℝ) * (1 - δ)) ≤ (2 : ℝ) ^ (p * (n : ℝ) * c) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := n.cast_nonneg
      have hle1δc : 1 - δ ≤ c := by dsimp [c]; linarith
      have h1 := mul_le_mul_of_nonneg_left hle1δc (mul_nonneg hp.le hnnonneg)
      linarith
    have hpx : 0 < T.psi ((2 : ℝ) ^ (p * (n : ℝ) * (1 - δ))) := hψpos _ hxL
    have hpy : 0 < T.psi ((2 : ℝ) ^ (p * (n : ℝ) * c)) := hψpos _ hyL
    have hAB : A n / B n =
        T.psi ((2 : ℝ) ^ (p * (n : ℝ) * (1 - δ))) /
          T.psi ((2 : ℝ) ^ (p * (n : ℝ) * c)) := by
      dsimp [A, B]
      field_simp [hpx.ne', hpy.ne']
    have hratio0 := psi_div_le_of_le hT (L := L) hψpos hxL hxpos hxy
    have heq : (2 : ℝ) ^ (p * (n : ℝ) * (1 - δ)) / (2 : ℝ) ^ (p * (n : ℝ) * c) =
        (2 : ℝ) ^ (-(n : ℝ) * θ) := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [c, θ]
      ring
    calc
      A n / B n = T.psi ((2 : ℝ) ^ (p * (n : ℝ) * (1 - δ))) /
          T.psi ((2 : ℝ) ^ (p * (n : ℝ) * c)) := hAB
      _ ≤ (2 : ℝ) ^ (p * (n : ℝ) * (1 - δ)) / (2 : ℝ) ^ (p * (n : ℝ) * c) := hratio0
      _ = (2 : ℝ) ^ (-(n : ℝ) * θ) := heq
  let G : ℕ → Set I := fun m => goodSet D A m
  have hGcover : ∀ᵐ u : I, ∃ m : ℕ, N0 ≤ m ∧ u ∈ G m := by
    filter_upwards [h c hc0 hc1] with u hu
    obtain ⟨m, hm⟩ := eventually_atTop.1 hu
    refine ⟨max m N0, le_max_right _ _, ?_⟩
    intro n hn t hut hdist
    exact hm n (le_trans (le_max_left _ _) hn) t hut hdist
  have hae_each : ∀ m : ℕ, N0 ≤ m → ∀ᵐ u : I, u ∈ G m → ∀ᶠ n : ℕ in atTop,
      volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} < ENNReal.ofReal (B n) := by
    intro m hmN0
    let μG : Measure I := volume.restrict (G m)
    have hGmeas : MeasurableSet (G m) :=
      measurableSet_goodSet D A (fun n hn => hApos n (le_trans hmN0 hn))
    let E : ℕ → Set I := fun n => if m ≤ n then
      {u : I | ENNReal.ofReal (B n) ≤
        volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))}} else ∅
    have hE : ∀ n : ℕ, μG (E n) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) := by
      intro n
      dsimp [E]
      split_ifs with hmn
      · have hf_meas : Measurable
            (fun u : I => volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))}) :=
          measurable_volume_ball D n
        have hBpos' : 0 < B n := hBpos n (le_trans hmN0 hmn)
        have hε0 : ENNReal.ofReal (B n) ≠ 0 := (ENNReal.ofReal_pos.mpr hBpos').ne'
        calc
          μG {u : I | ENNReal.ofReal (B n) ≤
              volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))}}
              ≤ (∫⁻ u, volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} ∂μG) /
                  ENNReal.ofReal (B n) :=
            meas_ge_le_lintegral_div hf_meas.aemeasurable hε0 ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (A n) / ENNReal.ofReal (B n) :=
            ENNReal.div_le_div_right
              (lintegral_goodSet_ball_le D A m n hmn (hApos n (le_trans hmN0 hmn))) _
          _ = ENNReal.ofReal (A n / B n) := by
            rw [← ENNReal.ofReal_div_of_pos hBpos']
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) :=
            ENNReal.ofReal_le_ofReal (hratio n (le_trans hmN0 hmn))
      · simp
    have hsum : (∑' n : ℕ, μG (E n)) ≠ ∞ :=
      ne_top_of_le_ne_top (ballVolume_tsum_ofReal_two_pow_neg_mul_ne_top hθ)
        (ENNReal.tsum_le_tsum hE)
    have hae_muG : ∀ᵐ u ∂μG, ∀ᶠ n : ℕ in atTop,
        volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} < ENNReal.ofReal (B n) := by
      filter_upwards [ae_eventually_notMem hsum] with u hu
      filter_upwards [hu, eventually_ge_atTop m] with n hn hmn
      have hnot : u ∉ E n := hn
      have heq : E n = {u : I | ENNReal.ofReal (B n) ≤
          volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))}} := by
        dsimp [E]
        rw [ite_eq_left hmn]
      rw [heq] at hnot
      exact not_le.mp hnot
    rwa [ae_restrict_iff' hGmeas] at hae_muG
  have hP : ∀ᵐ u : I, ∀ k : ℕ, u ∈ G (k + N0) → ∀ᶠ n : ℕ in atTop,
      volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} < ENNReal.ofReal (B n) := by
    rw [ae_all_iff]
    intro k
    exact hae_each (k + N0) (Nat.le_add_left N0 k)
  filter_upwards [hGcover, hP] with u ⟨m, hmN0, hum⟩ hall
  have hk : m - N0 + N0 = m := Nat.sub_add_cancel hmN0
  have hum' : u ∈ G (m - N0 + N0) := by rwa [hk]
  exact hall (m - N0) hum'

/-- Let `D` be a continuous pseudo-distance on `[0,1]`. Suppose that for every `c < 1`, for almost every `u`, for all large `n`,
the times after `u` at distance at most `2 · 2⁻ⁿ` from `u` are at most `1 / ψ(2^{p n c})` after `u`. Then for almost every `u`, for all
`0 < δ < 1` and all large `n`, the closed ball of radius `2⁻ⁿ` around `u` has volume less than `1 / ψ(2^{p n (1 - δ)})`. -/
theorem ae_volume_closedBall_lt_inv_psi (hT : T.Admissible) (D : CodedMetricMeasure.ContinuousPseudometric I) {p : ℝ}
    (hp : 0 < p) (h : ∀ c : ℝ, 0 < c → c < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop, ∀ t : I, u < t →
      D.distance u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) → (t : ℝ) - u ≤ (T.psi ((2 : ℝ) ^ (p * (n : ℝ) * c)))⁻¹) :
    ∀ᵐ u : I, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n : ℕ in atTop,
      volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} <
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ (p * (n : ℝ) * (1 - δ))))⁻¹ := by
  obtain ⟨L, hL1, hψpos, hψmono⟩ := exists_psi_pos_strictMonoOn hT
  have hδae : ∀ᵐ u : I, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      volume {t : I | D.distance u t ≤ (2 : ℝ) ^ (-(n : ℝ))} <
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ (p * (n : ℝ) * (1 - ((k : ℝ) + 2)⁻¹))))⁻¹ := by
    rw [ae_all_iff]
    intro k
    have hδ0 : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
    have hδ1 : ((k : ℝ) + 2)⁻¹ < 1 := by
      have h1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [k.cast_nonneg (α := ℝ)]
      exact inv_lt_one_of_one_lt₀ h1
    exact ae_volume_closedBall_lt_fixed hT D hp h hδ0 hδ1
  filter_upwards [hδae] with u hu δ hδ0 hδ1
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ0
  have hδk : ((k : ℝ) + 2)⁻¹ ≤ δ := by
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
    have hinv : ((k : ℝ) + 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := inv_anti₀ h1 h2
    have hk' : ((k : ℝ) + 1)⁻¹ ≤ δ := by simpa only [one_div] using hk.le
    exact hinv.trans hk'
  have htop : Tendsto (fun n : ℕ => (2 : ℝ) ^ (p * (n : ℝ) * (1 - δ))) atTop atTop := by
    refine (ballVolume_tendsto_two_rpow_mul (mul_pos hp (sub_pos.2 hδ1))).congr fun n => ?_
    congr 1
    ring
  filter_upwards [hu k, htop.eventually_ge_atTop L] with n hn hnL
  have hle_exp : p * (n : ℝ) * (1 - δ) ≤ p * (n : ℝ) * (1 - ((k : ℝ) + 2)⁻¹) := by
    have hle1 : 1 - δ ≤ 1 - ((k : ℝ) + 2)⁻¹ := by linarith
    have hpnn : (0 : ℝ) ≤ p * (n : ℝ) := mul_nonneg hp.le n.cast_nonneg
    exact mul_le_mul_of_nonneg_left hle1 hpnn
  have hxy : (2 : ℝ) ^ (p * (n : ℝ) * (1 - δ)) ≤
      (2 : ℝ) ^ (p * (n : ℝ) * (1 - ((k : ℝ) + 2)⁻¹)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
  have hψle := hψmono.monotoneOn hnL (hnL.trans hxy) hxy
  have hle_inv : (T.psi ((2 : ℝ) ^ (p * (n : ℝ) * (1 - ((k : ℝ) + 2)⁻¹))))⁻¹ ≤
      (T.psi ((2 : ℝ) ^ (p * (n : ℝ) * (1 - δ))))⁻¹ :=
    inv_anti₀ (hψpos _ hnL) hψle
  exact lt_of_lt_of_le hn (ENNReal.ofReal_le_ofReal hle_inv)

/-- The volume of the balls of the looptree around a typical point. -/
theorem IsBridgeLaw.ae_volume_looptree_ball_lt (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∀ᵐ u : I, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n : ℕ in atTop,
      volume {t : I | looptreeDist 1 (vervaatD f) u t ≤ (2 : ℝ) ^ (-(n : ℝ))} <
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - δ))))⁻¹ := by
  obtain ⟨L, hL1, hψpos, hψmono⟩ := exists_psi_pos_strictMonoOn hT
  have hpos := transitionDensity_one_pos hT hX hint 0
  have hRight := IsBridgeLaw.ae_sub_le_of_pathLoopDist_lt hT hX hint hQ
  have hExc := hQ.ae_isLoopExcursion hT hX hint hpos (ae_runSup_pos hT hX)
  have hReg := IsBridgeLaw.ae_regularExcursion hT hX hint hQ
  filter_upwards [hRight, hExc, hReg] with f hf hexc hreg
  have hdistance : (looptreePseudometric 1 (vervaatD f)).distance =
      looptreeDist 1 (vervaatD f) :=
    looptreePseudometric_distance hexc (by norm_num : (0 : ℝ) ≤ 1)
  have hno : NoNegJump (vervaatD f) := hreg.leftLim_le
  have hbase : ∀ t : I, vervaatD f 0 ≤ vervaatD f t := hreg.apply_zero_le
  have hpath (s t : I) :
      pathLoopDist 1 (vervaatD f) s t = looptreeDist 1 (vervaatD f) s t :=
    NoNegJump.pathLoopDist_eq_looptreeDist hno hbase 1 s t
  have hcHyp : ∀ c : ℝ, 0 < c → c < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop, ∀ t : I, u < t →
      (looptreePseudometric 1 (vervaatD f)).distance u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) →
        (t : ℝ) - u ≤ (T.psi ((2 : ℝ) ^ (1 * (n : ℝ) * c)))⁻¹ := by
    intro c hc0 hc1
    let c' : ℝ := (c + 1) / 2
    have hc'0 : 0 < c' := by dsimp [c']; linarith
    have hcc' : c < c' := by dsimp [c']; linarith
    have hc'1 : c' < 1 := by dsimp [c']; linarith
    let δ0 : ℝ := 1 - c'
    have hδ00 : 0 < δ0 := by dsimp [δ0]; linarith
    have hδ01 : δ0 < 1 := by dsimp [δ0]; linarith
    have hgap : 0 < c' - c := by linarith
    obtain ⟨Nexp, hNexp⟩ := exists_nat_ge (2 * c' / (c' - c))
    have hx_top : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * c)) atTop atTop :=
      ballVolume_tendsto_two_rpow_mul hc0
    obtain ⟨NL, hNL⟩ := eventually_atTop.1 (hx_top.eventually_ge_atTop L)
    let Nlarge : ℕ := max (max 2 Nexp) NL
    have hNlarge2 (n : ℕ) (hn : Nlarge ≤ n) : 2 ≤ n :=
      le_trans (le_trans (le_max_left 2 Nexp) (le_max_left (max 2 Nexp) NL)) hn
    have hNlargeNexp (n : ℕ) (hn : Nlarge ≤ n) : Nexp ≤ n :=
      le_trans (le_trans (le_max_right 2 Nexp) (le_max_left (max 2 Nexp) NL)) hn
    have hNlargeNL (n : ℕ) (hn : Nlarge ≤ n) : NL ≤ n :=
      le_trans (le_max_right (max 2 Nexp) NL) hn
    have hfδ := hf δ0 hδ00 hδ01
    filter_upwards [hfδ] with u hu
    obtain ⟨M, hM⟩ := eventually_atTop.1 hu
    filter_upwards [eventually_ge_atTop (max (M + 2) Nlarge)] with n hn
    intro t hut hdist
    have hnM : M ≤ n - 2 := by
      have : M + 2 ≤ n := le_trans (le_max_left (M + 2) Nlarge) hn
      omega
    have hnNlarge : Nlarge ≤ n := le_trans (le_max_right (M + 2) Nlarge) hn
    have hn2 : 2 ≤ n := hNlarge2 n hnNlarge
    have hnNexp : Nexp ≤ n := hNlargeNexp n hnNlarge
    have hnNL : NL ≤ n := hNlargeNL n hnNlarge
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.cast_sub hn2]
      norm_num
    have hNexpR : 2 * c' / (c' - c) ≤ (n : ℝ) := by
      exact hNexp.trans (Nat.cast_le.2 hnNexp)
    have hgapmul : 2 * c' ≤ (n : ℝ) * (c' - c) := by
      have h := mul_le_mul_of_nonneg_right hNexpR hgap.le
      rwa [div_mul_cancel₀ _ hgap.ne'] at h
    have hge_exp : (n : ℝ) * c ≤ ((n - 2 : ℕ) : ℝ) * c' := by
      rw [hcast]
      nlinarith [hgapmul]
    have hLxs : L ≤ (2 : ℝ) ^ ((n : ℝ) * c) := hNL n hnNL
    have hxy : (2 : ℝ) ^ ((n : ℝ) * c) ≤ (2 : ℝ) ^ (((n - 2 : ℕ) : ℝ) * c') :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hge_exp
    have hLbig : L ≤ (2 : ℝ) ^ (((n - 2 : ℕ) : ℝ) * c') := hLxs.trans hxy
    have hd_eq : (looptreePseudometric 1 (vervaatD f)).distance u t =
        pathLoopDist 1 (vervaatD f) u t := by
      rw [hdistance, ← hpath u t]
    have hpath_lt : pathLoopDist 1 (vervaatD f) u t <
        (2 : ℝ) ^ (-((n - 2 : ℕ) : ℝ)) := by
      have hdist' : pathLoopDist 1 (vervaatD f) u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [← hd_eq]
        exact hdist
      exact hdist'.trans_lt (two_mul_two_rpow_neg_lt n hn2)
    have hle1 := hM (n - 2) hnM t hut hpath_lt
    have h1δ0 : 1 - δ0 = c' := by dsimp [δ0]; ring
    have hle2 : (t : ℝ) - u ≤ (T.psi ((2 : ℝ) ^ (((n - 2 : ℕ) : ℝ) * c')))⁻¹ := by
      simpa only [h1δ0] using hle1
    have hψle := hψmono.monotoneOn hLxs hLbig hxy
    have hfin : (T.psi ((2 : ℝ) ^ (((n - 2 : ℕ) : ℝ) * c')))⁻¹ ≤
        (T.psi ((2 : ℝ) ^ ((n : ℝ) * c)))⁻¹ :=
      inv_anti₀ (hψpos _ hLxs) hψle
    exact hle2.trans (by simpa only [one_mul] using hfin)
  have hbound := ae_volume_closedBall_lt_inv_psi hT (looptreePseudometric 1 (vervaatD f))
    (p := 1) (by norm_num) hcHyp
  filter_upwards [hbound] with u hu δ hδ0 hδ1
  have huδ := hu δ hδ0 hδ1
  simpa only [one_mul, hdistance] using huδ

end LevyMaps
