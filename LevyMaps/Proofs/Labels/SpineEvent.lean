module

public import LevyMaps.Proofs.Labels.SpineModel
public import Mathlib.Topology.Bases
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Small labels of the model close to the top of a spine

Lemma 4.11 of the paper for the model, with points in a countable set and dyadic radii.
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory Filter Topology

namespace SpineLoops

variable {ι : Type*} (S : SpineLoops ι)

/-- The labels `Y` take a value at most `-r` relatively to the top of the spine, either at a point outside the loops or
at two points on the two sides of one loop, at a distance from the top at most `r ^ (2 * (1 - ε))`; the points are in
the set `J`. -/
def SmallLabels (J : Set (ℝ ⊕ ι × ℝ)) (ε r : ℝ) (Y : ℝ ⊕ ι × ℝ → ℝ) : Prop :=
  (∃ h, .inl h ∈ J ∧ h ∉ S.gaps ∧ S.labelVar (.inl 0) (.inl h) ≤ r ^ (2 * (1 - ε)) ∧ Y (.inl h) ≤ Y (.inl 0) - r) ∨
    ∃ i, ∃ y ∈ Icc 0 (S.z i), ∃ y' ∈ Icc 0 (S.w i), .inr (i, y) ∈ J ∧ .inl (S.c i + y') ∈ J ∧
      S.labelVar (.inl 0) (.inl (S.c i)) ≤ r ^ (2 * (1 - ε)) ∧ y ≤ r ^ (2 * (1 - ε)) ∧ y' ≤ r ^ (2 * (1 - ε)) ∧
        Y (.inr (i, y)) ≤ Y (.inl 0) - r ∧ Y (.inl (S.c i + y')) ≤ Y (.inl 0) - r

private lemma continuous_modelB (ω : ModelSpace ι) (k : Option (ι × Bool)) :
    Continuous (fun t : NNReal => modelB ω k t) :=
  ProbabilityTheory.continuous_brownian (ω k)

private lemma continuous_drivenBridge {b : NNReal → ℝ} (hb : Continuous b) (l : NNReal)
    (x y : ℝ) : Continuous (fun t : NNReal => drivenBridge b l x y t) := by
  have ht : Continuous (fun t : NNReal => ((t : ℝ) / (l : ℝ))) := by fun_prop
  unfold drivenBridge
  exact ((continuous_const.add hb).sub (ht.mul continuous_const)).add
    (ht.mul continuous_const)

private lemma continuous_modelB_clockR [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) (ω : ModelSpace ι) (k : Option (ι × Bool)) :
    Continuous (fun h' : ℝ => modelB ω k ⟨S.clockR h', S.clockR_nonneg h'⟩) := by
  have hclock : Continuous (fun h' : ℝ => (⟨S.clockR h', S.clockR_nonneg h'⟩ : NNReal)) :=
    Continuous.subtype_mk (S.continuous_clockR hH hS) (fun h' => S.clockR_nonneg h')
  exact (continuous_modelB ω k).comp hclock

private lemma exists_dense_approx_trace [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {A : Set ℝ}
    (hPclos : ∀ h, 0 ≤ h → h ≤ H → h ∉ S.gaps → h ∈ closure A)
    {ω : ModelSpace ι} {h B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hh0 : 0 ≤ h) (hhH : h ≤ H) (hhng : h ∉ S.gaps)
    (hf : S.clockR h ≤ B)
    (hg : modelB ω none ⟨S.clockR h, S.clockR_nonneg h⟩ ≤ -2 * R) :
    ∃ h' ∈ A, S.clockR h' ≤ 2 * B ∧
      modelB ω none ⟨S.clockR h', S.clockR_nonneg h'⟩ ≤ -R := by
  let f : ℝ → ℝ := fun x => S.clockR x
  let g : ℝ → ℝ := fun x => modelB ω none ⟨S.clockR x, S.clockR_nonneg x⟩
  have hfcont : ContinuousAt f h := (S.continuous_clockR hH hS).continuousAt
  have hgcont : ContinuousAt g h := (continuous_modelB_clockR S hH hS ω none).continuousAt
  rw [Metric.continuousAt_iff] at hfcont hgcont
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hgcont R hR
  obtain ⟨δ3, hδ3pos, hδ3⟩ := hfcont B hB
  have hδpos : 0 < min δ1 δ3 := lt_min hδ1pos hδ3pos
  have hmem : h ∈ closure A := hPclos h hh0 hhH hhng
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨h', hh'A, hdist⟩ := hmem (min δ1 δ3) hδpos
  have hdist' : dist h' h < min δ1 δ3 := by simpa [dist_comm] using hdist
  have hd1_dom : dist h' h < δ1 := lt_of_lt_of_le hdist' (min_le_left _ _)
  have hd3_dom : dist h' h < δ3 := lt_of_lt_of_le hdist' (min_le_right _ _)
  refine ⟨h', hh'A, ?_, ?_⟩
  · have hd : dist (f h') (f h) < B := hδ3 hd3_dom
    rw [Real.dist_eq] at hd
    have hlt : f h' - f h < B := (abs_lt.mp hd).2
    have : f h ≤ B := hf
    linarith
  · have hd2 : dist (g h') (g h) < R := hδ1 hd1_dom
    rw [Real.dist_eq] at hd2
    have hlt : g h' - g h < R := (abs_lt.mp hd2).2
    have : g h ≤ -2 * R := hg
    linarith

private lemma modelY_eq_right_at {ι : Type*} (S : SpineLoops ι) {H : ℝ}
    {B : Option (ι × Bool) → NNReal → ModelSpace ι → ℝ} {i : ι} {y' : ℝ}
    (hp : S.Valid H (Sum.inl (S.c i + y'))) (hy0 : 0 < y') (hyw : y' < S.w i)
    (ω : ModelSpace ι) :
    modelY S H B (Sum.inl (S.c i + y')) ω =
      drivenBridge (fun t => B (some (i, false)) t ω)
        ⟨S.w i, (S.w_pos i).le⟩ (B none (S.gapClock i) ω) (B none (S.gapClockEnd i) ω)
        ⟨y', hy0.le⟩ := by
  have hmem_i : S.c i + y' ∈ Ioo (S.c i) (S.c i + S.w i) := ⟨by linarith, by linarith⟩
  have hg : S.c i + y' ∈ S.gaps := mem_gaps_iff.mpr ⟨i, hmem_i⟩
  rw [S.modelY_eq_right B hp hg]
  have hi0 : Classical.choose (mem_gaps_iff.mp hg) = i :=
    S.gap_unique (Classical.choose_spec (mem_gaps_iff.mp hg)) hmem_i
  simp only [hi0]
  apply congrArg (fun z : NNReal => drivenBridge (fun t => B (some (i, false)) t ω)
    ⟨S.w i, (S.w_pos i).le⟩ (B none (S.gapClock i) ω) (B none (S.gapClockEnd i) ω) z)
  apply NNReal.eq
  simp

private lemma exists_rat_Ioo_close {l t δ : ℝ} (hl : 0 < l) (ht0 : 0 ≤ t) (htl : t ≤ l)
    (hδ : 0 < δ) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < l ∧ |(q : ℝ) - t| < δ := by
  have hlt : max 0 (t - δ) < min l (t + δ) := by
    apply max_lt
    · exact lt_min hl (by linarith)
    · exact lt_min (by linarith) (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
  have hqlt : (q : ℝ) < l := lt_of_lt_of_le hq2 (min_le_left _ _)
  have hq_tplus : (q : ℝ) < t + δ := lt_of_lt_of_le hq2 (min_le_right _ _)
  have hq_tminus : t - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
  refine ⟨q, hqpos, hqlt, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

private lemma exists_rat_bridge_close {b : NNReal → ℝ} (hb : Continuous b)
    (l : NNReal) (hl : 0 < l) (x y : ℝ) (t : NNReal) (htl : t ≤ l)
    {r H : ℝ} (hr : 0 < r) (hH : 0 < H) (htH : (t : ℝ) ≤ H)
    (hval : drivenBridge b l x y t ≤ -2 * r) :
    ∃ (q : ℚ) (hq : 0 < (q : ℝ)), (q : ℝ) < (l : ℝ) ∧ (q : ℝ) ≤ 2 * H ∧
      drivenBridge b l x y ⟨(q : ℝ), hq.le⟩ ≤ -r := by
  let g : NNReal → ℝ := fun s => drivenBridge b l x y s
  have hgcont : ContinuousAt g t := (continuous_drivenBridge hb l x y).continuousAt
  rw [Metric.continuousAt_iff] at hgcont
  obtain ⟨δg, hδgpos, hδg⟩ := hgcont r hr
  let δ : ℝ := min H δg
  have hδpos : 0 < δ := lt_min hH hδgpos
  have hlpos : (0 : ℝ) < (l : ℝ) := NNReal.coe_pos.mpr hl
  have ht0 : 0 ≤ (t : ℝ) := t.2
  have htlR : (t : ℝ) ≤ (l : ℝ) := by exact_mod_cast htl
  obtain ⟨q, hqpos, hqlt, habs⟩ := exists_rat_Ioo_close hlpos ht0 htlR hδpos
  refine ⟨q, hqpos, hqlt, ?_, ?_⟩
  · have hqt : (q : ℝ) < (t : ℝ) + δ := by
      have := (abs_lt.mp habs).2
      linarith
    have hδH : δ ≤ H := min_le_left _ _
    linarith
  · let qN : NNReal := ⟨(q : ℝ), hqpos.le⟩
    have hdist : dist qN t < δg := by
      rw [NNReal.dist_eq]
      exact lt_of_lt_of_le habs (min_le_right _ _)
    have hgq := hδg hdist
    rw [Real.dist_eq] at hgq
    have hdiff : g qN - g t < r := (abs_lt.mp hgq).2
    have : g qN ≤ -r := by linarith
    simpa [g, qN] using this

private lemma ae_eventually_trace_or_gap_model [Countable ι] (S : SpineLoops ι) {H : ℝ}
    (hH : 0 < H) (hS : ∀ i, S.c i + S.w i ≤ H) (l : ι → Bool → NNReal)
    (hl : ∀ i j, S.gapClockEnd i - S.gapClock i ≤ l i j)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᵐ ω ∂modelP ι, ∀ᶠ r : NNReal in 𝓝[>] (0 : NNReal),
      (∃ t ∈ S.traceSet, t ≤ r ^ (2 * (1 - ε')) ∧ modelB ω none t ≤ -(r : ℝ)) ∨
        ∃ i, S.gapClock i < r ^ (2 * (1 - ε')) ∧
          ∀ j : Bool, ∃ t ≤ min (l i j) (r ^ (2 * (1 - ε'))),
            drivenBridge (fun s => modelB ω (some (i, j)) s) (l i j)
              (modelB ω none (S.gapClock i)) (modelB ω none (S.gapClockEnd i)) t
                ≤ -(r : ℝ) := by
  have : IsProbabilityMeasure (modelP ι) := modelP_isProbability ι
  exact ae_eventually_trace_or_gap
    (F := S.traceSet) (g := S.gapClock) (d := S.gapClockEnd) (l := l)
    (B := fun k t ω => modelB ω k t)
    (S.isClosed_traceSet hH hS) (S.zero_mem_traceSet)
    (fun i => S.gapClock_lt_gapClockEnd hH hS i)
    (fun i => S.gapClock_mem_traceSet i)
    (fun i => S.gapClockEnd_mem_traceSet i)
    (by
      intro t ht
      have ht' : t ∈ S.traceSetᶜ := ht
      rw [S.traceSet_compl_eq hH hS] at ht'
      simpa [mem_iUnion, mem_Ioo] using ht')
    hl
    (fun k => modelB_preBrownian k) modelB_indep hε'

private lemma tendsto_half_pow_atTop_nhdsGT :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    simpa using h
  · exact Filter.Eventually.of_forall fun n => by
      change (0 : ℝ) < (1 / 2 : ℝ) ^ n
      positivity

private lemma tendsto_two_mul_rpow_nhdsWithin {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => (2 * r) ^ a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hlin : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hid
  have hp : ContinuousAt (fun x : ℝ => x ^ a) 0 :=
    Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
  have hp0 : Tendsto (fun x : ℝ => x ^ a) (𝓝 0) (𝓝 0) := by
    have := hp.tendsto
    simpa [Real.zero_rpow ha.ne'] using this
  exact hp0.comp hlin

private lemma eventually_two_mul_rpow_le {ε ε' : ℝ} (hε' : ε' < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      2 * (2 * r) ^ (2 * (1 - ε')) ≤ r ^ (2 * (1 - ε)) := by
  let a : ℝ := 2 * (1 - ε')
  let b : ℝ := 2 * (1 - ε)
  have hp : 0 < a - b := by dsimp [a, b]; linarith
  let c : ℝ := 2 * (2 : ℝ) ^ a
  have hcont : ContinuousAt (fun r : ℝ => c * r ^ (a - b)) 0 := by
    have hrpow : ContinuousAt (fun r : ℝ => r ^ (a - b)) 0 :=
      Real.continuousAt_rpow_const 0 (a - b) (Or.inr hp.le)
    exact continuousAt_const.mul hrpow
  have hlim : Tendsto (fun r : ℝ => c * r ^ (a - b)) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have := hcont.tendsto
    simpa [Real.zero_rpow hp.ne'] using this
  have hsmall_nhds : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), c * r ^ (a - b) < 1 :=
    hlim.eventually (Iio_mem_nhds zero_lt_one)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), c * r ^ (a - b) ≤ 1 :=
    (hsmall_nhds.filter_mono nhdsWithin_le_nhds).mono fun r hr => hr.le
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hrpos
  change 2 * (2 * r) ^ a ≤ r ^ b
  calc
    2 * (2 * r) ^ a = 2 * (2 ^ a * r ^ a) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hrpos)]
    _ = c * r ^ a := by dsimp [c]; ring
    _ = c * (r ^ (a - b) * r ^ b) := by
      rw [← Real.rpow_add hrpos]
      congr 1
      congr 1
      ring
    _ = (c * r ^ (a - b)) * r ^ b := by ring
    _ ≤ 1 * r ^ b := by
      exact mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (le_of_lt hrpos) b)
    _ = r ^ b := one_mul _

private def smallLabelSet (S : SpineLoops ι) (A : Set ℝ) : Set (ℝ ⊕ ι × ℝ) :=
  ({Sum.inl 0} : Set (ℝ ⊕ ι × ℝ)) ∪
    ((Set.range fun i : ι => (Sum.inl (S.c i) : ℝ ⊕ ι × ℝ)) ∪
      ((Set.image (fun h : ℝ => (Sum.inl h : ℝ ⊕ ι × ℝ)) A) ∪
        ((Set.image (fun p : ι × ℚ => (Sum.inl (S.c p.1 + (p.2 : ℝ)) : ℝ ⊕ ι × ℝ))
            {p : ι × ℚ | 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ S.w p.1}) ∪
          (Set.image (fun p : ι × ℚ => (Sum.inr (p.1, (p.2 : ℝ)) : ℝ ⊕ ι × ℝ))
            {p : ι × ℚ | 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ S.z p.1}))))

private lemma countable_smallLabelSet [Countable ι] (S : SpineLoops ι) {A : Set ℝ}
    (hA : A.Countable) : (smallLabelSet S A).Countable := by
  unfold smallLabelSet
  have hrange : (Set.range fun i : ι => (Sum.inl (S.c i) : ℝ ⊕ ι × ℝ)).Countable :=
    Set.countable_range _
  have himageA : (Set.image (fun h : ℝ => (Sum.inl h : ℝ ⊕ ι × ℝ)) A).Countable :=
    hA.image _
  have hdomW : ({p : ι × ℚ | 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ S.w p.1} : Set (ι × ℚ)).Countable :=
    Set.Countable.mono (Set.subset_univ _) Set.countable_univ
  have hdomZ : ({p : ι × ℚ | 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ S.z p.1} : Set (ι × ℚ)).Countable :=
    Set.Countable.mono (Set.subset_univ _) Set.countable_univ
  have hW : (Set.image (fun p : ι × ℚ => (Sum.inl (S.c p.1 + (p.2 : ℝ)) : ℝ ⊕ ι × ℝ))
      {p : ι × ℚ | 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ S.w p.1}).Countable :=
    hdomW.image _
  have hZ : (Set.image (fun p : ι × ℚ => (Sum.inr (p.1, (p.2 : ℝ)) : ℝ ⊕ ι × ℝ))
      {p : ι × ℚ | 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ S.z p.1}).Countable :=
    hdomZ.image _
  exact (Set.countable_singleton (Sum.inl 0)).union
    (hrange.union (himageA.union (hW.union hZ)))

private lemma mem_smallLabelSet_inl_zero (S : SpineLoops ι) (A : Set ℝ) :
    (Sum.inl (0 : ℝ) : ℝ ⊕ ι × ℝ) ∈ smallLabelSet S A := by
  simp [smallLabelSet]

private lemma mem_smallLabelSet_inl_of_mem (S : SpineLoops ι) {A : Set ℝ} {h : ℝ}
    (hh : h ∈ A) : (Sum.inl h : ℝ ⊕ ι × ℝ) ∈ smallLabelSet S A := by
  simp [smallLabelSet, hh]

private lemma mem_smallLabelSet_inl_gap_right (S : SpineLoops ι) (A : Set ℝ) (i : ι) (q : ℚ)
    (hq0 : 0 ≤ (q : ℝ)) (hqw : (q : ℝ) ≤ S.w i) :
    (Sum.inl (S.c i + (q : ℝ)) : ℝ ⊕ ι × ℝ) ∈ smallLabelSet S A := by
  unfold smallLabelSet
  simp only [mem_union, mem_singleton_iff, mem_range, mem_image, mem_ofPred_eq]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(i, q), ⟨hq0, hqw⟩, rfl⟩)))

private lemma mem_smallLabelSet_inr (S : SpineLoops ι) (A : Set ℝ) (i : ι) (q : ℚ)
    (hq0 : 0 ≤ (q : ℝ)) (hqz : (q : ℝ) ≤ S.z i) :
    (Sum.inr (i, (q : ℝ)) : ℝ ⊕ ι × ℝ) ∈ smallLabelSet S A := by
  unfold smallLabelSet
  simp only [mem_union, mem_singleton_iff, mem_range, mem_image, mem_ofPred_eq]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(i, q), ⟨hq0, hqz⟩, rfl⟩)))

private lemma valid_of_mem_smallLabelSet (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {A : Set ℝ}
    (hAP : ∀ h ∈ A, 0 ≤ h ∧ h ≤ H ∧ h ∉ S.gaps)
    (p : ℝ ⊕ ι × ℝ) (hp : p ∈ smallLabelSet S A) : S.Valid H p := by
  simp only [smallLabelSet, mem_union, mem_singleton_iff, mem_range, mem_image,
    mem_ofPred_eq] at hp
  rcases hp with h0 | ⟨i, rfl⟩ | ⟨h, hhA, rfl⟩ | ⟨⟨i, q⟩, hqW, rfl⟩ | ⟨⟨i, q⟩, hqZ, rfl⟩
  · rw [h0]
    simp [Valid, hH.le]
  · simp only [Valid]
    constructor
    · exact S.c_nonneg i
    · linarith [S.w_pos i, hS i]
  · have h := hAP h hhA
    simp only [Valid]
    exact ⟨h.1, h.2.1⟩
  · simp only [Valid]
    constructor
    · nlinarith [S.c_nonneg i, hqW.1]
    · linarith [hqW.2, hS i]
  · simp only [Valid]
    exact ⟨hqZ.1, hqZ.2⟩

/-- The labels of the model are small close to the top of the spine, at points of a countable set. -/
theorem exists_countable_ae_smallLabels_modelY [Countable ι] {H : ℝ} (hH : 0 < H) (hS : ∀ i, S.c i + S.w i ≤ H) :
    ∃ J : Set (ℝ ⊕ ι × ℝ), J.Countable ∧ .inl 0 ∈ J ∧ (∀ p ∈ J, S.Valid H p) ∧
      ∀ᵐ ω ∂modelP ι, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        S.SmallLabels J ε ((1 / 2) ^ n) fun p => modelY S H (fun k t ω => modelB ω k t) p ω := by
  classical
  let P : Set ℝ := {h | 0 ≤ h ∧ h ≤ H ∧ h ∉ S.gaps}
  obtain ⟨A, hAcnt, hAP, hPclos⟩ := TopologicalSpace.exists_countable_dense_subset P
  have hAvalid : ∀ h ∈ A, 0 ≤ h ∧ h ≤ H ∧ h ∉ S.gaps := by
    intro h hh
    exact hAP hh
  refine ⟨smallLabelSet S A, countable_smallLabelSet S hAcnt,
    mem_smallLabelSet_inl_zero S A, valid_of_mem_smallLabelSet S hH hS hAvalid, ?_⟩
  let l : ι → Bool → NNReal := fun i j =>
    if j then ⟨S.z i, (S.z_pos i).le⟩ else ⟨S.w i, (S.w_pos i).le⟩
  have hl : ∀ i j, S.gapClockEnd i - S.gapClock i ≤ l i j := by
    intro i j
    rw [S.gapClock_sub_gapClock hH hS i]
    cases j
    · change S.delta i ≤ S.w i
      exact S.delta_le_w i
    · change S.delta i ≤ S.z i
      exact S.delta_le_z i
  have hl_pos : ∀ i j, 0 < l i j := by
    intro i j
    cases j
    · change (0 : ℝ) < S.w i
      exact S.w_pos i
    · change (0 : ℝ) < S.z i
      exact S.z_pos i
  let εk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have htrace_each : ∀ k : ℕ, ∀ᵐ ω ∂modelP ι,
      ∀ᶠ r : NNReal in 𝓝[>] (0 : NNReal),
        (∃ t ∈ S.traceSet, t ≤ r ^ (2 * (1 - εk k)) ∧ modelB ω none t ≤ -(r : ℝ)) ∨
          ∃ i, S.gapClock i < r ^ (2 * (1 - εk k)) ∧
            ∀ j : Bool, ∃ t ≤ min (l i j) (r ^ (2 * (1 - εk k))),
              drivenBridge (fun s => modelB ω (some (i, j)) s) (l i j)
                (modelB ω none (S.gapClock i)) (modelB ω none (S.gapClockEnd i)) t
                  ≤ -(r : ℝ) := by
    intro k
    exact ae_eventually_trace_or_gap_model S hH hS l hl (by dsimp [εk]; positivity)
  have hall : ∀ᵐ ω ∂modelP ι, ∀ k : ℕ,
      ∀ᶠ r : NNReal in 𝓝[>] (0 : NNReal),
        (∃ t ∈ S.traceSet, t ≤ r ^ (2 * (1 - εk k)) ∧ modelB ω none t ≤ -(r : ℝ)) ∨
          ∃ i, S.gapClock i < r ^ (2 * (1 - εk k)) ∧
            ∀ j : Bool, ∃ t ≤ min (l i j) (r ^ (2 * (1 - εk k))),
              drivenBridge (fun s => modelB ω (some (i, j)) s) (l i j)
                (modelB ω none (S.gapClock i)) (modelB ω none (S.gapClockEnd i)) t
                  ≤ -(r : ℝ) := ae_all_iff.mpr htrace_each
  have hzero : ∀ᵐ ω ∂modelP ι, modelB ω none 0 = 0 :=
    (modelB_preBrownian (none : Option (ι × Bool))).eval_zero_ae_eq_zero
  let rseq : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let Rseq : ℕ → NNReal := fun n => ⟨2 * rseq n, by
    dsimp [rseq]
    positivity⟩
  have hrseq_pos : ∀ n : ℕ, 0 < rseq n := fun n => by dsimp [rseq]; positivity
  have hrseq_tendstoGT : Tendsto rseq atTop (𝓝[>] (0 : ℝ)) := by
    simpa [rseq] using tendsto_half_pow_atTop_nhdsGT
  have hRseq_tendsto : Tendsto (fun n : ℕ => (Rseq n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)).const_mul 2
    change Tendsto (fun n : ℕ => 2 * rseq n) atTop (𝓝 0)
    simpa [rseq] using h
  filter_upwards [hall, hzero] with ω hwall hB0
  let B : Option (ι × Bool) → NNReal → ModelSpace ι → ℝ := fun k t ω => modelB ω k t
  have hY0 : modelY S H B (Sum.inl 0) ω = 0 := by
    have hp0 : S.Valid H (Sum.inl (0 : ℝ)) := by
      dsimp [Valid]
      exact ⟨le_rfl, hH.le⟩
    rw [S.modelY_eq_outside B hp0 (S.zero_not_mem_gaps) ω]
    have hclk : S.clock ⟨(0 : ℝ), hp0.1⟩ = (0 : NNReal) := by
      have h0 : (⟨(0 : ℝ), hp0.1⟩ : NNReal) = 0 := by
        apply Subtype.ext
        rfl
      rw [h0]
      exact S.clock_zero
    simp [B, hclk, hB0]
  intro ε hε
  obtain ⟨k, hklt⟩ := exists_nat_one_div_lt (lt_min hε zero_lt_one)
  let ε' : ℝ := εk k
  have hε'eq : ε' = 1 / ((k : ℝ) + 1) := by dsimp [ε', εk]
  have hε'pos : 0 < ε' := by rw [hε'eq]; positivity
  have hε'ltε : ε' < ε := by
    rw [hε'eq]
    exact lt_of_lt_of_le hklt (min_le_left _ _)
  have hε'lt1 : ε' < 1 := by
    rw [hε'eq]
    exact lt_of_lt_of_le hklt (min_le_right _ _)
  let a : ℝ := 2 * (1 - ε')
  let b : ℝ := 2 * (1 - ε)
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hTHpos : 0 < S.clockR H := by
    have h := S.clockR_strictMono hH hS (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hH.le) hH
    rwa [S.clockR_zero] at h
  rcases (nhdsGT_basis (0 : NNReal)).eventually_iff.mp (hwall k) with
    ⟨r0, hr0pos, hr0sub⟩
  have hr0pos_real : (0 : ℝ) < (r0 : ℝ) := NNReal.coe_pos.mpr hr0pos
  have hRseq_lt_r0 : ∀ᶠ n : ℕ in atTop, Rseq n < r0 := by
    have hreal : ∀ᶠ n : ℕ in atTop, (Rseq n : ℝ) < (r0 : ℝ) :=
      hRseq_tendsto.eventually (Iio_mem_nhds hr0pos_real)
    filter_upwards [hreal] with n hn
    exact_mod_cast hn
  have hpow_n : ∀ᶠ n : ℕ in atTop,
      2 * (2 * rseq n) ^ a ≤ rseq n ^ b := by
    have h := hrseq_tendstoGT.eventually (eventually_two_mul_rpow_le hε'ltε)
    simpa [a, b] using h
  have hHreal_tendsto : Tendsto (fun n : ℕ => (2 * rseq n) ^ a) atTop (𝓝 0) :=
    (tendsto_two_mul_rpow_nhdsWithin ha_pos).comp hrseq_tendstoGT
  have hHreal_lt_TH : ∀ᶠ n : ℕ in atTop, (2 * rseq n) ^ a < S.clockR H :=
    hHreal_tendsto.eventually (Iio_mem_nhds hTHpos)
  filter_upwards [hRseq_lt_r0, hpow_n, hHreal_lt_TH] with n hn_r0 hn_pow hn_TH
  let R : NNReal := Rseq n
  let Hpow : NNReal := R ^ a
  have hR_pos : 0 < R := by
    apply NNReal.coe_pos.mp
    change (0 : ℝ) < 2 * rseq n
    positivity
  have hHpow_posNN : 0 < Hpow := NNReal.rpow_pos hR_pos
  have hHpow_pos : (0 : ℝ) < (Hpow : ℝ) := NNReal.coe_pos.mpr hHpow_posNN
  have hHpow_real : (Hpow : ℝ) = (2 * rseq n) ^ a := by
    change (((Rseq n : NNReal) ^ a : NNReal) : ℝ) = (2 * rseq n) ^ a
    rw [NNReal.coe_rpow]
    rfl
  have hPpow : 2 * (Hpow : ℝ) ≤ rseq n ^ b := by
    rw [hHpow_real]
    exact hn_pow
  have hPpow' : 2 * (Hpow : ℝ) ≤ rseq n ^ (2 * (1 - ε)) := by
    simpa only [b] using hPpow
  have hHpow_lt_clockH : Hpow < S.clock ⟨H, hH.le⟩ := by
    apply NNReal.coe_lt_coe.mp
    rw [hHpow_real]
    change (2 * rseq n) ^ a < S.clockR H
    exact hn_TH
  have hR_mem : R ∈ Ioo (0 : NNReal) r0 := ⟨hR_pos, hn_r0⟩
  have hout := hr0sub hR_mem
  have hnegR : -(R : ℝ) = -2 * rseq n := by
    change -(2 * rseq n) = -2 * rseq n
    ring
  rcases hout with htrace | hgap
  · left
    rcases htrace with ⟨t, htF, htHpow, htB⟩
    rcases htF with ⟨hN, hhNng, ht_eq⟩
    have ht_lt_clockH : t < S.clock ⟨H, hH.le⟩ :=
      lt_of_le_of_lt htHpow hHpow_lt_clockH
    have hN_lt_HN : hN < ⟨H, hH.le⟩ := by
      have hclock_lt : S.clock hN < S.clock ⟨H, hH.le⟩ := by
        rw [ht_eq]
        exact ht_lt_clockH
      exact (S.clock_lt_iff hH hS hN ⟨H, hH.le⟩).mp hclock_lt
    let h : ℝ := (hN : ℝ)
    have hh0 : 0 ≤ h := hN.2
    have hhH : h ≤ H := le_of_lt (by exact_mod_cast hN_lt_HN)
    have hhng : h ∉ S.gaps := by simpa [h] using hhNng
    have hclock_eq : S.clockR h = (t : ℝ) := by
      have h1 : S.clockR (hN : ℝ) = (t : ℝ) := by
        change ((S.clock hN : NNReal) : ℝ) = (t : ℝ)
        rw [ht_eq]
      simpa [h] using h1
    have hf_le : S.clockR h ≤ (Hpow : ℝ) := by
      rw [hclock_eq]
      exact_mod_cast htHpow
    have hgval_le : modelB ω none ⟨S.clockR h, S.clockR_nonneg h⟩ ≤ -2 * rseq n := by
      have hval_t : modelB ω none t ≤ -2 * rseq n := by
        have := htB
        rw [hnegR] at this
        exact this
      have hsub : (⟨S.clockR h, S.clockR_nonneg h⟩ : NNReal) = t := by
        apply Subtype.ext
        exact hclock_eq
      simpa [hsub] using hval_t
    obtain ⟨h', hh'A, hf'_le, hg'_le⟩ :=
      exists_dense_approx_trace S hH hS
        (fun x hx0 hxH hxng => hPclos ⟨hx0, hxH, hxng⟩)
        hHpow_pos (hrseq_pos n) hh0 hhH hhng hf_le hgval_le
    have hh'P : h' ∈ P := hAP hh'A
    refine ⟨h', ?_, hh'P.2.2, ?_, ?_⟩
    · exact mem_smallLabelSet_inl_of_mem S hh'A
    · rw [S.labelVar_base_outside hH hS hh'P.1 hh'P.2.2]
      exact hf'_le.trans hPpow'
    · have hpvalid : S.Valid H (Sum.inl h') := ⟨hh'P.1, hh'P.2.1⟩
      have hY_eq : modelY S H B (Sum.inl h') ω =
          modelB ω none ⟨S.clockR h', S.clockR_nonneg h'⟩ := by
        rw [S.modelY_eq_outside B hpvalid hh'P.2.2 ω]
        rfl
      change modelY S H B (Sum.inl h') ω ≤
        modelY S H B (Sum.inl 0) ω - rseq n
      rw [hY_eq, hY0]
      linarith
  · right
    rcases hgap with ⟨i, hgiH, hbridges⟩
    have hlabel : S.labelVar (Sum.inl 0) (Sum.inl (S.c i)) ≤ rseq n ^ (2 * (1 - ε)) := by
      rw [S.labelVar_base_outside hH hS (S.c_nonneg i) (S.c_not_mem_gaps i)]
      have hgi_lt : (S.gapClock i : ℝ) < (Hpow : ℝ) := by exact_mod_cast hgiH
      calc
        S.clockR (S.c i) = (S.gapClock i : ℝ) := (S.gapClock_coe i).symm
        _ ≤ (Hpow : ℝ) := le_of_lt hgi_lt
        _ ≤ 2 * (Hpow : ℝ) := by linarith
        _ ≤ rseq n ^ (2 * (1 - ε)) := hPpow' 
    obtain ⟨t_true, ht_true_min, ht_true_val⟩ := hbridges true
    obtain ⟨t_false, ht_false_min, ht_false_val⟩ := hbridges false
    have ht_true_l : t_true ≤ l i true := le_trans ht_true_min (min_le_left _ _)
    have ht_true_H : t_true ≤ Hpow := le_trans ht_true_min (min_le_right _ _)
    have ht_true_Hreal : (t_true : ℝ) ≤ (Hpow : ℝ) := by exact_mod_cast ht_true_H
    have ht_false_l : t_false ≤ l i false := le_trans ht_false_min (min_le_left _ _)
    have ht_false_H : t_false ≤ Hpow := le_trans ht_false_min (min_le_right _ _)
    have ht_false_Hreal : (t_false : ℝ) ≤ (Hpow : ℝ) := by exact_mod_cast ht_false_H
    have hval_true : drivenBridge (fun s => modelB ω (some (i, true)) s) (l i true)
        (modelB ω none (S.gapClock i)) (modelB ω none (S.gapClockEnd i)) t_true
          ≤ -2 * rseq n := by
      have := ht_true_val
      rw [hnegR] at this
      exact this
    have hval_false : drivenBridge (fun s => modelB ω (some (i, false)) s) (l i false)
        (modelB ω none (S.gapClock i)) (modelB ω none (S.gapClockEnd i)) t_false
          ≤ -2 * rseq n := by
      have := ht_false_val
      rw [hnegR] at this
      exact this
    obtain ⟨qT, hqTpos, hqTlt, hqTle2H, hqTbridge⟩ :=
      exists_rat_bridge_close (continuous_modelB ω (some (i, true))) (l i true)
        (hl_pos i true) (modelB ω none (S.gapClock i))
        (modelB ω none (S.gapClockEnd i)) t_true ht_true_l (hrseq_pos n)
        hHpow_pos ht_true_Hreal hval_true
    obtain ⟨qF, hqFpos, hqFlt, hqFle2H, hqFbridge⟩ :=
      exists_rat_bridge_close (continuous_modelB ω (some (i, false))) (l i false)
        (hl_pos i false) (modelB ω none (S.gapClock i))
        (modelB ω none (S.gapClockEnd i)) t_false ht_false_l (hrseq_pos n)
        hHpow_pos ht_false_Hreal hval_false
    have hqT_le_z : (qT : ℝ) ≤ S.z i := by
      change (qT : ℝ) ≤ (l i true : ℝ)
      exact le_of_lt hqTlt
    have hqF_lt_w : (qF : ℝ) < S.w i := by
      change (qF : ℝ) < (l i false : ℝ)
      exact hqFlt
    have hqF_le_w : (qF : ℝ) ≤ S.w i := le_of_lt hqF_lt_w
    have hqT_le_pow : (qT : ℝ) ≤ rseq n ^ (2 * (1 - ε)) :=
      hqTle2H.trans hPpow'
    have hqF_le_pow : (qF : ℝ) ≤ rseq n ^ (2 * (1 - ε)) :=
      hqFle2H.trans hPpow' 
    have hpT : S.Valid H (Sum.inr (i, (qT : ℝ))) := ⟨hqTpos.le, hqT_le_z⟩
    have hpF : S.Valid H (Sum.inl (S.c i + (qF : ℝ))) := by
      constructor
      · nlinarith [S.c_nonneg i, hqFpos]
      · linarith [hqF_lt_w, hS i]
    have hY_left_eq : modelY S H B (Sum.inr (i, (qT : ℝ))) ω =
        drivenBridge (fun s => modelB ω (some (i, true)) s) (l i true)
          (modelB ω none (S.gapClock i)) (modelB ω none (S.gapClockEnd i))
          ⟨(qT : ℝ), hqTpos.le⟩ := by
      have h := S.modelY_eq_left B hpT ω
      simpa [B, l] using h
    have hY_left : modelY S H B (Sum.inr (i, (qT : ℝ))) ω ≤ -rseq n := by
      rw [hY_left_eq]
      exact hqTbridge
    have hY_right_eq : modelY S H B (Sum.inl (S.c i + (qF : ℝ))) ω =
        drivenBridge (fun s => modelB ω (some (i, false)) s) (l i false)
          (modelB ω none (S.gapClock i)) (modelB ω none (S.gapClockEnd i))
          ⟨(qF : ℝ), hqFpos.le⟩ := by
      have h := modelY_eq_right_at S (H := H) (B := B) (i := i) (y' := (qF : ℝ))
        hpF hqFpos hqF_lt_w ω
      simpa [l] using h
    have hY_right : modelY S H B (Sum.inl (S.c i + (qF : ℝ))) ω ≤ -rseq n := by
      rw [hY_right_eq]
      exact hqFbridge
    have hY_left' : modelY S H B (Sum.inr (i, (qT : ℝ))) ω ≤
        modelY S H B (Sum.inl 0) ω - rseq n := by
      rw [hY0]
      linarith
    have hY_right' : modelY S H B (Sum.inl (S.c i + (qF : ℝ))) ω ≤
        modelY S H B (Sum.inl 0) ω - rseq n := by
      rw [hY0]
      linarith
    refine ⟨i, (qT : ℝ), ⟨hqTpos.le, hqT_le_z⟩, (qF : ℝ),
      ⟨hqFpos.le, hqF_le_w⟩, ?_, ?_, hlabel, hqT_le_pow, hqF_le_pow,
      hY_left', hY_right'⟩
    · exact mem_smallLabelSet_inr S A i qT hqTpos.le hqT_le_z
    · exact mem_smallLabelSet_inl_gap_right S A i qF hqFpos.le hqF_le_w

end SpineLoops

end LevyMaps
