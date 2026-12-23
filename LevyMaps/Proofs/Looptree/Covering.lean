module

public import LevyMaps.Proofs.Looptree.Pseudometric

/-! # Covering the looptree from a partition with small oscillation -/

@[expose] public section

namespace LevyMaps

open Set Filter Topology BGW.Skorokhod BGW.Looptrees
open scoped NNReal unitInterval Topology

private noncomputable def coveringTime (f : D 1 ℝ) (t : I) : I :=
  if (vervaatTime f : ℝ) + t < 1 then
    Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t)
  else Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t - 1)

private lemma coveringTime_value (f : D 1 ℝ) (t : I) :
    (coveringTime f t : ℝ) = if (vervaatTime f : ℝ) + t < 1 then
      (vervaatTime f : ℝ) + t else (vervaatTime f : ℝ) + t - 1 := by
  unfold coveringTime
  split_ifs with h
  · rw [Set.projIcc_of_mem]
    exact ⟨add_nonneg (vervaatTime f).property.1 t.property.1, h.le⟩
  · rw [Set.projIcc_of_mem]
    exact ⟨by linarith [not_lt.mp h], by linarith [t.property.2, (vervaatTime f).property.2]⟩

private lemma vervaatD_coveringTime (f : D 1 ℝ) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (t : I) :
    vervaatD f t = f (coveringTime f t) - ⨅ s, f s := by
  change (if (vervaatTime f : ℝ) + t ≤ 1 then
      f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t)) - ⨅ s, f s
    else f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t - 1)) +
      f ⟨1, zero_le_one, le_rfl⟩ - (⨅ s, f s) - f ⟨0, le_rfl, zero_le_one⟩) = _
  unfold coveringTime
  by_cases hlt : (vervaatTime f : ℝ) + t < 1
  · rw [ite_eq_left hlt.le, ite_eq_left hlt]
  · by_cases hle : (vervaatTime f : ℝ) + t ≤ 1
    · rw [ite_eq_left hle, ite_eq_right hlt]
      have heq : (vervaatTime f : ℝ) + t = 1 := le_antisymm hle (not_lt.mp hlt)
      have hone : Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t) = 1 := by
        rw [heq]
        exact Set.projIcc_of_mem zero_le_one unitInterval.one_mem
      have hzero : Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t - 1) = 0 := by
        rw [show (vervaatTime f : ℝ) + t - 1 = 0 by linarith]
        exact Set.projIcc_of_mem zero_le_one unitInterval.zero_mem
      rw [hone, hzero, h0, h1]
    · rw [ite_eq_right hle, ite_eq_right hlt]
      change (f _ + f 1 - ⨅ s, f s) - f 0 = f _ - ⨅ s, f s
      rw [h0, h1]
      ring

private lemma exists_partition_interval {m : ℕ} {τ : ℕ → ℝ} (_hτ : Monotone τ)
    (hτ0 : τ 0 = 0) (hτm : τ m = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ i < m, x ∈ Ico (τ i) (τ (i + 1)) := by
  classical
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    rw [hm0, hτ0] at hτm
    norm_num at hτm
  have hex : ∃ n : ℕ, x < τ n := ⟨m, by simpa [hτm] using hx1⟩
  let n := Nat.find hex
  have hn : x < τ n := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro hn0
    rw [hn0, hτ0] at hn
    exact (not_lt_of_ge hx0) hn
  have hnm : n ≤ m := Nat.find_min' hex (by simpa [hτm] using hx1)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨i, by omega, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (by omega : i < n))
  · simpa [hi] using hn

private lemma coveringTime_mem {f : D 1 ℝ} {t : I} (ht : (t : ℝ) < 1) :
    (coveringTime f t : ℝ) ∈ Ico (0 : ℝ) 1 := by
  rw [coveringTime_value]
  split_ifs with h
  · exact ⟨add_nonneg (vervaatTime f).property.1 t.property.1, h⟩
  · exact ⟨by linarith [not_lt.mp h], by linarith [(vervaatTime f).property.2]⟩

private lemma dist_project_le_of_osc {g : D 1 ℝ} (hg : IsLoopExcursion g) {r : ℝ≥0}
    {s t : I} (hst : s ≤ t)
    (hosc : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, |g u - g v| ≤ 2 * r) :
    dist (CodedMetricMeasure.project (looptreePseudometric 1 g) s)
      (CodedMetricMeasure.project (looptreePseudometric 1 g) t) ≤ 4 * r := by
  rcases hst.eq_or_lt with hst | hst
  · subst t
    simp
  rw [CodedMetricMeasure.dist_project, looptreePseudometric_distance hg zero_le_one]
  apply (looptreeDist_one_le hg hst).trans
  have hnebot : NeBot (𝓝[<] t) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
      (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨s, hst⟩))]
    exact Set.mem_Iic.mpr le_rfl
  have hleft (u : I) (hu : u ∈ Icc s t) : Function.leftLim g t ≤ g u + 2 * (r : ℝ) := by
    let _ := hnebot
    apply le_of_tendsto ((isCadlag g).tendsto_nhdsLT_leftLim t)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with v hvt hsv
    linarith [(abs_le.mp (hosc v ⟨hsv.le, hvt.le⟩ u hu)).2]
  have hinf_s : g s - 2 * (r : ℝ) ≤ pathInf g s t := by
    apply le_excursionInf_aux g hst.le
    intro u hu
    linarith [(abs_le.mp (hosc u hu s ⟨le_rfl, hst.le⟩)).1]
  have hinf_left : Function.leftLim g t - 2 * (r : ℝ) ≤ pathInf g s t := by
    apply le_excursionInf_aux g hst.le
    intro u hu
    linarith [hleft u hu]
  linarith

private noncomputable def coveringIndex (f : D 1 ℝ) {m : ℕ} {τ : ℕ → ℝ}
    (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = 1) (t : I) : ℕ :=
  if ht : (t : ℝ) < 1 then Classical.choose
    (exists_partition_interval hτ hτ0 hτm (coveringTime_mem (f := f) (t := t) ht).1 (coveringTime_mem (f := f) (t := t) ht).2)
  else 0

private lemma coveringIndex_spec (f : D 1 ℝ) {m : ℕ} {τ : ℕ → ℝ}
    (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = 1) {t : I} (ht : (t : ℝ) < 1) :
    coveringIndex f hτ hτ0 hτm t < m ∧
      (coveringTime f t : ℝ) ∈ Ico (τ (coveringIndex f hτ hτ0 hτm t))
        (τ (coveringIndex f hτ hτ0 hτm t + 1)) := by
  simp only [coveringIndex, dite_eq_left ht]
  exact Classical.choose_spec
    (exists_partition_interval hτ hτ0 hτm (coveringTime_mem (f := f) (t := t) ht).1 (coveringTime_mem (f := f) (t := t) ht).2)

private noncomputable def coveringCode (f : D 1 ℝ) {m : ℕ} {τ : ℕ → ℝ}
    (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = 1) (t : I) : Fin (m + 1) :=
  if ht : (t : ℝ) < 1 then
    if (vervaatTime f : ℝ) + t < 1 then
      ⟨coveringIndex f hτ hτ0 hτm t + 1,
        Nat.succ_lt_succ (coveringIndex_spec f hτ hτ0 hτm ht).1⟩
    else ⟨coveringIndex f hτ hτ0 hτm t,
      (coveringIndex_spec f hτ hτ0 hτm ht).1.trans (Nat.lt_succ_self m)⟩
  else ⟨0, Nat.zero_lt_succ m⟩

private lemma coveringCode_eq_of_eq (f : D 1 ℝ) {m : ℕ} {τ : ℕ → ℝ}
    (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = 1) {s t : I}
    (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (hcode : coveringCode f hτ hτ0 hτm s = coveringCode f hτ hτ0 hτm t) :
    coveringIndex f hτ hτ0 hτm s = coveringIndex f hτ hτ0 hτm t ∧
      ((vervaatTime f : ℝ) + s < 1 ↔ (vervaatTime f : ℝ) + t < 1) := by
  have hsval : (coveringCode f hτ hτ0 hτm s : ℕ) =
      if (vervaatTime f : ℝ) + s < 1 then coveringIndex f hτ hτ0 hτm s + 1
      else coveringIndex f hτ hτ0 hτm s := by
    simp only [coveringCode, dite_eq_left hs]
    split_ifs <;> rfl
  have htval : (coveringCode f hτ hτ0 hτm t : ℕ) =
      if (vervaatTime f : ℝ) + t < 1 then coveringIndex f hτ hτ0 hτm t + 1
      else coveringIndex f hτ hτ0 hτm t := by
    simp only [coveringCode, dite_eq_left ht]
    split_ifs <;> rfl
  have hval := congrArg Fin.val hcode
  rw [hsval, htval] at hval
  by_cases hv : (vervaatTime f : ℝ) < 1
  · obtain ⟨i, him, hi⟩ := exists_partition_interval hτ hτ0 hτm
      (vervaatTime f).property.1 hv
    have hbefore (u : I) (hu : (u : ℝ) < 1) (hside : (vervaatTime f : ℝ) + u < 1) :
        i < coveringIndex f hτ hτ0 hτm u + 1 := by
      have huI := (coveringIndex_spec f hτ hτ0 hτm hu).2
      by_contra! hle
      have hτle := hτ hle
      have hvu : (vervaatTime f : ℝ) ≤ (coveringTime f u : ℝ) := by
        rw [coveringTime_value, ite_eq_left hside]
        exact le_add_of_nonneg_right u.property.1
      exact (not_le_of_gt huI.2) (hτle.trans (hi.1.trans hvu))
    have hafter (u : I) (hu : (u : ℝ) < 1) (hside : ¬(vervaatTime f : ℝ) + u < 1) :
        coveringIndex f hτ hτ0 hτm u ≤ i := by
      have huI := (coveringIndex_spec f hτ hτ0 hτm hu).2
      by_contra! hlt
      have hτle := hτ hlt
      have huv : (coveringTime f u : ℝ) < (vervaatTime f : ℝ) := by
        rw [coveringTime_value, ite_eq_right hside]
        linarith
      exact (not_le_of_gt (huv.trans hi.2)) (hτle.trans huI.1)
    have hsides : ((vervaatTime f : ℝ) + s < 1 ↔ (vervaatTime f : ℝ) + t < 1) := by
      constructor
      · intro hss
        by_contra htt
        have h1 := hbefore s hs hss
        have h2 := hafter t ht htt
        simp only [hss, htt, ite_true, ite_false] at hval
        omega
      · intro htt
        by_contra hss
        have h1 := hafter s hs hss
        have h2 := hbefore t ht htt
        simp only [hss, htt, ite_true, ite_false] at hval
        omega
    refine ⟨?_, hsides⟩
    by_cases hss : (vervaatTime f : ℝ) + s < 1
    · have htt := hsides.mp hss
      simp only [hss, htt, ite_true] at hval
      omega
    · have htt : ¬(vervaatTime f : ℝ) + t < 1 := fun h => hss (hsides.mpr h)
      simpa only [hss, htt, ite_false] using hval
  · have hv1 : (vervaatTime f : ℝ) = 1 :=
      le_antisymm (vervaatTime f).property.2 (not_lt.mp hv)
    have hss : ¬(vervaatTime f : ℝ) + s < 1 := by rw [hv1]; linarith [s.property.1]
    have htt : ¬(vervaatTime f : ℝ) + t < 1 := by rw [hv1]; linarith [t.property.1]
    simp only [hss, htt, ite_false] at hval
    exact ⟨hval, iff_of_false hss htt⟩

private lemma vervaatD_sub_le_of_code_eq (f : D 1 ℝ) (h0 : f 0 = 0) (h1 : f 1 = 0)
    {r : ℝ≥0} {m : ℕ} {τ : ℕ → ℝ} (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = 1)
    (hosc : ∀ i < m, ∀ s t : I, (s : ℝ) ∈ Ico (τ i) (τ (i + 1)) →
      (t : ℝ) ∈ Ico (τ i) (τ (i + 1)) → |f s - f t| ≤ 2 * r)
    {s t : I} (_hst : s ≤ t) (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (hcode : coveringCode f hτ hτ0 hτm s = coveringCode f hτ hτ0 hτm t) :
    ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, |vervaatD f u - vervaatD f v| ≤ 2 * r := by
  obtain ⟨hidx, hsides⟩ := coveringCode_eq_of_eq f hτ hτ0 hτm hs ht hcode
  have hmem (u : I) (hu : u ∈ Icc s t) : (coveringTime f u : ℝ) ∈
      Ico (τ (coveringIndex f hτ hτ0 hτm s))
        (τ (coveringIndex f hτ hτ0 hτm s + 1)) := by
    have hsu : (s : ℝ) ≤ u := hu.1
    have hut : (u : ℝ) ≤ t := hu.2
    have hsI := (coveringIndex_spec f hτ hτ0 hτm hs).2
    have htI := (coveringIndex_spec f hτ hτ0 hτm ht).2
    rw [← hidx] at htI
    by_cases hss : (vervaatTime f : ℝ) + s < 1
    · have htt := hsides.mp hss
      have huu : (vervaatTime f : ℝ) + u < 1 := by linarith
      rw [coveringTime_value, ite_eq_left hss] at hsI
      rw [coveringTime_value, ite_eq_left htt] at htI
      rw [coveringTime_value, ite_eq_left huu]
      constructor
      · exact hsI.1.trans (by linarith)
      · exact (show (vervaatTime f : ℝ) + u ≤ (vervaatTime f : ℝ) + t by linarith).trans_lt htI.2
    · have htt : ¬(vervaatTime f : ℝ) + t < 1 := fun h => hss (hsides.mpr h)
      have huu : ¬(vervaatTime f : ℝ) + u < 1 := by
        intro h
        apply hss
        linarith
      rw [coveringTime_value, ite_eq_right hss] at hsI
      rw [coveringTime_value, ite_eq_right htt] at htI
      rw [coveringTime_value, ite_eq_right huu]
      constructor
      · exact hsI.1.trans (by linarith)
      · exact (show (vervaatTime f : ℝ) + u - 1 ≤ (vervaatTime f : ℝ) + t - 1 by
          linarith).trans_lt htI.2
  intro u hu v hv
  rw [vervaatD_coveringTime f h0 h1, vervaatD_coveringTime f h0 h1]
  have heq : (f (coveringTime f u) - ⨅ s, f s) - (f (coveringTime f v) - ⨅ s, f s) =
      f (coveringTime f u) - f (coveringTime f v) := by ring
  rw [heq]
  exact hosc _ (coveringIndex_spec f hτ hτ0 hτm hs).1 _ _ (hmem u hu) (hmem v hv)

private lemma dist_project_of_code_eq (f : D 1 ℝ) (hf : IsLoopExcursion (vervaatD f))
    (h0 : f 0 = 0) (h1 : f 1 = 0) {r : ℝ≥0} {m : ℕ} {τ : ℕ → ℝ}
    (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = 1)
    (hosc : ∀ i < m, ∀ s t : I, (s : ℝ) ∈ Ico (τ i) (τ (i + 1)) →
      (t : ℝ) ∈ Ico (τ i) (τ (i + 1)) → |f s - f t| ≤ 2 * r)
    {s t : I} (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1)
    (hcode : coveringCode f hτ hτ0 hτm s = coveringCode f hτ hτ0 hτm t) :
    dist (CodedMetricMeasure.project (looptreePseudometric 1 (vervaatD f)) s)
      (CodedMetricMeasure.project (looptreePseudometric 1 (vervaatD f)) t) ≤ 4 * r := by
  by_cases hst : s ≤ t
  · exact dist_project_le_of_osc hf hst
      (vervaatD_sub_le_of_code_eq f h0 h1 hτ hτ0 hτm hosc hst hs ht hcode)
  · rw [dist_comm]
    exact dist_project_le_of_osc hf (le_of_not_ge hst)
      (vervaatD_sub_le_of_code_eq f h0 h1 hτ hτ0 hτm hosc (le_of_not_ge hst)
        ht hs hcode.symm)

private noncomputable def coveringCenter (f : D 1 ℝ) {m : ℕ} {τ : ℕ → ℝ}
    (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = 1) (k : Fin (m + 1)) : I := by
  classical
  exact if h : ∃ t : I, (t : ℝ) < 1 ∧ coveringCode f hτ hτ0 hτm t = k then
    Classical.choose h
  else 0

private lemma coveringCenter_spec (f : D 1 ℝ) {m : ℕ} {τ : ℕ → ℝ}
    (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = 1) {k : Fin (m + 1)}
    (h : ∃ t : I, (t : ℝ) < 1 ∧ coveringCode f hτ hτ0 hτm t = k) :
    (coveringCenter f hτ hτ0 hτm k : ℝ) < 1 ∧
      coveringCode f hτ hτ0 hτm (coveringCenter f hτ hτ0 hτm k) = k := by
  simp only [coveringCenter, dite_eq_left h]
  exact Classical.choose_spec h

/-- If `[0, 1)` is a union of `m` successive half-open intervals on each of which `f` oscillates by
at most `2 r`, then `m + 2` balls of radius `4 r` cover the looptree coded by the Vervaat transform
of `f`. -/
theorem coveringNumber_looptree_vervaatD_le {f : D 1 ℝ} (hf : IsLoopExcursion (vervaatD f))
    (h0 : f 0 = 0) (h1 : f 1 = 0) {r : ℝ≥0} {m : ℕ} {τ : ℕ → ℝ} (hτ : Monotone τ)
    (hτ0 : τ 0 = 0) (hτm : τ m = 1)
    (hosc : ∀ i < m, ∀ s t : I, (s : ℝ) ∈ Ico (τ i) (τ (i + 1)) →
      (t : ℝ) ∈ Ico (τ i) (τ (i + 1)) → |f s - f t| ≤ 2 * r) :
    Metric.coveringNumber (4 * r) (univ : Set (Looptree (vervaatD f))) ≤ (m + 2 : ℕ) := by
  classical
  let d := looptreePseudometric 1 (vervaatD f)
  let C : Set (Looptree (vervaatD f)) := insert (CodedMetricMeasure.project d 1)
    (Set.range fun k : Fin (m + 1) =>
      CodedMetricMeasure.project d (coveringCenter f hτ hτ0 hτm k))
  have hcover : Metric.IsCover (4 * r) (univ : Set (Looptree (vervaatD f))) C := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x _
    obtain ⟨t, rfl⟩ := CodedMetricMeasure.project_surjective d x
    by_cases ht : (t : ℝ) < 1
    · let k := coveringCode f hτ hτ0 hτm t
      have hex : ∃ u : I, (u : ℝ) < 1 ∧ coveringCode f hτ hτ0 hτm u = k := ⟨t, ht, rfl⟩
      obtain ⟨hc, hcode⟩ := coveringCenter_spec f hτ hτ0 hτm hex
      have hdist : dist (CodedMetricMeasure.project d t)
          (CodedMetricMeasure.project d (coveringCenter f hτ hτ0 hτm k)) ≤ 4 * r := by
        rw [dist_comm]
        exact dist_project_of_code_eq f hf h0 h1 hτ hτ0 hτm hosc hc ht hcode
      apply Set.mem_iUnion.mpr
      refine ⟨CodedMetricMeasure.project d (coveringCenter f hτ hτ0 hτm k), ?_⟩
      apply Set.mem_iUnion.mpr
      refine ⟨?_, hdist⟩
      exact Set.mem_insert_of_mem _ ⟨k, rfl⟩
    · have ht1 : t = 1 := by
        apply Subtype.ext
        exact le_antisymm t.property.2 (not_lt.mp ht)
      subst t
      apply Set.mem_iUnion.mpr
      refine ⟨CodedMetricMeasure.project d 1, ?_⟩
      apply Set.mem_iUnion.mpr
      exact ⟨Set.mem_insert _ _, by simp⟩
  apply (hcover.coveringNumber_le_encard (Set.subset_univ C)).trans
  have hrange : (Set.range fun k : Fin (m + 1) =>
      CodedMetricMeasure.project d (coveringCenter f hτ hτ0 hτm k)).encard ≤ (m + 1 : ℕ) := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans_eq (by simp)
  dsimp only [C]
  calc
    (insert (CodedMetricMeasure.project d 1) (Set.range fun k : Fin (m + 1) =>
        CodedMetricMeasure.project d (coveringCenter f hτ hτ0 hτm k))).encard ≤
        (Set.range fun k : Fin (m + 1) =>
          CodedMetricMeasure.project d (coveringCenter f hτ hτ0 hτm k)).encard + 1 :=
      Set.encard_insert_le _ _
    _ ≤ (m + 1 : ℕ) + 1 := add_le_add_left hrange 1
    _ = (m + 2 : ℕ) := by exact_mod_cast (show m + 1 + 1 = m + 2 by omega)

end LevyMaps
