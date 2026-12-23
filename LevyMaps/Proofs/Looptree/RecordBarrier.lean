module

public import LevyMaps.Proofs.Looptree.Barrier
public import LevyMaps.Proofs.Levy.Record

/-! # The barrier estimate in terms of the path followed backwards -/

@[expose] public section

namespace LevyMaps

open MeasureTheory Set BGW.Skorokhod BGW.Looptrees
open scoped NNReal unitInterval

open Filter Topology
open scoped Classical

private noncomputable def reverseTime (u : I) (r : ℝ≥0) : I :=
  ⟨max 0 ((u : ℝ) - r), le_max_left _ _, max_le zero_le_one (by
    linarith [u.2.2, r.coe_nonneg])⟩

private lemma coe_reverseTime {u : I} {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) :
    (reverseTime u r : ℝ) = u - r := by
  apply max_eq_right
  have hr' : (r : ℝ) ≤ K := by exact_mod_cast hr
  linarith

private lemma reverseTime_le (u : I) (r : ℝ≥0) : reverseTime u r ≤ u := by
  change (reverseTime u r : ℝ) ≤ u
  exact (max_le u.2.1 (by simp only [sub_le_self_iff]; exact r.coe_nonneg))

private lemma reverseTime_mono_left {u : I} {K r s : ℝ≥0}
    (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) (hs : s ≤ K) (hsr : s ≤ r) :
    reverseTime u r ≤ reverseTime u s := by
  change (reverseTime u r : ℝ) ≤ reverseTime u s
  rw [coe_reverseTime hKu hr, coe_reverseTime hKu hs]
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  linarith

private lemma reverseTime_lt_of_lt {u : I} {K r s : ℝ≥0}
    (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) (hs : s ≤ K) (hsr : s < r) :
    reverseTime u r < reverseTime u s := by
  change (reverseTime u r : ℝ) < reverseTime u s
  rw [coe_reverseTime hKu hr, coe_reverseTime hKu hs]
  have hsr' : (s : ℝ) < r := by exact_mod_cast hsr
  linarith

private noncomputable def timeTo (u v : I) (hv : v ≤ u) : ℝ≥0 :=
  ⟨u - v, sub_nonneg.mpr hv⟩

private lemma coe_timeTo (u v : I) (hv : v ≤ u) : (timeTo u v hv : ℝ) = u - v := rfl

private lemma reverseTime_timeTo {u v : I} (hv : v ≤ u) :
    reverseTime u (timeTo u v hv) = v := by
  apply Subtype.ext
  change max 0 ((u : ℝ) - (timeTo u v hv : ℝ)) = v
  rw [coe_timeTo]
  simp [v.2.1]

private lemma timeTo_le {u q v : I} {r : ℝ≥0} (hv : v ≤ u) (hq : q ≤ v)
    (hqr : (q : ℝ) = u - r) : timeTo u v hv ≤ r := by
  change (timeTo u v hv : ℝ) ≤ r
  rw [coe_timeTo]
  have hq' : (q : ℝ) ≤ v := by exact_mod_cast hq
  linarith

private lemma timeTo_lt {u q v : I} {r : ℝ≥0} (hv : v ≤ u) (hq : q < v)
    (hqr : (q : ℝ) = u - r) : timeTo u v hv < r := by
  change (timeTo u v hv : ℝ) < r
  rw [coe_timeTo]
  have hq' : (q : ℝ) < v := by exact_mod_cast hq
  linarith

private lemma runSup_eq_spineLevel {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    runSup Y r = f u - spineLevel f (reverseTime u r) u := by
  let q := reverseTime u r
  have hqr : (q : ℝ) = u - r := coe_reverseTime hKu hr
  have hqu : q ≤ u := reverseTime_le u r
  have hbdd : BddAbove ((fun s => DLoc.eval s Y) '' Icc 0 r) := by
    refine ⟨f u, ?_⟩
    rintro z ⟨s, hs, rfl⟩
    have hsK := hs.2.trans hr
    change DLoc.eval s Y ≤ f u
    rw [hY s hsK (reverseTime u s) (coe_reverseTime hKu hsK)]
    exact sub_le_self _ (leftLim_nonneg_aux f hf _)
  have hne : ((fun s => DLoc.eval s Y) '' Icc 0 r).Nonempty :=
    ⟨DLoc.eval 0 Y, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro z ⟨s, hs, rfl⟩
    have hsK := hs.2.trans hr
    change DLoc.eval s Y ≤ _
    rw [hY s hsK (reverseTime u s) (coe_reverseTime hKu hsK)]
    by_cases hsr : s = r
    · subst s
      exact sub_le_sub_left (min_le_left _ _) _
    · have hslt : s < r := lt_of_le_of_ne hs.2 hsr
      have hqs : q < reverseTime u s := reverseTime_lt_of_lt hKu hr hsK hslt
      have hle : pathInf f q u ≤ Function.leftLim f (reverseTime u s) := by
        have h₁ : pathInf f q u ≤ pathInf f q (reverseTime u s) := by
          change excursionInf f q u ≤ excursionInf f q (reverseTime u s)
          exact excursionInf_antitone_right_aux f hf hqs.le
            (reverseTime_le u s)
        have h₂ : pathInf f q (reverseTime u s) ≤ Function.leftLim f (reverseTime u s) := by
          change excursionInf f q (reverseTime u s) ≤ Function.leftLim f (reverseTime u s)
          exact excursionInf_le_leftLim_aux f hf hqs
        exact h₁.trans h₂
      exact sub_le_sub_left ((min_le_right _ _).trans hle) _
  · have hupper : f u - runSup Y r ≤ pathInf f q u := by
      apply le_csInf
      · exact ⟨f q, q, ⟨le_rfl, hqu⟩, rfl⟩
      · rintro z ⟨v, hv, rfl⟩
        have hvu : v ≤ u := hv.2
        let s := timeTo u v hvu
        have hs : s ≤ r := timeTo_le hvu hv.1 hqr
        have hsv : reverseTime u s = v := reverseTime_timeTo hvu
        have hYv : DLoc.eval s Y = f u - Function.leftLim f v :=
          hY s (hs.trans hr) v (by rw [← hsv, coe_reverseTime hKu (hs.trans hr)])
        have hmem : DLoc.eval s Y ∈ (fun s => DLoc.eval s Y) '' Icc 0 r :=
          ⟨s, ⟨bot_le, hs⟩, rfl⟩
        have hle : DLoc.eval s Y ≤ runSup Y r := le_csSup hbdd hmem
        rw [hYv] at hle
        have hjump : Function.leftLim f v ≤ f v := hf.2.2.2 v
        linarith
    by_cases hmin : Function.leftLim f q ≤ pathInf f q u
    · have hmem : DLoc.eval r Y ∈ (fun s => DLoc.eval s Y) '' Icc 0 r :=
        ⟨r, ⟨bot_le, le_rfl⟩, rfl⟩
      have hle := le_csSup hbdd hmem
      rw [hY r hr q hqr] at hle
      rw [spineLevel, min_eq_left hmin]
      exact hle
    · have hmin' : pathInf f q u ≤ Function.leftLim f q := le_of_not_ge hmin
      rw [spineLevel, min_eq_right hmin']
      linarith

private lemma tendsto_leftLim_nhdsGT_recordBarrier {α : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {g : α → ℝ} {a : α}
    (h : Tendsto g (𝓝[>] a) (𝓝 (g a))) :
    Tendsto (Function.leftLim g) (𝓝[>] a) (𝓝 (g a)) := by
  apply (closed_nhds_basis (g a)).tendsto_right_iff.2
  rintro S ⟨hS, hclosed⟩
  rcases eq_or_neBot (𝓝[>] a) with hbot | hne
  · simp [hbot]
  obtain ⟨b, hb⟩ : (Set.Ioi a).Nonempty :=
    Filter.nonempty_of_mem (self_mem_nhdsWithin : Set.Ioi a ∈ 𝓝[>] a)
  obtain ⟨c, hac, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hb).mp (h.eventually hS)
  filter_upwards [Ioo_mem_nhdsGT hac] with x hx
  apply hclosed.mem_of_mapClusterPt (mapClusterPt_leftLim g x)
  filter_upwards [Ioo_mem_nhdsLE_of_mem hx] with y hy using hc hy

private lemma nhdsLT_neBot_nnreal {r : ℝ≥0} (hr : 0 < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨0, hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma tendsto_reverseTime {u : I} {K r : ℝ≥0}
    (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) :
    Tendsto (reverseTime u) (𝓝[<] r) (𝓝[>] reverseTime u r) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_subtype_rng.mpr
    exact (continuous_const.max
      (continuous_const.sub continuous_subtype_val)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hsr
    exact reverseTime_lt_of_lt hKu hr (hsr.le.trans hr) hsr

private lemma leftLim_eval_eq {f : D 1 ℝ} {u : I} {K r : ℝ≥0}
    (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) (hr0 : 0 < r) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    Function.leftLim (fun s => DLoc.eval s Y) r = f u - f (reverseTime u r) := by
  let _ := nhdsLT_neBot_nnreal hr0
  apply leftLim_eq_of_tendsto
  have hlim : Tendsto (fun s => f u - Function.leftLim f (reverseTime u s))
      (𝓝[<] r) (𝓝 (f u - f (reverseTime u r))) := by
    apply tendsto_const_nhds.sub
    exact (tendsto_leftLim_nhdsGT_recordBarrier
      ((isCadlag f).isRightContinuous (reverseTime u r)).tendsto).comp
        (tendsto_reverseTime hKu hr)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hsr
  have hsK := hsr.le.trans hr
  exact (hY s hsK (reverseTime u s) (coe_reverseTime hKu hsK)).symm

private lemma tendsto_runSup_left {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    Tendsto (runSup Y) (𝓝[<] r) (𝓝 (f u - pathInf f (reverseTime u r) u)) := by
  let q := reverseTime u r
  have hqu : q ≤ u := reverseTime_le u r
  rw [tendsto_order]
  constructor
  · intro b hb
    have hc : pathInf f q u < f u - b := by linarith
    obtain ⟨z, ⟨v, hv, rfl⟩, hvc⟩ := exists_lt_of_csInf_lt
      (excursionImage_nonempty_aux f hqu) hc
    by_cases hqv : q = v
    · subst v
      have hev : ∀ᶠ s in 𝓝[<] r, Function.leftLim f (reverseTime u s) < f u - b :=
        ((tendsto_leftLim_nhdsGT_recordBarrier
          ((isCadlag f).isRightContinuous q).tendsto).comp
            (tendsto_reverseTime hKu hr)).eventually (Iio_mem_nhds hvc)
      filter_upwards [hev, self_mem_nhdsWithin] with s hs hsr
      have hsK := hsr.le.trans hr
      rw [runSup_eq_spineLevel hf hKu hsK hY]
      have hle : spineLevel f (reverseTime u s) u ≤
          Function.leftLim f (reverseTime u s) := min_le_left _ _
      change b < f u - spineLevel f (reverseTime u s) u
      linarith
    · have hqv' : q < v := lt_of_le_of_ne hv.1 hqv
      have hev : ∀ᶠ s in 𝓝[<] r, reverseTime u s < v :=
        (tendsto_reverseTime hKu hr).mono_right nhdsWithin_le_nhds |>.eventually
          (Iio_mem_nhds hqv')
      filter_upwards [hev, self_mem_nhdsWithin] with s hs hsr
      have hsK := hsr.le.trans hr
      rw [runSup_eq_spineLevel hf hKu hsK hY]
      have hle : pathInf f (reverseTime u s) u ≤ f v := by
        change excursionInf f (reverseTime u s) u ≤ f v
        exact excursionInf_le_aux f hf ⟨hs.le, hv.2⟩
      have hle' := (min_le_right (Function.leftLim f (reverseTime u s))
        (pathInf f (reverseTime u s) u)).trans hle
      change spineLevel f (reverseTime u s) u ≤ f v at hle'
      change b < f u - spineLevel f (reverseTime u s) u
      linarith
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with s hsr
    have hsK := hsr.le.trans hr
    rw [runSup_eq_spineLevel hf hKu hsK hY]
    have hqs : q < reverseTime u s := reverseTime_lt_of_lt hKu hr hsK hsr
    have h₁ : pathInf f q u ≤ Function.leftLim f (reverseTime u s) := by
      change excursionInf f q u ≤ Function.leftLim f (reverseTime u s)
      exact (excursionInf_antitone_right_aux f hf hqs.le (reverseTime_le u s)).trans
        (excursionInf_le_leftLim_aux f hf hqs)
    have h₂ : pathInf f q u ≤ pathInf f (reverseTime u s) u := by
      change excursionInf f q u ≤ excursionInf f (reverseTime u s) u
      exact excursionInf_mono_left_aux f hf hqs.le (reverseTime_le u s)
    have hle : pathInf f q u ≤ spineLevel f (reverseTime u s) u := le_min h₁ h₂
    change f u - spineLevel f (reverseTime u s) u < b
    linarith

private lemma leftLim_runSup_eq {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) (hr0 : 0 < r) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    Function.leftLim (runSup Y) r = f u - pathInf f (reverseTime u r) u := by
  let _ := nhdsLT_neBot_nnreal hr0
  exact leftLim_eq_of_tendsto (tendsto_runSup_left hf hKu hr hY)

private lemma pathJump_eq_excursionJump {f : D 1 ℝ} {u : I} {K r : ℝ≥0}
    (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) (hr0 : 0 < r) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    pathJump Y r = excursionJump f (reverseTime u r) := by
  rw [pathJump, hY r hr (reverseTime u r) (coe_reverseTime hKu hr),
    leftLim_eval_eq hKu hr hr0 hY]
  simp only [excursionJump]
  ring

private lemma recordOvershoot_eq_totalCoord {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) (hr0 : 0 < r) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    recordOvershoot Y r = excursionTotalCoord f (reverseTime u r) u := by
  rw [recordOvershoot, hY r hr (reverseTime u r) (coe_reverseTime hKu hr),
    leftLim_runSup_eq hf hKu hr hr0 hY]
  have hqu : reverseTime u r ≤ u := reverseTime_le u r
  simp only [excursionTotalCoord, ite_eq_left hqu, excursionAncestorCoord]
  rw [show f u - Function.leftLim f (reverseTime u r) -
      (f u - pathInf f (reverseTime u r) u) =
      pathInf f (reverseTime u r) u - Function.leftLim f (reverseTime u r) by ring]
  simp only [pathInf, excursionInf]
  exact max_comm _ _

private lemma record_jump_term_eq {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) (hr0 : 0 < r) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    min (recordOvershoot Y r) (pathJump Y r - recordOvershoot Y r) =
      min (excursionTotalCoord f (reverseTime u r) u)
        (excursionJump f (reverseTime u r) - excursionTotalCoord f (reverseTime u r) u) := by
  rw [recordOvershoot_eq_totalCoord hf hKu hr hr0 hY,
    pathJump_eq_excursionJump hKu hr hr0 hY]

private lemma pathInf_le_leftLim_of_lt_record {f : D 1 ℝ} (hf : IsLoopExcursion f)
    {q₁ q₂ u : I} (hq₁q₂ : q₁ < q₂) (hq₂u : q₂ ≤ u) :
    pathInf f q₁ u ≤ Function.leftLim f q₂ := by
  change excursionInf f q₁ u ≤ Function.leftLim f q₂
  exact (excursionInf_antitone_right_aux f hf hq₁q₂.le hq₂u).trans
    (excursionInf_le_leftLim_aux f hf hq₁q₂)

private lemma spineLevel_mono_record {f : D 1 ℝ} (hf : IsLoopExcursion f) {q₁ q₂ u : I}
    (hq₁₂ : q₁ ≤ q₂) (hq₂u : q₂ ≤ u) :
    spineLevel f q₁ u ≤ spineLevel f q₂ u := by
  rcases eq_or_lt_of_le hq₁₂ with rfl | hlt
  · exact le_rfl
  · have h₁ : pathInf f q₁ u ≤ pathInf f q₂ u := by
      change excursionInf f q₁ u ≤ excursionInf f q₂ u
      exact excursionInf_mono_left_aux f hf hq₁₂ hq₂u
    have h₂ : pathInf f q₁ u ≤ Function.leftLim f q₂ :=
      pathInf_le_leftLim_of_lt_record hf hlt hq₂u
    exact le_min ((min_le_right (Function.leftLim f q₁) (pathInf f q₁ u)).trans h₂)
      ((min_le_right (Function.leftLim f q₁) (pathInf f q₁ u)).trans h₁)

private lemma measureReal_eq_of_countable_sdiff {A B E : Set ℝ} (hE : E.Countable)
    (hAB : A \ B ⊆ E) (hBA : B \ A ⊆ E) : volume.real A = volume.real B := by
  have hA : volume (A \ B) = 0 := measure_mono_null hAB (hE.measure_zero volume)
  have hB : volume (B \ A) = 0 := measure_mono_null hBA (hE.measure_zero volume)
  have h₁ : volume A = volume (A ∩ B) := by
    symm
    apply measure_eq_measure_of_null_sdiff inter_subset_left
    have heq : A \ (A ∩ B) = A \ B := by
      ext z
      change (z ∈ A ∧ ¬ (z ∈ A ∧ z ∈ B)) ↔ (z ∈ A ∧ ¬ z ∈ B)
      tauto
    rw [heq]
    exact hA
  have h₂ : volume B = volume (A ∩ B) := by
    symm
    apply measure_eq_measure_of_null_sdiff inter_subset_right
    have heq : B \ (A ∩ B) = B \ A := by
      ext z
      change (z ∈ B ∧ ¬ (z ∈ A ∧ z ∈ B)) ↔ (z ∈ B ∧ ¬ z ∈ A)
      tauto
    rw [heq]
    exact hB
  simp only [Measure.real, h₁, h₂]

private lemma measureReal_reflection (c : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    volume.real ((fun y => c - y) '' A) = volume.real A := by
  have himage : (fun y => c - y) '' A = (fun y => c - y) ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change c - (c - x) ∈ A
      simpa only [sub_sub_cancel] using hx
    · intro hy
      exact ⟨c - y, hy, by simp⟩
  rw [himage]
  exact ((volume : Measure ℝ).measurePreserving_sub_left c).measureReal_preimage
    hA.nullMeasurableSet

private lemma spineRange_measure_eq {f : D 1 ℝ} (hf : IsLoopExcursion f) {q u : I}
    (hqu : q ≤ u) :
    volume.real ((fun v => spineLevel f v u) '' Icc q u) =
      volume.real (infRange f u ∩ Ici (spineLevel f q u)) := by
  let A := (fun v => spineLevel f v u) '' Icc q u
  let B := infRange f u ∩ Ici (spineLevel f q u)
  let J := {v : I | Function.leftLim f v ≠ f v}
  let E := {spineLevel f q u} ∪
    ((fun v => Function.leftLim f v) '' J ∪ (fun v => pathInf f v u) '' J)
  have hJ : J.Countable := countable_setOf_jump_ne f
  have hE : E.Countable := (countable_singleton _).union ((hJ.image _).union (hJ.image _))
  apply measureReal_eq_of_countable_sdiff hE
  · rintro z ⟨⟨v, hv, rfl⟩, hzB⟩
    have hlevel : spineLevel f q u ≤ spineLevel f v u :=
      spineLevel_mono_record hf hv.1 hv.2
    have hnotinf : spineLevel f v u ∉ infRange f u := fun hmem => hzB ⟨hmem, hlevel⟩
    have hlt : Function.leftLim f v < pathInf f v u := by
      by_contra! hle
      apply hnotinf
      rw [spineLevel, min_eq_right hle]
      exact ⟨v, hv.2, rfl⟩
    have hjump : Function.leftLim f v ≠ f v := by
      have hpv : pathInf f v u ≤ f v := by
        change excursionInf f v u ≤ f v
        exact excursionInf_le_aux f hf ⟨le_rfl, hv.2⟩
      exact ne_of_lt (hlt.trans_le hpv)
    have hz : spineLevel f v u = Function.leftLim f v := min_eq_left hlt.le
    exact Or.inr (Or.inl ⟨v, hjump, hz.symm⟩)
  · rintro z ⟨⟨⟨v, hvu, rfl⟩, hzlevel⟩, hzA⟩
    by_cases hqv : q ≤ v
    · have hlt : Function.leftLim f v < pathInf f v u := by
        by_contra! hle
        apply hzA
        exact ⟨v, ⟨hqv, hvu⟩, by simp [spineLevel, min_eq_right hle]⟩
      have hjump : Function.leftLim f v ≠ f v := by
        have hpv : pathInf f v u ≤ f v := by
          change excursionInf f v u ≤ f v
          exact excursionInf_le_aux f hf ⟨le_rfl, hvu⟩
        exact ne_of_lt (hlt.trans_le hpv)
      exact Or.inr (Or.inr ⟨v, hjump, rfl⟩)
    · have hvq : v < q := lt_of_not_ge hqv
      have h₁ : pathInf f v u ≤ Function.leftLim f q :=
        pathInf_le_leftLim_of_lt_record hf hvq hqu
      have h₂ : pathInf f v u ≤ pathInf f q u := by
        change excursionInf f v u ≤ excursionInf f q u
        exact excursionInf_mono_left_aux f hf hvq.le hqu
      have hle : pathInf f v u ≤ spineLevel f q u := le_min h₁ h₂
      exact Or.inl (le_antisymm hle hzlevel)

private lemma spineRange_measurable {f : D 1 ℝ} (hf : IsLoopExcursion f) (q u : I) :
    MeasurableSet ((fun v => spineLevel f v u) '' Icc q u) := by
  apply MeasurableSet.image_of_monotoneOn measurableSet_Icc
  intro v _ w hw hvw
  exact spineLevel_mono_record hf hvw hw.2

private lemma reverseTime_lt_self {u : I} {K s : ℝ≥0}
    (hKu : (K : ℝ) ≤ u) (hs : s ≤ K) (hs0 : 0 < s) : reverseTime u s < u := by
  change (reverseTime u s : ℝ) < u
  rw [coe_reverseTime hKu hs]
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  linarith

private lemma runSup_range_eq {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    runSup Y '' Icc 0 r = (fun y => f u - y) ''
      ((fun v => spineLevel f v u) '' Icc (reverseTime u r) u) := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsK := hs.2.trans hr
    refine ⟨spineLevel f (reverseTime u s) u, ⟨reverseTime u s, ?_, rfl⟩, ?_⟩
    · exact ⟨reverseTime_mono_left hKu hr hsK hs.2, reverseTime_le u s⟩
    · exact (runSup_eq_spineLevel hf hKu hsK hY).symm
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    let s := timeTo u v hv.2
    have hs : s ≤ r := timeTo_le hv.2 hv.1 (coe_reverseTime hKu hr)
    have hsv : reverseTime u s = v := reverseTime_timeTo hv.2
    refine ⟨s, ⟨bot_le, hs⟩, ?_⟩
    rw [runSup_eq_spineLevel hf hKu (hs.trans hr) hY, hsv]

private lemma runSup_range_measure_eq {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    volume.real (runSup Y '' Icc 0 r) =
      volume.real (infRange f u ∩ Ici (spineLevel f (reverseTime u r) u)) := by
  rw [runSup_range_eq hf hKu hr hY,
    measureReal_reflection _ (spineRange_measurable hf (reverseTime u r) u),
    spineRange_measure_eq hf (reverseTime_le u r)]

private noncomputable def recordTimeEquiv (u : I) (K r : ℝ≥0)
    (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) :
    ↥(Ioc 0 r) ≃ ↥(Ico (reverseTime u r) u) where
  toFun s := ⟨reverseTime u s,
    reverseTime_mono_left hKu hr (s.2.2.trans hr) s.2.2,
    reverseTime_lt_self hKu (s.2.2.trans hr) s.2.1⟩
  invFun v := ⟨timeTo u v v.2.2.le,
    by
      constructor
      · change (0 : ℝ) < timeTo u v v.2.2.le
        rw [coe_timeTo]
        exact sub_pos.mpr v.2.2
      · exact timeTo_le v.2.2.le v.2.1
          (coe_reverseTime hKu hr)⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    change (timeTo u (reverseTime u (s : ℝ≥0)) (reverseTime_le u s) : ℝ) = (s : ℝ)
    rw [coe_timeTo, coe_reverseTime hKu (s.2.2.trans hr)]
    ring
  right_inv v := by
    apply Subtype.ext
    exact reverseTime_timeTo v.2.2.le

private lemma record_tsum_eq {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    (∑' s : ℝ≥0, if 0 < s ∧ s ≤ r then
      min (recordOvershoot Y s) (pathJump Y s - recordOvershoot Y s) else 0) =
      ∑' v : I, if reverseTime u r ≤ v ∧ v < u then
        min (excursionTotalCoord f v u) (excursionJump f v - excursionTotalCoord f v u) else 0 := by
  let g : ℝ≥0 → ℝ := fun s => min (recordOvershoot Y s)
    (pathJump Y s - recordOvershoot Y s)
  let h : I → ℝ := fun v => min (excursionTotalCoord f v u)
    (excursionJump f v - excursionTotalCoord f v u)
  let e := recordTimeEquiv u K r hKu hr
  calc
    (∑' s : ℝ≥0, if 0 < s ∧ s ≤ r then
        min (recordOvershoot Y s) (pathJump Y s - recordOvershoot Y s) else 0) =
        ∑' s : ↥(Ioc 0 r), g s := by
      rw [tsum_subtype]
      apply tsum_congr
      intro s
      by_cases hs : 0 < s ∧ s ≤ r <;> simp [g, Set.indicator, hs]
    _ = ∑' s : ↥(Ioc 0 r), h (e s) := by
      apply tsum_congr
      intro s
      change min (recordOvershoot Y s) (pathJump Y s - recordOvershoot Y s) =
        min (excursionTotalCoord f (reverseTime u s) u)
          (excursionJump f (reverseTime u s) - excursionTotalCoord f (reverseTime u s) u)
      exact record_jump_term_eq hf hKu (s.2.2.trans hr) s.2.1 hY
    _ = ∑' v : ↥(Ico (reverseTime u r) u), h v := by
      exact e.tsum_eq (fun v => h (v : I))
    _ = ∑' v : I, if reverseTime u r ≤ v ∧ v < u then
        min (excursionTotalCoord f v u) (excursionJump f v - excursionTotalCoord f v u) else 0 := by
      rw [tsum_subtype]
      apply tsum_congr
      intro v
      by_cases hv : reverseTime u r ≤ v ∧ v < u <;> simp [h, Set.indicator, hv]

private lemma recordWidth_eq_spineWidth {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    {K r : ℝ≥0} (hKu : (K : ℝ) ≤ u) (hr : r ≤ K) {Y : DLoc}
    (hY : ∀ s ≤ K, ∀ q : I, (q : ℝ) = u - s →
      DLoc.eval s Y = f u - Function.leftLim f q) :
    recordWidth Y r = spineWidth f (reverseTime u r) u := by
  unfold recordWidth spineWidth
  rw [runSup_range_measure_eq hf hKu hr hY, record_tsum_eq hf hKu hr hY]

/-- Let `Y_r = f(u) - f((u - r)-)` for `r ≤ K`. If the records of `Y` have width at least `ρ` once
its supremum exceeds `x`, and `f` goes below `f(u) - x - ρ` between `u` and `t`, then the looptree
distance from `u` to `t` is at least `ρ`. -/
theorem le_looptreeDist_of_recordWidth {f : D 1 ℝ} (hf : IsLoopExcursion f) {u t : I}
    (hcont : Function.leftLim f u = f u) (hut : u < t) {K : ℝ≥0} (hK : 0 < K) (hKu : (K : ℝ) ≤ u)
    {Y : DLoc} (hY : ∀ r ≤ K, ∀ q : I, (q : ℝ) = u - r →
      DLoc.eval r Y = f u - Function.leftLim f q)
    {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) (hdrop : x + ρ < f u - pathInf f u t)
    (hsup : x < runSup Y K) (hwidth : ∀ r ≤ K, x < runSup Y r → ρ ≤ recordWidth Y r) :
    ρ ≤ looptreeDist 1 f u t := by
  let q₀ := reverseTime u K
  apply le_looptreeDist_of_spineWidth hf hcont hut hx hρ hdrop (q₀ := q₀)
  · exact reverseTime_lt_self hKu le_rfl hK
  · rw [← runSup_eq_spineLevel hf hKu le_rfl hY]
    exact hsup
  · intro q hq₀ hqu hlevel
    let r := timeTo u q hqu
    have hrK : r ≤ K := timeTo_le hqu hq₀ (coe_reverseTime hKu le_rfl)
    have hqr : reverseTime u r = q := reverseTime_timeTo hqu
    have hs : x < runSup Y r := by
      rw [runSup_eq_spineLevel hf hKu hrK hY, hqr]
      exact hlevel
    have hw := hwidth r hrK hs
    rwa [recordWidth_eq_spineWidth hf hKu hrK hY, hqr] at hw

end LevyMaps
