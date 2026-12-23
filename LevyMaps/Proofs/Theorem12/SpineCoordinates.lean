module

public import LevyMaps.Proofs.Labels.SpineLabels
public import LevyMaps.Proofs.Theorem12.RegularExcursion
public import LevyMaps.Proofs.Theorem12.SeparatingPair
public import LevyMaps.Proofs.Looptree.PathVariance

/-!
# The spine below a time of a regular excursion
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory Filter Topology BGW.Skorokhod
open scoped unitInterval
open scoped ENNReal Classical

/-! ### Elementary properties of the path infimum -/

private lemma spine_pathImage_nonempty (f : D 1 ℝ) {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private lemma spine_pathImage_bddBelow (f : D 1 ℝ) (s t : I) :
    BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma spine_pathInf_le {f : D 1 ℝ} {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (spine_pathImage_bddBelow f s t) ⟨u, hu, rfl⟩

private lemma spine_le_pathInf {f : D 1 ℝ} {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf (spine_pathImage_nonempty f hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

private lemma spine_pathInf_self (f : D 1 ℝ) (t : I) : pathInf f t t = f t := by
  apply le_antisymm
  · exact spine_pathInf_le ⟨le_rfl, le_rfl⟩
  · exact spine_le_pathInf le_rfl fun u hu => by
      have : u = t := le_antisymm hu.2 hu.1
      rw [this]

private lemma spine_pathInf_mono_left {f : D 1 ℝ} {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    pathInf f r t ≤ pathInf f s t := by
  apply spine_le_pathInf hst
  intro u hu
  exact spine_pathInf_le ⟨hrs.trans hu.1, hu.2⟩

private lemma spine_pathInf_antitone_right {f : D 1 ℝ} {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    pathInf f r t ≤ pathInf f r s := by
  apply spine_le_pathInf hrs
  intro u hu
  exact spine_pathInf_le ⟨hu.1, hu.2.trans hst⟩

private lemma spine_pathInf_split {f : D 1 ℝ} {q s t : I} (hqs : q ≤ s) (hst : s ≤ t) :
    pathInf f q t = min (pathInf f q s) (pathInf f s t) := by
  apply le_antisymm
  · apply le_min
    · exact spine_le_pathInf hqs fun u hu => spine_pathInf_le ⟨hu.1, hu.2.trans hst⟩
    · exact spine_le_pathInf hst fun u hu => spine_pathInf_le ⟨hqs.trans hu.1, hu.2⟩
  · apply spine_le_pathInf (hqs.trans hst)
    intro u hu
    by_cases hus : u ≤ s
    · exact (min_le_left _ _).trans (spine_pathInf_le ⟨hu.1, hus⟩)
    · have hsu : s ≤ u := le_of_not_ge hus
      exact (min_le_right _ _).trans (spine_pathInf_le ⟨hsu, hu.2⟩)

private lemma spine_nhdsLT_neBot_of_pos_path {r : I} (hr : (0 : I) < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma spine_pathInf_le_leftLim {f : D 1 ℝ} {r s : I} (hrs : r < s) :
    pathInf f r s ≤ Function.leftLim f s := by
  have hs : (0 : I) < s := lt_of_le_of_lt bot_le hrs
  have hnebot : NeBot (𝓝[<] s) := spine_nhdsLT_neBot_of_pos_path hs
  let _ := hnebot
  apply ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim s)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrs)]
    with u hus hru
  exact spine_pathInf_le ⟨hru.le, hus.le⟩

private lemma spine_pathInfRange_subset_Icc (f : D 1 ℝ) (t : I) :
    (fun s : I => pathInf f s t) '' Iic t ⊆ Icc (pathInf f 0 1) (f t) := by
  rintro y ⟨q, hq, rfl⟩
  constructor
  · apply spine_le_pathInf hq
    intro u hu
    exact spine_pathInf_le ⟨le_trans (show (0 : ℝ) ≤ (q : ℝ) from q.2.1)
      (show (q : ℝ) ≤ (u : ℝ) from hu.1),
      le_trans (show (u : ℝ) ≤ (t : ℝ) from hu.2)
      (show (t : ℝ) ≤ 1 from t.2.2)⟩
  · exact spine_pathInf_le ⟨hq, le_rfl⟩

private lemma spine_pathInfRange_finite (f : D 1 ℝ) (t : I) :
    volume ((fun s : I => pathInf f s t) '' Iic t) ≠ ∞ := by
  apply measure_ne_top_of_subset (spine_pathInfRange_subset_Icc f t)
  simp [Real.volume_Icc]

/-! ### Residuals -/

private lemma spine_residual_nonneg {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [spine_pathInf_self]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma spine_residual_le_jump {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    residual f r t ≤ f r - Function.leftLim f r := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · have hle : pathInf f r t ≤ f r := spine_pathInf_le ⟨le_rfl, hprec.1.le⟩
      linarith
    · subst r
      rw [spine_pathInf_self]
  · exact sub_nonneg.mpr (hf r)

private lemma spine_residual_mem_Icc {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    residual f r t ∈ Icc 0 (f r - Function.leftLim f r) :=
  ⟨spine_residual_nonneg hf r t, spine_residual_le_jump hf r t⟩

private lemma spine_residual_eq_zero_of_lt {f : D 1 ℝ} {r t : I} (htr : t < r) :
    residual f r t = 0 := by
  unfold residual
  have hprec : ¬ Prec f r t := fun h => (not_lt_of_gt htr) h.1
  have hne : r ≠ t := htr.ne'
  rw [ite_eq_right (by simp [hprec, hne])]

private lemma spine_residual_eq_posPart {f : D 1 ℝ} (hf : NoNegJump f) {r t : I} (hrt : r ≤ t) :
    residual f r t = max (pathInf f r t - Function.leftLim f r) 0 := by
  unfold residual
  by_cases hprec : Prec f r t
  · rw [ite_eq_left (Or.inl hprec), max_eq_left (sub_nonneg.mpr hprec.2)]
  · by_cases hreq : r = t
    · subst r
      rw [ite_eq_left (Or.inr rfl), spine_pathInf_self, max_eq_left (sub_nonneg.mpr (hf t))]
    · have hlt : r < t := lt_of_le_of_ne hrt hreq
      rw [ite_eq_right (by simp [hprec, hreq])]
      have hnotle : ¬ Function.leftLim f r ≤ pathInf f r t := fun hle => hprec ⟨hlt, hle⟩
      have hlt' : pathInf f r t < Function.leftLim f r := lt_of_not_ge hnotle
      rw [max_eq_right (sub_nonpos.mpr hlt'.le)]

/-! ### The continuous part and its distance -/

private lemma spine_continuousPart_le_of_right {f : D 1 ℝ} {s v t : I}
    (hsv : s ≤ v) (hvt : v ≤ t)
    (hmin : ∀ x ∈ Icc s t, f t ≤ f x) :
    continuousPart f t ≤ continuousPart f v := by
  have hvt_inf : pathInf f v t = f t := by
    apply le_antisymm
    · exact spine_pathInf_le ⟨hvt, le_rfl⟩
    · exact spine_le_pathInf hvt fun x hx => hmin x ⟨hsv.trans hx.1, hx.2⟩
  have hsubset : (fun q : I => pathInf f q t) '' Iic t ⊆
      (fun q : I => pathInf f q v) '' Iic v ∪ {f t} := by
    rintro y ⟨q, hq, rfl⟩
    by_cases hqv : q ≤ v
    · have hsplit := spine_pathInf_split (f := f) hqv hvt
      rw [hvt_inf] at hsplit
      by_cases hle : pathInf f q v ≤ f t
      · left
        refine ⟨q, hqv, ?_⟩
        change pathInf f q v = pathInf f q t
        rw [hsplit, min_eq_left hle]
      · right
        have : pathInf f q t = f t := by
          rw [hsplit, min_eq_right (le_of_not_ge hle)]
        exact this
    · have hvq : v < q := lt_of_not_ge hqv
      right
      have hge : f t ≤ pathInf f q t := by
        rw [← hvt_inf]
        exact spine_pathInf_mono_left hvq.le hq
      exact le_antisymm (spine_pathInf_le ⟨hq, le_rfl⟩) hge
  have hfin : volume ((fun q : I => pathInf f q v) '' Iic v ∪ {f t}) ≠ ∞ := by
    apply measure_ne_top_of_subset ?_ (by simp [Real.volume_Icc] : volume (Icc (pathInf f 0 1) (f v)) ≠ ∞)
    intro y hy
    rcases hy with hy | hy
    · exact spine_pathInfRange_subset_Icc f v hy
    · rw [Set.mem_singleton_iff] at hy
      subst y
      constructor
      · exact spine_pathInf_le (s := (0 : I)) (t := 1) (u := t) ⟨bot_le, le_top⟩
      · exact hmin v ⟨hsv, hvt⟩
  unfold continuousPart
  calc
    volume.real ((fun q : I => pathInf f q t) '' Iic t)
        ≤ volume.real ((fun q : I => pathInf f q v) '' Iic v ∪ {f t}) :=
          measureReal_mono hsubset hfin
    _ ≤ volume.real ((fun q : I => pathInf f q v) '' Iic v) +
          volume.real ({f t} : Set ℝ) := measureReal_union_le _ _
    _ = volume.real ((fun q : I => pathInf f q v) '' Iic v) := by
          have hsing : volume.real ({f t} : Set ℝ) = 0 := by simp [Measure.real]
          rw [hsing, add_zero]

private lemma spine_continuousPart_le_of_left {f : D 1 ℝ} {s v t : I}
    (hsv : s ≤ v) (hvt : v ≤ t)
    (hmin : ∀ x ∈ Icc s t, f s ≤ f x) :
    continuousPart f s ≤ continuousPart f v := by
  have hsv_inf : pathInf f s v = f s := by
    apply le_antisymm
    · exact spine_pathInf_le ⟨le_rfl, hsv⟩
    · exact spine_le_pathInf hsv fun x hx => hmin x ⟨hx.1, hx.2.trans hvt⟩
  have hsubset : (fun q : I => pathInf f q s) '' Iic s ⊆
      (fun q : I => pathInf f q v) '' Iic v := by
    rintro y ⟨q, hq, rfl⟩
    refine ⟨q, hq.trans hsv, ?_⟩
    have hsplit := spine_pathInf_split (f := f) hq hsv
    rw [hsv_inf] at hsplit
    have hle : pathInf f q s ≤ f s := spine_pathInf_le ⟨hq, le_rfl⟩
    change pathInf f q v = pathInf f q s
    rw [hsplit, min_eq_left hle]
  unfold continuousPart
  exact measureReal_mono hsubset (spine_pathInfRange_finite f v)

private lemma spine_continuousPartDist_eq_of_right {f : D 1 ℝ} {s t : I} (hst : s ≤ t)
    (hmin : ∀ x ∈ Icc s t, f t ≤ f x) :
    continuousPartDist f s t = continuousPart f s - continuousPart f t := by
  have hle : ∀ v ∈ Icc s t, continuousPart f t ≤ continuousPart f v :=
    fun v hv => spine_continuousPart_le_of_right hv.1 hv.2 hmin
  have hne : (continuousPart f '' Icc s t).Nonempty :=
    ⟨continuousPart f t, t, ⟨hst, le_rfl⟩, rfl⟩
  have hbdd : BddBelow (continuousPart f '' Icc s t) := ⟨0, by
    rintro y ⟨v, _, rfl⟩
    exact measureReal_nonneg⟩
  have hinf : sInf (continuousPart f '' Icc s t) = continuousPart f t := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨t, ⟨hst, le_rfl⟩, rfl⟩
    · apply le_csInf hne
      rintro y ⟨v, hv, rfl⟩
      exact hle v hv
  unfold continuousPartDist
  rw [uIcc_of_le hst, hinf]
  ring

private lemma spine_continuousPartDist_eq_of_left {f : D 1 ℝ} {s t : I} (hst : s ≤ t)
    (hmin : ∀ x ∈ Icc s t, f s ≤ f x) :
    continuousPartDist f s t = continuousPart f t - continuousPart f s := by
  have hle : ∀ v ∈ Icc s t, continuousPart f s ≤ continuousPart f v :=
    fun v hv => spine_continuousPart_le_of_left hv.1 hv.2 hmin
  have hne : (continuousPart f '' Icc s t).Nonempty :=
    ⟨continuousPart f s, s, ⟨le_rfl, hst⟩, rfl⟩
  have hbdd : BddBelow (continuousPart f '' Icc s t) := ⟨0, by
    rintro y ⟨v, _, rfl⟩
    exact measureReal_nonneg⟩
  have hinf : sInf (continuousPart f '' Icc s t) = continuousPart f s := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨s, ⟨le_rfl, hst⟩, rfl⟩
    · apply le_csInf hne
      rintro y ⟨v, hv, rfl⟩
      exact hle v hv
  unfold continuousPartDist
  rw [uIcc_of_le hst, hinf]
  ring

private lemma spine_continuousPartDist_eq_of_subinterval {f : D 1 ℝ} {s t r : I}
    (hst : s ≤ t) (htr : t ≤ r)
    (hmin : ∀ x ∈ Icc s r, f r ≤ f x) (hCs : continuousPart f s = continuousPart f r) :
    continuousPartDist f s t = continuousPart f t - continuousPart f s := by
  have hle : ∀ v ∈ Icc s t, continuousPart f s ≤ continuousPart f v := by
    intro v hv
    rw [hCs]
    exact spine_continuousPart_le_of_right hv.1 (hv.2.trans htr) hmin
  have hne : (continuousPart f '' Icc s t).Nonempty :=
    ⟨continuousPart f s, s, ⟨le_rfl, hst⟩, rfl⟩
  have hbdd : BddBelow (continuousPart f '' Icc s t) := ⟨0, by
    rintro y ⟨v, _, rfl⟩
    exact measureReal_nonneg⟩
  have hinf : sInf (continuousPart f '' Icc s t) = continuousPart f s := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨s, ⟨le_rfl, hst⟩, rfl⟩
    · apply le_csInf hne
      rintro y ⟨v, hv, rfl⟩
      exact hle v hv
  unfold continuousPartDist
  rw [uIcc_of_le hst, hinf]
  ring

/-! ### Loop coordinates attached to a jump -/

private noncomputable def loopW (f : D 1 ℝ) (u j : I) : ℝ :=
  pathInf f j u - Function.leftLim f j

private noncomputable def loopC (f : D 1 ℝ) (u j : I) : ℝ :=
  f u - pathInf f j u

private noncomputable def loopZ (f : D 1 ℝ) (u j : I) : ℝ :=
  f j - pathInf f j u

private def spineActive (f : D 1 ℝ) (u j : I) : Prop :=
  j < u ∧ Function.leftLim f j < f j ∧ 0 < loopW f u j


/-! ### Regular excursions and first passages -/

private lemma RegularExcursion.f_nonneg {f : D 1 ℝ} (hf : RegularExcursion f) (t : I) : 0 ≤ f t := by
  by_cases ht0 : t = 0
  · rw [ht0, hf.zero]
  · by_cases ht1 : t = 1
    · rw [ht1, hf.one]
    · have htpos : (0 : I) < t := unitInterval.pos_iff_ne_zero.mpr ht0
      have htlt : t < (1 : I) := unitInterval.lt_one_iff_ne_one.mpr ht1
      have hpos : 0 < Function.leftLim f t := hf.pos t htpos htlt
      have hle := hf.leftLim_le t
      linarith

private lemma RegularExcursion.pathInf_zero {f : D 1 ℝ} (hf : RegularExcursion f) (t : I) :
    pathInf f 0 t = 0 := by
  apply le_antisymm
  · have hle : pathInf f 0 t ≤ f 0 := spine_pathInf_le ⟨le_rfl, bot_le⟩
    simpa [hf.zero] using hle
  · exact spine_le_pathInf bot_le fun v _ => hf.f_nonneg v

private lemma RegularExcursion.continuousPart_eq_sub_tsum {f : D 1 ℝ} (hf : RegularExcursion f) (t : I) :
    continuousPart f t = f t - ∑' r : I, residual f r t := by
  have hno : NoNegJump f := hf.leftLim_le
  have h := NoNegJump.continuousPart_add_tsum_residual (f := f) hno t
  rw [hf.pathInf_zero t, sub_zero] at h
  linarith

private noncomputable def firstPassage (f : D 1 ℝ) (start : I) (y : ℝ) : I :=
  sInf {t : I | start ≤ t ∧ f t ≤ y}

private lemma firstPassage_bddBelow (f : D 1 ℝ) (start : I) (y : ℝ) :
    BddBelow {t : I | start ≤ t ∧ f t ≤ y} :=
  ⟨start, fun _ ht => ht.1⟩

private lemma firstPassage_le_of_mem {f : D 1 ℝ} {start t : I} {y : ℝ}
    (hstart : start ≤ t) (hft : f t ≤ y) : firstPassage f start y ≤ t :=
  csInf_le (firstPassage_bddBelow f start y) ⟨hstart, hft⟩

private lemma firstPassage_strict_before {f : D 1 ℝ} {start s : I} {y : ℝ}
    (hsstart : start ≤ s) (hs : s < firstPassage f start y) : y < f s := by
  by_contra hle
  have hmem : s ∈ {t : I | start ≤ t ∧ f t ≤ y} := ⟨hsstart, le_of_not_gt hle⟩
  have hleinf : firstPassage f start y ≤ s :=
    csInf_le (firstPassage_bddBelow f start y) hmem
  exact not_lt_of_ge hleinf hs

private lemma firstPassage_spec {f : D 1 ℝ} {start : I} {y : ℝ}
    (hne : ({t : I | start ≤ t ∧ f t ≤ y}).Nonempty) :
    start ≤ firstPassage f start y ∧ f (firstPassage f start y) ≤ y := by
  let S := {t : I | start ≤ t ∧ f t ≤ y}
  let t0 := sInf S
  have hbdd : BddBelow S := firstPassage_bddBelow f start y
  have hstart_le : start ≤ t0 := le_csInf hne (fun t ht => ht.1)
  refine ⟨hstart_le, ?_⟩
  by_cases ht1 : t0 = (1 : I)
  · have hmem : (1 : I) ∈ S := by
      by_contra hnot
      obtain ⟨s, hs⟩ := hne
      have hs1 : (1 : I) ≤ s := by
        rw [← ht1]
        exact csInf_le hbdd hs
      have hseq : s = 1 := le_antisymm s.2.2 hs1
      exact hnot (hseq ▸ hs)
    change f t0 ≤ y
    rw [ht1]
    exact hmem.2
  · obtain ⟨u, _hu_anti, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hne hbdd
    have hft_le : f t0 ≤ y := by
      by_cases hsome : ∃ n, u n = t0
      · obtain ⟨n, hn⟩ := hsome
        rw [← hn]
        exact (hu_mem n).2
      · have hgt : ∀ n, t0 < u n := by
          intro n
          exact lt_of_le_of_ne (csInf_le hbdd (hu_mem n))
            (fun h => hsome ⟨n, h.symm⟩)
        have hwithin : Tendsto u atTop (𝓝[>] t0) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨hu_tend, Eventually.of_forall hgt⟩
        have hcont : ContinuousWithinAt f (Ioi t0) t0 := (isCadlag f).isRightContinuous t0
        have hftend : Tendsto (fun n => f (u n)) atTop (𝓝 (f t0)) :=
          hcont.tendsto.comp hwithin
        exact le_of_tendsto hftend (Eventually.of_forall fun n => (hu_mem n).2)
    change f t0 ≤ y at hft_le
    exact hft_le

private lemma firstPassage_value_of_regular {f : D 1 ℝ} (hf : RegularExcursion f)
    {start : I} {y : ℝ} (hne : ({t : I | start ≤ t ∧ f t ≤ y}).Nonempty)
    (hstrict : start < firstPassage f start y) :
    f (firstPassage f start y) = y := by
  let t := firstPassage f start y
  have hspec := firstPassage_spec (f := f) (start := start) (y := y) hne
  have hle : f t ≤ y := hspec.2
  apply le_antisymm hle
  by_contra hle_y
  have hfty : f t < y := lt_of_not_ge hle_y
  by_cases hjump : Function.leftLim f t < f t
  · have hleft_lt : Function.leftLim f t < y := lt_trans hjump hfty
    obtain ⟨q, hstartq, hqt, hfq⟩ := hf.exists_lt_before t hjump start hstrict
    have hq : q ∈ {t : I | start ≤ t ∧ f t ≤ y} :=
      ⟨hstartq.le, le_of_lt (lt_trans hfq hleft_lt)⟩
    have hleinf : t ≤ q := csInf_le (firstPassage_bddBelow f start y) hq
    exact not_lt_of_ge hleinf hqt
  · have hcont : Function.leftLim f t = f t := le_antisymm (hf.leftLim_le t) (le_of_not_gt hjump)
    have htpos : (0 : I) < t := lt_of_le_of_lt bot_le hstrict
    have hnebot : NeBot (𝓝[<] t) := spine_nhdsLT_neBot_of_pos_path htpos
    let _ := hnebot
    have hev : ∀ᶠ s in 𝓝[<] t, f s < y :=
      ((isCadlag f).tendsto_nhdsLT_leftLim t).eventually
        (Iio_mem_nhds (by simpa [hcont] using hfty))
    have hev2 : ∀ᶠ s in 𝓝[<] t, start < s :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hstrict)
    obtain ⟨q, hfq, hstartq, hqt⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
    have hq : q ∈ {t : I | start ≤ t ∧ f t ≤ y} := ⟨hstartq.le, le_of_lt hfq⟩
    have hleinf : t ≤ q := csInf_le (firstPassage_bddBelow f start y) hq
    exact not_lt_of_ge hleinf hqt

private lemma pathInf_attained {f : D 1 ℝ} (hf : RegularExcursion f) {s t : I} (hst : s ≤ t) :
    ∃ v ∈ Icc s t, f v = pathInf f s t := by
  let m := pathInf f s t
  let S := f '' Icc s t
  have hne : S.Nonempty := spine_pathImage_nonempty f hst
  have hbdd : BddBelow S := spine_pathImage_bddBelow f s t
  have hseq : ∀ n : ℕ, ∃ v ∈ Icc s t, f v < m + 1 / (n + 1 : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hlt : sInf S < m + 1 / (n + 1 : ℝ) := by
      have h1 : sInf S < sInf S + 1 / (n + 1 : ℝ) := lt_add_of_pos_right _ hpos
      have hm : m = sInf S := rfl
      rw [hm]
      exact h1
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (s := S) hne hlt
    exact ⟨v, hv, hy⟩
  choose v hvmem hvlt using hseq
  obtain ⟨v0, hv0mem, φ, hφmono, hφtend⟩ :=
    (isCompact_Icc : IsCompact (Icc s t)).tendsto_subseq (fun n => hvmem n)
  have hφatTop : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  have hv_tend : Tendsto (fun n => f (v (φ n))) atTop (𝓝 m) := by
    have hup : Tendsto (fun n => m + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 m) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := h0.comp hφatTop
      simpa using (tendsto_const_nhds (x := m)).add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := m)) hup
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    · exact csInf_le hbdd ⟨v (φ n), hvmem (φ n), rfl⟩
    · have h := (hvlt (φ n)).le
      simpa [Nat.cast_add, Nat.cast_one] using h
  have hv0_tend : Tendsto (fun n => v (φ n)) atTop (𝓝 v0) := hφtend
  obtain ⟨g, hgcases⟩ := Nat.exists_subseq_of_forall_mem_union (fun n => v (φ n))
    (fun n => by
      rcases lt_or_ge (v (φ n)) v0 with h | h
      · exact Or.inl (Set.mem_Iio.mpr h)
      · exact Or.inr (Set.mem_Ici.mpr h))
  have hgatTop : Tendsto g atTop atTop := g.strictMono.tendsto_atTop
  have hw_tend : Tendsto (fun n => v (φ (g n))) atTop (𝓝 v0) := hv0_tend.comp hgatTop
  have hfw_tend : Tendsto (fun n => f (v (φ (g n)))) atTop (𝓝 m) := hv_tend.comp hgatTop
  have hfv0 : f v0 = m := by
    rcases hgcases with hbelow | habove
    · have hbelow' : ∀ n, v (φ (g n)) < v0 := fun n => Set.mem_Iio.mp (hbelow n)
      have hsv0 : s < v0 := lt_of_le_of_lt (hvmem (φ (g 0))).1 (hbelow' 0)
      have hwithin : Tendsto (fun n => v (φ (g n))) atTop (𝓝[<] v0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hw_tend, Eventually.of_forall hbelow'⟩
      have hl : Tendsto (fun n => f (v (φ (g n)))) atTop (𝓝 (Function.leftLim f v0)) :=
        ((isCadlag f).tendsto_nhdsLT_leftLim v0).comp hwithin
      have hleft_eq : Function.leftLim f v0 = m := tendsto_nhds_unique hl hfw_tend
      have hle : Function.leftLim f v0 ≤ f v0 := hf.leftLim_le v0
      have heq : Function.leftLim f v0 = f v0 := by
        by_contra hne'
        have hlt : Function.leftLim f v0 < f v0 := lt_of_le_of_ne hle hne'
        obtain ⟨q, hsq, hqv0, hfq⟩ := hf.exists_lt_before v0 hlt s hsv0
        have hle_m : m ≤ f q := by
          have hmem : q ∈ Icc s t := ⟨hsq.le, hqv0.le.trans hv0mem.2⟩
          exact spine_pathInf_le hmem
        linarith
      linarith
    · have habove' : ∀ n, v0 ≤ v (φ (g n)) := fun n => Set.mem_Ici.mp (habove n)
      have hwithin : Tendsto (fun n => v (φ (g n))) atTop (𝓝[Ici v0] v0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hw_tend, Eventually.of_forall habove'⟩
      have hc : ContinuousWithinAt f (Ici v0) v0 :=
        continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag f).isRightContinuous v0)
      have hr : Tendsto (fun n => f (v (φ (g n)))) atTop (𝓝 (f v0)) := hc.tendsto.comp hwithin
      exact tendsto_nhds_unique hr hfw_tend
  exact ⟨v0, hv0mem, hfv0⟩

/-! ### Horizon, index and loops -/

private lemma loopC_nonneg {f : D 1 ℝ} {u j : I} (hju : j ≤ u) : 0 ≤ loopC f u j :=
  sub_nonneg.mpr (spine_pathInf_le (f := f) (s := j) (t := u) (u := u) ⟨hju, le_rfl⟩)

private lemma loopC_add_loopW (f : D 1 ℝ) (u j : I) :
    loopC f u j + loopW f u j = f u - Function.leftLim f j := by
  unfold loopC loopW
  ring

private lemma loopC_pos_of_left {f : D 1 ℝ} {u j : I}
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u) (hju : j < u) :
    0 < loopC f u j := by
  have hle : 0 ≤ loopC f u j := loopC_nonneg hju.le
  refine lt_of_le_of_ne hle ?_
  intro hc0
  have hinf_eq : pathInf f j u = f u := by
    unfold loopC at hc0
    linarith
  obtain ⟨t, hjt, htu, hft⟩ := hleft j hju
  have hle_inf : pathInf f j u ≤ f t := spine_pathInf_le ⟨hjt.le, htu.le⟩
  linarith

private noncomputable def spineMid (f : D 1 ℝ) (u : I) : ℝ := f u / 2

private noncomputable def spineHorizon (f : D 1 ℝ) (u : I) : ℝ :=
  if h : ∃ j : I, spineActive f u j ∧
      spineMid f u ∈ Ioo (loopC f u j) (loopC f u j + loopW f u j) then
    loopC f u (Classical.choose h)
  else spineMid f u

private lemma RegularExcursion.f_u_pos {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u) : 0 < f u := by
  rw [← hu]
  exact hf.pos u h0 h1

private lemma spineHorizon_spec {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u) :
    0 < spineHorizon f u ∧ spineHorizon f u < f u ∧
      (∀ j, spineActive f u j →
        spineHorizon f u ∉ Ioo (loopC f u j) (loopC f u j + loopW f u j)) := by
  have hfu : 0 < f u := hf.f_u_pos h0 h1 hu
  by_cases hcase : ∃ j : I, spineActive f u j ∧
      spineMid f u ∈ Ioo (loopC f u j) (loopC f u j + loopW f u j)
  · let j := Classical.choose hcase
    have hj : spineActive f u j ∧
        spineMid f u ∈ Ioo (loopC f u j) (loopC f u j + loopW f u j) :=
      Classical.choose_spec hcase
    have hH : spineHorizon f u = loopC f u j := by
      rw [spineHorizon, dite_eq_left hcase]
    have hjlt : j < u := hj.1.1
    have hjwpos : 0 < loopW f u j := hj.1.2.2
    have hcpos : 0 < loopC f u j := loopC_pos_of_left hleft hjlt
    have hclt : loopC f u j < spineMid f u := hj.2.1
    have hmidlt : spineMid f u < f u := by unfold spineMid; linarith
    refine ⟨by rw [hH]; exact hcpos, by rw [hH]; exact lt_trans hclt hmidlt, ?_⟩
    intro k hk
    rw [hH]
    have hklt : k < u := hk.1
    rcases lt_trichotomy k j with hkj | hkj | hjk
    · have hle1 : pathInf f k u ≤ pathInf f k j :=
        spine_pathInf_antitone_right hkj.le hjlt.le
      have hle2 : pathInf f k j ≤ Function.leftLim f j := spine_pathInf_le_leftLim hkj
      have hle : pathInf f k u ≤ Function.leftLim f j := le_trans hle1 hle2
      have hlt : loopC f u j < loopC f u k := by
        have hsum : loopC f u j + loopW f u j = f u - Function.leftLim f j :=
          loopC_add_loopW f u j
        have hstep : loopC f u j + loopW f u j ≤ loopC f u k := by
          rw [hsum]
          unfold loopC
          linarith
        linarith
      intro hy
      exact not_lt_of_ge hlt.le hy.1
    · subst k
      simp [Set.mem_Ioo, hjwpos]
    · have hle1 : pathInf f j u ≤ pathInf f j k :=
        spine_pathInf_antitone_right hjk.le hklt.le
      have hle2 : pathInf f j k ≤ Function.leftLim f k := spine_pathInf_le_leftLim hjk
      have hle : pathInf f j u ≤ Function.leftLim f k := le_trans hle1 hle2
      have hsum : loopC f u k + loopW f u k = f u - Function.leftLim f k :=
        loopC_add_loopW f u k
      have hleC : loopC f u k + loopW f u k ≤ loopC f u j := by
        rw [hsum]
        unfold loopC
        linarith
      intro hy
      have hyk : loopC f u j < loopC f u k + loopW f u k := hy.2
      linarith
  · have hH : spineHorizon f u = spineMid f u := by
      rw [spineHorizon, dite_eq_right hcase]
    have hmidpos : 0 < spineMid f u := by unfold spineMid; linarith
    have hmidlt : spineMid f u < f u := by unfold spineMid; linarith
    refine ⟨by rw [hH]; exact hmidpos, by rw [hH]; exact hmidlt, ?_⟩
    intro j hj
    rw [hH]
    intro hm
    exact hcase ⟨j, hj, hm⟩

private def SpineIndexSet (f : D 1 ℝ) (u : I) : Set I :=
  {j | spineActive f u j ∧ loopC f u j + loopW f u j ≤ spineHorizon f u}

private abbrev SpineIndex (f : D 1 ℝ) (u : I) : Type :=
  {j : I // j ∈ SpineIndexSet f u}

private lemma countable_spineIndex (f : D 1 ℝ) (u : I) : Countable (SpineIndex f u) := by
  let Jumps := {t : I // Function.leftLim f t ≠ f t}
  have hJ : Countable Jumps := (countable_setOf_jump_ne f).to_subtype
  have hinj : Function.Injective (fun i : SpineIndex f u =>
      (⟨i.val, ne_of_lt i.2.1.2.1⟩ : Jumps)) := by
    intro a b hab
    have hval : a.val = b.val := congrArg (fun x : Jumps => x.val) hab
    exact Subtype.ext hval
  exact hinj.countable

private noncomputable def spineLoopsOf {f : D 1 ℝ} (u : I) (hf : RegularExcursion f) :
    SpineLoops (SpineIndex f u) where
  c i := loopC f u i.val
  w i := loopW f u i.val
  z i := loopZ f u i.val
  c_nonneg i := loopC_nonneg (le_of_lt i.2.1.1)
  w_pos i := i.2.1.2.2
  z_pos i := by
    let j := i.val
    have hj : j < u := i.2.1.1
    have hlt : Function.leftLim f j < f j := i.2.1.2.1
    obtain ⟨q, hjq, hqu, hfq⟩ := hf.exists_lt_after j hlt u hj
    have hle : pathInf f j u ≤ f q := spine_pathInf_le ⟨hjq.le, hqu.le⟩
    have hpos : 0 < f j - pathInf f j u := by linarith
    simpa [loopZ] using hpos
  disjoint := by
    intro i k hne
    have hjk_ne : i.val ≠ k.val := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hjk_ne with hik | hki
    · have hle1 : pathInf f i.val u ≤ pathInf f i.val k.val :=
        spine_pathInf_antitone_right hik.le (le_of_lt k.2.1.1)
      have hle2 : pathInf f i.val k.val ≤ Function.leftLim f k.val :=
        spine_pathInf_le_leftLim hik
      have hle : pathInf f i.val u ≤ Function.leftLim f k.val := le_trans hle1 hle2
      have hsum : loopC f u k.val + loopW f u k.val = f u - Function.leftLim f k.val :=
        loopC_add_loopW f u k.val
      have hleC : loopC f u k.val + loopW f u k.val ≤ loopC f u i.val := by
        rw [hsum]
        unfold loopC
        linarith
      apply Set.disjoint_left.mpr
      intro y hyi hyk
      have hyi_gt : loopC f u i.val < y := hyi.1
      have hyk_lt : y < loopC f u k.val + loopW f u k.val := hyk.2
      linarith
    · have hle1 : pathInf f k.val u ≤ pathInf f k.val i.val :=
        spine_pathInf_antitone_right hki.le (le_of_lt i.2.1.1)
      have hle2 : pathInf f k.val i.val ≤ Function.leftLim f i.val :=
        spine_pathInf_le_leftLim hki
      have hle : pathInf f k.val u ≤ Function.leftLim f i.val := le_trans hle1 hle2
      have hsum : loopC f u i.val + loopW f u i.val = f u - Function.leftLim f i.val :=
        loopC_add_loopW f u i.val
      have hleC : loopC f u i.val + loopW f u i.val ≤ loopC f u k.val := by
        rw [hsum]
        unfold loopC
        linarith
      apply Set.disjoint_left.mpr
      intro y hyi hyk
      have hyk_gt : loopC f u k.val < y := hyk.1
      have hyi_lt : y < loopC f u i.val + loopW f u i.val := hyi.2
      linarith


/-! ### Volumes of truncated gaps and the spine time -/

private lemma spine_volume_Icc_inter_Ioo {h c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) :
    volume.real (Icc (0 : ℝ) h ∩ Ioo c (c + w)) = max 0 (min h (c + w) - c) := by
  by_cases hle0 : h ≤ 0
  · have hsub : Icc (0 : ℝ) h ∩ Ioo c (c + w) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx1, hx2⟩
      have hx0 : 0 ≤ x := hx1.1
      have hxh : x ≤ h := hx1.2
      have hcx : c < x := hx2.1
      linarith
    rw [hsub]
    have hmax : max 0 (min h (c + w) - c) = 0 := by
      have hmin : min h (c + w) ≤ h := min_le_left _ _
      exact max_eq_left (by linarith)
    rw [hmax, Measure.real]
    simp
  · have hpos : 0 < h := lt_of_not_ge hle0
    by_cases hc_h : h ≤ c
    · have hsub : Icc (0 : ℝ) h ∩ Ioo c (c + w) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx1, hx2⟩
        have hxh : x ≤ h := hx1.2
        have hcx : c < x := hx2.1
        linarith
      rw [hsub]
      have hmax : max 0 (min h (c + w) - c) = 0 := by
        have hmin : min h (c + w) ≤ h := min_le_left _ _
        exact max_eq_left (by linarith)
      rw [hmax, Measure.real]
      simp
    · have hc_lt_h : c < h := lt_of_not_ge hc_h
      by_cases hcw : h ≤ c + w
      · rcases hcw.eq_or_lt with heq_h | hlt_h
        · have heq : Icc (0 : ℝ) h ∩ Ioo c (c + w) = Ioo c h := by
            rw [heq_h]
            ext x
            constructor
            · rintro ⟨hx1, hx2⟩
              exact hx2
            · intro hx
              exact ⟨⟨by linarith [hc, hx.1], hx.2.le⟩, hx⟩
          rw [heq, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
          have hmin : min h (c + w) = h := min_eq_left hcw
          rw [hmin]
          exact (max_eq_right (by linarith)).symm
        · have heq : Icc (0 : ℝ) h ∩ Ioo c (c + w) = Ioc c h := by
            ext x
            constructor
            · rintro ⟨hx1, hx2⟩
              exact ⟨hx2.1, hx1.2⟩
            · rintro ⟨hcx, hxh⟩
              refine ⟨⟨?_, hxh⟩, ?_, ?_⟩
              · linarith [hc, hcx]
              · exact hcx
              · linarith [hxh, hlt_h]
          rw [heq, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
          have hmin : min h (c + w) = h := min_eq_left hcw
          rw [hmin]
          exact (max_eq_right (by linarith)).symm
      · have hcw_lt : c + w < h := lt_of_not_ge hcw
        have heq : Icc (0 : ℝ) h ∩ Ioo c (c + w) = Ioo c (c + w) := by
          ext x
          constructor
          · rintro ⟨hx1, hx2⟩
            exact hx2
          · intro hx
            exact ⟨⟨by linarith [hc, hx.1], by linarith [hx.2, hcw_lt.le]⟩, hx⟩
        rw [heq, Measure.real, Real.volume_Ioo]
        have hval : c + w - c = w := by ring
        rw [hval, ENNReal.toReal_ofReal hw.le]
        have hmin : min h (c + w) = c + w := min_eq_right hcw_lt.le
        rw [hmin]
        have hmax : max 0 (c + w - c) = w := by rw [hval]; exact max_eq_right hw.le
        rw [hmax]

private lemma spine_position_inl_eq {c w h : ℝ} (_hc : 0 ≤ c) (hw : 0 < w) :
    w - max 0 (min h (c + w) - c) = max 0 (min w (c + w - h)) := by
  by_cases h1 : h ≤ c
  · have hmin : min h (c + w) = h := min_eq_left (by linarith)
    have hmax0 : max 0 (h - c) = 0 := max_eq_left (by linarith)
    have hmin2 : min w (c + w - h) = w := min_eq_left (by linarith)
    rw [hmin, hmax0, hmin2, sub_zero]
    exact (max_eq_right hw.le).symm
  · have hc_h : c < h := lt_of_not_ge h1
    by_cases h2 : h ≤ c + w
    · have hmin : min h (c + w) = h := min_eq_left h2
      have hmax : max 0 (h - c) = h - c := max_eq_right (by linarith)
      have hmin2 : min w (c + w - h) = c + w - h := min_eq_right (by linarith)
      rw [hmin, hmax, hmin2, max_eq_right (by linarith)]
      ring
    · have hcw_h : c + w < h := lt_of_not_ge h2
      have hmin : min h (c + w) = c + w := min_eq_right hcw_h.le
      have hmax : max 0 (c + w - c) = w := by
        have : c + w - c = w := by ring
        rw [this]; exact max_eq_right hw.le
      have hmin2 : min w (c + w - h) = c + w - h := min_eq_right (by linarith)
      have hmax2 : max 0 (c + w - h) = 0 := max_eq_left (by linarith)
      rw [hmin, hmax, hmin2, hmax2, sub_self]

private noncomputable def spineTime (f : D 1 ℝ) (u : I) :
    ℝ ⊕ (SpineIndex f u) × ℝ → I
  | .inl h =>
      if h ∈ Icc (0 : ℝ) (spineHorizon f u) then firstPassage f u (f u - h) else u
  | .inr (i, y) =>
      if 0 ≤ y ∧ y ≤ loopZ f u i.val then
        firstPassage f i.val (pathInf f i.val u + y)
      else i.val

private lemma spineTime_inl_of_mem (f : D 1 ℝ) (u : I) {h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u)) :
    spineTime f u (.inl h) = firstPassage f u (f u - h) := by
  rw [spineTime, ite_eq_left hh]

private lemma spineTime_inr_of_mem (f : D 1 ℝ) (u : I) (i : SpineIndex f u) {y : ℝ}
    (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) :
    spineTime f u (.inr (i, y)) = firstPassage f i.val (pathInf f i.val u + y) := by
  rw [spineTime, ite_eq_left hy]

private lemma spineTime_inl_zero {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u) :
    spineTime f u (.inl 0) = u := by
  have hH := (spineHorizon_spec hf h0 h1 hu hleft).1
  have hh : (0 : ℝ) ∈ Icc (0 : ℝ) (spineHorizon f u) := ⟨le_rfl, hH.le⟩
  rw [spineTime_inl_of_mem f u hh]
  have hne : ({t : I | u ≤ t ∧ f t ≤ f u - 0}).Nonempty :=
    ⟨u, le_rfl, by linarith⟩
  have hle : firstPassage f u (f u - 0) ≤ u :=
    firstPassage_le_of_mem (f := f) (start := u) (t := u) le_rfl (by linarith)
  have hge : u ≤ firstPassage f u (f u - 0) :=
    le_csInf hne (fun t ht => ht.1)
  exact le_antisymm hle hge

private lemma spineTime_inl_bounds {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u)) :
    u ≤ spineTime f u (.inl h) ∧ spineTime f u (.inl h) ≤ 1 ∧
      f (spineTime f u (.inl h)) = f u - h ∧
      (∀ t : I, u ≤ t → t < spineTime f u (.inl h) → f u - h < f t) := by
  let b := spineTime f u (.inl h)
  have hfu : 0 < f u := hf.f_u_pos h0 h1 hu
  have hHspec := spineHorizon_spec hf h0 h1 hu hleft
  have hhH : h ≤ spineHorizon f u := hh.2
  have htarget_pos : 0 < f u - h := by linarith [hHspec.2.1]
  have hhne : ({t : I | u ≤ t ∧ f t ≤ f u - h}).Nonempty := by
    refine ⟨1, le_top, ?_⟩
    rw [hf.one]
    exact htarget_pos.le
  have hspec := firstPassage_spec (f := f) (start := u) (y := f u - h) hhne
  have hb_eq : b = firstPassage f u (f u - h) := spineTime_inl_of_mem f u hh
  have hub : u ≤ b := by rw [hb_eq]; exact hspec.1
  have hb1 : b ≤ 1 := by
    rw [hb_eq]
    exact firstPassage_le_of_mem (f := f) (start := u) (t := 1) (y := f u - h) le_top (by
      rw [hf.one]
      linarith [htarget_pos])
  have hfb_le : f b ≤ f u - h := by rw [hb_eq]; exact hspec.2
  have hvalue : f b = f u - h := by
    by_cases hzero : h = 0
    · subst h
      have : b = u := by simp [b, spineTime_inl_zero hf h0 h1 hu hleft]
      rw [this]
      ring
    · have hgt : (0 : ℝ) < h := lt_of_le_of_ne hh.1 (Ne.symm hzero)
      have hstrict : u < firstPassage f u (f u - h) := by
        rw [← hb_eq]
        refine lt_of_le_of_ne hub ?_
        intro hbu
        have : f u = f b := by rw [hbu]
        linarith
      have := firstPassage_value_of_regular hf hhne hstrict
      simpa [b, hb_eq] using this
  have hstrict_before : ∀ t : I, u ≤ t → t < b → f u - h < f t := by
    intro t hut htb
    have htb' : t < firstPassage f u (f u - h) := by rwa [← hb_eq]
    exact firstPassage_strict_before (f := f) (start := u) (s := t) (y := f u - h) hut htb'
  exact ⟨hub, hb1, hvalue, hstrict_before⟩

private lemma spine_pathInf_inl {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u)) :
    pathInf f u (spineTime f u (.inl h)) = f u - h := by
  let b := spineTime f u (.inl h)
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  apply le_antisymm
  · have hle := spine_pathInf_le (f := f) (s := u) (t := b) (u := b) ⟨hb.1, le_rfl⟩
    rw [hb.2.2.1] at hle
    exact hle
  · apply spine_le_pathInf hb.1
    intro t ht
    by_cases htb : t = b
    · rw [htb, hb.2.2.1]
    · have hlt : t < b := lt_of_le_of_ne ht.2 htb
      exact (hb.2.2.2 t ht.1 hlt).le

private lemma spine_residual_inl_zero_of_u_le {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u)) {r : I}
    (hur : u ≤ r) :
    residual f r (spineTime f u (.inl h)) = 0 := by
  have hno : NoNegJump f := hf.leftLim_le
  let b := spineTime f u (.inl h)
  change residual f r b = 0
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  by_cases hbr : b < r
  · exact spine_residual_eq_zero_of_lt hbr
  · have hrb : r ≤ b := le_of_not_gt hbr
    by_cases hzero : h = 0
    · subst h
      have hbu : b = u := by simp [b, spineTime_inl_zero hf h0 h1 hu hleft]
      have hru : r = u := le_antisymm (by rwa [hbu] at hrb) hur
      subst r
      rw [hbu]
      have : residual f u u = 0 := by
        unfold residual
        rw [ite_eq_left (Or.inr rfl), spine_pathInf_self]
        linarith [hu]
      exact this
    · have hpos : 0 < h := lt_of_le_of_ne hh.1 (Ne.symm hzero)
      have hfb_eq : f b = f u - h := hb.2.2.1
      have hfb_lt : f b < f u := by linarith
      have hleft_ge : f b ≤ Function.leftLim f r := by
        by_cases hru : r = u
        · subst r
          rw [hu]
          exact hfb_lt.le
        · have hur' : u < r := lt_of_le_of_ne hur (Ne.symm hru)
          have hnebot : NeBot (𝓝[<] r) :=
            spine_nhdsLT_neBot_of_pos_path (lt_trans h0 hur')
          let _ := hnebot
          have hev : ∀ᶠ s in 𝓝[<] r, f b ≤ f s := by
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hur'),
              self_mem_nhdsWithin] with s hus hsr
            have hfs : f u - h ≤ f s :=
              (hb.2.2.2 s hus.le (hsr.trans_le hrb)).le
            linarith [hfb_eq]
          exact ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim r) hev
      have hpath : pathInf f r b = f b := by
        apply le_antisymm
        · exact spine_pathInf_le (f := f) (s := r) (t := b) (u := b) ⟨hrb, le_rfl⟩
        · apply spine_le_pathInf hrb
          intro t ht
          by_cases htb : t = b
          · rw [htb]
          · have hlt : t < b := lt_of_le_of_ne ht.2 htb
            have hft : f u - h ≤ f t := (hb.2.2.2 t (hur.trans ht.1) hlt).le
            linarith [hfb_eq]
      rw [spine_residual_eq_posPart hno hrb, hpath]
      exact max_eq_right (by linarith)


private lemma loopC_add_loopW_le_of_lt {f : D 1 ℝ} {u j k : I} (hjk : j < k) (hku : k ≤ u) :
    loopC f u k + loopW f u k ≤ loopC f u j := by
  have hle1 : pathInf f j u ≤ pathInf f j k :=
    spine_pathInf_antitone_right hjk.le hku
  have hle2 : pathInf f j k ≤ Function.leftLim f k := spine_pathInf_le_leftLim hjk
  have hsum : loopC f u k + loopW f u k = f u - Function.leftLim f k :=
    loopC_add_loopW f u k
  have hle : pathInf f j u ≤ Function.leftLim f k := le_trans hle1 hle2
  rw [hsum]
  unfold loopC
  linarith

private lemma residual_spineTime_inl_of_mem {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u)) {r : I}
    (hr : r ∈ SpineIndexSet f u) :
    residual f r (spineTime f u (.inl h)) =
      (spineLoopsOf u hf).position ⟨r, hr⟩ (.inl h) := by
  have hno : NoNegJump f := hf.leftLim_le
  let b := spineTime f u (.inl h)
  change residual f r b =
    (spineLoopsOf u hf).position ⟨r, hr⟩ (.inl h)
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  have hrinf := spine_pathInf_inl hf h0 h1 hu hleft hh
  have hru : r < u := hr.1.1
  have hrb : r ≤ b := le_trans hru.le hb.1
  have hpath : pathInf f r b = min (pathInf f r u) (f u - h) := by
    rw [← hrinf]
    exact spine_pathInf_split hru.le hb.1
  have hres := spine_residual_eq_posPart hno hrb
  rw [hres, hpath]
  have hc_nonneg : 0 ≤ loopC f u r := loopC_nonneg hru.le
  have hw_pos : 0 < loopW f u r := hr.1.2.2
  have hmin_eq : min (pathInf f r u) (f u - h) - Function.leftLim f r =
      min (loopW f u r) (loopC f u r + loopW f u r - h) := by
    have h1 : pathInf f r u - Function.leftLim f r = loopW f u r := by
      unfold loopW; ring
    have h2 : f u - h - Function.leftLim f r = loopC f u r + loopW f u r - h := by
      unfold loopC loopW; ring
    rw [← min_sub_sub_right, h1, h2]
  rw [hmin_eq]
  have hvol := spine_volume_Icc_inter_Ioo (h := h) (c := loopC f u r) (w := loopW f u r)
    hc_nonneg hw_pos
  have hpos_eq := spine_position_inl_eq (c := loopC f u r) (w := loopW f u r) (h := h)
    hc_nonneg hw_pos
  simp only [SpineLoops.position, spineLoopsOf]
  rw [max_comm (min (loopW f u r) (loopC f u r + loopW f u r - h)) 0]
  rw [hvol, ← hpos_eq]

private lemma residual_spineTime_inl_of_not_mem {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u)) {r : I}
    (hr : r ∉ SpineIndexSet f u) :
    residual f r (spineTime f u (.inl h)) = residual f r u := by
  have hno : NoNegJump f := hf.leftLim_le
  let b := spineTime f u (.inl h)
  change residual f r b = residual f r u
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  by_cases hru : r < u
  · have hrb : r ≤ b := le_trans hru.le hb.1
    have hpath : pathInf f r b = min (pathInf f r u) (f u - h) := by
      rw [← spine_pathInf_inl hf h0 h1 hu hleft hh]
      exact spine_pathInf_split hru.le hb.1
    rw [spine_residual_eq_posPart hno hrb, spine_residual_eq_posPart hno hru.le, hpath]
    by_cases hact : spineActive f u r
    · have hHnot : spineHorizon f u ∉
          Ioo (loopC f u r) (loopC f u r + loopW f u r) :=
        (spineHorizon_spec hf h0 h1 hu hleft).2.2 r hact
      have hnotle : ¬ loopC f u r + loopW f u r ≤ spineHorizon f u := by
        intro hle
        exact hr ⟨hact, hle⟩
      have hHle : spineHorizon f u ≤ loopC f u r := by
        by_contra hlt_not
        have hlt : loopC f u r < spineHorizon f u := lt_of_not_ge hlt_not
        have hlt' : spineHorizon f u < loopC f u r + loopW f u r := lt_of_not_ge hnotle
        exact hHnot ⟨hlt, hlt'⟩
      have hh_c : h ≤ loopC f u r := le_trans hh.2 hHle
      have hge : pathInf f r u ≤ f u - h := by
        have hsum : f u - loopC f u r = pathInf f r u := by
          unfold loopC; ring
        linarith
      rw [min_eq_left hge]
    · have hw_le : loopW f u r ≤ 0 := by
        by_cases hltlim : Function.leftLim f r < f r
        · have hwpos : ¬ 0 < loopW f u r := fun hw => hact ⟨hru, hltlim, hw⟩
          exact le_of_not_gt hwpos
        · have hle_lim : Function.leftLim f r ≤ f r := hf.leftLim_le r
          have hlim_eq : Function.leftLim f r = f r :=
            le_antisymm hle_lim (le_of_not_gt hltlim)
          have hinf_le : pathInf f r u ≤ f r := spine_pathInf_le ⟨le_rfl, hru.le⟩
          unfold loopW
          linarith
      have hle : pathInf f r u ≤ Function.leftLim f r := by
        unfold loopW at hw_le
        linarith
      have hmin_le : min (pathInf f r u) (f u - h) ≤ Function.leftLim f r :=
        le_trans (min_le_left _ _) hle
      have hb0 : max (min (pathInf f r u) (f u - h) - Function.leftLim f r) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr hmin_le)
      have hu0 : max (pathInf f r u - Function.leftLim f r) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr hle)
      rw [hb0, hu0]
  · have hur : u ≤ r := le_of_not_gt hru
    have hres_u : residual f r u = 0 := by
      rcases eq_or_lt_of_le hur with heq | hlt
      · subst r
        unfold residual
        rw [ite_eq_left (Or.inr rfl), spine_pathInf_self]
        linarith [hu]
      · exact spine_residual_eq_zero_of_lt hlt
    have hres_b : residual f r b = 0 := by
      have := spine_residual_inl_zero_of_u_le hf h0 h1 hu hleft hh hur
      simpa [b] using this
    rw [hres_b, hres_u]


private lemma residual_at_u_of_mem {f : D 1 ℝ} (hf : RegularExcursion f) {u : I} {r : I}
    (hr : r ∈ SpineIndexSet f u) : residual f r u = loopW f u r := by
  have hno : NoNegJump f := hf.leftLim_le
  have hru : r < u := hr.1.1
  have hw_pos : 0 < loopW f u r := hr.1.2.2
  rw [spine_residual_eq_posPart hno hru.le]
  have hw : pathInf f r u - Function.leftLim f r = loopW f u r := by
    unfold loopW; ring
  rw [hw]
  exact max_eq_left hw_pos.le

private lemma loopW_nonpos_of_not_active {f : D 1 ℝ} (hf : RegularExcursion f) {u r : I}
    (hru : r < u) (hnot : ¬ spineActive f u r) : loopW f u r ≤ 0 := by
  by_cases hltlim : Function.leftLim f r < f r
  · have hwpos : ¬ 0 < loopW f u r := fun hw => hnot ⟨hru, hltlim, hw⟩
    exact le_of_not_gt hwpos
  · have hle_lim : Function.leftLim f r ≤ f r := hf.leftLim_le r
    have hlim_eq : Function.leftLim f r = f r := le_antisymm hle_lim (le_of_not_gt hltlim)
    have hinf_le : pathInf f r u ≤ f r := spine_pathInf_le ⟨le_rfl, hru.le⟩
    unfold loopW
    linarith

private lemma residual_at_u_eq_zero_of_not_active {f : D 1 ℝ} (hf : RegularExcursion f) {u r : I}
    (hru : r < u) (hnot : ¬ spineActive f u r) : residual f r u = 0 := by
  have hno : NoNegJump f := hf.leftLim_le
  have hw_le : loopW f u r ≤ 0 := loopW_nonpos_of_not_active hf hru hnot
  have hle : pathInf f r u ≤ Function.leftLim f r := by
    unfold loopW at hw_le
    linarith
  rw [spine_residual_eq_posPart hno hru.le]
  exact max_eq_right (sub_nonpos.mpr hle)

private lemma spineTime_inr_bounds {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) :
    i.val ≤ spineTime f u (.inr (i, y)) ∧
      spineTime f u (.inr (i, y)) ≤ u ∧
      f (spineTime f u (.inr (i, y))) = pathInf f i.val u + y ∧
      (∀ t : I, i.val ≤ t → t < spineTime f u (.inr (i, y)) →
        pathInf f i.val u + y < f t) := by
  let j := i.val
  let a := spineTime f u (.inr (i, y))
  have hju : j ≤ u := (i.2.1.1).le
  have ha_eq : a = firstPassage f j (pathInf f j u + y) :=
    spineTime_inr_of_mem f u i hy
  obtain ⟨v, hvmem, hfv⟩ := pathInf_attained hf hju
  have hne : ({t : I | j ≤ t ∧ f t ≤ pathInf f j u + y}).Nonempty := by
    refine ⟨v, hvmem.1, ?_⟩
    rw [hfv]
    linarith [hy.1]
  have hspec := firstPassage_spec (f := f) (start := j) (y := pathInf f j u + y) hne
  have hja : j ≤ a := by rw [ha_eq]; exact hspec.1
  have hau : a ≤ u := by
    rw [ha_eq]
    have hle_v : firstPassage f j (pathInf f j u + y) ≤ v :=
      firstPassage_le_of_mem (f := f) (start := j) (t := v)
        (y := pathInf f j u + y) hvmem.1 (by rw [hfv]; linarith [hy.1])
    exact le_trans hle_v hvmem.2
  have hfa_le : f a ≤ pathInf f j u + y := by rw [ha_eq]; exact hspec.2
  have hfa : f a = pathInf f j u + y := by
    by_cases hstrict : j < firstPassage f j (pathInf f j u + y)
    · have hval := firstPassage_value_of_regular hf hne hstrict
      have hval' : f (firstPassage f j (pathInf f j u + y)) = pathInf f j u + y := hval
      rw [← ha_eq] at hval'
      exact hval'
    · have hfpj : firstPassage f j (pathInf f j u + y) = j :=
        le_antisymm (le_of_not_gt hstrict) hspec.1
      have hfj_le : f j ≤ pathInf f j u + y := by
        have := hspec.2
        rwa [hfpj] at this
      have hinf_le : pathInf f j u ≤ f j := spine_pathInf_le ⟨le_rfl, hju⟩
      have htarget_le : pathInf f j u + y ≤ f j := by
        have hz : loopZ f u j = f j - pathInf f j u := rfl
        linarith [hy.2, hz, hinf_le]
      have haj : a = j := by rw [ha_eq, hfpj]
      have : f a = f j := by rw [haj]
      linarith
  have hstrict_before : ∀ t : I, j ≤ t → t < a → pathInf f j u + y < f t := by
    intro t hjt hta
    have hta' : t < firstPassage f j (pathInf f j u + y) := by rwa [← ha_eq]
    exact firstPassage_strict_before hjt hta'
  exact ⟨hja, hau, hfa, hstrict_before⟩

private lemma spine_pathInf_inr_at_index {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) :
    pathInf f i.val (spineTime f u (.inr (i, y))) = pathInf f i.val u + y := by
  let j := i.val
  let a := spineTime f u (.inr (i, y))
  have hb := spineTime_inr_bounds hf i hy
  apply le_antisymm
  · have := spine_pathInf_le (f := f) (s := j) (t := a) (u := a) ⟨hb.1, le_rfl⟩
    exact le_trans this hb.2.2.1.le
  · apply spine_le_pathInf hb.1
    intro t ht
    by_cases hta : t = a
    · rw [hta, hb.2.2.1]
    · have hlt : t < a := lt_of_le_of_ne ht.2 hta
      exact (hb.2.2.2 t ht.1 hlt).le

private lemma residual_spineTime_inr_at_index {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) :
    residual f i.val (spineTime f u (.inr (i, y))) = loopW f u i.val + y := by
  have hno : NoNegJump f := hf.leftLim_le
  let j := i.val
  let a := spineTime f u (.inr (i, y))
  have hb := spineTime_inr_bounds hf i hy
  have hpath := spine_pathInf_inr_at_index hf i hy
  have hwpos : 0 < loopW f u j := i.2.1.2.2
  rw [spine_residual_eq_posPart hno hb.1]
  rw [hpath]
  have hdiff : pathInf f j u + y - Function.leftLim f j = loopW f u j + y := by
    unfold loopW; ring
  rw [hdiff]
  exact max_eq_left (by linarith)

private lemma residual_spineTime_inr_of_lt {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val)
    {r : I} (hrj : r < i.val) :
    residual f r (spineTime f u (.inr (i, y))) = residual f r u := by
  have hno : NoNegJump f := hf.leftLim_le
  let j := i.val
  let a := spineTime f u (.inr (i, y))
  have hb := spineTime_inr_bounds hf i hy
  have hja : j ≤ a := hb.1
  have hru : r ≤ u := le_trans hrj.le (le_of_lt i.2.1.1)
  have hra : r ≤ a := le_trans hrj.le hja
  have hpath_a : pathInf f r a = pathInf f r j := by
    have hsplit := spine_pathInf_split (f := f) hrj.le hja
    have hpa := spine_pathInf_inr_at_index hf i hy
    have hle1 : pathInf f r j ≤ Function.leftLim f j := spine_pathInf_le_leftLim hrj
    have hlim_lt : Function.leftLim f j < pathInf f j u := by
      have hw := i.2.1.2.2
      unfold loopW at hw
      linarith
    have hlt : pathInf f r j ≤ pathInf f j u + y := by
      linarith [hle1, hlim_lt, hy.1]
    rw [hsplit, hpa, min_eq_left hlt]
  have hpath_u : pathInf f r u = pathInf f r j := by
    have hsplit := spine_pathInf_split (f := f) hrj.le (le_of_lt i.2.1.1)
    have hle1 : pathInf f r j ≤ Function.leftLim f j := spine_pathInf_le_leftLim hrj
    have hlim_lt : Function.leftLim f j < pathInf f j u := by
      have hw := i.2.1.2.2
      unfold loopW at hw
      linarith
    have hlt : pathInf f r j ≤ pathInf f j u := le_trans hle1 hlim_lt.le
    rw [hsplit, min_eq_left hlt]
  rw [spine_residual_eq_posPart hno hra, spine_residual_eq_posPart hno hru, hpath_a, hpath_u]

private lemma residual_spineTime_inr_of_gt {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val)
    {r : I} (hjr : i.val < r) :
    residual f r (spineTime f u (.inr (i, y))) = 0 := by
  have hno : NoNegJump f := hf.leftLim_le
  let j := i.val
  let a := spineTime f u (.inr (i, y))
  change residual f r a = 0
  have hb := spineTime_inr_bounds hf i hy
  by_cases har : a < r
  · exact spine_residual_eq_zero_of_lt har
  · have hra : r ≤ a := le_of_not_gt har
    have hpath : pathInf f r a = f a := by
      apply le_antisymm
      · exact spine_pathInf_le (f := f) (s := r) (t := a) (u := a) ⟨hra, le_rfl⟩
      · apply spine_le_pathInf hra
        intro t ht
        by_cases hta : t = a
        · rw [hta]
        · have hlt : t < a := lt_of_le_of_ne ht.2 hta
          rw [hb.2.2.1]
          exact (hb.2.2.2 t (le_trans hjr.le ht.1) hlt).le
    have hleft_ge : f a ≤ Function.leftLim f r := by
      have hrpos : (0 : I) < r := lt_of_le_of_lt bot_le (lt_of_le_of_lt bot_le hjr)
      have hnebot : NeBot (𝓝[<] r) := spine_nhdsLT_neBot_of_pos_path hrpos
      let _ := hnebot
      have hev : ∀ᶠ s in 𝓝[<] r, f a ≤ f s := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hjr),
          self_mem_nhdsWithin] with s hjs hsr
        have hsa : s < a := lt_of_lt_of_le hsr hra
        rw [hb.2.2.1]
        exact (hb.2.2.2 s hjs.le hsa).le
      exact ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim r) hev
    rw [spine_residual_eq_posPart hno hra, hpath]
    exact max_eq_right (sub_nonpos.mpr hleft_ge)

private lemma spine_position_inr_lt {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    {i r : SpineIndex f u} {y : ℝ} (hrj : r.val < i.val) (hri : r ≠ i) :
    (spineLoopsOf u hf).position r (.inr (i, y)) = loopW f u r.val := by
  have hleC : loopC f u i.val + loopW f u i.val ≤ loopC f u r.val :=
    loopC_add_loopW_le_of_lt hrj (i.2.1.1.le)
  have hw_i : 0 < loopW f u i.val := i.2.1.2.2
  have hltC : loopC f u i.val < loopC f u r.val := by linarith
  simp only [SpineLoops.position, spineLoopsOf]
  rw [ite_eq_right hri]
  have hempty : Icc (0 : ℝ) (loopC f u i.val) ∩
      Ioo (loopC f u r.val) (loopC f u r.val + loopW f u r.val) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx1, hx2⟩
    linarith [hx1.2, hx2.1]
  rw [hempty, Measure.real]
  simp

private lemma spine_position_inr_gt {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    {i r : SpineIndex f u} {y : ℝ} (hij : i.val < r.val) (hri : r ≠ i) :
    (spineLoopsOf u hf).position r (.inr (i, y)) = 0 := by
  have hleC : loopC f u r.val + loopW f u r.val ≤ loopC f u i.val :=
    loopC_add_loopW_le_of_lt hij (r.2.1.1.le)
  have hsub : Ioo (loopC f u r.val) (loopC f u r.val + loopW f u r.val) ⊆
      Icc (0 : ℝ) (loopC f u i.val) := by
    intro x hx
    exact ⟨le_trans (loopC_nonneg r.2.1.1.le) hx.1.le, hx.2.le.trans hleC⟩
  have hint : Icc (0 : ℝ) (loopC f u i.val) ∩
      Ioo (loopC f u r.val) (loopC f u r.val + loopW f u r.val) =
      Ioo (loopC f u r.val) (loopC f u r.val + loopW f u r.val) :=
    Set.inter_eq_right.mpr hsub
  simp only [SpineLoops.position, spineLoopsOf]
  rw [ite_eq_right hri, hint, Measure.real, Real.volume_Ioo]
  have hval : loopC f u r.val + loopW f u r.val - loopC f u r.val = loopW f u r.val := by
    ring
  rw [hval, ENNReal.toReal_ofReal (le_of_lt r.2.1.2.2), sub_self]


private lemma residual_at_u_self_eq_zero {f : D 1 ℝ} {u : I}
    (hu : Function.leftLim f u = f u) : residual f u u = 0 := by
  unfold residual
  rw [ite_eq_left (Or.inr rfl), spine_pathInf_self]
  linarith

private lemma residual_spineTime_inr_of_mem {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) {r : I}
    (hr : r ∈ SpineIndexSet f u) :
    residual f r (spineTime f u (.inr (i, y))) =
      (spineLoopsOf u hf).position ⟨r, hr⟩ (.inr (i, y)) := by
  rcases lt_trichotomy r i.val with hrj | hreq | hij
  · have hne : (⟨r, hr⟩ : SpineIndex f u) ≠ i := by
      intro h
      exact (ne_of_lt hrj) (congrArg Subtype.val h)
    rw [residual_spineTime_inr_of_lt hf i hy hrj, residual_at_u_of_mem hf hr]
    exact (spine_position_inr_lt hf (i := i) (r := ⟨r, hr⟩) hrj hne).symm
  · have hsub : (⟨r, hr⟩ : SpineIndex f u) = i := Subtype.ext hreq
    rw [hsub, hreq, residual_spineTime_inr_at_index hf i hy]
    simp [SpineLoops.position, spineLoopsOf]
  · have hne : (⟨r, hr⟩ : SpineIndex f u) ≠ i := by
      intro h
      exact (ne_of_lt hij) (congrArg Subtype.val h).symm
    rw [residual_spineTime_inr_of_gt hf i hy hij]
    exact (spine_position_inr_gt hf (i := i) (r := ⟨r, hr⟩) hij hne).symm

private lemma residual_spineTime_inr_of_not_mem {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (hu : Function.leftLim f u = f u)
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) {r : I}
    (hr : r ∉ SpineIndexSet f u) :
    residual f r (spineTime f u (.inr (i, y))) = residual f r u := by
  rcases lt_trichotomy r i.val with hrj | hreq | hij
  · exact residual_spineTime_inr_of_lt hf i hy hrj
  · have hmem : r ∈ SpineIndexSet f u := by rw [hreq]; exact i.2
    exact (hr hmem).elim
  · have hres_a : residual f r (spineTime f u (.inr (i, y))) = 0 :=
      residual_spineTime_inr_of_gt hf i hy hij
    have hres_u : residual f r u = 0 := by
      by_cases hur : u ≤ r
      · rcases eq_or_lt_of_le hur with heq | hlt
        · rw [← heq]; exact residual_at_u_self_eq_zero hu
        · exact spine_residual_eq_zero_of_lt hlt
      · have hru : r < u := lt_of_not_ge hur
        have hnotactive : ¬ spineActive f u r := by
          intro hact
          have hle : loopC f u r + loopW f u r ≤ loopC f u i.val :=
            loopC_add_loopW_le_of_lt hij hru.le
          have hleH : loopC f u i.val + loopW f u i.val ≤ spineHorizon f u := i.2.2
          have hw_i : 0 < loopW f u i.val := i.2.1.2.2
          have hc_le : loopC f u i.val ≤ spineHorizon f u := by linarith
          have : loopC f u r + loopW f u r ≤ spineHorizon f u := le_trans hle hc_le
          exact hr ⟨hact, this⟩
        exact residual_at_u_eq_zero_of_not_active hf hru hnotactive
    rw [hres_a, hres_u]


private lemma spine_trunk_inl {ι : Type*} [Countable ι] (S : SpineLoops ι) {h : ℝ} (hh : 0 ≤ h) :
    S.trunk (.inl h) =
      h - ∑' i : ι, volume.real (Icc (0 : ℝ) h ∩ Ioo (S.c i) (S.c i + S.w i)) := by
  have hIcc : volume.real (Icc (0 : ℝ) h) = h := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hmeas_gaps : MeasurableSet S.gaps := by
    unfold SpineLoops.gaps
    exact MeasurableSet.iUnion (fun i => measurableSet_Ioo)
  have hfin : volume (Icc (0 : ℝ) h) ≠ ∞ := by simp [Real.volume_Icc]
  have hsplit : volume.real (Icc (0 : ℝ) h ∩ S.gaps) +
      volume.real (Icc (0 : ℝ) h \ S.gaps) = volume.real (Icc (0 : ℝ) h) :=
    measureReal_inter_add_sdiff hmeas_gaps hfin
  have hset : Icc (0 : ℝ) h ∩ S.gaps =
      ⋃ i : ι, (Icc (0 : ℝ) h ∩ Ioo (S.c i) (S.c i + S.w i)) := by
    ext x
    constructor
    · rintro ⟨hx, hi⟩
      rw [SpineLoops.gaps] at hi
      rcases Set.mem_iUnion.mp hi with ⟨i, hxi⟩
      exact Set.mem_iUnion.mpr ⟨i, hx, hxi⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      refine ⟨hxi.1, ?_⟩
      rw [SpineLoops.gaps]
      exact Set.mem_iUnion.mpr ⟨i, hxi.2⟩
  have hdisj : Pairwise (fun i j : ι => Disjoint
      (Icc (0 : ℝ) h ∩ Ioo (S.c i) (S.c i + S.w i))
      (Icc (0 : ℝ) h ∩ Ioo (S.c j) (S.c j + S.w j))) := by
    intro i j hij
    exact (S.disjoint hij).mono Set.inter_subset_right Set.inter_subset_right
  have hvol_union : volume (⋃ i : ι,
      (Icc (0 : ℝ) h ∩ Ioo (S.c i) (S.c i + S.w i))) =
      ∑' i : ι, volume (Icc (0 : ℝ) h ∩ Ioo (S.c i) (S.c i + S.w i)) :=
    measure_iUnion hdisj (fun i => measurableSet_Icc.inter measurableSet_Ioo)
  have htsum_real : volume.real (⋃ i : ι,
      (Icc (0 : ℝ) h ∩ Ioo (S.c i) (S.c i + S.w i))) =
      ∑' i : ι, volume.real (Icc (0 : ℝ) h ∩ Ioo (S.c i) (S.c i + S.w i)) := by
    rw [Measure.real, hvol_union, ENNReal.tsum_toReal_eq
      (fun i => measure_ne_top_of_subset Set.inter_subset_left hfin)]
    rfl
  change volume.real (Icc (0 : ℝ) h \ S.gaps) =
    h - ∑' i : ι, volume.real (Icc (0 : ℝ) h ∩ Ioo (S.c i) (S.c i + S.w i))
  have hvol_inter : volume.real (Icc (0 : ℝ) h ∩ S.gaps) =
      ∑' i : ι, volume.real (Icc (0 : ℝ) h ∩ Ioo (S.c i) (S.c i + S.w i)) := by
    rw [hset]
    exact htsum_real
  linarith [hsplit, hIcc, hvol_inter]

private lemma continuousPart_spineTime_inl {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u)) :
    continuousPart f (spineTime f u (.inl h)) =
      continuousPart f u - (spineLoopsOf u hf).trunk (.inl h) := by
  let S := spineLoopsOf u hf
  let b := spineTime f u (.inl h)
  change continuousPart f b = continuousPart f u - S.trunk (.inl h)
  have : Countable (SpineIndex f u) := countable_spineIndex f u
  have hno : NoNegJump f := hf.leftLim_le
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  have hsum_u := NoNegJump.summable_residual hno u
  have hsum_b := NoNegJump.summable_residual hno b
  have hsum_diff : (∑' r : I, residual f r b) - (∑' r : I, residual f r u) =
      ∑' r : I, (residual f r b - residual f r u) :=
    (hsum_b.tsum_sub hsum_u).symm
  let F : I → ℝ := fun r => residual f r b - residual f r u
  have hF_zero : ∀ r ∉ SpineIndexSet f u, F r = 0 := by
    intro r hr
    have hnot := residual_spineTime_inl_of_not_mem hf h0 h1 hu hleft hh hr
    change residual f r b - residual f r u = 0
    rw [hnot, sub_self]
  have hsupp : Function.support F ⊆ SpineIndexSet f u := by
    intro r hr
    by_contra hnot
    exact hr (hF_zero r hnot)
  have hF_tsum : (∑' r : I, F r) = ∑' r : SpineIndex f u, F r.val :=
    (tsum_subtype_eq_of_support_subset (s := SpineIndexSet f u) hsupp).symm
  have hF_index : (∑' r : SpineIndex f u, F r.val) =
      ∑' r : SpineIndex f u, - volume.real
        (Icc (0 : ℝ) h ∩ Ioo (S.c r) (S.c r + S.w r)) := by
    apply tsum_congr
    intro r
    have hmem := residual_spineTime_inl_of_mem hf h0 h1 hu hleft hh r.2
    have hu_mem := residual_at_u_of_mem hf r.2
    change residual f r.val b - residual f r.val u = _
    rw [hmem, hu_mem]
    dsimp only [S]
    simp only [SpineLoops.position, spineLoopsOf]
    ring
  have htsum_neg : (∑' r : SpineIndex f u, - volume.real
      (Icc (0 : ℝ) h ∩ Ioo (S.c r) (S.c r + S.w r))) =
      - ∑' r : SpineIndex f u, volume.real
        (Icc (0 : ℝ) h ∩ Ioo (S.c r) (S.c r + S.w r)) := tsum_neg
  have htrunk := spine_trunk_inl S hh.1
  have hsum_eq : (∑' r : I, residual f r b) - (∑' r : I, residual f r u) =
      - ∑' r : SpineIndex f u, volume.real
        (Icc (0 : ℝ) h ∩ Ioo (S.c r) (S.c r + S.w r)) := by
    rw [hsum_diff, hF_tsum, hF_index, htsum_neg]
  have hdiff : continuousPart f u - continuousPart f b =
      h - ∑' r : SpineIndex f u, volume.real
        (Icc (0 : ℝ) h ∩ Ioo (S.c r) (S.c r + S.w r)) := by
    rw [hf.continuousPart_eq_sub_tsum u, hf.continuousPart_eq_sub_tsum b, hb.2.2.1]
    linarith
  linarith [hdiff, htrunk]

private lemma spine_position_inr_self {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (i : SpineIndex f u) (y : ℝ) :
    (spineLoopsOf u hf).position i (.inr (i, y)) = loopW f u i.val + y := by
  simp [SpineLoops.position, spineLoopsOf]

private lemma spine_position_inl_c_self {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (i : SpineIndex f u) :
    (spineLoopsOf u hf).position i (.inl (loopC f u i.val)) = loopW f u i.val := by
  simp only [SpineLoops.position, spineLoopsOf]
  have hempty : Icc (0 : ℝ) (loopC f u i.val) ∩
      Ioo (loopC f u i.val) (loopC f u i.val + loopW f u i.val) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx1, hx2⟩
    linarith [hx1.2, hx2.1]
  rw [hempty, Measure.real]
  simp

private lemma spine_position_inr_eq_inl_c {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    {i r : SpineIndex f u} {y : ℝ} (hri : r ≠ i) :
    (spineLoopsOf u hf).position r (.inr (i, y)) =
      (spineLoopsOf u hf).position r (.inl (loopC f u i.val)) := by
  have hne_val : r.val ≠ i.val := fun h => hri (Subtype.ext h)
  rcases lt_or_gt_of_ne hne_val with hrj | hij
  · rw [spine_position_inr_lt hf hrj hri]
    have hltC : loopC f u i.val < loopC f u r.val := by
      have hle : loopC f u i.val + loopW f u i.val ≤ loopC f u r.val :=
        loopC_add_loopW_le_of_lt (f := f) (u := u) hrj i.2.1.1.le
      have hw := i.2.1.2.2
      linarith
    have hempty : Icc (0 : ℝ) (loopC f u i.val) ∩
        Ioo (loopC f u r.val) (loopC f u r.val + loopW f u r.val) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx1, hx2⟩
      linarith [hx1.2, hx2.1]
    simp only [SpineLoops.position, spineLoopsOf]
    rw [hempty, Measure.real]
    simp
  · rw [spine_position_inr_gt hf hij hri]
    have hleC : loopC f u r.val + loopW f u r.val ≤ loopC f u i.val :=
      loopC_add_loopW_le_of_lt hij r.2.1.1.le
    have hsub : Ioo (loopC f u r.val) (loopC f u r.val + loopW f u r.val) ⊆
        Icc (0 : ℝ) (loopC f u i.val) := by
      intro x hx
      exact ⟨le_trans (loopC_nonneg r.2.1.1.le) hx.1.le, hx.2.le.trans hleC⟩
    have hint : Icc (0 : ℝ) (loopC f u i.val) ∩
        Ioo (loopC f u r.val) (loopC f u r.val + loopW f u r.val) =
        Ioo (loopC f u r.val) (loopC f u r.val + loopW f u r.val) :=
      Set.inter_eq_right.mpr hsub
    simp only [SpineLoops.position, spineLoopsOf]
    rw [hint, Measure.real, Real.volume_Ioo]
    have hval : loopC f u r.val + loopW f u r.val - loopC f u r.val = loopW f u r.val := by
      ring
    rw [hval, ENNReal.toReal_ofReal (le_of_lt r.2.1.2.2), sub_self]

private lemma continuousPart_spineTime_inr {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) :
    continuousPart f (spineTime f u (.inr (i, y))) =
      continuousPart f u - (spineLoopsOf u hf).trunk (.inr (i, y)) := by
  let S := spineLoopsOf u hf
  let a := spineTime f u (.inr (i, y))
  change continuousPart f a = continuousPart f u - S.trunk (.inr (i, y))
  have : Countable (SpineIndex f u) := countable_spineIndex f u
  let c := loopC f u i.val
  have hc_nonneg : 0 ≤ c := loopC_nonneg i.2.1.1.le
  have hc_le_H : c ≤ spineHorizon f u := by
    have hw := i.2.1.2.2
    have hle := i.2.2
    linarith
  have hh_c : c ∈ Icc (0 : ℝ) (spineHorizon f u) := ⟨hc_nonneg, hc_le_H⟩
  let bc := spineTime f u (.inl c)
  have hb_c := spineTime_inl_bounds hf h0 h1 hu hleft hh_c
  have ha_bounds := spineTime_inr_bounds hf i hy
  have hno : NoNegJump f := hf.leftLim_le
  have hsum_a := NoNegJump.summable_residual hno a
  have hsum_bc := NoNegJump.summable_residual hno bc
  have hCa_eq : continuousPart f a = continuousPart f bc := by
    have hf_diff : f a - f bc = y := by
      have hfa := ha_bounds.2.2.1
      have hfbc := hb_c.2.2.1
      have hc_def : c = f u - pathInf f i.val u := rfl
      linarith
    have hsum_diff : (∑' r : I, residual f r a) - (∑' r : I, residual f r bc) =
        ∑' r : I, (residual f r a - residual f r bc) :=
      (hsum_a.tsum_sub hsum_bc).symm
    let F : I → ℝ := fun r => residual f r a - residual f r bc
    have hF_zero : ∀ r ∉ SpineIndexSet f u, F r = 0 := by
      intro r hr
      change residual f r a - residual f r bc = 0
      rw [residual_spineTime_inr_of_not_mem hf hu i hy hr,
        residual_spineTime_inl_of_not_mem hf h0 h1 hu hleft hh_c hr, sub_self]
    have hsupp : Function.support F ⊆ SpineIndexSet f u := by
      intro r hr
      by_contra hnot
      exact hr (hF_zero r hnot)
    have hF_tsum : (∑' r : I, F r) = ∑' r : SpineIndex f u, F r.val :=
      (tsum_subtype_eq_of_support_subset (s := SpineIndexSet f u) hsupp).symm
    have hF_index : (∑' r : SpineIndex f u, F r.val) = y := by
      rw [tsum_eq_single i]
      · change residual f i.val a - residual f i.val bc = y
        rw [residual_spineTime_inr_of_mem hf i hy i.2,
          residual_spineTime_inl_of_mem hf h0 h1 hu hleft hh_c i.2,
          spine_position_inr_self, spine_position_inl_c_self]
        ring
      · intro r hri
        change residual f r.val a - residual f r.val bc = 0
        rw [residual_spineTime_inr_of_mem hf i hy r.2,
          residual_spineTime_inl_of_mem hf h0 h1 hu hleft hh_c r.2,
          spine_position_inr_eq_inl_c hf hri, sub_self]
    rw [hf.continuousPart_eq_sub_tsum a, hf.continuousPart_eq_sub_tsum bc]
    linarith [hf_diff, hsum_diff, hF_tsum, hF_index]
  have hC_bc : continuousPart f bc = continuousPart f u - S.trunk (.inl c) :=
    continuousPart_spineTime_inl hf h0 h1 hu hleft hh_c
  have htrunk_eq : S.trunk (.inr (i, y)) = S.trunk (.inl c) := by
    simp [SpineLoops.trunk, S, c, spineLoopsOf]
  rw [hCa_eq, hC_bc, htrunk_eq]


private lemma continuousPartDist_comm (f : D 1 ℝ) (s t : I) :
    continuousPartDist f s t = continuousPartDist f t s := by
  unfold continuousPartDist
  rw [uIcc_comm, add_comm]

private lemma continuousPart_spineTime {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (p : ℝ ⊕ (SpineIndex f u) × ℝ)
    (hp : (spineLoopsOf u hf).Valid (spineHorizon f u) p) :
    continuousPart f (spineTime f u p) =
      continuousPart f u - (spineLoopsOf u hf).trunk p := by
  cases p with
  | inl h => exact continuousPart_spineTime_inl hf h0 h1 hu hleft hp
  | inr iy =>
      obtain ⟨i, y⟩ := iy
      have hp' : 0 ≤ y ∧ y ≤ loopZ f u i.val := by
        simpa [SpineLoops.Valid, spineLoopsOf] using hp
      exact continuousPart_spineTime_inr hf h0 h1 hu hleft i hp'

private lemma spine_trunk_inl_mono {ι : Type*} [Countable ι] (S : SpineLoops ι)
    {h h' : ℝ} (_h0 : 0 ≤ h) (hh : h ≤ h') :
    S.trunk (.inl h) ≤ S.trunk (.inl h') := by
  change volume.real (Icc (0 : ℝ) h \ S.gaps) ≤ volume.real (Icc (0 : ℝ) h' \ S.gaps)
  apply measureReal_mono
  · intro x hx
    exact ⟨⟨hx.1.1, le_trans hx.1.2 hh⟩, hx.2⟩
  · exact measure_ne_top_of_subset
      (show Icc (0 : ℝ) h' \ S.gaps ⊆ Icc (0 : ℝ) h' from Set.sdiff_subset)
      (by simp [Real.volume_Icc])

private lemma spine_trunk_inr_eq_inl {ι : Type*} (S : SpineLoops ι) (i : ι) (y : ℝ) :
    S.trunk (.inr (i, y)) = S.trunk (.inl (S.c i)) := rfl

private lemma spineTime_inl_mono {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h h' : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u))
    (hh' : h' ∈ Icc (0 : ℝ) (spineHorizon f u)) (hle : h ≤ h') :
    spineTime f u (.inl h) ≤ spineTime f u (.inl h') := by
  let b := spineTime f u (.inl h)
  let b' := spineTime f u (.inl h')
  change b ≤ b'
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  have hb' := spineTime_inl_bounds hf h0 h1 hu hleft hh'
  have hmem : b' ∈ {t : I | u ≤ t ∧ f t ≤ f u - h} := by
    refine ⟨hb'.1, ?_⟩
    rw [hb'.2.2.1]
    linarith
  have hle' : firstPassage f u (f u - h) ≤ b' :=
    firstPassage_le_of_mem (f := f) (start := u) (t := b') (y := f u - h) hmem.1 hmem.2
  have hb_eq : b = firstPassage f u (f u - h) := spineTime_inl_of_mem f u hh
  rw [hb_eq]
  exact hle'

private lemma spine_f_ge_inl_c {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (i : SpineIndex f u) :
    let c := loopC f u i.val
    let bc := spineTime f u (.inl c)
    ∀ x ∈ Icc i.val bc, f bc ≤ f x := by
  intro c bc
  have hc_nonneg : 0 ≤ c := loopC_nonneg i.2.1.1.le
  have hc_le_H : c ≤ spineHorizon f u := by
    have hw := i.2.1.2.2
    have hle := i.2.2
    linarith
  have hh_c : c ∈ Icc (0 : ℝ) (spineHorizon f u) := ⟨hc_nonneg, hc_le_H⟩
  have hb_c := spineTime_inl_bounds hf h0 h1 hu hleft hh_c
  have hfc_eq : f bc = pathInf f i.val u := by
    rw [hb_c.2.2.1]
    unfold c loopC
    ring
  intro x hx
  by_cases hxu : x ≤ u
  · have hxI : x ∈ Icc i.val u := ⟨hx.1, hxu⟩
    rw [hfc_eq]
    exact spine_pathInf_le hxI
  · have hux : u ≤ x := le_of_not_ge hxu
    by_cases hxb : x = bc
    · rw [hxb]
    · have hlt : x < bc := lt_of_le_of_ne hx.2 hxb
      have hgt := hb_c.2.2.2 x hux hlt
      rw [hfc_eq]
      exact (show pathInf f i.val u < f x by
        have hc_def : c = f u - pathInf f i.val u := rfl
        have hfbc : f bc = f u - c := hb_c.2.2.1
        linarith [hgt, hfbc, hc_def]).le

private lemma spine_f_ge_inr_to_inl_c {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) :
    let a := spineTime f u (.inr (i, y))
    let c := loopC f u i.val
    let bc := spineTime f u (.inl c)
    ∀ x ∈ Icc a bc, f bc ≤ f x := by
  intro a c bc
  have hc_nonneg : 0 ≤ c := loopC_nonneg i.2.1.1.le
  have hc_le_H : c ≤ spineHorizon f u := by
    have hw := i.2.1.2.2
    have hle := i.2.2
    linarith
  have hh_c : c ∈ Icc (0 : ℝ) (spineHorizon f u) := ⟨hc_nonneg, hc_le_H⟩
  have hb_c := spineTime_inl_bounds hf h0 h1 hu hleft hh_c
  have ha := spineTime_inr_bounds hf i hy
  have hfc_eq : f bc = pathInf f i.val u := by
    rw [hb_c.2.2.1]
    unfold c loopC
    ring
  intro x hx
  by_cases hxu : x ≤ u
  · have hxI : x ∈ Icc i.val u := ⟨le_trans ha.1 hx.1, hxu⟩
    rw [hfc_eq]
    exact spine_pathInf_le hxI
  · have hux : u ≤ x := le_of_not_ge hxu
    by_cases hxb : x = bc
    · rw [hxb]
    · have hlt : x < bc := lt_of_le_of_ne hx.2 hxb
      have hgt := hb_c.2.2.2 x hux hlt
      rw [hfc_eq]
      have hfcb : f bc = f u - c := hb_c.2.2.1
      have hinf_c : f u - c = pathInf f i.val u := by unfold c loopC; ring
      linarith

private lemma continuousPartDist_inl_inl_le {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h h' : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u))
    (hh' : h' ∈ Icc (0 : ℝ) (spineHorizon f u)) (hle : h ≤ h') :
    continuousPartDist f (spineTime f u (.inl h)) (spineTime f u (.inl h')) =
      (spineLoopsOf u hf).trunk (.inl h') - (spineLoopsOf u hf).trunk (.inl h) := by
  let S := spineLoopsOf u hf
  let b := spineTime f u (.inl h)
  let b' := spineTime f u (.inl h')
  have hbb' : b ≤ b' := spineTime_inl_mono hf h0 h1 hu hleft hh hh' hle
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  have hb' := spineTime_inl_bounds hf h0 h1 hu hleft hh'
  have hmin : ∀ x ∈ Icc b b', f b' ≤ f x := by
    intro x hx
    by_cases hxb : x = b'
    · rw [hxb]
    · have hlt : x < b' := lt_of_le_of_ne hx.2 hxb
      have hfb' : f b' = f u - h' := hb'.2.2.1
      rw [hfb']
      exact (hb'.2.2.2 x (le_trans hb.1 hx.1) hlt).le
  have hcpd := spine_continuousPartDist_eq_of_right (f := f) hbb' hmin
  rw [hcpd, continuousPart_spineTime_inl hf h0 h1 hu hleft hh,
    continuousPart_spineTime_inl hf h0 h1 hu hleft hh']
  ring

private lemma continuousPartDist_inl_inr_ge {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u))
    (hc_le_h : loopC f u i.val ≤ h) :
    continuousPartDist f (spineTime f u (.inr (i, y))) (spineTime f u (.inl h)) =
      (spineLoopsOf u hf).trunk (.inl h) -
        (spineLoopsOf u hf).trunk (.inr (i, y)) := by
  let S := spineLoopsOf u hf
  let a := spineTime f u (.inr (i, y))
  let b := spineTime f u (.inl h)
  have ha := spineTime_inr_bounds hf i hy
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  have hab : a ≤ b := le_trans ha.2.1 hb.1
  have hmin : ∀ x ∈ Icc a b, f b ≤ f x := by
    intro x hx
    by_cases hxu : x ≤ u
    · rw [hb.2.2.1]
      have hle : f u - h ≤ pathInf f i.val u := by
        have hc_def : loopC f u i.val = f u - pathInf f i.val u := rfl
        linarith
      exact le_trans hle (spine_pathInf_le ⟨le_trans ha.1 hx.1, hxu⟩)
    · have hux : u ≤ x := le_of_not_ge hxu
      by_cases hxb : x = b
      · rw [hxb]
      · have hlt : x < b := lt_of_le_of_ne hx.2 hxb
        have hfb : f b = f u - h := hb.2.2.1
        rw [hfb]
        exact (hb.2.2.2 x hux hlt).le
  have hcpd := spine_continuousPartDist_eq_of_right (f := f) hab hmin
  rw [hcpd, continuousPart_spineTime_inr hf h0 h1 hu hleft i hy,
    continuousPart_spineTime_inl hf h0 h1 hu hleft hh]
  ring

private lemma continuousPartDist_inl_inr_lt {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u))
    (h_lt_c : h < loopC f u i.val) :
    continuousPartDist f (spineTime f u (.inr (i, y))) (spineTime f u (.inl h)) =
      (spineLoopsOf u hf).trunk (.inr (i, y)) -
        (spineLoopsOf u hf).trunk (.inl h) := by
  let S := spineLoopsOf u hf
  let a := spineTime f u (.inr (i, y))
  let b := spineTime f u (.inl h)
  let c := loopC f u i.val
  let bc := spineTime f u (.inl c)
  have hc_nonneg : 0 ≤ c := loopC_nonneg i.2.1.1.le
  have hc_le_H : c ≤ spineHorizon f u := by
    have hw := i.2.1.2.2
    have hle := i.2.2
    linarith
  have hh_c : c ∈ Icc (0 : ℝ) (spineHorizon f u) := ⟨hc_nonneg, hc_le_H⟩
  have ha := spineTime_inr_bounds hf i hy
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  have hbc_bounds := spineTime_inl_bounds hf h0 h1 hu hleft hh_c
  have hab : a ≤ b := le_trans ha.2.1 hb.1
  have hbbc : b ≤ bc := by
    have hle' : h ≤ c := h_lt_c.le
    have := spineTime_inl_mono hf h0 h1 hu hleft hh hh_c hle'
    simpa [b, bc] using this
  have ha_bc : a ≤ bc := le_trans hab hbbc
  have hmin : ∀ x ∈ Icc a bc, f bc ≤ f x := by
    simpa [a, c, bc] using spine_f_ge_inr_to_inl_c hf h0 h1 hu hleft i hy
  have hCa_bc : continuousPart f a = continuousPart f bc := by
    have hCa := continuousPart_spineTime_inr hf h0 h1 hu hleft i hy
    have hCbc := continuousPart_spineTime_inl hf h0 h1 hu hleft hh_c
    have htr : S.trunk (.inr (i, y)) = S.trunk (.inl c) := by
      simp [SpineLoops.trunk, S, c, spineLoopsOf]
    rw [hCa, hCbc, htr]
  have hcpd := spine_continuousPartDist_eq_of_subinterval (f := f) hab hbbc hmin hCa_bc
  rw [hcpd, continuousPart_spineTime_inl hf h0 h1 hu hleft hh,
    continuousPart_spineTime_inr hf h0 h1 hu hleft i hy]
  ring

private lemma continuousPartDist_inr_inr_le {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {i j : SpineIndex f u} {y y' : ℝ}
    (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) (hy' : 0 ≤ y' ∧ y' ≤ loopZ f u j.val)
    (hij : i.val ≤ j.val) :
    continuousPartDist f (spineTime f u (.inr (i, y))) (spineTime f u (.inr (j, y'))) =
      (spineLoopsOf u hf).trunk (.inr (i, y)) -
        (spineLoopsOf u hf).trunk (.inr (j, y')) := by
  let S := spineLoopsOf u hf
  let ai := spineTime f u (.inr (i, y))
  let aj := spineTime f u (.inr (j, y'))
  let ci := loopC f u i.val
  let bci := spineTime f u (.inl ci)
  have hci_nonneg : 0 ≤ ci := loopC_nonneg i.2.1.1.le
  have hci_le_H : ci ≤ spineHorizon f u := by
    have hw := i.2.1.2.2
    have hle := i.2.2
    linarith
  have hh_ci : ci ∈ Icc (0 : ℝ) (spineHorizon f u) := ⟨hci_nonneg, hci_le_H⟩
  have hai := spineTime_inr_bounds hf i hy
  have haj := spineTime_inr_bounds hf j hy'
  have hbci := spineTime_inl_bounds hf h0 h1 hu hleft hh_ci
  have hai_Icc : ai ∈ Icc i.val bci := ⟨hai.1, le_trans hai.2.1 hbci.1⟩
  have haj_Icc : aj ∈ Icc i.val bci := by
    refine ⟨le_trans hij haj.1, le_trans haj.2.1 hbci.1⟩
  have hmin : ∀ x ∈ Icc i.val bci, f bci ≤ f x := by
    simpa [ci, bci] using spine_f_ge_inl_c hf h0 h1 hu hleft i
  have hsub : uIcc ai aj ⊆ Icc i.val bci :=
    uIcc_subset_Icc hai_Icc haj_Icc
  have hCai_eq : continuousPart f ai = continuousPart f bci := by
    have hCai := continuousPart_spineTime_inr hf h0 h1 hu hleft i hy
    have hCbci := continuousPart_spineTime_inl hf h0 h1 hu hleft hh_ci
    have htr : S.trunk (.inr (i, y)) = S.trunk (.inl ci) := by
      simp [SpineLoops.trunk, S, ci, spineLoopsOf]
    rw [hCai, hCbci, htr]
  have hbdd : BddBelow (continuousPart f '' uIcc ai aj) := ⟨0, by
    rintro z ⟨v, _, rfl⟩
    exact measureReal_nonneg⟩
  have hne : (continuousPart f '' uIcc ai aj).Nonempty :=
    ⟨continuousPart f ai, ai, left_mem_uIcc, rfl⟩
  have hle_all : ∀ z ∈ continuousPart f '' uIcc ai aj, continuousPart f ai ≤ z := by
    rintro z ⟨v, hv, rfl⟩
    have hvI := hsub hv
    have hge := spine_continuousPart_le_of_right (f := f) (s := i.val) (v := v) (t := bci)
      hvI.1 hvI.2 hmin
    linarith [hge, hCai_eq]
  have hsInf : sInf (continuousPart f '' uIcc ai aj) = continuousPart f ai := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨ai, left_mem_uIcc, rfl⟩
    · exact le_csInf hne hle_all
  unfold continuousPartDist
  rw [hsInf]
  have hCai := continuousPart_spineTime_inr hf h0 h1 hu hleft i hy
  have hCaj := continuousPart_spineTime_inr hf h0 h1 hu hleft j hy'
  linarith [hCai, hCaj]


private lemma continuousPartDist_inl_inl {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h h' : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u))
    (hh' : h' ∈ Icc (0 : ℝ) (spineHorizon f u)) :
    continuousPartDist f (spineTime f u (.inl h)) (spineTime f u (.inl h')) =
      |(spineLoopsOf u hf).trunk (.inl h) - (spineLoopsOf u hf).trunk (.inl h')| := by
  let S := spineLoopsOf u hf
  change continuousPartDist f (spineTime f u (.inl h)) (spineTime f u (.inl h')) =
    |S.trunk (.inl h) - S.trunk (.inl h')|
  have : Countable (SpineIndex f u) := countable_spineIndex f u
  rcases le_total h h' with hle | hle
  · rw [continuousPartDist_inl_inl_le hf h0 h1 hu hleft hh hh' hle]
    have htr : S.trunk (.inl h) ≤ S.trunk (.inl h') :=
      spine_trunk_inl_mono S hh.1 hle
    rw [abs_of_nonpos (sub_nonpos.mpr htr)]
    ring
  · rw [continuousPartDist_comm f (spineTime f u (.inl h)) (spineTime f u (.inl h'))]
    rw [continuousPartDist_inl_inl_le hf h0 h1 hu hleft hh' hh hle]
    have htr : S.trunk (.inl h') ≤ S.trunk (.inl h) :=
      spine_trunk_inl_mono S hh'.1 hle
    rw [abs_of_nonneg (sub_nonneg.mpr htr)]

private lemma continuousPartDist_inl_inr {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (i : SpineIndex f u) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u)) :
    continuousPartDist f (spineTime f u (.inl h)) (spineTime f u (.inr (i, y))) =
      |(spineLoopsOf u hf).trunk (.inl h) - (spineLoopsOf u hf).trunk (.inr (i, y))| := by
  let S := spineLoopsOf u hf
  change continuousPartDist f (spineTime f u (.inl h)) (spineTime f u (.inr (i, y))) =
    |S.trunk (.inl h) - S.trunk (.inr (i, y))|
  let c := loopC f u i.val
  have hc_nonneg : 0 ≤ c := loopC_nonneg i.2.1.1.le
  have : Countable (SpineIndex f u) := countable_spineIndex f u
  have htr_inr : S.trunk (.inr (i, y)) = S.trunk (.inl c) := by
    simp [SpineLoops.trunk, S, c, spineLoopsOf]
  rcases lt_or_ge h c with hlt | hge
  · rw [continuousPartDist_comm f (spineTime f u (.inl h)) (spineTime f u (.inr (i, y)))]
    rw [continuousPartDist_inl_inr_lt hf h0 h1 hu hleft i hy hh hlt]
    change S.trunk (.inr (i, y)) - S.trunk (.inl h) =
      |S.trunk (.inl h) - S.trunk (.inr (i, y))|
    have htr : S.trunk (.inl h) ≤ S.trunk (.inr (i, y)) := by
      rw [htr_inr]
      exact spine_trunk_inl_mono S hh.1 hlt.le
    rw [abs_of_nonpos (sub_nonpos.mpr htr)]
    ring
  · rw [continuousPartDist_comm f (spineTime f u (.inl h)) (spineTime f u (.inr (i, y)))]
    rw [continuousPartDist_inl_inr_ge hf h0 h1 hu hleft i hy hh hge]
    change S.trunk (.inl h) - S.trunk (.inr (i, y)) =
      |S.trunk (.inl h) - S.trunk (.inr (i, y))|
    have htr : S.trunk (.inr (i, y)) ≤ S.trunk (.inl h) := by
      rw [htr_inr]
      exact spine_trunk_inl_mono S hc_nonneg hge
    rw [abs_of_nonneg (sub_nonneg.mpr htr)]

private lemma continuousPartDist_inr_inr {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {i j : SpineIndex f u} {y y' : ℝ}
    (hy : 0 ≤ y ∧ y ≤ loopZ f u i.val) (hy' : 0 ≤ y' ∧ y' ≤ loopZ f u j.val) :
    continuousPartDist f (spineTime f u (.inr (i, y))) (spineTime f u (.inr (j, y'))) =
      |(spineLoopsOf u hf).trunk (.inr (i, y)) -
        (spineLoopsOf u hf).trunk (.inr (j, y'))| := by
  let S := spineLoopsOf u hf
  change continuousPartDist f (spineTime f u (.inr (i, y))) (spineTime f u (.inr (j, y'))) =
    |S.trunk (.inr (i, y)) - S.trunk (.inr (j, y'))|
  have : Countable (SpineIndex f u) := countable_spineIndex f u
  have htr_i : S.trunk (.inr (i, y)) = S.trunk (.inl (loopC f u i.val)) := by
    simp [SpineLoops.trunk, S, spineLoopsOf]
  have htr_j : S.trunk (.inr (j, y')) = S.trunk (.inl (loopC f u j.val)) := by
    simp [SpineLoops.trunk, S, spineLoopsOf]
  rcases le_total i.val j.val with hij | hji
  · rw [continuousPartDist_inr_inr_le hf h0 h1 hu hleft hy hy' hij]
    have htr : S.trunk (.inr (j, y')) ≤ S.trunk (.inr (i, y)) := by
      rcases eq_or_lt_of_le hij with heq | hlt
      · have hsub : i = j := Subtype.ext heq
        subst j
        exact le_rfl
      · have hleC : loopC f u j.val + loopW f u j.val ≤ loopC f u i.val :=
          loopC_add_loopW_le_of_lt hlt j.2.1.1.le
        have hw_j : 0 < loopW f u j.val := j.2.1.2.2
        have hle_c : loopC f u j.val ≤ loopC f u i.val := by linarith
        have hc_j_nonneg : 0 ≤ loopC f u j.val := loopC_nonneg j.2.1.1.le
        rw [htr_i, htr_j]
        exact spine_trunk_inl_mono S hc_j_nonneg hle_c
    rw [abs_of_nonneg (sub_nonneg.mpr htr)]
  · rw [continuousPartDist_comm f (spineTime f u (.inr (i, y)))
      (spineTime f u (.inr (j, y')))]
    rw [continuousPartDist_inr_inr_le hf h0 h1 hu hleft hy' hy hji]
    have htr : S.trunk (.inr (i, y)) ≤ S.trunk (.inr (j, y')) := by
      rcases eq_or_lt_of_le hji with heq | hlt
      · have hsub : j = i := Subtype.ext heq
        subst i
        exact le_rfl
      · have hleC : loopC f u i.val + loopW f u i.val ≤ loopC f u j.val :=
          loopC_add_loopW_le_of_lt hlt i.2.1.1.le
        have hw_i : 0 < loopW f u i.val := i.2.1.2.2
        have hle_c : loopC f u i.val ≤ loopC f u j.val := by linarith
        have hc_i_nonneg : 0 ≤ loopC f u i.val := loopC_nonneg i.2.1.1.le
        rw [htr_i, htr_j]
        exact spine_trunk_inl_mono S hc_i_nonneg hle_c
    rw [abs_of_nonpos (sub_nonpos.mpr htr)]
    ring

private lemma continuousPartDist_spineTime {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u) :
    ∀ p q, (spineLoopsOf u hf).Valid (spineHorizon f u) p →
      (spineLoopsOf u hf).Valid (spineHorizon f u) q →
      continuousPartDist f (spineTime f u p) (spineTime f u q) =
        |(spineLoopsOf u hf).trunk p - (spineLoopsOf u hf).trunk q| := by
  intro p q hp hq
  cases p with
  | inl h =>
      cases q with
      | inl h' =>
          have hh : h ∈ Icc (0 : ℝ) (spineHorizon f u) := by
            simpa [SpineLoops.Valid, Set.mem_Icc] using hp
          have hh' : h' ∈ Icc (0 : ℝ) (spineHorizon f u) := by
            simpa [SpineLoops.Valid, Set.mem_Icc] using hq
          exact continuousPartDist_inl_inl hf h0 h1 hu hleft hh hh'
      | inr iy =>
          obtain ⟨i, y⟩ := iy
          have hh : h ∈ Icc (0 : ℝ) (spineHorizon f u) := by
            simpa [SpineLoops.Valid, Set.mem_Icc] using hp
          have hy : 0 ≤ y ∧ y ≤ loopZ f u i.val := by
            simpa [SpineLoops.Valid, spineLoopsOf] using hq
          exact continuousPartDist_inl_inr hf h0 h1 hu hleft i hy hh
  | inr iy =>
      obtain ⟨i, y⟩ := iy
      have hy : 0 ≤ y ∧ y ≤ loopZ f u i.val := by
        simpa [SpineLoops.Valid, spineLoopsOf] using hp
      cases q with
      | inl h =>
          have hh : h ∈ Icc (0 : ℝ) (spineHorizon f u) := by
            simpa [SpineLoops.Valid, Set.mem_Icc] using hq
          rw [continuousPartDist_comm f (spineTime f u (.inr (i, y)))
            (spineTime f u (.inl h))]
          rw [continuousPartDist_inl_inr hf h0 h1 hu hleft i hy hh, abs_sub_comm]
      | inr jy =>
          obtain ⟨j, y'⟩ := jy
          have hy' : 0 ≤ y' ∧ y' ≤ loopZ f u j.val := by
            simpa [SpineLoops.Valid, spineLoopsOf] using hq
          exact continuousPartDist_inr_inr hf h0 h1 hu hleft hy hy'


private lemma residual_spineTime_of_mem {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (p : ℝ ⊕ (SpineIndex f u) × ℝ)
    (hp : (spineLoopsOf u hf).Valid (spineHorizon f u) p) {r : I}
    (hr : r ∈ SpineIndexSet f u) :
    residual f r (spineTime f u p) =
      (spineLoopsOf u hf).position ⟨r, hr⟩ p := by
  cases p with
  | inl h =>
      have hh : h ∈ Icc (0 : ℝ) (spineHorizon f u) := by
        simpa [SpineLoops.Valid, Set.mem_Icc] using hp
      exact residual_spineTime_inl_of_mem hf h0 h1 hu hleft hh hr
  | inr iy =>
      obtain ⟨i, y⟩ := iy
      have hy : 0 ≤ y ∧ y ≤ loopZ f u i.val := by
        simpa [SpineLoops.Valid, spineLoopsOf] using hp
      exact residual_spineTime_inr_of_mem hf i hy hr

private lemma residual_spineTime_of_not_mem {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (p : ℝ ⊕ (SpineIndex f u) × ℝ)
    (hp : (spineLoopsOf u hf).Valid (spineHorizon f u) p) {r : I}
    (hr : r ∉ SpineIndexSet f u) :
    residual f r (spineTime f u p) = residual f r u := by
  cases p with
  | inl h =>
      have hh : h ∈ Icc (0 : ℝ) (spineHorizon f u) := by
        simpa [SpineLoops.Valid, Set.mem_Icc] using hp
      exact residual_spineTime_inl_of_not_mem hf h0 h1 hu hleft hh hr
  | inr iy =>
      obtain ⟨i, y⟩ := iy
      have hy : 0 ≤ y ∧ y ≤ loopZ f u i.val := by
        simpa [SpineLoops.Valid, spineLoopsOf] using hp
      exact residual_spineTime_inr_of_not_mem hf hu i hy hr

private lemma spine_pathLabelVar_eq {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u) :
    ∀ p q, (spineLoopsOf u hf).Valid (spineHorizon f u) p →
      (spineLoopsOf u hf).Valid (spineHorizon f u) q →
      pathLabelVar (1 / 3) f (spineTime f u p) (spineTime f u q) =
        (spineLoopsOf u hf).labelVar p q := by
  intro p q hp hq
  let R : I → ℝ := fun r =>
    |residual f r (spineTime f u p) - residual f r (spineTime f u q)| -
      |residual f r (spineTime f u p) - residual f r (spineTime f u q)| ^ 2 /
        (f r - Function.leftLim f r)
  let G : SpineIndex f u → ℝ := fun i =>
    |(spineLoopsOf u hf).position i p - (spineLoopsOf u hf).position i q| -
      |(spineLoopsOf u hf).position i p - (spineLoopsOf u hf).position i q| ^ 2 /
        ((spineLoopsOf u hf).w i + (spineLoopsOf u hf).z i)
  have hR_zero : ∀ r ∉ SpineIndexSet f u, R r = 0 := by
    intro r hr
    have h1' := residual_spineTime_of_not_mem hf h0 h1 hu hleft p hp hr
    have h2' := residual_spineTime_of_not_mem hf h0 h1 hu hleft q hq hr
    change |residual f r (spineTime f u p) - residual f r (spineTime f u q)| -
      |residual f r (spineTime f u p) - residual f r (spineTime f u q)| ^ 2 /
        (f r - Function.leftLim f r) = 0
    rw [h1', h2']
    simp
  have hRG : ∀ i : SpineIndex f u, R i.val = G i := by
    intro i
    have h1' := residual_spineTime_of_mem hf h0 h1 hu hleft p hp i.2
    have h2' := residual_spineTime_of_mem hf h0 h1 hu hleft q hq i.2
    have hden : f i.val - Function.leftLim f i.val =
        (spineLoopsOf u hf).w i + (spineLoopsOf u hf).z i := by
      simp [spineLoopsOf, loopW, loopZ]
    change |residual f i.val (spineTime f u p) - residual f i.val (spineTime f u q)| -
      |residual f i.val (spineTime f u p) - residual f i.val (spineTime f u q)| ^ 2 /
        (f i.val - Function.leftLim f i.val) = G i
    rw [h1', h2', hden]
  have hsupp : Function.support R ⊆ SpineIndexSet f u := by
    intro r hr
    by_contra hnot
    exact hr (hR_zero r hnot)
  have htsum_R : (∑' r : I, R r) = ∑' i : SpineIndex f u, R i.val :=
    (tsum_subtype_eq_of_support_subset (s := SpineIndexSet f u) hsupp).symm
  have htsum_RG : (∑' i : SpineIndex f u, R i.val) = ∑' i : SpineIndex f u, G i :=
    tsum_congr hRG
  have hcpd := continuousPartDist_spineTime hf h0 h1 hu hleft p q hp hq
  have hRfun : (fun r : I =>
      |residual f r (spineTime f u p) - residual f r (spineTime f u q)| -
        |residual f r (spineTime f u p) - residual f r (spineTime f u q)| ^ 2 /
          (f r - Function.leftLim f r)) = R := rfl
  unfold pathLabelVar SpineLoops.labelVar
  rw [hRfun]
  have hGsum : (∑' r : SpineIndex f u,
      (|(spineLoopsOf u hf).position r p - (spineLoopsOf u hf).position r q| -
        ((spineLoopsOf u hf).position r p - (spineLoopsOf u hf).position r q) ^ 2 /
          ((spineLoopsOf u hf).w r + (spineLoopsOf u hf).z r))) =
      ∑' i : SpineIndex f u, G i := by
    apply tsum_congr
    intro i
    simp [G]
  rw [hGsum, htsum_R, htsum_RG, hcpd]
  ring


private lemma pathLabelVar_eq_zero_of_samePoint_first {f : D 1 ℝ} (hf : RegularExcursion f)
    {a b : I} (hab : a ≤ b) (hval : f a = f b)
    (hmin : ∀ t : I, a ≤ t → t ≤ b → f a ≤ f t) :
    pathLabelVar (1 / 3) f a b = 0 := by
  have hno : NoNegJump f := hf.leftLim_le
  have hpath_ab : pathInf f a b = f a := by
    apply le_antisymm
    · have := spine_pathInf_le (f := f) (s := a) (t := b) (u := b) ⟨hab, le_rfl⟩
      simpa [hval] using this
    · exact spine_le_pathInf hab fun t ht => hmin t ht.1 ht.2
  have hR_eq : ∀ r : I, residual f r a = residual f r b := by
    intro r
    by_cases hra : r ≤ a
    · have hrb : r ≤ b := le_trans hra hab
      have hpath : pathInf f r b = pathInf f r a := by
        rw [spine_pathInf_split hra hab, hpath_ab]
        exact min_eq_left (spine_pathInf_le (f := f) (s := r) (t := a) (u := a) ⟨hra, le_rfl⟩)
      rw [spine_residual_eq_posPart hno hra, spine_residual_eq_posPart hno hrb, hpath]
    · have har : a < r := lt_of_not_ge hra
      have hRa : residual f r a = 0 := spine_residual_eq_zero_of_lt har
      have hRb : residual f r b = 0 := by
        by_cases hbr : b < r
        · exact spine_residual_eq_zero_of_lt hbr
        · have hrb : r ≤ b := le_of_not_gt hbr
          have hpath : pathInf f r b = f a := by
            apply le_antisymm
            · have := spine_pathInf_le (f := f) (s := r) (t := b) (u := b) ⟨hrb, le_rfl⟩
              simpa [hval] using this
            · exact spine_le_pathInf hrb fun t ht => hmin t (le_trans har.le ht.1) ht.2
          have hleft_ge : f a ≤ Function.leftLim f r := by
            have hnebot : NeBot (𝓝[<] r) :=
              spine_nhdsLT_neBot_of_pos_path (lt_of_le_of_lt bot_le har)
            let _ := hnebot
            have hev : ∀ᶠ s in 𝓝[<] r, f a ≤ f s := by
              filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds har),
                self_mem_nhdsWithin] with s has hsr
              exact hmin s has.le (le_trans hsr.le hrb)
            exact ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim r) hev
          rw [spine_residual_eq_posPart hno hrb, hpath]
          exact max_eq_right (sub_nonpos.mpr hleft_ge)
      rw [hRa, hRb]
  have hsum_eq : (∑' r : I, residual f r a) = ∑' r : I, residual f r b :=
    tsum_congr hR_eq
  have hCa : continuousPart f a = continuousPart f b := by
    rw [hf.continuousPart_eq_sub_tsum a, hf.continuousPart_eq_sub_tsum b, hval, hsum_eq]
  have hcpd : continuousPartDist f a b = 0 := by
    have hhmin : ∀ x ∈ Icc a b, f b ≤ f x := by
      intro x hx
      rw [← hval]
      exact hmin x hx.1 hx.2
    rw [spine_continuousPartDist_eq_of_right hab hhmin]
    linarith
  have hterm_zero : ∀ r : I,
      |residual f r a - residual f r b| -
        |residual f r a - residual f r b| ^ 2 / (f r - Function.leftLim f r) = 0 := by
    intro r
    rw [hR_eq r]
    simp
  have hsum0 : (∑' r : I, (|residual f r a - residual f r b| - |residual f r a - residual f r b| ^ 2 / (f r - Function.leftLim f r))) = 0 := by
    have : (fun r : I => |residual f r a - residual f r b| -
        |residual f r a - residual f r b| ^ 2 / (f r - Function.leftLim f r)) =
        fun _ => (0 : ℝ) := funext hterm_zero
    rw [this]
    simp
  unfold pathLabelVar
  rw [hsum0, hcpd]
  norm_num

private lemma pathLabelVar_eq_zero_of_samePoint_second {f : D 1 ℝ} (hf : RegularExcursion f)
    {a b : I} (hll : Function.leftLim f a < f a) (hab : a < b)
    (hval : f b = Function.leftLim f a)
    (hmin : ∀ t : I, a ≤ t → t < b → Function.leftLim f a < f t) :
    pathLabelVar (1 / 3) f a b = 0 := by
  have hno : NoNegJump f := hf.leftLim_le
  let x := f a - Function.leftLim f a
  have hxpos : 0 < x := sub_pos.mpr hll
  have hpath_ab : pathInf f a b = Function.leftLim f a := by
    apply le_antisymm
    · have := spine_pathInf_le (f := f) (s := a) (t := b) (u := b) ⟨hab.le, le_rfl⟩
      rwa [hval] at this
    · apply spine_le_pathInf hab.le
      intro t ht
      by_cases htb : t = b
      · rw [htb, hval]
      · exact (hmin t ht.1 (lt_of_le_of_ne ht.2 htb)).le
  have hdiff : ∀ r : I, residual f r a - residual f r b = if r = a then x else 0 := by
    intro r
    by_cases hra : r = a
    · subst r
      have hRa : residual f a a = x := by
        rw [spine_residual_eq_posPart hno le_rfl, spine_pathInf_self]
        unfold x
        exact max_eq_left (le_of_lt (sub_pos.mpr hll))
      have hRb : residual f a b = 0 := by
        rw [spine_residual_eq_posPart hno hab.le, hpath_ab]
        exact max_eq_right (by linarith)
      rw [hRa, hRb, ite_eq_left rfl]
      simp
    · rw [ite_eq_right hra]
      rcases lt_or_gt_of_ne hra with hlt | hgt
      · have hrb : r ≤ b := le_trans hlt.le hab.le
        have hpath : pathInf f r b = pathInf f r a := by
          rw [spine_pathInf_split hlt.le hab.le, hpath_ab]
          exact min_eq_left (spine_pathInf_le_leftLim hlt)
        rw [spine_residual_eq_posPart hno hlt.le, spine_residual_eq_posPart hno hrb, hpath,
          sub_self]
      · have hRa : residual f r a = 0 := spine_residual_eq_zero_of_lt hgt
        have hRb : residual f r b = 0 := by
          by_cases hbr : b < r
          · exact spine_residual_eq_zero_of_lt hbr
          · have hrb : r ≤ b := le_of_not_gt hbr
            have hpath : pathInf f r b = Function.leftLim f a := by
              apply le_antisymm
              · have := spine_pathInf_le (f := f) (s := r) (t := b) (u := b) ⟨hrb, le_rfl⟩
                rwa [hval] at this
              · apply spine_le_pathInf hrb
                intro t ht
                by_cases htb : t = b
                · rw [htb, hval]
                · exact (hmin t (le_trans hgt.le ht.1) (lt_of_le_of_ne ht.2 htb)).le
            have hleft_ge : Function.leftLim f a ≤ Function.leftLim f r := by
              have hrpos : (0 : I) < r := lt_of_le_of_lt bot_le (lt_of_le_of_lt bot_le hgt)
              have hnebot : NeBot (𝓝[<] r) := spine_nhdsLT_neBot_of_pos_path hrpos
              let _ := hnebot
              have hev : ∀ᶠ s in 𝓝[<] r, Function.leftLim f a ≤ f s := by
                filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt),
                  self_mem_nhdsWithin] with s hgs hsr
                have hsb : s < b := lt_of_lt_of_le hsr hrb
                exact (hmin s hgs.le hsb).le
              exact ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim r) hev
            rw [spine_residual_eq_posPart hno hrb, hpath]
            exact max_eq_right (sub_nonpos.mpr hleft_ge)
        rw [hRa, hRb, sub_self]
  have hsum_diff : (∑' r : I, residual f r a) - (∑' r : I, residual f r b) = x := by
    have hsum_a := NoNegJump.summable_residual hno a
    have hsum_b := NoNegJump.summable_residual hno b
    rw [← hsum_a.tsum_sub hsum_b]
    rw [tsum_eq_single a]
    · rw [hdiff a, ite_eq_left rfl]
    · intro r hra
      rw [hdiff r, ite_eq_right hra]
  have hCa : continuousPart f a = continuousPart f b := by
    rw [hf.continuousPart_eq_sub_tsum a, hf.continuousPart_eq_sub_tsum b]
    have hx_eq : f a - f b = x := by
      unfold x
      rw [hval]
    linarith
  have hcpd : continuousPartDist f a b = 0 := by
    have hhmin : ∀ t ∈ Icc a b, f b ≤ f t := by
      intro t ht
      by_cases htb : t = b
      · rw [htb]
      · have hlt : t < b := lt_of_le_of_ne ht.2 htb
        have := (hmin t ht.1 hlt).le
        simpa [hval] using this
    rw [spine_continuousPartDist_eq_of_right hab.le hhmin]
    linarith
  have hterm_zero : ∀ r : I,
      |residual f r a - residual f r b| -
        |residual f r a - residual f r b| ^ 2 / (f r - Function.leftLim f r) = 0 := by
    intro r
    rw [hdiff r]
    by_cases hra : r = a
    · rw [hra, ite_eq_left rfl]
      change |x| - |x| ^ 2 / x = 0
      rw [abs_of_pos hxpos]
      field_simp [ne_of_gt hxpos]
      ring
    · rw [ite_eq_right hra]
      simp
  have hsum0 : (∑' r : I, (|residual f r a - residual f r b| - |residual f r a - residual f r b| ^ 2 / (f r - Function.leftLim f r))) = 0 := by
    have : (fun r : I => |residual f r a - residual f r b| -
        |residual f r a - residual f r b| ^ 2 / (f r - Function.leftLim f r)) =
        fun _ => (0 : ℝ) := funext hterm_zero
    rw [this]
    simp
  unfold pathLabelVar
  rw [hsum0, hcpd]
  norm_num


private lemma leftLim_zero_path (f : D 1 ℝ) : Function.leftLim f 0 = f 0 :=
  leftLim_eq_of_isBot (fun b : I => b.2.1)

private lemma spineTime_inl_gt_of_pos {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (spineHorizon f u)) (hpos : 0 < h) :
    u < spineTime f u (.inl h) := by
  let b := spineTime f u (.inl h)
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
  refine lt_of_le_of_ne hb.1 ?_
  intro hbu
  have : f u = f b := by rw [hbu]
  linarith [hb.2.2.1]

private lemma exists_separatingPair_of_not_mem_gaps {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    {h : ℝ} (hh0 : 0 ≤ h) (hhH : h ≤ spineHorizon f u)
    (hgap : h ∉ (spineLoopsOf u hf).gaps) :
    ∃ a, SeparatingPair f a u (spineTime f u (.inl h)) ∧
      pathLabelVar (1 / 3) f a (spineTime f u (.inl h)) = 0 := by
  have hHspec := spineHorizon_spec hf h0 h1 hu hleft
  by_cases hzero : h = 0
  · subst h
    refine ⟨u, ?_, ?_⟩
    · rw [spineTime_inl_zero hf h0 h1 hu hleft]
      exact ⟨le_rfl, le_rfl, Or.inl (Or.inl ⟨rfl, fun t h1 h2 => by
        rw [le_antisymm h2 h1]⟩)⟩
    · rw [spineTime_inl_zero hf h0 h1 hu hleft]
      exact pathLabelVar_eq_zero_of_samePoint_first hf le_rfl rfl (fun t h1 h2 => by
        rw [le_antisymm h2 h1])
  · have hpos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hzero)
    let b := spineTime f u (.inl h)
    let ℓ := f u - h
    have hh : h ∈ Icc (0 : ℝ) (spineHorizon f u) := ⟨hh0, hhH⟩
    have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh
    have hℓpos : 0 < ℓ := by
      dsimp [ℓ]
      linarith [hHspec.2.1]
    have hℓ_lt_fu : ℓ < f u := by dsimp [ℓ]; linarith
    have hb_gt_u : u < b := spineTime_inl_gt_of_pos hf h0 h1 hu hleft hh hpos
    let A : Set I := {s : I | s < u ∧ f s < ℓ}
    have hAne : A.Nonempty := by
      refine ⟨0, h0, ?_⟩
      rw [hf.zero]
      exact hℓpos
    have hAbdd : BddAbove A := ⟨u, fun s hs => hs.1.le⟩
    let a₀ := sSup A
    have hnebot_u : NeBot (𝓝[<] u) := spine_nhdsLT_neBot_of_pos_path h0
    let _ := hnebot_u
    have hleft_tend : Tendsto f (𝓝[<] u) (𝓝 (f u)) := by
      have := (isCadlag f).tendsto_nhdsLT_leftLim u
      simpa [hu] using this
    have hev : ∀ᶠ s in 𝓝[<] u, ℓ < f s :=
      hleft_tend.eventually (Ioi_mem_nhds hℓ_lt_fu)
    obtain ⟨s0, hs0u, hs0sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).mp hev
    have hbound_s0 : ∀ s ∈ A, s ≤ s0 := by
      intro s hs
      by_contra hnot
      have hs0s : s0 < s := lt_of_not_ge hnot
      have hgt : ℓ < f s := hs0sub ⟨hs0s, hs.1⟩
      linarith [hs.2, hgt]
    have ha0_lt_u : a₀ < u := lt_of_le_of_lt (csSup_le hAne hbound_s0) hs0u
    have hfa_ge : ℓ ≤ f a₀ := by
      by_contra hnot
      have hfa_lt : f a₀ < ℓ := lt_of_not_ge hnot
      have hnebot : NeBot (𝓝[>] a₀) := nhdsGT_neBot_of_exists_gt ⟨u, ha0_lt_u⟩
      let _ := hnebot
      have hcont : ContinuousWithinAt f (Ioi a₀) a₀ := (isCadlag f).isRightContinuous a₀
      have hev' : ∀ᶠ t in 𝓝[>] a₀, a₀ < t ∧ t < u ∧ f t < ℓ := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha0_lt_u),
          hcont.tendsto.eventually (Iio_mem_nhds hfa_lt)] with t hat htu hft
        exact ⟨hat, htu, hft⟩
      obtain ⟨t, hat, htu, hft⟩ := hev'.exists
      have hmemA : t ∈ A := ⟨htu, hft⟩
      have hle : t ≤ a₀ := le_csSup hAbdd hmemA
      exact (not_lt_of_ge hle) hat
    have hleft_le : Function.leftLim f a₀ ≤ ℓ := by
      by_cases ha0_zero : a₀ = 0
      · rw [ha0_zero, leftLim_zero_path f, hf.zero]
        exact le_of_lt hℓpos
      · have ha0_pos : (0 : I) < a₀ := unitInterval.pos_iff_ne_zero.mpr ha0_zero
        have hnebot0 : NeBot (𝓝[<] a₀) := spine_nhdsLT_neBot_of_pos_path ha0_pos
        let _ := hnebot0
        obtain ⟨w, _hwmono, hwtend, hwA⟩ := exists_seq_tendsto_sSup hAne hAbdd
        have hw_lt : ∀ n, w n < a₀ := by
          intro n
          have hle : w n ≤ a₀ := le_csSup hAbdd (hwA n)
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hfa_lt : f a₀ < ℓ := by rw [← heq]; exact (hwA n).2
          linarith
        have hwithin : Tendsto w atTop (𝓝[<] a₀) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨hwtend, Eventually.of_forall hw_lt⟩
        have hlim : Tendsto (fun n => f (w n)) atTop (𝓝 (Function.leftLim f a₀)) :=
          ((isCadlag f).tendsto_nhdsLT_leftLim a₀).comp hwithin
        exact le_of_tendsto hlim (Eventually.of_forall fun n => (hwA n).2.le)
    have hge_to_u : ∀ t : I, a₀ ≤ t → t ≤ u → ℓ ≤ f t := by
      intro t hat htu
      by_cases htu_eq : t = u
      · rw [htu_eq]
        linarith
      · have htu_lt : t < u := lt_of_le_of_ne htu htu_eq
        by_cases hta : t = a₀
        · rw [hta]
          exact hfa_ge
        · have hgt : a₀ < t := lt_of_le_of_ne hat (Ne.symm hta)
          by_contra hnot
          have hmemA : t ∈ A := ⟨htu_lt, lt_of_not_ge hnot⟩
          have hle : t ≤ a₀ := le_csSup hAbdd hmemA
          exact (not_lt_of_ge hle) hgt
    have hge_to_b : ∀ t : I, a₀ ≤ t → t ≤ b → ℓ ≤ f t := by
      intro t hat htb
      by_cases htu : t ≤ u
      · exact hge_to_u t hat htu
      · have hut : u ≤ t := le_of_not_ge htu
        by_cases htbeq : t = b
        · rw [htbeq, hb.2.2.1]
        · have hlt : t < b := lt_of_le_of_ne htb htbeq
          exact (hb.2.2.2 t hut hlt).le
    have hgap_i : ∀ i : SpineIndex f u,
        h ∉ Ioo (loopC f u i.val) (loopC f u i.val + loopW f u i.val) := by
      intro i hm
      apply hgap
      rw [SpineLoops.gaps]
      exact Set.mem_iUnion.mpr ⟨i, by simpa [spineLoopsOf] using hm⟩
    by_cases hcont_eq : Function.leftLim f a₀ = f a₀
    · have hfa_eq : f a₀ = ℓ := le_antisymm (by linarith) hfa_ge
      have hmin : ∀ t : I, a₀ ≤ t → t ≤ b → f a₀ ≤ f t := by
        intro t hat htb
        rw [hfa_eq]
        exact hge_to_b t hat htb
      refine ⟨a₀, ?_, ?_⟩
      · refine ⟨ha0_lt_u.le, hb.1, Or.inl (Or.inl ⟨?_, hmin⟩)⟩
        rw [hfa_eq, hb.2.2.1]
      · exact pathLabelVar_eq_zero_of_samePoint_first hf (le_trans ha0_lt_u.le hb.1) (by
          rw [hfa_eq, hb.2.2.1]) hmin
    · have hll : Function.leftLim f a₀ < f a₀ := by
        exact lt_of_le_of_ne (hf.leftLim_le a₀) hcont_eq
      by_cases hlim_eq : Function.leftLim f a₀ = ℓ
      · have ha0_b : a₀ < b := lt_trans ha0_lt_u hb_gt_u
        have hfb_eq : f b = Function.leftLim f a₀ := by
          rw [hb.2.2.1, hlim_eq]
        have hstrict : ∀ t : I, a₀ ≤ t → t < b →
            Function.leftLim f a₀ < f t := by
          intro t hat htb
          have hge : ℓ ≤ f t := hge_to_b t hat htb.le
          rw [hlim_eq]
          refine lt_of_le_of_ne hge ?_
          intro hft_eq
          have hll' : ℓ < f a₀ := by simpa [hlim_eq] using hll
          have ha0_lt_t : a₀ < t := by
            refine lt_of_le_of_ne hat ?_
            intro hta
            have : f a₀ = ℓ := by rw [hta, ← hft_eq]
            linarith
          have htlt1 : t < (1 : I) := lt_of_lt_of_le htb hb.2.1
          have hloc : IsLocalMin f t := by
            change ∀ᶠ s in 𝓝 t, f t ≤ f s
            filter_upwards [Ioo_mem_nhds ha0_lt_t htb] with s hs
            rw [← hft_eq]
            exact hge_to_b s hs.1.le hs.2.le
          exact (hf.leftLim_ne_localMin a₀ t hll ha0_lt_t htlt1 hloc)
            (hft_eq.symm.trans hlim_eq.symm)
        refine ⟨a₀, ?_, ?_⟩
        · refine ⟨ha0_lt_u.le, hb.1, Or.inl (Or.inr ⟨hll, ha0_b, hfb_eq, hstrict⟩)⟩
        · exact pathLabelVar_eq_zero_of_samePoint_second hf hll ha0_b hfb_eq hstrict
      · have hlim_lt : Function.leftLim f a₀ < ℓ :=
          lt_of_le_of_ne hleft_le hlim_eq
        by_cases hfa_eq : f a₀ = ℓ
        · have hll' : Function.leftLim f a₀ < f a₀ := by linarith
          obtain ⟨q, ha0q, hqu, hfq⟩ := hf.exists_lt_after a₀ hll' u ha0_lt_u
          have hge : ℓ ≤ f q := hge_to_u q ha0q.le hqu.le
          linarith
        · have hfa_gt : ℓ < f a₀ := lt_of_le_of_ne hfa_ge (Ne.symm hfa_eq)
          have hw_pos : 0 < loopW f u a₀ := by
            have hinf_ge : ℓ ≤ pathInf f a₀ u := by
              apply spine_le_pathInf ha0_lt_u.le
              intro t ht
              exact hge_to_u t ht.1 ht.2
            unfold loopW
            linarith
          have hactive : spineActive f u a₀ := ⟨ha0_lt_u, hll, hw_pos⟩
          have hinf_ge : ℓ ≤ pathInf f a₀ u := by
            apply spine_le_pathInf ha0_lt_u.le
            intro t ht
            exact hge_to_u t ht.1 ht.2
          have hc_le_h : loopC f u a₀ ≤ h := by
            unfold loopC
            linarith [hinf_ge, show ℓ = f u - h from rfl]
          have hcw_gt : h < loopC f u a₀ + loopW f u a₀ := by
            rw [loopC_add_loopW]
            linarith [hlim_lt, show ℓ = f u - h from rfl]
          have hc_eq_h : loopC f u a₀ = h := by
            by_contra hcne
            have hc_lt_h : loopC f u a₀ < h := lt_of_le_of_ne hc_le_h hcne
            have hmem_gap : h ∈ Ioo (loopC f u a₀) (loopC f u a₀ + loopW f u a₀) :=
              ⟨hc_lt_h, hcw_gt⟩
            by_cases hmem : a₀ ∈ SpineIndexSet f u
            · exact hgap_i ⟨a₀, hmem⟩ hmem_gap
            · have hHle : spineHorizon f u ≤ loopC f u a₀ := by
                have hHnot := hHspec.2.2 a₀ hactive
                have hnotle : ¬ loopC f u a₀ + loopW f u a₀ ≤ spineHorizon f u := by
                  intro hle
                  exact hmem ⟨hactive, hle⟩
                by_contra hlt_not
                exact hHnot ⟨lt_of_not_ge hlt_not, lt_of_not_ge hnotle⟩
              linarith
          have hinf_eq : pathInf f a₀ u = ℓ := by
            have hc_def : loopC f u a₀ = f u - pathInf f a₀ u := rfl
            linarith
          obtain ⟨a, haIcc, hfa⟩ := pathInf_attained hf ha0_lt_u.le
          have ha_le_u : a ≤ u := haIcc.2
          have ha0_le_a : a₀ ≤ a := haIcc.1
          have hfa_eq_ℓ : f a = ℓ := by rw [hfa, hinf_eq]
          have hmin : ∀ t : I, a ≤ t → t ≤ b → f a ≤ f t := by
            intro t hat htb
            rw [hfa_eq_ℓ]
            exact hge_to_b t (le_trans ha0_le_a hat) htb
          refine ⟨a, ?_, ?_⟩
          · refine ⟨ha_le_u, hb.1, Or.inl (Or.inl ⟨?_, hmin⟩)⟩
            rw [hfa_eq_ℓ, hb.2.2.1]
          · exact pathLabelVar_eq_zero_of_samePoint_first hf (le_trans ha_le_u hb.1) (by
              rw [hfa_eq_ℓ, hb.2.2.1]) hmin


private lemma separatingPair_inr_inl {f : D 1 ℝ} (hf : RegularExcursion f) {u : I}
    (h0 : 0 < u) (h1 : u < 1) (hu : Function.leftLim f u = f u)
    (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (i : SpineIndex f u) {y y' : ℝ}
    (hy0 : 0 ≤ y) (hyz : y < loopZ f u i.val)
    (hy'pos : 0 < y') (hy'w : y' < loopW f u i.val) :
    SeparatingPair f (spineTime f u (.inr (i, y))) u
      (spineTime f u (.inl (loopC f u i.val + y'))) := by
  let j := i.val
  let a := spineTime f u (.inr (i, y))
  let c := loopC f u j
  let b := spineTime f u (.inl (c + y'))
  change SeparatingPair f a u b
  have hz_def : loopZ f u j = f j - pathInf f j u := rfl
  have hw_def : loopW f u j = pathInf f j u - Function.leftLim f j := rfl
  have ha := spineTime_inr_bounds hf i ⟨hy0, le_of_lt hyz⟩
  have hc_nonneg : 0 ≤ c := loopC_nonneg i.2.1.1.le
  have hw_pos : 0 < loopW f u j := i.2.1.2.2
  have hleH : c + loopW f u j ≤ spineHorizon f u := by
    simpa [c, j, spineLoopsOf] using i.2.2
  have hh_cy' : c + y' ∈ Icc (0 : ℝ) (spineHorizon f u) := by
    refine ⟨by linarith, by linarith⟩
  have hb := spineTime_inl_bounds hf h0 h1 hu hleft hh_cy'
  have hb_gt_u : u < b := by
    have hpos : 0 < c + y' := by linarith
    exact spineTime_inl_gt_of_pos hf h0 h1 hu hleft hh_cy' hpos
  have htarget_lt_fj : pathInf f j u + y < f j := by
    linarith [hyz, hz_def]
  have hja_lt : j < a := by
    refine lt_of_le_of_ne ha.1 ?_
    intro hja_eq
    have hfa_eq_fj : f a = f j := by rw [hja_eq]
    linarith [ha.2.2.1, htarget_lt_fj]
  have hleft_a : Function.leftLim f a = f a := by
    apply le_antisymm (hf.leftLim_le a)
    by_contra hnot
    have hltlim : Function.leftLim f a < f a := lt_of_not_ge hnot
    obtain ⟨q, hjq, hqa, hfq⟩ := hf.exists_lt_before a hltlim j hja_lt
    have hgt := ha.2.2.2 q hjq.le hqa
    have hfa : f a = pathInf f j u + y := ha.2.2.1
    linarith
  have hleft_a_lt_fj : Function.leftLim f a < f j := by
    rw [hleft_a, ha.2.2.1]
    exact htarget_lt_fj
  have hfb_eq : f b = pathInf f j u - y' := by
    have hfbc : f b = f u - (c + y') := hb.2.2.1
    have hcdef : c = f u - pathInf f j u := rfl
    linarith
  have hleft_b : Function.leftLim f b = f b := by
    apply le_antisymm (hf.leftLim_le b)
    by_contra hnot
    have hltlim : Function.leftLim f b < f b := lt_of_not_ge hnot
    obtain ⟨q, huq, hqb, hfq⟩ := hf.exists_lt_before b hltlim u hb_gt_u
    have hgt := hb.2.2.2 q huq.le hqb
    have hfbc : f b = f u - (c + y') := hb.2.2.1
    linarith
  have hleft_b_lt_a : Function.leftLim f b < Function.leftLim f a := by
    rw [hleft_b, hleft_a, hfb_eq, ha.2.2.1]
    linarith
  have hleft_j_lt_b : Function.leftLim f j < Function.leftLim f b := by
    rw [hleft_b, hfb_eq]
    linarith [hy'w, hw_def]
  have hle_a : ∀ t : I, j ≤ t → t < a → Function.leftLim f a ≤ f t := by
    intro t hjt hta
    rw [hleft_a, ha.2.2.1]
    exact (ha.2.2.2 t hjt hta).le
  have hle_b : ∀ t : I, j ≤ t → t < b → Function.leftLim f b ≤ f t := by
    intro t hjt htb
    rw [hleft_b, hfb_eq]
    by_cases htu : t ≤ u
    · have hinf := spine_pathInf_le (f := f) (s := j) (t := u) (u := t) ⟨hjt, htu⟩
      linarith
    · have hut : u ≤ t := le_of_not_ge htu
      have hgt := hb.2.2.2 t hut htb
      linarith [hgt, hb.2.2.1, hfb_eq]
  refine ⟨ha.2.1, hb.1, Or.inr ?_⟩
  exact ⟨j, hja_lt, hleft_a_lt_fj, hleft_b_lt_a, hleft_j_lt_b, hle_a, hle_b⟩

/-- Below a time `u` at which a regular excursion is continuous and which is a local minimum from neither side,
the points at small depth form a spine with loops: the right sides of the loops and the points outside them are
visited after `u`, the left sides before `u`, and the points outside the loops are also visited before `u`. -/
theorem RegularExcursion.exists_spineLoops {f : D 1 ℝ} (hf : RegularExcursion f) {u : I} (h0 : 0 < u) (h1 : u < 1)
    (hu : Function.leftLim f u = f u) (hleft : ∀ s < u, ∃ t, s < t ∧ t < u ∧ f t < f u)
    (hright : ∀ s, u < s → ∃ t, u < t ∧ t < s ∧ f t < f u) :
    ∃ (ι : Type) (_ : Countable ι) (S : SpineLoops ι) (H : ℝ) (time : ℝ ⊕ ι × ℝ → I),
      0 < H ∧ (∀ i, S.c i + S.w i ≤ H) ∧ time (.inl 0) = u ∧
      (∀ p q, S.Valid H p → S.Valid H q → pathLabelVar (1 / 3) f (time p) (time q) = S.labelVar p q) ∧
      (∀ h, 0 ≤ h → h ≤ H → h ∉ S.gaps →
        ∃ a, SeparatingPair f a u (time (.inl h)) ∧ pathLabelVar (1 / 3) f a (time (.inl h)) = 0) ∧
      ∀ i y y', 0 ≤ y → y < S.z i → 0 < y' → y' < S.w i →
        SeparatingPair f (time (.inr (i, y))) u (time (.inl (S.c i + y'))) := by
  have := hright
  refine ⟨SpineIndex f u, countable_spineIndex f u, spineLoopsOf u hf,
    spineHorizon f u, spineTime f u, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (spineHorizon_spec hf h0 h1 hu hleft).1
  · intro i
    simpa [spineLoopsOf] using i.2.2
  · exact spineTime_inl_zero hf h0 h1 hu hleft
  · exact spine_pathLabelVar_eq hf h0 h1 hu hleft
  · intro h hh0 hhH hgap
    exact exists_separatingPair_of_not_mem_gaps (h := h) hf h0 h1 hu hleft hh0 hhH hgap
  · intro i y y' hy0 hyz hy'pos hy'w
    have hyz' : y < loopZ f u i.val := by simpa [spineLoopsOf] using hyz
    have hy'w' : y' < loopW f u i.val := by simpa [spineLoopsOf] using hy'w
    have hres := separatingPair_inr_inl hf h0 h1 hu hleft i hy0 hyz' hy'pos hy'w'
    simpa [spineLoopsOf] using hres

end LevyMaps
