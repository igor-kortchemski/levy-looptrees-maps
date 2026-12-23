module

public import LevyMaps.Proofs.Looptree.ContinuousPart
public import LevyMaps.Proofs.Looptree.LoopPart
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # A barrier on the spine -/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod BGW.Looptrees
open scoped unitInterval Classical Topology ENNReal

/-- The level reached at time `q` by the path followed backwards from `u`. -/
noncomputable def spineLevel (f : D 1 ℝ) (q u : I) : ℝ :=
  min (Function.leftLim f q) (pathInf f q u)

/-- The part of the continuous range above the level at `q`, plus the shorter arcs of the cycles
met on the spine of `u` between `q` and `u`. -/
noncomputable def spineWidth (f : D 1 ℝ) (q u : I) : ℝ :=
  volume.real (infRange f u ∩ Ici (spineLevel f q u)) +
    ∑' r : I, if q ≤ r ∧ r < u then
      min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0


private lemma nhdsLT_neBot_of_pos {r : I} (hr : (0 : I) < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma pathInf_split' {f : D 1 ℝ} (hf : IsLoopExcursion f) {q s t : I}
    (hqs : q ≤ s) (hst : s ≤ t) :
    pathInf f q t = min (pathInf f q s) (pathInf f s t) := by
  apply le_antisymm
  · apply le_min
    · exact le_excursionInf_aux f hqs fun u hu =>
        excursionInf_le_aux f hf (s := q) (t := t) ⟨hu.1, hu.2.trans hst⟩
    · exact le_excursionInf_aux f hst fun u hu =>
        excursionInf_le_aux f hf (s := q) (t := t) ⟨hqs.trans hu.1, hu.2⟩
  · apply le_excursionInf_aux f (hqs.trans hst)
    intro u hu
    by_cases hus : u ≤ s
    · exact (min_le_left _ _).trans (excursionInf_le_aux f hf (s := q) (t := s) ⟨hu.1, hus⟩)
    · have hsu : s ≤ u := le_of_not_ge hus
      exact (min_le_right _ _).trans
        (excursionInf_le_aux f hf (s := s) (t := t) ⟨hsu, hu.2⟩)

private lemma tendsto_pathInf_left {f : D 1 ℝ} (hf : IsLoopExcursion f) (t : I) :
    Tendsto (fun s : I => pathInf f s t) (𝓝[<] t) (𝓝 (Function.leftLim f t)) := by
  by_cases ht0 : t = 0
  · subst t
    have hbot : 𝓝[<] (0 : I) = ⊥ := nhdsLT_eq_bot_iff.mpr (Or.inl isBot_bot)
    rw [hbot]
    exact tendsto_bot
  · have htpos : (0 : I) < t := bot_lt_iff_ne_bot.mpr ht0
    rw [tendsto_order]
    constructor
    · intro b hb
      let c := (b + Function.leftLim f t) / 2
      have hbc : b < c := by dsimp [c]; linarith
      have hcl : c < Function.leftLim f t := by dsimp [c]; linarith
      have hf_event : ∀ᶠ u in 𝓝[<] t, c < f u :=
        ((isCadlag f).tendsto_nhdsLT_leftLim t).eventually (Ioi_mem_nhds hcl)
      obtain ⟨u, hut, hu_sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' htpos).mp hf_event
      filter_upwards [Ioo_mem_nhdsLT hut] with s hs
      have hle : c ≤ pathInf f s t := by
        apply le_excursionInf_aux f hs.2.le
        intro v hv
        by_cases hvt : v < t
        · exact (hu_sub ⟨hs.1.trans_le hv.1, hvt⟩).le
        · have hveq : v = t := le_antisymm hv.2 (le_of_not_gt hvt)
          subst v
          exact hcl.le.trans (hf.2.2.2 t)
      exact lt_of_lt_of_le hbc hle
    · intro b hb
      have hf_event : ∀ᶠ u in 𝓝[<] t, f u < b :=
        ((isCadlag f).tendsto_nhdsLT_leftLim t).eventually (Iio_mem_nhds hb)
      obtain ⟨u, hut, hu_sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' htpos).mp hf_event
      filter_upwards [Ioo_mem_nhdsLT hut] with s hs
      exact lt_of_le_of_lt
        (excursionInf_le_aux f hf (s := s) (t := t) (u := s) ⟨le_rfl, hs.2.le⟩)
        (hu_sub hs)

private lemma measurableSet_infRange {f : D 1 ℝ} (hf : IsLoopExcursion f) (t : I) :
    MeasurableSet (infRange f t) := by
  have hmono : MonotoneOn (fun s : I => pathInf f s t) (Iic t) := by
    intro s _ u hu hsu
    simpa [pathInf, excursionInf] using excursionInf_mono_left_aux f hf hsu hu
  exact MeasurableSet.image_of_monotoneOn measurableSet_Iic hmono

private lemma infRange_subset_Icc' {f : D 1 ℝ} (hf : IsLoopExcursion f) (t : I) :
    infRange f t ⊆ Icc 0 (f t) := by
  rintro y ⟨q, hq, rfl⟩
  exact ⟨le_excursionInf_aux f hq fun u _ => hf.2.2.1 u,
    excursionInf_le_aux f hf (s := q) (t := t) (u := t) ⟨hq, le_rfl⟩⟩

private lemma infRange_finite' {f : D 1 ℝ} (hf : IsLoopExcursion f) (t : I) :
    volume (infRange f t) ≠ ∞ :=
  measure_ne_top_of_subset (infRange_subset_Icc' hf t) (by simp [Real.volume_Icc])

private lemma spineLevel_le_leftLim (f : D 1 ℝ) (q u : I) :
    spineLevel f q u ≤ Function.leftLim f q := min_le_left _ _

private lemma spineLevel_le_pathInf (f : D 1 ℝ) (q u : I) :
    spineLevel f q u ≤ pathInf f q u := min_le_right _ _

private lemma pathInf_le_leftLim_of_lt {f : D 1 ℝ} (hf : IsLoopExcursion f) {q₁ q₂ u : I}
    (hq₁q₂ : q₁ < q₂) (hq₂u : q₂ ≤ u) : pathInf f q₁ u ≤ Function.leftLim f q₂ := by
  by_contra hnot
  have hlt : Function.leftLim f q₂ < pathInf f q₁ u := lt_of_not_ge hnot
  have hne : NeBot (𝓝[<] q₂) := nhdsLT_neBot_of_pos (lt_of_le_of_lt bot_le hq₁q₂)
  have hev : ∀ᶠ s in 𝓝[<] q₂, f s < pathInf f q₁ u :=
    ((isCadlag f).tendsto_nhdsLT_leftLim q₂).eventually (Iio_mem_nhds hlt)
  have hev2 : ∀ᶠ s in 𝓝[<] q₂, q₁ < s :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hq₁q₂)
  have hboth : ∀ᶠ s in 𝓝[<] q₂, s < q₂ ∧ q₁ < s ∧ f s < pathInf f q₁ u := by
    filter_upwards [self_mem_nhdsWithin, hev2, hev] with s hs_lt hqs hfs
    exact ⟨hs_lt, hqs, hfs⟩
  obtain ⟨s, hs_lt, hqs, hfs⟩ := hboth.exists
  have hle : pathInf f q₁ u ≤ f s :=
    excursionInf_le_aux f hf (s := q₁) (t := u) (u := s) ⟨hqs.le, hs_lt.le.trans hq₂u⟩
  linarith

private lemma spineLevel_mono {f : D 1 ℝ} (hf : IsLoopExcursion f) {q₁ q₂ u : I}
    (hq₁₂ : q₁ ≤ q₂) (hq₂u : q₂ ≤ u) : spineLevel f q₁ u ≤ spineLevel f q₂ u := by
  rcases eq_or_lt_of_le hq₁₂ with rfl | hlt
  · exact le_rfl
  · have h₁ : pathInf f q₁ u ≤ pathInf f q₂ u := by
      simpa [pathInf, excursionInf] using excursionInf_mono_left_aux f hf hq₁₂ hq₂u
    have h₂ : pathInf f q₁ u ≤ Function.leftLim f q₂ :=
      pathInf_le_leftLim_of_lt hf hlt hq₂u
    exact le_min ((spineLevel_le_pathInf f q₁ u).trans h₂)
      ((spineLevel_le_pathInf f q₁ u).trans h₁)

private lemma spineLevel_tendsto_left {f : D 1 ℝ} (hf : IsLoopExcursion f) {q u : I}
    (hqu : q ≤ u) :
    Tendsto (fun s : I => spineLevel f s u) (𝓝[<] q) (𝓝 (spineLevel f q u)) := by
  have hleft : Tendsto (fun s : I => Function.leftLim f s) (𝓝[<] q) (𝓝 (Function.leftLim f q)) :=
    (continuousWithinAt_leftLim_Iic ((isCadlag f).tendsto_nhdsLT_leftLim q)).tendsto.mono_left
      (nhdsWithin_mono q Iio_subset_Iic_self)
  have hpathq : Tendsto (fun s : I => pathInf f s q) (𝓝[<] q) (𝓝 (Function.leftLim f q)) :=
    tendsto_pathInf_left hf q
  have hmin1 : Tendsto (fun s : I => min (pathInf f s q) (pathInf f q u)) (𝓝[<] q)
      (𝓝 (min (Function.leftLim f q) (pathInf f q u))) :=
    hpathq.min tendsto_const_nhds
  have hpathu : Tendsto (fun s : I => pathInf f s u) (𝓝[<] q)
      (𝓝 (min (Function.leftLim f q) (pathInf f q u))) := by
    refine hmin1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (pathInf_split' hf hs.le hqu).symm
  have hmin2 := hleft.min hpathu
  have hlim : min (Function.leftLim f q) (min (Function.leftLim f q) (pathInf f q u)) =
      spineLevel f q u := by
    simp [spineLevel]
  simpa [spineLevel, hlim] using hmin2

private lemma spineLevel_self {f : D 1 ℝ} (hf : IsLoopExcursion f) (u : I) :
    spineLevel f u u = Function.leftLim f u := by
  have hself : pathInf f u u = f u := by
    simp [pathInf]
  rw [spineLevel, hself]
  exact min_eq_left (hf.2.2.2 u)

private lemma spineLevel_tendsto_nhds {f : D 1 ℝ} (hf : IsLoopExcursion f) {u : I}
    (hcont : Function.leftLim f u = f u) :
    Tendsto (fun q : I => spineLevel f q u) (𝓝[<] u) (𝓝 (f u)) := by
  have h := spineLevel_tendsto_left hf (q := u) (u := u) le_rfl
  rw [spineLevel_self hf u, hcont] at h
  exact h

private lemma excursionLoopTerm_nonneg {f : D 1 ℝ} (hf : IsLoopExcursion f) (s t r : I) :
    0 ≤ excursionLoopTerm f s t r :=
  (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r) _ _ _
    (excursionTotalCoord_spec f hf r s).1
    (excursionTotalCoord_spec f hf r t).1
    (excursionTotalCoord_spec f hf r t).1).1

private lemma spineTerm_nonneg {f : D 1 ℝ} (hf : IsLoopExcursion f) (u r : I) :
    0 ≤ min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) := by
  have hspec := excursionTotalCoord_spec f hf r u
  exact le_min hspec.1.1 (sub_nonneg.mpr hspec.1.2)

private lemma summable_spineTerm {f : D 1 ℝ} (hf : IsLoopExcursion f) (u : I) :
    Summable (fun r : I =>
      min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u)) := by
  apply (summable_excursionTotalCoord f hf u).of_nonneg_of_le
  · intro r
    exact spineTerm_nonneg hf u r
  · intro r
    exact min_le_left _ _

private lemma summable_ite_spineTerm {f : D 1 ℝ} (hf : IsLoopExcursion f) (u : I)
    (P : I → Prop) [DecidablePred P] :
    Summable (fun r : I => if P r then
      min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0) := by
  apply (summable_spineTerm hf u).of_nonneg_of_le
  · intro r
    split_ifs
    · exact spineTerm_nonneg hf u r
    · exact le_rfl
  · intro r
    split_ifs
    · exact le_rfl
    · exact spineTerm_nonneg hf u r

private lemma totalCoord_eq_zero_of_leftLim_gt {f : D 1 ℝ} (hf : IsLoopExcursion f)
    {r u t : I} (hru : r ≤ u) (hut : u ≤ t) (hgt : pathInf f u t < Function.leftLim f r) :
    excursionTotalCoord f r t = 0 := by
  have hrt : r ≤ t := hru.trans hut
  have hle : pathInf f r t ≤ pathInf f u t := by
    simpa [pathInf, excursionInf] using excursionInf_mono_left_aux f hf hru hut
  have hraw : excursionAncestorCoord f r t < 0 := by
    unfold excursionAncestorCoord
    change pathInf f r t - Function.leftLim f r < 0
    linarith
  have htot : excursionTotalCoord f r t = max (excursionAncestorCoord f r t) 0 := by
    simp [excursionTotalCoord, hrt]
  rw [htot, max_eq_right hraw.le]

private lemma loopTerm_eq_min_of_totalCoord_eq_zero {f : D 1 ℝ} (hf : IsLoopExcursion f)
    {u t r : I} (ht : excursionTotalCoord f r t = 0) :
    excursionLoopTerm f u t r =
      min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) := by
  have hnonneg : 0 ≤ excursionTotalCoord f r u := (excursionTotalCoord_spec f hf r u).1.1
  unfold excursionLoopTerm loopCircleDist
  rw [ht, sub_zero, abs_of_nonneg hnonneg]

private lemma volume_real_inter_Ici_eq_sub {R : Set ℝ}
    (hR : MeasurableSet R) (hfin : volume R ≠ ∞) (a : ℝ) :
    volume.real (R ∩ Ici a) = volume.real R - volume.real (R ∩ Iio a) := by
  have hd : Disjoint (R ∩ Iio a) (R ∩ Ici a) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact not_lt_of_ge hz2.2 hz1.2
  have hmeas : MeasurableSet (R ∩ Ici a) := hR.inter measurableSet_Ici
  have h1fin : volume (R ∩ Iio a) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  have h2fin : volume (R ∩ Ici a) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  have hunion : R ∩ Iio a ∪ R ∩ Ici a = R := by
    ext z
    simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ici]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases lt_or_ge z a with hlt | hge
      · exact Or.inl ⟨hz, hlt⟩
      · exact Or.inr ⟨hz, hge⟩
  have hadd := measureReal_union hd hmeas h1fin h2fin
  rw [hunion] at hadd
  linarith

private lemma volume_real_inter_Ioi_eq_inter_Ici {R : Set ℝ} (hfin : volume R ≠ ∞) (a : ℝ) :
    volume.real (R ∩ Ioi a) = volume.real (R ∩ Ici a) := by
  have hsing_zero : volume (R ∩ {a}) = 0 :=
    measure_mono_null inter_subset_right Real.volume_singleton
  have hsing_real : volume.real (R ∩ {a}) = 0 := by simp [Measure.real, hsing_zero]
  have hd : Disjoint (R ∩ Ioi a) (R ∩ {a}) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hza : z = a := hz2.2
    rw [hza] at hz1
    exact lt_irrefl a hz1.2
  have hunion : (R ∩ Ioi a) ∪ (R ∩ {a}) = R ∩ Ici a := by
    ext z
    simp only [mem_union, mem_inter_iff, mem_Ioi, mem_singleton_iff, mem_Ici]
    constructor
    · rintro (⟨hz, hlt⟩ | ⟨hz, rfl⟩)
      · exact ⟨hz, hlt.le⟩
      · exact ⟨hz, le_rfl⟩
    · rintro ⟨hz, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hz, hlt⟩
      · exact Or.inr ⟨hz, heq.symm⟩
  have h1fin : volume (R ∩ Ioi a) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  have h2fin : volume (R ∩ {a}) ≠ ∞ := by simp [hsing_zero]
  have hadd := measureReal_union₀ (NullMeasurableSet.of_null hsing_zero) hd.aedisjoint h1fin h2fin
  rw [hunion] at hadd
  rw [hadd, hsing_real, add_zero]

private lemma volume_real_inter_Iic_eq_volume_inter_Iio {R₁ R₂ : Set ℝ} {m : ℝ}
    (hfin : volume R₂ ≠ ∞) (hm : m ∈ R₂) (hEq : R₁ ∩ Iio m = R₂ ∩ Iio m) :
    volume.real (R₂ ∩ Iic m) = volume.real (R₁ ∩ Iio m) := by
  have hIic_eq : R₂ ∩ Iic m = (R₂ ∩ Iio m) ∪ {m} := by
    ext z
    simp only [mem_inter_iff, mem_Iic, mem_union, mem_Iio, mem_singleton_iff]
    constructor
    · rintro ⟨hzR, hzm⟩
      rcases lt_or_eq_of_le hzm with hlt | heq
      · exact Or.inl ⟨hzR, hlt⟩
      · exact Or.inr heq
    · rintro (⟨hzR, hlt⟩ | rfl)
      · exact ⟨hzR, hlt.le⟩
      · exact ⟨hm, le_rfl⟩
  have hdisj : Disjoint (R₂ ∩ Iio m) ({m} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hzm : z = m := hz2
    rw [hzm] at hz1
    exact lt_irrefl m hz1.2
  have h1fin : volume (R₂ ∩ Iio m) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  have h2fin : volume ({m} : Set ℝ) ≠ ∞ := by simp
  have hadd := measureReal_union hdisj (measurableSet_singleton m) h1fin h2fin
  rw [hIic_eq, hadd]
  have hsing : volume.real ({m} : Set ℝ) = 0 := by
    simp [Measure.real]
  rw [hsing, add_zero, ← hEq]

private lemma continuousPartDist_ge_volume_Ioi {f : D 1 ℝ} (hf : IsLoopExcursion f)
    {u t : I} (hut : u < t) :
    volume.real (infRange f u ∩ Ioi (pathInf f u t)) ≤ continuousPartDist f u t := by
  let m := pathInf f u t
  have hst : u ≤ t := hut.le
  have huIcc : uIcc u t = Icc u t := Set.uIcc_of_le hst
  have hsinf : sInf (continuousPart f '' uIcc u t) = volume.real (infRange f t ∩ Iic m) := by
    rw [huIcc]
    exact sInf_continuousPart hf hst
  have hm_mem : m ∈ infRange f t := ⟨u, hst, rfl⟩
  have hRt_fin : volume (infRange f t) ≠ ∞ := infRange_finite' hf t
  have hRu_fin : volume (infRange f u) ≠ ∞ := infRange_finite' hf u
  have hstep1 : volume.real (infRange f t ∩ Iic m) =
      volume.real (infRange f u ∩ Iio m) :=
    volume_real_inter_Iic_eq_volume_inter_Iio hRt_fin hm_mem
      (infRange_inter_Iio_pathInf hf hst)
  have hstep2 : volume.real (infRange f u ∩ Ici m) =
      volume.real (infRange f u ∩ Ioi m) :=
    (volume_real_inter_Ioi_eq_inter_Ici hRu_fin m).symm
  have hstep3 : continuousPart f u =
      volume.real (infRange f u ∩ Iio m) + volume.real (infRange f u ∩ Ioi m) := by
    have hCu : continuousPart f u = volume.real (infRange f u) := rfl
    rw [hCu, ← hstep2]
    have hsub := volume_real_inter_Ici_eq_sub (R := infRange f u)
      (measurableSet_infRange hf u) hRu_fin m
    linarith
  have hbdd : BddBelow (continuousPart f '' uIcc u t) :=
    ⟨0, by rintro y ⟨x, _, rfl⟩; exact measureReal_nonneg⟩
  have hmem_t : t ∈ uIcc u t := Set.mem_uIcc_of_le hst le_rfl
  have hsInf_le_Ct : sInf (continuousPart f '' uIcc u t) ≤ continuousPart f t :=
    csInf_le hbdd ⟨t, hmem_t, rfl⟩
  have hCu_sub : continuousPart f u - sInf (continuousPart f '' uIcc u t) =
      volume.real (infRange f u ∩ Ioi m) := by
    rw [hsinf, hstep1, hstep3]
    ring
  have hdist : continuousPartDist f u t =
      (continuousPart f u - sInf (continuousPart f '' uIcc u t)) +
      (continuousPart f t - sInf (continuousPart f '' uIcc u t)) := by
    unfold continuousPartDist
    ring
  rw [hdist, hCu_sub]
  linarith

private lemma volume_real_Ici_sub_le {S : Set ℝ} (hfin : volume S ≠ ∞) {a b : ℝ} (hab : a ≤ b) :
    volume.real (S ∩ Ici a) - volume.real (S ∩ Ici b) ≤ b - a := by
  have hsub : S ∩ Ici a ⊆ (S ∩ Ici b) ∪ Ico a b := by
    intro z hz
    rcases le_or_gt b z with hbz | hzb
    · exact Or.inl ⟨hz.1, hbz⟩
    · exact Or.inr ⟨hz.2, hzb⟩
  have h1fin : volume (S ∩ Ici b) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  have h2fin : volume (Ico a b) ≠ ∞ := by rw [Real.volume_Ico]; simp
  have hfin_union : volume ((S ∩ Ici b) ∪ Ico a b) ≠ ∞ :=
    measure_union_ne_top h1fin h2fin
  have hmono : volume.real (S ∩ Ici a) ≤ volume.real ((S ∩ Ici b) ∪ Ico a b) :=
    measureReal_mono hsub hfin_union
  have hunion : volume.real ((S ∩ Ici b) ∪ Ico a b) ≤
      volume.real (S ∩ Ici b) + volume.real (Ico a b) :=
    measureReal_union_le (S ∩ Ici b) (Ico a b)
  have hIco : volume.real (Ico a b) = b - a := Real.volume_real_Ico_of_le hab
  linarith

private lemma tendsto_tsum_Ico_zero {g : I → ℝ} (hg : Summable g) (hg0 : ∀ r, 0 ≤ g r) {q : I} :
    Tendsto (fun s : I => ∑' r : I, if s ≤ r ∧ r < q then g r else 0) (𝓝[<] q) (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    refine Eventually.of_forall fun s => ?_
    have hnonneg : 0 ≤ ∑' r : I, if s ≤ r ∧ r < q then g r else 0 := by
      apply tsum_nonneg
      intro r
      split_ifs
      · exact hg0 r
      · exact le_rfl
    linarith
  · intro b hb
    obtain ⟨F, hF⟩ := hg.vanishing (Iio_mem_nhds (half_pos hb))
    have hev : ∀ᶠ s in 𝓝[<] q, ∀ r ∈ F, ¬ (s ≤ r ∧ r < q) := by
      rw [eventually_all_finset]
      intro r _
      by_cases hrq : r < q
      · have hgt : ∀ᶠ s in 𝓝[<] q, r < s :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrq)
        filter_upwards [hgt] with s hs hsr
        exact not_le_of_gt hs hsr.1
      · exact Eventually.of_forall fun s hsr => hrq hsr.2
    apply Eventually.mono hev
    intro s hs
    have hle : (∑' r : I, if s ≤ r ∧ r < q then g r else 0) ≤ b / 2 := by
      apply Real.tsum_le_of_sum_le
      · intro r
        simp only [Pi.zero_apply]
        split_ifs
        · exact hg0 r
        · exact le_rfl
      · intro t
        have hbound : ∑ r ∈ t, (if s ≤ r ∧ r < q then g r else 0) ≤
            ∑ r ∈ t \ F, g r := by
          calc
            ∑ r ∈ t, (if s ≤ r ∧ r < q then g r else 0)
                = ∑ r ∈ t.filter (fun r => s ≤ r ∧ r < q), g r := by
                  rw [Finset.sum_filter]
            _ ≤ ∑ r ∈ t \ F, g r := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro r hr
                    have hr' := Finset.mem_filter.mp hr
                    exact Finset.mem_sdiff.mpr ⟨hr'.1, fun hrF => hs r hrF hr'.2⟩
                  · intro r _ _
                    exact hg0 r
        have hdisj : Disjoint (t \ F) F := by
          simp [Finset.disjoint_left]
        have hlt := hF (t \ F) hdisj
        have hnonneg : 0 ≤ ∑ r ∈ t \ F, g r := Finset.sum_nonneg fun r _ => hg0 r
        rw [Set.mem_Iio] at hlt
        linarith
    exact lt_of_le_of_lt hle (half_lt_self hb)

private lemma spineWidth_tsum_sub {f : D 1 ℝ} (hf : IsLoopExcursion f) {s q u : I}
    (hsq : s ≤ q) (hqu : q ≤ u) :
    (∑' r : I, if s ≤ r ∧ r < u then
      min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0) =
    (∑' r : I, if q ≤ r ∧ r < u then
      min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0) +
    (∑' r : I, if s ≤ r ∧ r < q then
      min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0) := by
  let g : I → ℝ := fun r => min (excursionTotalCoord f r u)
    (excursionJump f r - excursionTotalCoord f r u)
  have hs1 : Summable (fun r : I => if q ≤ r ∧ r < u then g r else 0) :=
    summable_ite_spineTerm hf u (fun r => q ≤ r ∧ r < u)
  have hs2 : Summable (fun r : I => if s ≤ r ∧ r < q then g r else 0) :=
    summable_ite_spineTerm hf u (fun r => s ≤ r ∧ r < q)
  have hpoint : ∀ r : I,
      (if s ≤ r ∧ r < u then g r else 0) =
      (if q ≤ r ∧ r < u then g r else 0) + (if s ≤ r ∧ r < q then g r else 0) := by
    intro r
    by_cases hsu : s ≤ r ∧ r < u
    · rw [ite_eq_left hsu]
      rcases lt_or_ge r q with hrq | hqr
      · have h2 : s ≤ r ∧ r < q := ⟨hsu.1, hrq⟩
        have h1 : ¬ (q ≤ r ∧ r < u) := fun h => not_lt_of_ge h.1 hrq
        rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      · have h1 : q ≤ r ∧ r < u := ⟨hqr, hsu.2⟩
        have h2 : ¬ (s ≤ r ∧ r < q) := fun h => not_lt_of_ge hqr h.2
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
    · have h1 : ¬ (q ≤ r ∧ r < u) := fun h => hsu ⟨hsq.trans h.1, h.2⟩
      have h2 : ¬ (s ≤ r ∧ r < q) := fun h => hsu ⟨h.1, h.2.trans_le hqu⟩
      rw [ite_eq_right hsu, ite_eq_right h1, ite_eq_right h2, add_zero]
  calc
    (∑' r : I, if s ≤ r ∧ r < u then
      min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0)
        = ∑' r : I, ((if q ≤ r ∧ r < u then g r else 0) +
            (if s ≤ r ∧ r < q then g r else 0)) := by
          apply tsum_congr
          intro r
          exact hpoint r
    _ = (∑' r : I, if q ≤ r ∧ r < u then g r else 0) +
          (∑' r : I, if s ≤ r ∧ r < q then g r else 0) := hs1.tsum_add hs2

private lemma spineWidth_tendsto_left {f : D 1 ℝ} (hf : IsLoopExcursion f) {q u : I} (hqu : q ≤ u) :
    Tendsto (fun s : I => spineWidth f s u) (𝓝[<] q) (𝓝 (spineWidth f q u)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hev : ∀ᶠ s in 𝓝[<] q, spineWidth f q u ≤ spineWidth f s u := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hsle : s ≤ q := hs.le
      have hℓ : spineLevel f s u ≤ spineLevel f q u := spineLevel_mono hf hsle hqu
      have hV : volume.real (infRange f u ∩ Ici (spineLevel f q u)) ≤
          volume.real (infRange f u ∩ Ici (spineLevel f s u)) := by
        apply measureReal_mono
        · rintro z ⟨hzR, hz⟩
          exact ⟨hzR, hℓ.trans hz⟩
        · exact measure_ne_top_of_subset inter_subset_left (infRange_finite' hf u)
      have hT : (∑' r : I, if q ≤ r ∧ r < u then
            min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0)
          ≤ (∑' r : I, if s ≤ r ∧ r < u then
            min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0) := by
        rw [spineWidth_tsum_sub hf hsle hqu]
        exact le_add_of_nonneg_right (tsum_nonneg fun r => by
          split_ifs
          · exact spineTerm_nonneg hf u r
          · exact le_rfl)
      unfold spineWidth
      linarith
    filter_upwards [hev] with s hs
    linarith
  · intro b hb
    have hε : 0 < b - spineWidth f q u := sub_pos.mpr hb
    have hℓlim : Tendsto (fun s : I => spineLevel f q u - spineLevel f s u) (𝓝[<] q) (𝓝 0) := by
      have hc : Tendsto (fun _ : I => spineLevel f q u) (𝓝[<] q) (𝓝 (spineLevel f q u)) :=
        tendsto_const_nhds
      simpa using hc.sub (spineLevel_tendsto_left hf hqu)
    have hTlim : Tendsto (fun s : I => ∑' r : I, if s ≤ r ∧ r < q then
        min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0)
        (𝓝[<] q) (𝓝 0) :=
      tendsto_tsum_Ico_zero (summable_spineTerm hf u) (spineTerm_nonneg hf u)
    have hevℓ : ∀ᶠ s in 𝓝[<] q, spineLevel f q u - spineLevel f s u <
        (b - spineWidth f q u) / 2 :=
      hℓlim.eventually (Iio_mem_nhds (half_pos hε))
    have hevT : ∀ᶠ s in 𝓝[<] q, (∑' r : I, if s ≤ r ∧ r < q then
        min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0) <
        (b - spineWidth f q u) / 2 :=
      hTlim.eventually (Iio_mem_nhds (half_pos hε))
    filter_upwards [hevℓ, hevT, self_mem_nhdsWithin] with s hsℓ hsT hsq
    have hsqle : s ≤ q := hsq.le
    have hℓ : spineLevel f s u ≤ spineLevel f q u := spineLevel_mono hf hsqle hqu
    have hV : volume.real (infRange f u ∩ Ici (spineLevel f s u)) -
        volume.real (infRange f u ∩ Ici (spineLevel f q u)) ≤
        spineLevel f q u - spineLevel f s u :=
      volume_real_Ici_sub_le (infRange_finite' hf u) hℓ
    have hT : (∑' r : I, if s ≤ r ∧ r < u then
          min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0) =
        (∑' r : I, if q ≤ r ∧ r < u then
          min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0) +
        (∑' r : I, if s ≤ r ∧ r < q then
          min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0) :=
      spineWidth_tsum_sub hf hsqle hqu
    unfold spineWidth at hε hsℓ hsT ⊢
    linarith


private lemma spineWidth_le_looptreeDist_of_lt {f : D 1 ℝ} (hf : IsLoopExcursion f)
    {u t q : I} (hut : u < t) (hgt : pathInf f u t < spineLevel f q u) :
    spineWidth f q u ≤ looptreeDist 1 f u t := by
  have hV : volume.real (infRange f u ∩ Ici (spineLevel f q u)) ≤ continuousPartDist f u t := by
    have hsubset : infRange f u ∩ Ici (spineLevel f q u) ⊆
        infRange f u ∩ Ioi (pathInf f u t) := by
      rintro z ⟨hzR, hz⟩
      exact ⟨hzR, lt_of_lt_of_le hgt hz⟩
    have hfin : volume (infRange f u ∩ Ioi (pathInf f u t)) ≠ ∞ :=
      measure_ne_top_of_subset inter_subset_left (infRange_finite' hf u)
    exact (measureReal_mono hsubset hfin).trans (continuousPartDist_ge_volume_Ioi hf hut)
  have hT : (∑' r : I, if q ≤ r ∧ r < u then
        min (excursionTotalCoord f r u) (excursionJump f r - excursionTotalCoord f r u) else 0)
      ≤ excursionLoopDist f u t := by
    apply (summable_ite_spineTerm hf u (fun r => q ≤ r ∧ r < u)).tsum_le_tsum _
      (summable_excursionLoopTerm f hf u t)
    intro r
    by_cases hqr : q ≤ r ∧ r < u
    · rw [ite_eq_left hqr]
      by_cases hpos : 0 < excursionTotalCoord f r u
      · have hru : r ≤ u := hqr.2.le
        have hℓr : spineLevel f q u ≤ spineLevel f r u := spineLevel_mono hf hqr.1 hru
        have hleft : pathInf f u t < Function.leftLim f r :=
          lt_of_lt_of_le hgt (hℓr.trans (spineLevel_le_leftLim f r u))
        have ht0 : excursionTotalCoord f r t = 0 :=
          totalCoord_eq_zero_of_leftLim_gt hf hru hut.le hleft
        exact le_of_eq (loopTerm_eq_min_of_totalCoord_eq_zero hf ht0).symm
      · have hzero : excursionTotalCoord f r u = 0 :=
          le_antisymm (not_lt.mp hpos) (excursionTotalCoord_spec f hf r u).1.1
        have hmin : min (excursionTotalCoord f r u)
            (excursionJump f r - excursionTotalCoord f r u) = 0 := by
          rw [hzero]
          exact min_eq_left (by simpa using (excursionJump_nonneg f hf).1 r)
        rw [hmin]
        exact excursionLoopTerm_nonneg hf u t r
    · rw [ite_eq_right hqr]
      exact excursionLoopTerm_nonneg hf u t r
  rw [looptreeDist_eq hf 1 u t, one_mul]
  unfold spineWidth
  linarith

theorem le_looptreeDist_of_spineWidth {f : D 1 ℝ} (hf : IsLoopExcursion f) {q₀ u t : I}
    (hcont : Function.leftLim f u = f u) (hut : u < t) {x ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ)
    (hdrop : x + ρ < f u - pathInf f u t) (hq₀ : q₀ < u) (hstart : x < f u - spineLevel f q₀ u)
    (hwidth : ∀ q, q₀ ≤ q → q ≤ u → x < f u - spineLevel f q u → ρ ≤ spineWidth f q u) :
    ρ ≤ looptreeDist 1 f u t := by
  let S : Set I := {q | q₀ ≤ q ∧ q ≤ u ∧ x < f u - spineLevel f q u}
  let qs : I := sSup S
  let h : I → ℝ := fun r => min (excursionTotalCoord f r u)
    (excursionJump f r - excursionTotalCoord f r u)
  have hSne : S.Nonempty := ⟨q₀, le_rfl, hq₀.le, hstart⟩
  have hSbdd : BddAbove S := ⟨u, fun q hq => hq.2.1⟩
  have hqs_ge : q₀ ≤ qs := le_csSup hSbdd ⟨le_rfl, hq₀.le, hstart⟩
  have hqs_le : qs ≤ u := csSup_le hSne fun q hq => hq.2.1
  have hqs_lt : qs < u := by
    have hne : NeBot (𝓝[<] u) := nhdsLT_neBot_of_pos (lt_of_le_of_lt bot_le hq₀)
    have hev1 : ∀ᶠ q in 𝓝[<] u, f u - x < spineLevel f q u :=
      (spineLevel_tendsto_nhds hf hcont).eventually (Ioi_mem_nhds (by linarith : f u - x < f u))
    have hev2 : ∀ᶠ q in 𝓝[<] u, q₀ < q :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hq₀)
    have hboth : ∀ᶠ q in 𝓝[<] u, q₀ < q ∧ q < u ∧ f u - x < spineLevel f q u := by
      filter_upwards [hev2, self_mem_nhdsWithin, hev1] with q hq1 hqu hqℓ
      exact ⟨hq1, hqu, hqℓ⟩
    obtain ⟨q₁, hq₁_gt, hq₁_lt, hq₁_ℓ⟩ := hboth.exists
    have hle_q1 : qs ≤ q₁ := by
      apply csSup_le hSne
      intro q hq
      by_contra hnot
      have hq₁q : q₁ < q := lt_of_not_ge hnot
      have hℓ : spineLevel f q₁ u ≤ spineLevel f q u := spineLevel_mono hf hq₁q.le hq.2.1
      linarith [hq.2.2, hq₁_ℓ]
    exact lt_of_le_of_lt hle_q1 hq₁_lt
  have hℓ_qs : spineLevel f qs u ≤ f u - x := by
    by_cases hmem : qs ∈ S
    · linarith [hmem.2.2]
    · obtain ⟨seq, _, hlim, hmemseq⟩ := exists_seq_tendsto_sSup hSne hSbdd
      have hseq_lt : ∀ n, seq n < qs := by
        intro n
        have hle : seq n ≤ qs := le_csSup hSbdd (hmemseq n)
        exact lt_of_le_of_ne hle (fun heq => hmem (heq ▸ hmemseq n))
      have hseq_tend : Tendsto seq atTop (𝓝[<] qs) :=
        tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hseq_lt⟩
      have hℓ_tend : Tendsto (fun n => spineLevel f (seq n) u) atTop (𝓝 (spineLevel f qs u)) :=
        (spineLevel_tendsto_left hf hqs_le).comp hseq_tend
      have hle_ev : ∀ᶠ n in atTop, spineLevel f (seq n) u ≤ f u - x :=
        Eventually.of_forall fun n => by linarith [(hmemseq n).2.2]
      exact le_of_tendsto hℓ_tend hle_ev
  have hℓ_gt : ∀ q : I, qs < q → q ≤ u → f u - x ≤ spineLevel f q u := by
    intro q hqs_q hqu
    by_contra hnot
    have hq_mem : q ∈ S := ⟨le_trans hqs_ge hqs_q.le, hqu, by linarith [lt_of_not_ge hnot]⟩
    exact not_lt_of_ge (le_csSup hSbdd hq_mem) hqs_q
  have hwidth_qs : ρ ≤ spineWidth f qs u := by
    by_cases hmem : qs ∈ S
    · exact hwidth qs hmem.1 hmem.2.1 hmem.2.2
    · obtain ⟨seq, _, hlim, hmemseq⟩ := exists_seq_tendsto_sSup hSne hSbdd
      have hseq_lt : ∀ n, seq n < qs := by
        intro n
        have hle : seq n ≤ qs := le_csSup hSbdd (hmemseq n)
        exact lt_of_le_of_ne hle (fun heq => hmem (heq ▸ hmemseq n))
      have hseq_tend : Tendsto seq atTop (𝓝[<] qs) :=
        tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hseq_lt⟩
      have hW_tend : Tendsto (fun n => spineWidth f (seq n) u) atTop (𝓝 (spineWidth f qs u)) :=
        (spineWidth_tendsto_left hf hqs_le).comp hseq_tend
      have hge_ev : ∀ᶠ n in atTop, ρ ≤ spineWidth f (seq n) u :=
        Eventually.of_forall fun n =>
          hwidth (seq n) (hmemseq n).1 (hmemseq n).2.1 (hmemseq n).2.2
      exact ge_of_tendsto hW_tend hge_ev
  by_cases hcase : pathInf f u t < spineLevel f qs u
  · exact le_trans hwidth_qs (spineWidth_le_looptreeDist_of_lt hf hut hcase)
  · have hℓ_le_m : spineLevel f qs u ≤ pathInf f u t := le_of_not_gt hcase
    have hf_ge : ∀ s : I, qs < s → s ≤ u → f u - x ≤ f s := by
      intro s hqs_s hsu
      rcases eq_or_lt_of_le hsu with rfl | hs_lt
      · linarith [hx]
      · exact (hℓ_gt s hqs_s hsu).trans ((spineLevel_le_pathInf f s u).trans
          (excursionInf_le_aux f hf (s := s) (t := u) (u := s) ⟨le_rfl, hsu⟩))
    have hf_qs : f u - x ≤ f qs := by
      have hright : ContinuousWithinAt f (Ioi qs) qs := (isCadlag f).isRightContinuous qs
      have hne : NeBot (𝓝[>] qs) := nhdsGT_neBot_of_exists_gt ⟨u, hqs_lt⟩
      have hEven : ∀ᶠ s in 𝓝[>] qs, f u - x ≤ f s := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqs_lt)]
          with s hqs_s hsu
        exact hf_ge s hqs_s hsu.le
      exact ge_of_tendsto hright.tendsto hEven
    have hD_total_ge : f u - x ≤ pathInf f qs u := by
      apply le_excursionInf_aux f hqs_le
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hqs_s
      · exact hf_qs
      · exact hf_ge s hqs_s hs.2
    have hm_lt_Dtotal : pathInf f u t < pathInf f qs u := by
      have h1 : pathInf f u t + ρ < f u - x := by linarith [hdrop, hx]
      linarith
    have hleft_eq : Function.leftLim f qs = spineLevel f qs u := by
      have hlt : spineLevel f qs u < pathInf f qs u := lt_of_le_of_lt hℓ_le_m hm_lt_Dtotal
      have hab : Function.leftLim f qs < pathInf f qs u := by
        by_contra hnot
        have hmin : spineLevel f qs u = pathInf f qs u := by
          unfold spineLevel
          exact min_eq_right (le_of_not_gt hnot)
        linarith
      have hmin : spineLevel f qs u = Function.leftLim f qs := by
        unfold spineLevel
        exact min_eq_left hab.le
      exact hmin.symm
    set w : ℝ := excursionTotalCoord f qs u with hw
    set D : ℝ := pathInf f qs u - pathInf f u t with hD
    set z : ℝ := excursionJump f qs - w with hz
    have hw_eq : w = pathInf f qs u - Function.leftLim f qs := by
      rw [hw]
      have hqu : qs ≤ u := hqs_le
      have hraw_pos : 0 < excursionAncestorCoord f qs u := by
        unfold excursionAncestorCoord
        change 0 < pathInf f qs u - Function.leftLim f qs
        rw [hleft_eq]
        linarith [hm_lt_Dtotal, hℓ_le_m]
      have htot : excursionTotalCoord f qs u = max (excursionAncestorCoord f qs u) 0 := by
        simp [excursionTotalCoord, hqu]
      rw [htot, max_eq_left hraw_pos.le]
      rfl
    have hD_gt : ρ < D := by
      rw [hD]
      have h1 : pathInf f u t + ρ < f u - x := by linarith [hdrop, hx]
      linarith
    have hD_le_w : D ≤ w := by
      rw [hD, hw_eq]
      linarith [hleft_eq, hℓ_le_m]
    have hz_nonneg : 0 ≤ z := by
      rw [hz, hw_eq]
      have hΔ : excursionJump f qs = f qs - Function.leftLim f qs := rfl
      have hDtotal_le : pathInf f qs u ≤ f qs :=
        excursionInf_le_aux f hf (s := qs) (t := u) (u := qs) ⟨le_rfl, hqs_le⟩
      rw [hΔ]
      have heq : (f qs - Function.leftLim f qs) -
          (pathInf f qs u - Function.leftLim f qs) = f qs - pathInf f qs u := by ring
      rw [heq]
      linarith
    have hpt : excursionTotalCoord f qs t = w - D := by
      have hqs_t : qs ≤ t := hqs_le.trans hut.le
      have hsplit : pathInf f qs t = pathInf f u t := by
        have hs := pathInf_split' hf hqs_le hut.le
        rw [hs, min_eq_right hm_lt_Dtotal.le]
      have hraw_nonneg : 0 ≤ excursionAncestorCoord f qs t := by
        unfold excursionAncestorCoord
        change 0 ≤ pathInf f qs t - Function.leftLim f qs
        rw [hsplit, hleft_eq]
        linarith
      have htot : excursionTotalCoord f qs t = max (excursionAncestorCoord f qs t) 0 := by
        simp [excursionTotalCoord, hqs_t]
      rw [htot, max_eq_left hraw_nonneg]
      unfold excursionAncestorCoord
      change pathInf f qs t - Function.leftLim f qs = w - D
      rw [hsplit, hw_eq, hD]
      ring
    have hterm_qs : min D z ≤ excursionLoopTerm f u t qs := by
      unfold excursionLoopTerm loopCircleDist
      have h1 : excursionTotalCoord f qs u = w := hw.symm
      have h2 : excursionTotalCoord f qs t = w - D := hpt
      rw [h1, h2]
      have hdiff : w - (w - D) = D := by ring
      rw [hdiff, abs_of_nonneg (le_of_lt (lt_trans hρ hD_gt))]
      have hΔ : excursionJump f qs = z + w := by
        rw [hz]
        ring
      have hle : z ≤ excursionJump f qs - D := by
        rw [hΔ]
        linarith [hD_le_w]
      exact le_min (min_le_left _ _) ((min_le_right _ _).trans hle)
    by_cases hzρ : ρ ≤ z
    · have hle_term : ρ ≤ excursionLoopTerm f u t qs :=
        le_trans (le_min hD_gt.le hzρ) hterm_qs
      have hterm_sum : excursionLoopTerm f u t qs ≤ excursionLoopDist f u t :=
        (summable_excursionLoopTerm f hf u t).le_tsum qs
          (fun r _ => excursionLoopTerm_nonneg hf u t r)
      have hdist_le : excursionLoopDist f u t ≤ looptreeDist 1 f u t := by
        rw [looptreeDist_eq hf 1 u t, one_mul]
        have hcp : 0 ≤ continuousPartDist f u t :=
          le_trans measureReal_nonneg (continuousPartDist_ge_volume_Ioi hf hut)
        linarith
      exact le_trans hle_term (le_trans hterm_sum hdist_le)
    · have hz_lt : z < ρ := lt_of_not_ge hzρ
      have hV_le : volume.real (infRange f u ∩ Ici (spineLevel f qs u)) ≤
          continuousPartDist f u t := by
        have hsubset : infRange f u ∩ Ici (spineLevel f qs u) ⊆
            ({spineLevel f qs u} : Set ℝ) ∪ (infRange f u ∩ Ioi (pathInf f u t)) := by
          rintro z' ⟨⟨s, hs, rfl⟩, hz_ge⟩
          have hsu : s ≤ u := hs
          rcases le_or_gt s qs with hsq | hqs_s
          · rcases eq_or_lt_of_le hsq with rfl | hs_lt
            · right
              exact ⟨⟨qs, hqs_le, rfl⟩, hm_lt_Dtotal⟩
            · left
              have hsplit := pathInf_split' hf hsq hqs_le
              have hle_left : pathInf f s qs ≤ Function.leftLim f qs :=
                pathInf_le_leftLim_of_lt hf hs_lt le_rfl
              have hle_a : pathInf f s u ≤ spineLevel f qs u := by
                rw [hsplit]
                exact (min_le_left _ _).trans (hle_left.trans hleft_eq.le)
              exact le_antisymm hle_a hz_ge
          · right
            exact ⟨⟨s, hsu, rfl⟩, lt_of_lt_of_le hm_lt_Dtotal
              (by simpa [pathInf, excursionInf] using
                excursionInf_mono_left_aux f hf hqs_s.le hsu)⟩
        have h1fin : volume ({spineLevel f qs u} : Set ℝ) ≠ ∞ := by simp
        have h2fin : volume (infRange f u ∩ Ioi (pathInf f u t)) ≠ ∞ :=
          measure_ne_top_of_subset inter_subset_left (infRange_finite' hf u)
        have hfin_union : volume (({spineLevel f qs u} : Set ℝ) ∪
            (infRange f u ∩ Ioi (pathInf f u t))) ≠ ∞ :=
          measure_union_ne_top h1fin h2fin
        have hmono := measureReal_mono hsubset hfin_union
        have hunion : volume.real (({spineLevel f qs u} : Set ℝ) ∪
            (infRange f u ∩ Ioi (pathInf f u t))) ≤
            volume.real (infRange f u ∩ Ioi (pathInf f u t)) := by
          have hle : volume.real (({spineLevel f qs u} : Set ℝ) ∪
              (infRange f u ∩ Ioi (pathInf f u t))) ≤
              volume.real ({spineLevel f qs u} : Set ℝ) +
              volume.real (infRange f u ∩ Ioi (pathInf f u t)) :=
            measureReal_union_le _ _
          have hsing : volume.real ({spineLevel f qs u} : Set ℝ) = 0 := by
            simp [Measure.real]
          linarith
        exact hmono.trans (hunion.trans (continuousPartDist_ge_volume_Ioi hf hut))
      let fA : I → ℝ := fun r => if r = qs then z else 0
      let fB : I → ℝ := fun r => if qs < r ∧ r < u then h r else 0
      have hsumA : Summable fA := (hasSum_ite_eq qs z).summable
      have hsumB : Summable fB := summable_ite_spineTerm hf u (fun r => qs < r ∧ r < u)
      have hh_qs : h qs = z := by
        change min (excursionTotalCoord f qs u)
          (excursionJump f qs - excursionTotalCoord f qs u) = z
        rw [hw.symm, hz.symm]
        exact min_eq_right (by linarith [hz_lt, hD_gt, hD_le_w])
      have hT_split : (∑' r : I, if qs ≤ r ∧ r < u then h r else 0) =
          z + (∑' r : I, if qs < r ∧ r < u then h r else 0) := by
        have hpoint : ∀ r : I,
            (if qs ≤ r ∧ r < u then h r else 0) = fA r + fB r := by
          intro r
          by_cases heq : r = qs
          · have h1 : qs ≤ r ∧ r < u := by
              rw [heq]
              exact ⟨le_rfl, hqs_lt⟩
            have h2 : ¬ (qs < r ∧ r < u) := by
              rw [heq]
              exact fun hlt => lt_irrefl qs hlt.1
            have hrq : h r = z := by
              rw [heq]
              exact hh_qs
            dsimp only [fA, fB]
            rw [ite_eq_left h1, ite_eq_left heq, ite_eq_right h2, hrq, add_zero]
          · by_cases hlt : qs < r ∧ r < u
            · have h1 : qs ≤ r ∧ r < u := ⟨hlt.1.le, hlt.2⟩
              dsimp only [fA, fB]
              rw [ite_eq_left h1, ite_eq_right heq, ite_eq_left hlt, zero_add]
            · have h1 : ¬ (qs ≤ r ∧ r < u) := by
                rintro ⟨hsr, hru⟩
                rcases eq_or_lt_of_le hsr with heq' | hlt'
                · exact heq heq'.symm
                · exact hlt ⟨hlt', hru⟩
              dsimp only [fA, fB]
              rw [ite_eq_right h1, ite_eq_right heq, ite_eq_right hlt, add_zero]
        calc
          (∑' r : I, if qs ≤ r ∧ r < u then h r else 0)
              = ∑' r : I, (fA r + fB r) := by
                apply tsum_congr
                intro r
                exact hpoint r
          _ = (∑' r : I, fA r) + (∑' r : I, fB r) := hsumA.tsum_add hsumB
          _ = z + (∑' r : I, if qs < r ∧ r < u then h r else 0) := by
                have hAz : (∑' r : I, fA r) = z := by
                  simp [fA]
                rw [hAz]
      let g : I → ℝ := fun r => (if r = qs then z else 0) +
        (if qs < r ∧ r < u then h r else 0)
      have hsumg : Summable g := hsumA.add hsumB
      have hg_sum : (∑' r : I, g r) = z + (∑' r : I, if qs < r ∧ r < u then h r else 0) := by
        have hAz : (∑' r : I, fA r) = z := by
          simp [fA]
        have h := hsumA.tsum_add hsumB
        simpa [g, fA, fB, hAz] using h
      have hg_le : ∀ r : I, g r ≤ excursionLoopTerm f u t r := by
        intro r
        by_cases heq : r = qs
        · have hA : (if r = qs then z else 0) = z := ite_eq_left heq
          have hB : (if qs < r ∧ r < u then h r else 0) = 0 := by
            rw [ite_eq_right]
            rw [heq]
            exact fun hlt => lt_irrefl qs hlt.1
          have hgr : g r = z := by simp [g, hA, hB]
          rw [hgr, heq]
          have hminz : min D z = z := min_eq_right (le_of_lt (lt_trans hz_lt hD_gt))
          rw [hminz] at hterm_qs
          exact hterm_qs
        · have hA : (if r = qs then z else 0) = 0 := ite_eq_right heq
          by_cases hlt : qs < r ∧ r < u
          · have hB : (if qs < r ∧ r < u then h r else 0) = h r := ite_eq_left hlt
            have hgr : g r = h r := by simp [g, hA, hB]
            rw [hgr]
            have hru : r ≤ u := hlt.2.le
            have hleft_gt : pathInf f u t < Function.leftLim f r := by
              have h1 : f u - x ≤ spineLevel f r u := hℓ_gt r hlt.1 hru
              have h2 : pathInf f u t < f u - x := by linarith [hdrop, hρ]
              exact lt_of_lt_of_le h2 (h1.trans (spineLevel_le_leftLim f r u))
            have ht0 : excursionTotalCoord f r t = 0 :=
              totalCoord_eq_zero_of_leftLim_gt hf hru hut.le hleft_gt
            exact le_of_eq (loopTerm_eq_min_of_totalCoord_eq_zero hf ht0).symm
          · have hB : (if qs < r ∧ r < u then h r else 0) = 0 := ite_eq_right hlt
            have hgr : g r = 0 := by simp [g, hA, hB]
            rw [hgr]
            exact excursionLoopTerm_nonneg hf u t r
      have hsum_le : (∑' r : I, g r) ≤ excursionLoopDist f u t :=
        hsumg.tsum_le_tsum hg_le (summable_excursionLoopTerm f hf u t)
      have hSpine_le : spineWidth f qs u ≤ looptreeDist 1 f u t := by
        have hT_le : (∑' r : I, if qs ≤ r ∧ r < u then h r else 0) ≤
            excursionLoopDist f u t := by
          rw [hT_split, ← hg_sum]
          exact hsum_le
        have hdist_eq : looptreeDist 1 f u t =
            excursionLoopDist f u t + continuousPartDist f u t := by
          rw [looptreeDist_eq hf 1 u t, one_mul]
        have hspine_def : spineWidth f qs u =
            volume.real (infRange f u ∩ Ici (spineLevel f qs u)) +
            (∑' r : I, if qs ≤ r ∧ r < u then h r else 0) := rfl
        rw [hspine_def, hdist_eq]
        linarith
      exact le_trans hwidth_qs hSpine_le

end LevyMaps
