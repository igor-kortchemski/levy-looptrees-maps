module

public import LevyMaps.Proofs.Looptree.ContinuousPart
public import LevyMaps.Proofs.Looptree.LoopPart
public import LevyMaps.Geometry.TreeCoding
public import BGW.Looptrees.ExcursionQuotient

/-! # The looptree distance is a continuous pseudo-distance -/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod BGW.Looptrees
open scoped unitInterval Topology ENNReal

variable {f : D 1 ℝ}

private lemma pseudo_nhdsLT_neBot_of_pos {r : I} (hr : (0 : I) < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma pseudo_pathInf_zero (hf : IsLoopExcursion f) (t : I) : pathInf f 0 t = 0 := by
  apply le_antisymm
  · exact (excursionInf_le_aux f hf (s := (0 : I)) (t := t) (u := 0)
      ⟨le_rfl, bot_le⟩).trans_eq hf.1
  · exact le_excursionInf_aux f bot_le fun u _ => hf.2.2.1 u

private lemma pseudo_pathInf_split (hf : IsLoopExcursion f) {q s t : I} (hqs : q ≤ s) (hst : s ≤ t) :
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

private lemma pseudo_tendsto_pathInf_left (hf : IsLoopExcursion f) (t : I) :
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

private lemma pseudo_continuousWithinAt_pathInf_left (hf : IsLoopExcursion f) {r t : I} (hrt : r < t) :
    ContinuousWithinAt (fun s : I => pathInf f s t) (Ici r) r := by
  have hrightF : ContinuousWithinAt f (Ici r) r :=
    (continuousWithinAt_Ioi_iff_Ici).mp ((isCadlag f).isRightContinuous r)
  rw [ContinuousWithinAt]
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)]
      with s hs hst
    exact lt_of_lt_of_le hb (excursionInf_mono_left_aux f hf hs hst.le)
  · intro b hb
    obtain ⟨y, hy_mem, hy_lt⟩ :=
      exists_lt_of_csInf_lt (excursionImage_nonempty_aux f hrt.le) (s := f '' Icc r t) hb
    obtain ⟨u, hu_mem, rfl⟩ := hy_mem
    rcases lt_or_eq_of_le hu_mem.1 with hru | hru
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hru)] with s hs
      exact lt_of_le_of_lt
        (excursionInf_le_aux f hf (s := s) (t := t) (u := u) ⟨hs.le, hu_mem.2⟩) hy_lt
    · have hur : u = r := hru.symm
      subst u
      have hf_ev : ∀ᶠ s in 𝓝[Ici r] r, f s < b :=
        hrightF.eventually (Iio_mem_nhds hy_lt)
      have hst_ev : ∀ᶠ s in 𝓝[Ici r] r, s < t :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)
      filter_upwards [hf_ev, hst_ev] with s hs hst
      exact lt_of_le_of_lt
        (excursionInf_le_aux f hf (s := s) (t := t) (u := s) ⟨le_rfl, hst.le⟩) hs

private noncomputable def pseudoInfExt (f : D 1 ℝ) (t : I) (s : I) : ℝ :=
  if s ≤ t then pathInf f s t else f t

private lemma pseudoInfExt_monotone (hf : IsLoopExcursion f) (t : I) :
    Monotone (pseudoInfExt f t) := by
  intro s u hsu
  by_cases hut : u ≤ t
  · have hst : s ≤ t := hsu.trans hut
    simp [pseudoInfExt, hst, hut]
    exact le_excursionInf_aux f hut fun v hv =>
      excursionInf_le_aux f hf (s := s) (t := t) ⟨hsu.trans hv.1, hv.2⟩
  · have htu : t < u := lt_of_not_ge hut
    by_cases hst : s ≤ t
    · simp [pseudoInfExt, hst, hut]
      exact excursionInf_le_aux f hf (s := s) (t := t) (u := t) ⟨hst, le_rfl⟩
    · have hts : t < s := lt_of_not_ge hst
      simp [pseudoInfExt, hst, hut]

private lemma pseudoInfExt_continuousWithinAt (hf : IsLoopExcursion f) (t : I) {r : I} (hrt : r < t) :
    ContinuousWithinAt (pseudoInfExt f t) (Ici r) r := by
  have hpath := pseudo_continuousWithinAt_pathInf_left hf hrt
  refine hpath.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)] with s hs
    have hst : s ≤ t := (show s < t from hs).le
    simp only [pseudoInfExt]
    rw [ite_eq_left hst]
  · simp only [pseudoInfExt]
    rw [ite_eq_left hrt.le]

private lemma leftLim_pseudoInfExt_le (hf : IsLoopExcursion f) (t : I) {r : I}
    (hr0 : (0 : I) < r) (hrt : r ≤ t) :
    Function.leftLim (pseudoInfExt f t) r =
      min (Function.leftLim f r) (pathInf f r t) := by
  let g := pseudoInfExt f t
  have hg : Monotone g := pseudoInfExt_monotone hf t
  have hEq1 : g =ᶠ[𝓝[<] r] (fun s : I => pathInf f s t) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : s ≤ t := hs.le.trans hrt
    simp [g, pseudoInfExt, hst]
  have hEq2 : (fun s : I => pathInf f s t) =ᶠ[𝓝[<] r]
      (fun s : I => min (pathInf f s r) (pathInf f r t)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pseudo_pathInf_split hf hs.le hrt
  have htend_path : Tendsto (fun s : I => pathInf f s r) (𝓝[<] r)
      (𝓝 (Function.leftLim f r)) := pseudo_tendsto_pathInf_left hf r
  have htend_min : Tendsto (fun s : I => min (pathInf f s r) (pathInf f r t)) (𝓝[<] r)
      (𝓝 (min (Function.leftLim f r) (pathInf f r t))) :=
    htend_path.min tendsto_const_nhds
  have htend_pathT : Tendsto (fun s : I => pathInf f s t) (𝓝[<] r)
      (𝓝 (min (Function.leftLim f r) (pathInf f r t))) :=
    (tendsto_congr' hEq2).mpr htend_min
  have htend_g : Tendsto g (𝓝[<] r)
      (𝓝 (min (Function.leftLim f r) (pathInf f r t))) :=
    (tendsto_congr' hEq1).mpr htend_pathT
  have hnebot : NeBot (𝓝[<] r) := pseudo_nhdsLT_neBot_of_pos hr0
  let _ := hnebot
  exact tendsto_nhds_unique (hg.tendsto_leftLim r) htend_g

private lemma leftLim_pseudoInfExt_gt (hf : IsLoopExcursion f) (t : I) {r : I} (htr : t < r) :
    Function.leftLim (pseudoInfExt f t) r = f t := by
  let g := pseudoInfExt f t
  have hg : Monotone g := pseudoInfExt_monotone hf t
  have hev : g =ᶠ[𝓝[<] r] (fun _ : I => f t) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htr)] with s hs
    have hst : ¬ s ≤ t := not_le_of_gt (show t < s from hs)
    simp only [g, pseudoInfExt]
    rw [ite_eq_right hst]
  have hconst : Tendsto g (𝓝[<] r) (𝓝 (f t)) :=
    (tendsto_const_nhds (x := f t)).congr' hev.symm
  have hrpos : (0 : I) < r := lt_of_le_of_lt bot_le htr
  have hnebot : NeBot (𝓝[<] r) := pseudo_nhdsLT_neBot_of_pos hrpos
  let _ := hnebot
  exact tendsto_nhds_unique (hg.tendsto_leftLim r) hconst

private lemma pseudoInfExt_sub_leftLim (hf : IsLoopExcursion f) (t r : I) :
    pseudoInfExt f t r - Function.leftLim (pseudoInfExt f t) r = excursionTotalCoord f r t := by
  by_cases hr0 : r = 0
  · subst r
    have hzero := pseudo_pathInf_zero hf t
    have h0t : (0 : I) ≤ t := bot_le
    have hinf0 : pseudoInfExt f t (0 : I) = 0 := by
      simp only [pseudoInfExt]
      rw [ite_eq_left h0t, hzero]
    have hleft0 : Function.leftLim (pseudoInfExt f t) (0 : I) = 0 := by
      rw [leftLim_eq_of_isBot (f := pseudoInfExt f t) (a := (0 : I)) fun b : I => b.2.1, hinf0]
    have hcoord0 : excursionAncestorCoord f (0 : I) t = 0 := by
      change pathInf f 0 t - Function.leftLim f (0 : I) = 0
      rw [hzero, leftLim_zero_aux f, hf.1, sub_self]
    have hcoord : excursionTotalCoord f (0 : I) t = 0 := by
      simp [excursionTotalCoord, hcoord0]
    rw [hleft0, hinf0, sub_zero, hcoord]
  · have hrpos : (0 : I) < r := bot_lt_iff_ne_bot.mpr hr0
    by_cases hrt : r ≤ t
    · have hleft := leftLim_pseudoInfExt_le hf t hrpos hrt
      have hri : pseudoInfExt f t r = pathInf f r t := by simp [pseudoInfExt, hrt]
      have hcoord : excursionTotalCoord f r t =
          max (pathInf f r t - Function.leftLim f r) 0 := by
        simp [excursionTotalCoord, excursionAncestorCoord, excursionInf, pathInf, hrt]
      rw [hri, hleft, hcoord]
      by_cases hle : Function.leftLim f r ≤ pathInf f r t
      · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
      · have hlt : pathInf f r t < Function.leftLim f r := lt_of_not_ge hle
        rw [min_eq_right hlt.le, sub_self, max_eq_right (sub_nonpos.mpr hlt.le)]
    · have htr : t < r := lt_of_not_ge hrt
      have hleft := leftLim_pseudoInfExt_gt hf t htr
      have hri : pseudoInfExt f t r = f t := by simp [pseudoInfExt, hrt]
      rw [hri, hleft, sub_self]
      simp [excursionTotalCoord, hrt]

private theorem pseudo_monotone_range_add_tsum (g : I → ℝ) (t : I) (hmono : Monotone g)
    (hright : ∀ r : I, r < t → ContinuousWithinAt g (Ici r) r) :
    g t - g 0 = volume.real (g '' Iic t) +
      ∑' r : I, if r ≤ t then g r - Function.leftLim g r else 0 := by
  classical
  let jump : I → ℝ := fun r => if r ≤ t then g r - Function.leftLim g r else 0
  have hleft_le : ∀ r, Function.leftLim g r ≤ g r := fun r => hmono.leftLim_le le_rfl
  have hjump_nonneg : ∀ r, 0 ≤ jump r := by
    intro r
    by_cases hrt : r ≤ t
    · simp [jump, hrt, sub_nonneg.mpr (hleft_le r)]
    · simp [jump, hrt]
  let J : Set I := {r | r ≤ t ∧ Function.leftLim g r < g r}
  have hJcount : J.Countable := by
    refine hmono.countable_not_continuousAt.mono ?_
    intro r hr hcont
    have hcontIio : ContinuousWithinAt g (Iio r) r :=
      hcont.continuousWithinAt.mono fun x _ => trivial
    have hleft : Function.leftLim g r = g r :=
      (hmono.continuousWithinAt_Iio_iff_leftLim_eq).mp hcontIio
    exact (ne_of_lt hr.2) hleft
  let gap : I → Set ℝ := fun r => Ioo (Function.leftLim g r) (g r)
  let G : Set ℝ := ⋃ r ∈ J, gap r
  have hGmeas : MeasurableSet G :=
    (isOpen_biUnion fun r _ => isOpen_Ioo).measurableSet
  have hdisj : J.PairwiseDisjoint gap := by
    intro r hr s hs hne
    apply Set.disjoint_left.mpr
    intro y hyr hys
    rcases lt_or_gt_of_ne hne with hrs | hsr
    · have hle : g r ≤ Function.leftLim g s := hmono.le_leftLim hrs
      linarith [hyr.2, hys.1]
    · have hle : g s ≤ Function.leftLim g r := hmono.le_leftLim hsr
      linarith [hyr.1, hys.2]
  have hGmeasure_sub : volume G = ∑' r : J, ENNReal.ofReal (jump r) := by
    calc
      volume G = ∑' r : J, volume (gap r) := by
        exact measure_biUnion hJcount hdisj fun r _ => measurableSet_Ioo
      _ = ∑' r : J, ENNReal.ofReal (jump r) := by
        apply tsum_congr
        intro r
        have hjr : jump r = g r - Function.leftLim g r := by
          simp [jump, (show (r : I) ≤ t from r.2.1)]
        rw [Real.volume_Ioo, hjr]
  have hGmeasure : volume G = ∑' r : I, ENNReal.ofReal (jump r) := by
    calc
      volume G = ∑' r : J, ENNReal.ofReal (jump r) := hGmeasure_sub
      _ = ∑' r : I, if r ∈ J then ENNReal.ofReal (jump r) else 0 := by
        simpa [Set.indicator] using
          (tsum_subtype J (fun r : I => ENNReal.ofReal (jump r)))
      _ = ∑' r : I, ENNReal.ofReal (jump r) := by
        apply tsum_congr
        intro r
        by_cases hr : r ∈ J
        · simp [hr]
        · have hjr0 : jump r = 0 := by
            simp only [jump]
            by_cases hrt : r ≤ t
            · have hnotlt : ¬ Function.leftLim g r < g r := fun hlt => hr ⟨hrt, hlt⟩
              have heq : Function.leftLim g r = g r :=
                le_antisymm (hleft_le r) (not_lt.mp hnotlt)
              simp [hrt, heq]
            · simp [hrt]
          simp [hr, hjr0]
  let E : Set ℝ := Function.leftLim g '' J
  have hEcount : E.Countable := by
    simpa [E] using hJcount.image (fun r : I => Function.leftLim g r)
  have hEmeasure : volume E = 0 := hEcount.measure_zero volume
  have hEreal : volume.real E = 0 := by
    simp [Measure.real, hEmeasure]
  have hcover : Icc (g 0) (g t) ⊆ (g '' Iic t) ∪ G ∪ E := by
    intro y hy
    by_cases hyR : y ∈ g '' Iic t
    · exact Or.inl (Or.inl hyR)
    · by_cases hyG : y ∈ G
      · exact Or.inl (Or.inr hyG)
      · right
        have hy0 : g 0 < y := by
          apply lt_of_le_of_ne hy.1
          intro heq
          exact hyR ⟨0, by simp, heq⟩
        have hyt : y < g t := by
          apply lt_of_le_of_ne hy.2
          intro heq
          exact hyR ⟨t, by simp, heq.symm⟩
        let S : Set I := {s | s ≤ t ∧ y < g s}
        have hSne : S.Nonempty := ⟨t, le_rfl, hyt⟩
        let r : I := sInf S
        have hr_le_t : r ≤ t := sInf_le ⟨le_rfl, hyt⟩
        have hbelow : ∀ s : I, s < r → g s ≤ y := by
          intro s hsr
          have hst : s ≤ t := hsr.le.trans hr_le_t
          have hsnot : s ∉ S := fun hs => not_lt_of_ge (sInf_le hs) hsr
          exact le_of_not_gt fun hys => hsnot ⟨hst, hys⟩
        have hy_le_gr : y ≤ g r := by
          rcases lt_or_eq_of_le hr_le_t with hrt | hreq
          · obtain ⟨u, hu_anti, hu_mem, hu_lim⟩ := exists_seq_strictAnti_tendsto' hrt
            have huS : ∀ n, u n ∈ S := by
              intro n
              have hlt : r < u n := (hu_mem n).1
              obtain ⟨v, hvS, hvlt⟩ := (sInf_lt_iff).mp hlt
              exact ⟨(hu_mem n).2.le, hvS.2.trans_le (hmono hvlt.le)⟩
            have htend : Tendsto (fun n => g (u n)) atTop (𝓝 (g r)) := by
              have hwithin : Tendsto u atTop (𝓝[Ici r] r) :=
                tendsto_nhdsWithin_iff.mpr
                  ⟨hu_lim, Eventually.of_forall fun n => (hu_mem n).1.le⟩
              exact ((hright r hrt).tendsto.comp hwithin)
            exact ge_of_tendsto htend (Eventually.of_forall fun n => (huS n).2.le)
          · rw [hreq]
            exact hyt.le
        have hy_gr : y < g r := by
          apply lt_of_le_of_ne hy_le_gr
          intro heq
          exact hyR ⟨r, hr_le_t, heq.symm⟩
        have hrpos : (0 : I) < r := by
          apply bot_lt_iff_ne_bot.mpr
          intro hr0
          have hgr0 : g r = g 0 := by rw [hr0]; rfl
          linarith
        have hnebot : NeBot (𝓝[<] r) := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
            (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hrpos⟩))]
          exact Set.mem_Iic.mpr le_rfl
        have hleft_le_y : Function.leftLim g r ≤ y := by
          let _ := hnebot
          apply le_of_tendsto (hmono.tendsto_leftLim r)
          filter_upwards [self_mem_nhdsWithin] with s hsr
          exact hbelow s hsr
        have hleft_eq_y : Function.leftLim g r = y := by
          by_contra hne
          have hlt : Function.leftLim g r < y := lt_of_le_of_ne hleft_le_y hne
          have hrJ : r ∈ J := ⟨hr_le_t, hlt.trans hy_gr⟩
          have hyGap : y ∈ Ioo (Function.leftLim g r) (g r) := ⟨hlt, hy_gr⟩
          apply hyG
          simp only [G, Set.mem_iUnion, exists_prop]
          exact ⟨r, hrJ, hyGap⟩
        have hrJ : r ∈ J := ⟨hr_le_t, hleft_eq_y ▸ hy_gr⟩
        simp only [E, Set.mem_image]
        exact ⟨r, hrJ, hleft_eq_y⟩
  have hRsub : g '' Iic t ⊆ Icc (g 0) (g t) := by
    rintro y ⟨s, hs, rfl⟩
    exact ⟨hmono bot_le, hmono hs⟩
  have hGsub : G ⊆ Icc (g 0) (g t) := by
    intro y hy
    simp only [G, Set.mem_iUnion, exists_prop] at hy
    obtain ⟨r, hrJ, hyL, hyU⟩ := hy
    have hr_le : r ≤ t := hrJ.1
    have hleft_ge : g 0 ≤ Function.leftLim g r := by
      by_cases hr0 : r = 0
      · subst r
        rw [leftLim_eq_of_isBot (f := g) (a := (0 : I)) fun b : I => b.2.1]
      · exact hmono.le_leftLim (bot_lt_iff_ne_bot.mpr hr0)
    exact ⟨hleft_ge.trans hyL.le, hyU.le.trans (hmono hr_le)⟩
  have hEsub : E ⊆ Icc (g 0) (g t) := by
    intro y hy
    simp only [E, Set.mem_image] at hy
    obtain ⟨r, hrJ, rfl⟩ := hy
    have hr_le : r ≤ t := hrJ.1
    have hleft_ge : g 0 ≤ Function.leftLim g r := by
      by_cases hr0 : r = 0
      · subst r
        rw [leftLim_eq_of_isBot (f := g) (a := (0 : I)) fun b : I => b.2.1]
      · exact hmono.le_leftLim (bot_lt_iff_ne_bot.mpr hr0)
    exact ⟨hleft_ge, (hleft_le r).trans (hmono hr_le)⟩
  have hRGdisj : Disjoint (g '' Iic t) G := by
    apply Set.disjoint_left.mpr
    rintro y ⟨s, hs, rfl⟩ hyG
    simp only [G, Set.mem_iUnion, exists_prop] at hyG
    obtain ⟨r, hrJ, hyL, hyU⟩ := hyG
    rcases lt_or_ge s r with hsr | hrs
    · have hle : g s ≤ Function.leftLim g r := hmono.le_leftLim hsr
      linarith
    · have hle : g r ≤ g s := hmono hrs
      linarith
  have hIcc_fin : volume (Icc (g 0) (g t)) ≠ ∞ := by
    simp [Real.volume_Icc]
  have hUnion_fin : volume ((g '' Iic t) ∪ G ∪ E) ≠ ∞ :=
    measure_ne_top_of_subset (by
      intro y hy
      rcases hy with h | h
      · rcases h with h | h
        · exact hRsub h
        · exact hGsub h
      · exact hEsub h) hIcc_fin
  have hle_total : g t - g 0 ≤ volume.real (g '' Iic t) + volume.real G := by
    calc
      g t - g 0 = volume.real (Icc (g 0) (g t)) :=
        (Real.volume_real_Icc_of_le (hmono bot_le)).symm
      _ ≤ volume.real ((g '' Iic t) ∪ G ∪ E) := measureReal_mono hcover hUnion_fin
      _ = volume.real (((g '' Iic t) ∪ G) ∪ E) := rfl
      _ ≤ volume.real ((g '' Iic t) ∪ G) + volume.real E := measureReal_union_le _ _
      _ ≤ (volume.real (g '' Iic t) + volume.real G) + volume.real E :=
        add_le_add (measureReal_union_le _ _) le_rfl
      _ = volume.real (g '' Iic t) + volume.real G := by rw [hEreal, add_zero]
  have hDiff_fin : volume (Icc (g 0) (g t) \ G) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset hIcc_fin
  have hRsubDiff : g '' Iic t ⊆ Icc (g 0) (g t) \ G := by
    intro y hy
    exact ⟨hRsub hy, fun hyG => Set.disjoint_left.mp hRGdisj hy hyG⟩
  have hRleDiff : volume.real (g '' Iic t) ≤ volume.real (Icc (g 0) (g t) \ G) :=
    measureReal_mono hRsubDiff hDiff_fin
  have hGfin : volume G ≠ ∞ := measure_ne_top_of_subset hGsub hIcc_fin
  have hadd := measureReal_add_sdiff (μ := volume) (s := G) (t := Icc (g 0) (g t))
    hGmeas hGfin hIcc_fin
  have hunion : G ∪ Icc (g 0) (g t) = Icc (g 0) (g t) := union_eq_right.mpr hGsub
  rw [hunion] at hadd
  have hge_total : volume.real (g '' Iic t) + volume.real G ≤ g t - g 0 := by
    calc
      volume.real (g '' Iic t) + volume.real G = volume.real G + volume.real (g '' Iic t) := by
        ring
      _ ≤ volume.real G + volume.real (Icc (g 0) (g t) \ G) :=
        add_le_add le_rfl hRleDiff
      _ = volume.real (Icc (g 0) (g t)) := hadd
      _ = g t - g 0 := Real.volume_real_Icc_of_le (hmono bot_le)
  have hGreal : volume.real G = ∑' r : I, jump r := by
    calc
      volume.real G = (volume G).toReal := rfl
      _ = (∑' r : I, ENNReal.ofReal (jump r)).toReal := by rw [hGmeasure]
      _ = ∑' r : I, (ENNReal.ofReal (jump r)).toReal :=
        ENNReal.tsum_toReal_eq fun r => ENNReal.ofReal_ne_top
      _ = ∑' r : I, jump r := by
        apply tsum_congr
        intro r
        exact ENNReal.toReal_ofReal (hjump_nonneg r)
  have hmain : g t - g 0 = volume.real (g '' Iic t) + volume.real G :=
    le_antisymm hle_total hge_total
  rw [hmain, hGreal]



private noncomputable def pseudoClip (f : D 1 ℝ) (u : I) (m : ℝ) (r : I) : ℝ :=
  max (pseudoInfExt f u r) m

private lemma pseudoClip_monotone (hf : IsLoopExcursion f) (u : I) (m : ℝ) :
    Monotone (pseudoClip f u m) :=
  (pseudoInfExt_monotone hf u).max monotone_const

private lemma leftLim_pseudoClip (hf : IsLoopExcursion f) (u : I) (m : ℝ) (r : I) :
    Function.leftLim (pseudoClip f u m) r =
      max (Function.leftLim (pseudoInfExt f u) r) m := by
  by_cases hr0 : r = 0
  · subst r
    rw [leftLim_eq_of_isBot (f := pseudoClip f u m) (a := (0 : I)) fun b : I => b.2.1,
      leftLim_eq_of_isBot (f := pseudoInfExt f u) (a := (0 : I)) fun b : I => b.2.1]
    rfl
  · have hrpos : (0 : I) < r := bot_lt_iff_ne_bot.mpr hr0
    have hnebot : NeBot (𝓝[<] r) := pseudo_nhdsLT_neBot_of_pos hrpos
    let _ := hnebot
    exact tendsto_nhds_unique ((pseudoClip_monotone hf u m).tendsto_leftLim r)
      (((pseudoInfExt_monotone hf u).tendsto_leftLim r).max tendsto_const_nhds)

private lemma pseudo_clipped_range_add_tsum (hf : IsLoopExcursion f) (u : I)
    {m : ℝ} (hm0 : 0 ≤ m) (hmu : m ≤ f u) :
    f u - m = volume.real (pseudoClip f u m '' Iic u) + ∑' r : I,
      if r ≤ u then pseudoClip f u m r - Function.leftLim (pseudoClip f u m) r else 0 := by
  have hgen := pseudo_monotone_range_add_tsum (pseudoClip f u m) u
    (pseudoClip_monotone hf u m) (fun r hr =>
      (pseudoInfExt_continuousWithinAt hf u hr).max continuousWithinAt_const)
  have hu : pseudoClip f u m u = f u := by
    have hself : pathInf f u u = f u := excursionInf_self_aux f u
    simp [pseudoClip, pseudoInfExt, hself, hmu]
  have h0 : pseudoClip f u m 0 = m := by
    simp [pseudoClip, pseudoInfExt, pseudo_pathInf_zero hf u, hm0]
  simpa only [hu, h0] using hgen


private lemma pseudo_infRange_subset_Icc (hf : IsLoopExcursion f) (t : I) :
    infRange f t ⊆ Icc 0 (f t) := by
  rintro y ⟨s, hs, rfl⟩
  exact ⟨le_excursionInf_aux f hs fun u _ => hf.2.2.1 u,
    excursionInf_le_aux f hf (s := s) (t := t) (u := t) ⟨hs, le_rfl⟩⟩

private lemma pseudo_infRange_finite (hf : IsLoopExcursion f) (t : I) :
    volume (infRange f t) ≠ ∞ := by
  apply measure_ne_top_of_subset (pseudo_infRange_subset_Icc hf t)
  simp [Real.volume_Icc]

private lemma pseudoClip_range_measure (hf : IsLoopExcursion f) (u : I)
    {m : ℝ} (hm0 : 0 ≤ m) :
    volume.real (pseudoClip f u m '' Iic u) = volume.real (infRange f u ∩ Ici m) := by
  have himg : pseudoClip f u m '' Iic u = (fun y => max y m) '' infRange f u := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨pathInf f q u, ⟨q, hq, rfl⟩, ?_⟩
      have hqu : q ≤ u := hq
      simp [pseudoClip, pseudoInfExt, hqu]
    · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
      have hqu : q ≤ u := hq
      exact ⟨q, hq, by simp [pseudoClip, pseudoInfExt, hqu]⟩
  have hz : (0 : ℝ) ∈ infRange f u :=
    ⟨0, show (0 : I) ≤ u from bot_le, pseudo_pathInf_zero hf u⟩
  have hmax : (fun y => max y m) '' infRange f u = (infRange f u ∩ Ici m) ∪ {m} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hmx : m ≤ x
      · change max x m ∈ (infRange f u ∩ Ici m) ∪ {m}
        rw [max_eq_left hmx]
        exact Or.inl ⟨hx, hmx⟩
      · exact Or.inr (by simp [max_eq_right (le_of_not_ge hmx)])
    · intro hy
      rcases hy with hy | hy
      · exact ⟨y, hy.1, max_eq_left hy.2⟩
      · have hyeq : y = m := by simpa using hy
        subst y
        exact ⟨0, hz, max_eq_right hm0⟩
  have hmeasure : volume.real ((infRange f u ∩ Ici m) ∪ {m}) =
      volume.real (infRange f u ∩ Ici m) := by
    apply le_antisymm
    · calc
        volume.real ((infRange f u ∩ Ici m) ∪ {m}) ≤
            volume.real (infRange f u ∩ Ici m) + volume.real {m} :=
          measureReal_union_le _ _
        _ = volume.real (infRange f u ∩ Ici m) := by simp [Measure.real]
    · exact measureReal_le_measureReal_union_left (by simp)
  rw [himg, hmax, hmeasure]


private noncomputable def pseudoJump (f : D 1 ℝ) (u : I) (m : ℝ) (r : I) : ℝ :=
  if r ≤ u then pseudoClip f u m r - Function.leftLim (pseudoClip f u m) r else 0

private lemma pseudoJump_nonneg (hf : IsLoopExcursion f) (u : I) (m : ℝ) (r : I) :
    0 ≤ pseudoJump f u m r := by
  by_cases hru : r ≤ u
  · rw [pseudoJump, ite_eq_left hru]
    exact sub_nonneg.mpr ((pseudoClip_monotone hf u m).leftLim_le le_rfl)
  · simp [pseudoJump, hru]

private lemma pseudoJump_le_totalCoord (hf : IsLoopExcursion f) (u : I) (m : ℝ) (r : I) :
    pseudoJump f u m r ≤ excursionTotalCoord f r u := by
  by_cases hru : r ≤ u
  · rw [pseudoJump, ite_eq_left hru, ← pseudoInfExt_sub_leftLim hf u r, pseudoClip,
      leftLim_pseudoClip hf u m r]
    have hLG := (pseudoInfExt_monotone hf u).leftLim_le (show r ≤ r from le_rfl)
    rcases le_total m (Function.leftLim (pseudoInfExt f u) r) with hmL | hLm
    · have hmG : m ≤ pseudoInfExt f u r := hmL.trans hLG
      rw [max_eq_left hmL, max_eq_left hmG]
    · rcases le_total m (pseudoInfExt f u r) with hmG | hGm
      · rw [max_eq_right hLm, max_eq_left hmG]
        linarith
      · rw [max_eq_right hLm, max_eq_right hGm]
        simpa only [sub_self] using sub_nonneg.mpr hLG
  · simp [pseudoJump, hru, (excursionTotalCoord_spec f hf r u).1.1]

private lemma summable_pseudoJump (hf : IsLoopExcursion f) (u : I) (m : ℝ) :
    Summable (pseudoJump f u m) := by
  apply (summable_excursionTotalCoord f hf u).of_nonneg_of_le
  · exact pseudoJump_nonneg hf u m
  · exact pseudoJump_le_totalCoord hf u m

private lemma pseudo_coordinate_diff_le {L G m : ℝ} (hLG : L ≤ G) :
    |(G - L) - (min G m - min L m)| ≤ max G m - max L m := by
  rcases le_total m L with hmL | hLm
  · have hmG : m ≤ G := hmL.trans hLG
    rw [min_eq_right hmG, min_eq_right hmL, max_eq_left hmG, max_eq_left hmL,
      sub_self, sub_zero, abs_of_nonneg (sub_nonneg.mpr hLG)]
  · rcases le_total m G with hmG | hGm
    · rw [min_eq_right hmG, min_eq_left hLm, max_eq_left hmG, max_eq_right hLm]
      rw [show (G - L) - (m - L) = G - m by ring, abs_of_nonneg (sub_nonneg.mpr hmG)]
    · rw [min_eq_left hGm, min_eq_left hLm, max_eq_right hGm, max_eq_right hLm]
      simp


private lemma pseudoLoopTerm_le_abs (hf : IsLoopExcursion f) (s t r : I) :
    excursionLoopTerm f s t r ≤
      |excursionTotalCoord f r s - excursionTotalCoord f r t| :=
  (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
    _ _ _ (excursionTotalCoord_spec f hf r s).1
    (excursionTotalCoord_spec f hf r t).1
    (excursionTotalCoord_spec f hf r t).1).2.2.2.2

private lemma pseudoLoopTerm_le_jumps (hf : IsLoopExcursion f) {s t : I} (hst : s < t)
    (r : I) : excursionLoopTerm f s t r ≤
      pseudoJump f s (pathInf f s t) r +
        if r = t then 0 else pseudoJump f t (pathInf f s t) r := by
  classical
  let m := pathInf f s t
  change excursionLoopTerm f s t r ≤ pseudoJump f s m r +
    if r = t then 0 else pseudoJump f t m r
  have hm0 : 0 ≤ m := le_excursionInf_aux f hst.le fun u _ => hf.2.2.1 u
  have hterm := pseudoLoopTerm_le_abs hf s t r
  by_cases hrs : r ≤ s
  · by_cases hr0 : r = 0
    · subst r
      have hGs : pseudoInfExt f s 0 = 0 := by
        simp [pseudoInfExt, pseudo_pathInf_zero hf s]
      have hGt : pseudoInfExt f t 0 = 0 := by
        simp [pseudoInfExt, pseudo_pathInf_zero hf t]
      have hLs : Function.leftLim (pseudoInfExt f s) 0 = 0 := by
        rw [leftLim_eq_of_isBot (f := pseudoInfExt f s) (a := (0 : I)) fun b : I => b.2.1,
          hGs]
      have hLt : Function.leftLim (pseudoInfExt f t) 0 = 0 := by
        rw [leftLim_eq_of_isBot (f := pseudoInfExt f t) (a := (0 : I)) fun b : I => b.2.1,
          hGt]
      have hps : excursionTotalCoord f 0 s = 0 := by
        have h := pseudoInfExt_sub_leftLim hf s 0
        rw [hGs, hLs, sub_self] at h
        exact h.symm
      have hpt : excursionTotalCoord f 0 t = 0 := by
        have h := pseudoInfExt_sub_leftLim hf t 0
        rw [hGt, hLt, sub_self] at h
        exact h.symm
      have hjs : pseudoJump f s m 0 = 0 := by
        rw [pseudoJump, ite_eq_left (show (0 : I) ≤ s from bot_le),
          leftLim_pseudoClip hf s m 0, hLs]
        simp [pseudoClip, hGs, hm0]
      rw [hps, hpt, sub_self, abs_zero] at hterm
      apply hterm.trans
      rw [hjs, zero_add]
      split_ifs
      · exact le_rfl
      · exact pseudoJump_nonneg hf t m 0
    · have hrpos : (0 : I) < r := bot_lt_iff_ne_bot.mpr hr0
      let L := Function.leftLim (pseudoInfExt f s) r
      let G := pseudoInfExt f s r
      have hLG : L ≤ G := (pseudoInfExt_monotone hf s).leftLim_le le_rfl
      have hG : pseudoInfExt f t r = min G m := by
        dsimp only [G, m]
        simp only [pseudoInfExt]
        rw [ite_eq_left hrs, ite_eq_left (hrs.trans hst.le)]
        exact pseudo_pathInf_split hf hrs hst.le
      have hL : Function.leftLim (pseudoInfExt f t) r = min L m := by
        dsimp only [L, m]
        rw [leftLim_pseudoInfExt_le hf t hrpos (hrs.trans hst.le),
          leftLim_pseudoInfExt_le hf s hrpos hrs, pseudo_pathInf_split hf hrs hst.le,
          min_assoc]
      have hps : excursionTotalCoord f r s = G - L := by
        rw [← pseudoInfExt_sub_leftLim hf s r]
      have hpt : excursionTotalCoord f r t = min G m - min L m := by
        rw [← pseudoInfExt_sub_leftLim hf t r, hG, hL]
      have hjs : pseudoJump f s m r = max G m - max L m := by
        rw [pseudoJump, ite_eq_left hrs, leftLim_pseudoClip hf s m r]
        rfl
      rw [hps, hpt] at hterm
      apply hterm.trans
      rw [hjs]
      exact (pseudo_coordinate_diff_le hLG).trans (le_add_of_nonneg_right (by
        split_ifs
        · exact le_rfl
        · exact pseudoJump_nonneg hf t m r))
  · have hsr : s < r := lt_of_not_ge hrs
    by_cases hrt : r < t
    · have hrpos : (0 : I) < r := bot_le.trans_lt hsr
      let L := Function.leftLim (pseudoInfExt f t) r
      let G := pseudoInfExt f t r
      have hLG : L ≤ G := (pseudoInfExt_monotone hf t).leftLim_le le_rfl
      have hmL : m ≤ L := by
        dsimp only [L]
        rw [leftLim_pseudoInfExt_le hf t hrpos hrt.le]
        apply le_min
        · exact (excursionInf_antitone_right_aux f hf hsr.le hrt.le).trans
            (excursionInf_le_leftLim_aux f hf hsr)
        · exact excursionInf_mono_left_aux f hf hsr.le hrt.le
      have hps : excursionTotalCoord f r s = 0 := by
        simp [excursionTotalCoord, not_le_of_gt hsr]
      have hpt : excursionTotalCoord f r t = G - L := by
        rw [← pseudoInfExt_sub_leftLim hf t r]
      have hjs : pseudoJump f s m r = 0 := by simp [pseudoJump, not_le_of_gt hsr]
      have hjt : pseudoJump f t m r = G - L := by
        rw [pseudoJump, ite_eq_left hrt.le, leftLim_pseudoClip hf t m r]
        change max G m - max L m = G - L
        rw [max_eq_left (hmL.trans hLG), max_eq_left hmL]
      rw [hps, hpt, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hLG)] at hterm
      simpa [hjs, hjt, hrt.ne] using hterm
    · by_cases hreq : r = t
      · subst r
        have hps : excursionTotalCoord f t s = 0 := by
          simp [excursionTotalCoord, not_le_of_gt hst]
        have hpt : excursionTotalCoord f t t = excursionJump f t :=
          (excursionTotalCoord_spec f hf t t).2.2.2
        have hjs : pseudoJump f s m t = 0 := by simp [pseudoJump, not_le_of_gt hst]
        have hmem : (0 : ℝ) ∈ Icc 0 (excursionJump f t) :=
          ⟨le_rfl, (excursionJump_nonneg f hf).1 t⟩
        have hz := (loopCircleDist_endpoints (excursionJump f t)
          ((excursionJump_nonneg f hf).1 t) 0 0 hmem hmem).1
        simp [excursionLoopTerm, hps, hpt, hjs, hz]
      · have htr : t < r := lt_of_le_of_ne (le_of_not_gt hrt) (Ne.symm hreq)
        have hps : excursionTotalCoord f r s = 0 := by
          simp [excursionTotalCoord, not_le_of_gt (hst.trans htr)]
        have hpt : excursionTotalCoord f r t = 0 := by
          simp [excursionTotalCoord, not_le_of_gt htr]
        have hjs : pseudoJump f s m r = 0 := by
          simp [pseudoJump, not_le_of_gt (hst.trans htr)]
        have hjt : pseudoJump f t m r = 0 := by simp [pseudoJump, not_le_of_gt htr]
        have hmem : (0 : ℝ) ∈ Icc 0 (excursionJump f r) :=
          ⟨le_rfl, (excursionJump_nonneg f hf).1 r⟩
        have hz := (loopCircleDist_laws (excursionJump f r)
          ((excursionJump_nonneg f hf).1 r) 0 0 0 hmem hmem hmem).2.1
        simp [excursionLoopTerm, hps, hpt, hjs, hjt, hz]


private lemma pseudoJump_self (hf : IsLoopExcursion f) {u : I} (hu : 0 < u)
    {m : ℝ} (hm : m ≤ Function.leftLim f u) :
    pseudoJump f u m u = excursionJump f u := by
  have hself : pathInf f u u = f u := excursionInf_self_aux f u
  have hleft := leftLim_pseudoInfExt_le hf u hu le_rfl
  rw [hself, min_eq_left (hf.2.2.2 u)] at hleft
  rw [pseudoJump, ite_eq_left le_rfl, leftLim_pseudoClip hf u m u, hleft]
  have hclip : pseudoClip f u m u = f u := by
    simp [pseudoClip, pseudoInfExt, hself, hm.trans (hf.2.2.2 u)]
  rw [hclip, max_eq_left hm]
  rfl

private lemma pseudo_continuousPartDist_eq (hf : IsLoopExcursion f) {s t : I}
    (hst : s < t) : continuousPartDist f s t =
      volume.real (infRange f s ∩ Ici (pathInf f s t)) +
        volume.real (infRange f t ∩ Ici (pathInf f s t)) := by
  let m := pathInf f s t
  let A := infRange f t ∩ Iio m
  have hA_eq : volume.real (infRange f t ∩ Iic m) = volume.real A := by
    have hfin : volume (infRange f t ∩ Iic m) ≠ ∞ :=
      measure_ne_top_of_subset inter_subset_left (pseudo_infRange_finite hf t)
    have hsub : infRange f t ∩ Iic m ⊆ A ∪ {m} := by
      intro y hy
      by_cases hylt : y < m
      · exact Or.inl ⟨hy.1, hylt⟩
      · exact Or.inr (by simp [le_antisymm hy.2 (le_of_not_gt hylt)])
    have hle : volume.real (infRange f t ∩ Iic m) ≤ volume.real A := by
      calc
        volume.real (infRange f t ∩ Iic m) ≤ volume.real (A ∪ {m}) :=
          measureReal_mono hsub (by
            apply measure_ne_top_of_subset (union_subset_union_left _ inter_subset_left)
            exact (measure_union_lt_top (lt_top_iff_ne_top.mpr (pseudo_infRange_finite hf t))
              (by simp)).ne)
        _ ≤ volume.real A + volume.real {m} := measureReal_union_le _ _
        _ = volume.real A := by simp [Measure.real]
    apply le_antisymm hle
    have hAsub : A ⊆ infRange f t ∩ Iic m := fun y hy => ⟨hy.1, hy.2.le⟩
    exact measureReal_mono hAsub hfin
  have hmeasure (u : I) : continuousPart f u =
      volume.real (infRange f u ∩ Iio m) + volume.real (infRange f u ∩ Ici m) := by
    have h := measureReal_inter_add_sdiff (μ := volume) (s := infRange f u) (t := Iio m)
      measurableSet_Iio (pseudo_infRange_finite hf u)
    have hsdiff : infRange f u \ Iio m = infRange f u ∩ Ici m := by
      ext y
      simp only [Set.mem_sdiff, mem_inter_iff, mem_Iio, mem_Ici, not_lt]
    rw [hsdiff] at h
    exact h.symm
  have hmin := sInf_continuousPart hf hst.le
  have hbelow : volume.real (infRange f s ∩ Iio m) = volume.real A := by
    rw [show infRange f s ∩ Iio m = A from infRange_inter_Iio_pathInf hf hst.le]
  rw [continuousPartDist, uIcc_of_le hst.le, hmeasure s, hmeasure t, hmin, hA_eq, hbelow]
  ring

theorem looptreePseudometric_distance (hf : IsLoopExcursion f) {a : ℝ} (ha : 0 ≤ a) :
    (looptreePseudometric a f).distance = looptreeDist a f := by
  let C : C(I, ℝ) := ⟨continuousPart f, continuous_continuousPart hf⟩
  let d : CodedMetricMeasure.ContinuousPseudometric I :=
    { distance := fun s t => excursionLoopDist f s t + a * TreeCoding.treeDist C s t
      self := fun s => by simp [excursionLoopDist_self f hf, TreeCoding.treeDist_self]
      comm := fun s t => by rw [excursionLoopDist_comm f hf, TreeCoding.treeDist_comm]
      triangle := fun s t u => by
        have hloop := excursionLoopDist_triangle f hf s t u
        have htree := mul_le_mul_of_nonneg_left (TreeCoding.treeDist_triangle C s t u) ha
        linarith
      continuous_distance :=
        (continuous_excursionLoopDist f hf).add
          (continuous_const.mul (TreeCoding.continuous_treeDist C)) }
  have hd : d.distance = looptreeDist a f := by
    funext s t
    dsimp only [d]
    rw [looptreeDist_eq hf]
    rfl
  unfold looptreePseudometric
  split_ifs with h
  · exact h.choose_spec
  · exact (h ⟨d, hd⟩).elim

/-- The bound of the looptree distance by the path, with the left limit at the later time. -/
theorem looptreeDist_one_le (hf : IsLoopExcursion f) {s t : I} (hst : s < t) :
    looptreeDist 1 f s t ≤ f s + Function.leftLim f t - 2 * pathInf f s t := by
  classical
  let m := pathInf f s t
  let qs := pseudoJump f s m
  let qt := pseudoJump f t m
  let qt' : I → ℝ := fun r => if r = t then 0 else qt r
  have hm0 : 0 ≤ m := le_excursionInf_aux f hst.le fun u _ => hf.2.2.1 u
  have hms : m ≤ f s := excursionInf_le_aux f hf (s := s) (t := t) (u := s) ⟨le_rfl, hst.le⟩
  have hml : m ≤ Function.leftLim f t := excursionInf_le_leftLim_aux f hf hst
  have hmt : m ≤ f t := hml.trans (hf.2.2.2 t)
  have hsumS : Summable qs := summable_pseudoJump hf s m
  have hsumT : Summable qt := summable_pseudoJump hf t m
  have hsumT' : Summable qt' := by
    apply hsumT.of_nonneg_of_le
    · intro r
      dsimp only [qt']
      split_ifs
      · exact le_rfl
      · exact pseudoJump_nonneg hf t m r
    · intro r
      dsimp only [qt']
      split_ifs
      · exact pseudoJump_nonneg hf t m r
      · exact le_rfl
  have hE : excursionLoopDist f s t ≤ (∑' r, qs r) + ∑' r, qt' r := by
    calc
      excursionLoopDist f s t = ∑' r, excursionLoopTerm f s t r := rfl
      _ ≤ ∑' r, (qs r + qt' r) := by
        exact (summable_excursionLoopTerm f hf s t).tsum_le_tsum
          (fun r => pseudoLoopTerm_le_jumps hf hst r) (hsumS.add hsumT')
      _ = (∑' r, qs r) + ∑' r, qt' r := hsumS.tsum_add hsumT'
  have hdecompT : (∑' r, qt r) = qt t + ∑' r, qt' r := by
    let single : I → ℝ := fun r => if r = t then qt t else 0
    have hsumSingle : Summable single := (hasSum_ite_eq t (qt t)).summable
    calc
      (∑' r, qt r) = ∑' r, (single r + qt' r) := by
        apply tsum_congr
        intro r
        by_cases hrt : r = t
        · subst r
          simp [single, qt']
        · simp [single, qt', hrt]
      _ = (∑' r, single r) + ∑' r, qt' r := hsumSingle.tsum_add hsumT'
      _ = qt t + ∑' r, qt' r := by simp [single]
  have hIdS := pseudo_clipped_range_add_tsum hf s hm0 hms
  have hIdT := pseudo_clipped_range_add_tsum hf t hm0 hmt
  rw [pseudoClip_range_measure hf s hm0] at hIdS
  rw [pseudoClip_range_measure hf t hm0] at hIdT
  change f s - m = volume.real (infRange f s ∩ Ici m) + ∑' r, qs r at hIdS
  change f t - m = volume.real (infRange f t ∩ Ici m) + ∑' r, qt r at hIdT
  have htpos : (0 : I) < t := bot_le.trans_lt hst
  have hself : qt t = excursionJump f t := pseudoJump_self hf htpos hml
  have hIdT' : Function.leftLim f t - m =
      volume.real (infRange f t ∩ Ici m) + ∑' r, qt' r := by
    rw [hdecompT, hself] at hIdT
    dsimp only [excursionJump] at hIdT
    linarith
  have hD := pseudo_continuousPartDist_eq hf hst
  rw [looptreeDist_eq hf, one_mul]
  change excursionLoopDist f s t + continuousPartDist f s t ≤
    f s + Function.leftLim f t - 2 * m
  change continuousPartDist f s t = volume.real (infRange f s ∩ Ici m) +
    volume.real (infRange f t ∩ Ici m) at hD
  linarith

end LevyMaps
