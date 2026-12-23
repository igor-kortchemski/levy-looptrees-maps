module

public import LevyMaps.Statements.Definitions
public import BGW.Looptrees.ExcursionCoding
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.LeftRight

/-! # The continuous part of an excursion path -/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod BGW.Looptrees
open scoped unitInterval Topology ENNReal

variable {f : D 1 ℝ}

private lemma nhdsLT_neBot_of_pos {r : I} (hr : (0 : I) < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

/-- The range whose Lebesgue measure is `continuousPart f t`. -/
def infRange (f : D 1 ℝ) (t : I) : Set ℝ := (fun s => pathInf f s t) '' Iic t

private lemma pathInf_zero (hf : IsLoopExcursion f) (t : I) : pathInf f 0 t = 0 := by
  apply le_antisymm
  · exact (excursionInf_le_aux f hf (s := (0 : I)) (t := t) (u := 0)
      ⟨le_rfl, bot_le⟩).trans_eq hf.1
  · exact le_excursionInf_aux f bot_le fun u _ => hf.2.2.1 u

private lemma pathInf_split (hf : IsLoopExcursion f) {q s t : I} (hqs : q ≤ s) (hst : s ≤ t) :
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

private lemma tendsto_pathInf_left (hf : IsLoopExcursion f) (t : I) :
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

private lemma continuousWithinAt_pathInf_left (hf : IsLoopExcursion f) {r t : I} (hrt : r < t) :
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

private noncomputable def infExt (f : D 1 ℝ) (t : I) (s : I) : ℝ :=
  if s ≤ t then pathInf f s t else f t

private lemma infExt_monotone (hf : IsLoopExcursion f) (t : I) :
    Monotone (infExt f t) := by
  intro s u hsu
  by_cases hut : u ≤ t
  · have hst : s ≤ t := hsu.trans hut
    simp [infExt, hst, hut]
    exact le_excursionInf_aux f hut fun v hv =>
      excursionInf_le_aux f hf (s := s) (t := t) ⟨hsu.trans hv.1, hv.2⟩
  · have htu : t < u := lt_of_not_ge hut
    by_cases hst : s ≤ t
    · simp [infExt, hst, hut]
      exact excursionInf_le_aux f hf (s := s) (t := t) (u := t) ⟨hst, le_rfl⟩
    · have hts : t < s := lt_of_not_ge hst
      simp [infExt, hst, hut]

private lemma infExt_continuousWithinAt (hf : IsLoopExcursion f) (t : I) {r : I} (hrt : r < t) :
    ContinuousWithinAt (infExt f t) (Ici r) r := by
  have hpath := continuousWithinAt_pathInf_left hf hrt
  refine hpath.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)] with s hs
    have hst : s ≤ t := (show s < t from hs).le
    simp only [infExt]
    rw [ite_eq_left hst]
  · simp only [infExt]
    rw [ite_eq_left hrt.le]

private lemma leftLim_infExt_le (hf : IsLoopExcursion f) (t : I) {r : I}
    (hr0 : (0 : I) < r) (hrt : r ≤ t) :
    Function.leftLim (infExt f t) r =
      min (Function.leftLim f r) (pathInf f r t) := by
  let g := infExt f t
  have hg : Monotone g := infExt_monotone hf t
  have hEq1 : g =ᶠ[𝓝[<] r] (fun s : I => pathInf f s t) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : s ≤ t := hs.le.trans hrt
    simp [g, infExt, hst]
  have hEq2 : (fun s : I => pathInf f s t) =ᶠ[𝓝[<] r]
      (fun s : I => min (pathInf f s r) (pathInf f r t)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pathInf_split hf hs.le hrt
  have htend_path : Tendsto (fun s : I => pathInf f s r) (𝓝[<] r)
      (𝓝 (Function.leftLim f r)) := tendsto_pathInf_left hf r
  have htend_min : Tendsto (fun s : I => min (pathInf f s r) (pathInf f r t)) (𝓝[<] r)
      (𝓝 (min (Function.leftLim f r) (pathInf f r t))) :=
    htend_path.min tendsto_const_nhds
  have htend_pathT : Tendsto (fun s : I => pathInf f s t) (𝓝[<] r)
      (𝓝 (min (Function.leftLim f r) (pathInf f r t))) :=
    (tendsto_congr' hEq2).mpr htend_min
  have htend_g : Tendsto g (𝓝[<] r)
      (𝓝 (min (Function.leftLim f r) (pathInf f r t))) :=
    (tendsto_congr' hEq1).mpr htend_pathT
  have hnebot : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos hr0
  let _ := hnebot
  exact tendsto_nhds_unique (hg.tendsto_leftLim r) htend_g

private lemma leftLim_infExt_gt (hf : IsLoopExcursion f) (t : I) {r : I} (htr : t < r) :
    Function.leftLim (infExt f t) r = f t := by
  let g := infExt f t
  have hg : Monotone g := infExt_monotone hf t
  have hev : g =ᶠ[𝓝[<] r] (fun _ : I => f t) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htr)] with s hs
    have hst : ¬ s ≤ t := not_le_of_gt (show t < s from hs)
    simp only [g, infExt]
    rw [ite_eq_right hst]
  have hconst : Tendsto g (𝓝[<] r) (𝓝 (f t)) :=
    (tendsto_const_nhds (x := f t)).congr' hev.symm
  have hrpos : (0 : I) < r := lt_of_le_of_lt bot_le htr
  have hnebot : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos hrpos
  let _ := hnebot
  exact tendsto_nhds_unique (hg.tendsto_leftLim r) hconst

private lemma infExt_sub_leftLim (hf : IsLoopExcursion f) (t r : I) :
    infExt f t r - Function.leftLim (infExt f t) r = excursionTotalCoord f r t := by
  by_cases hr0 : r = 0
  · subst r
    have hzero := pathInf_zero hf t
    have h0t : (0 : I) ≤ t := bot_le
    have hinf0 : infExt f t (0 : I) = 0 := by
      simp only [infExt]
      rw [ite_eq_left h0t, hzero]
    have hleft0 : Function.leftLim (infExt f t) (0 : I) = 0 := by
      rw [leftLim_eq_of_isBot (f := infExt f t) (a := (0 : I)) fun b : I => b.2.1, hinf0]
    have hcoord0 : excursionAncestorCoord f (0 : I) t = 0 := by
      change pathInf f 0 t - Function.leftLim f (0 : I) = 0
      rw [hzero, leftLim_zero_aux f, hf.1, sub_self]
    have hcoord : excursionTotalCoord f (0 : I) t = 0 := by
      simp [excursionTotalCoord, hcoord0]
    rw [hleft0, hinf0, sub_zero, hcoord]
  · have hrpos : (0 : I) < r := bot_lt_iff_ne_bot.mpr hr0
    by_cases hrt : r ≤ t
    · have hleft := leftLim_infExt_le hf t hrpos hrt
      have hri : infExt f t r = pathInf f r t := by simp [infExt, hrt]
      have hcoord : excursionTotalCoord f r t =
          max (pathInf f r t - Function.leftLim f r) 0 := by
        simp [excursionTotalCoord, excursionAncestorCoord, excursionInf, pathInf, hrt]
      rw [hri, hleft, hcoord]
      by_cases hle : Function.leftLim f r ≤ pathInf f r t
      · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
      · have hlt : pathInf f r t < Function.leftLim f r := lt_of_not_ge hle
        rw [min_eq_right hlt.le, sub_self, max_eq_right (sub_nonpos.mpr hlt.le)]
    · have htr : t < r := lt_of_not_ge hrt
      have hleft := leftLim_infExt_gt hf t htr
      have hri : infExt f t r = f t := by simp [infExt, hrt]
      rw [hri, hleft, sub_self]
      simp [excursionTotalCoord, hrt]

private theorem monotone_range_add_tsum (g : I → ℝ) (t : I) (hmono : Monotone g)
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

theorem eq_continuousPart_add_tsum (hf : IsLoopExcursion f) (t : I) :
    f t = continuousPart f t + ∑' r : I, excursionTotalCoord f r t := by
  have hgen := monotone_range_add_tsum (infExt f t) t (infExt_monotone hf t)
    (fun r hr => infExt_continuousWithinAt hf t hr)
  have ht : infExt f t t = f t := by
    simp only [infExt]
    rw [ite_eq_left le_rfl]
    exact excursionInf_self_aux f t
  have h0 : infExt f t 0 = 0 := by
    simp [infExt, pathInf_zero hf t]
  have himg : infExt f t '' Iic t = infRange f t := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by simp [infExt, show s ≤ t from hs]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by simp [infExt, show s ≤ t from hs]⟩
  have hsum : (∑' r : I, if r ≤ t then infExt f t r - Function.leftLim (infExt f t) r else 0) =
      ∑' r : I, excursionTotalCoord f r t := by
    apply tsum_congr
    intro r
    by_cases hrt : r ≤ t
    · simp [hrt, infExt_sub_leftLim hf t r]
    · have htr : t < r := lt_of_not_ge hrt
      simp [excursionTotalCoord, hrt]
  rw [ht, h0, himg, hsum] at hgen
  simpa [continuousPart, infRange] using hgen

private lemma infRange_subset_Icc (hf : IsLoopExcursion f) (t : I) :
    infRange f t ⊆ Icc 0 (f t) := by
  rintro y ⟨q, hq, rfl⟩
  dsimp only
  have hqt : q ≤ t := hq
  exact ⟨le_excursionInf_aux f hqt fun u _ => hf.2.2.1 u,
    excursionInf_le_aux f hf (s := q) (t := t) (u := t) ⟨hqt, le_rfl⟩⟩

private lemma infRange_finite (hf : IsLoopExcursion f) (t : I) :
    volume (infRange f t) ≠ ∞ :=
  measure_ne_top_of_subset (infRange_subset_Icc hf t) (by simp [Real.volume_Icc])

private lemma infRange_inter_Iio_pathInf_aux (hf : IsLoopExcursion f) {s t : I} (hst : s ≤ t) :
    infRange f s ∩ Iio (pathInf f s t) = infRange f t ∩ Iio (pathInf f s t) := by
  ext y
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hy⟩
    dsimp only at hy ⊢
    have hqst : q ≤ s := hq
    have hsplit := pathInf_split hf hqst hst
    have hlt : pathInf f q s < pathInf f s t := hy
    have hpath : pathInf f q t = pathInf f q s := by
      rw [hsplit, min_eq_left hlt.le]
    exact ⟨⟨q, hqst.trans hst, hpath⟩, hy⟩
  · rintro ⟨⟨q, hq, rfl⟩, hy⟩
    dsimp only at hy ⊢
    have hy_lt : pathInf f q t < pathInf f s t := hy
    have hqst : q ≤ s := by
      by_contra hnot
      have hsq : s ≤ q := le_of_not_ge hnot
      have hle : pathInf f s t ≤ pathInf f q t :=
        excursionInf_mono_left_aux f hf hsq hq
      linarith
    have hsplit := pathInf_split hf hqst hst
    have hy' := hy_lt
    rw [hsplit] at hy'
    have hlt : pathInf f q s < pathInf f s t := by
      rcases min_lt_iff.mp hy' with h | h
      · exact h
      · exact (lt_irrefl _ h).elim
    have hpath : pathInf f q s = pathInf f q t := by
      rw [hsplit, min_eq_left hlt.le]
    exact ⟨⟨q, hqst, hpath⟩, hy⟩

private lemma continuousPart_abs_sub_le (hf : IsLoopExcursion f) {s t : I} (hst : s ≤ t) :
    |continuousPart f s - continuousPart f t| ≤
      max (f s - pathInf f s t) (Function.leftLim f t - pathInf f s t) := by
  rcases eq_or_lt_of_le hst with hseq | hstlt
  · subst t
    have hself : pathInf f s s = f s := excursionInf_self_aux f s
    have hsub : f s - pathInf f s s = 0 := by
      rw [hself, sub_self]
    have hleftsub : Function.leftLim f s - pathInf f s s ≤ 0 := by
      rw [hself]
      exact sub_nonpos.mpr (hf.2.2.2 s)
    rw [sub_self, abs_zero, hsub, max_eq_left hleftsub]
  · let m := pathInf f s t
    let Rs := infRange f s
    let Rt := infRange f t
    let A := Rt ∩ Iio m
    let Cs := Rs ∩ Ici m
    let Ct := Rt ∩ Ici m
    have hAB : Rs ∩ Iio m = A := infRange_inter_Iio_pathInf_aux hf hst
    have hms : m ≤ f s :=
      excursionInf_le_aux f hf (s := s) (t := t) (u := s) ⟨le_rfl, hst⟩
    have hml : m ≤ Function.leftLim f t := excursionInf_le_leftLim_aux f hf hstlt
    have hRs_fin := infRange_finite hf s
    have hRt_fin := infRange_finite hf t
    have hCs_bound : volume.real Cs ≤ f s - m := by
      have hsub : Cs ⊆ Icc m (f s) := by
        rintro y ⟨hyR, hym⟩
        exact ⟨hym, (infRange_subset_Icc hf s hyR).2⟩
      calc
        volume.real Cs ≤ volume.real (Icc m (f s)) :=
          measureReal_mono hsub (by simp [Real.volume_Icc])
        _ = f s - m := Real.volume_real_Icc_of_le hms
    have hCt_bound : volume.real Ct ≤ Function.leftLim f t - m := by
      have hUnion_fin : volume (Icc m (Function.leftLim f t) ∪ {f t}) ≠ ∞ := by
        apply measure_ne_top_of_subset ?_ (by simp [Real.volume_Icc] :
          volume (Icc m (f t)) ≠ ∞)
        intro y hy
        rcases hy with hy | hy
        · exact ⟨hy.1, hy.2.trans (hf.2.2.2 t)⟩
        · have hyeq : y = f t := by simpa using hy
          subst y
          exact ⟨hml.trans (hf.2.2.2 t), le_rfl⟩
      have hsub : Ct ⊆ Icc m (Function.leftLim f t) ∪ {f t} := by
        rintro y ⟨⟨q, hq, rfl⟩, hym⟩
        dsimp only at hym ⊢
        by_cases hqt : q = t
        · right
          subst q
          exact excursionInf_self_aux f t
        · left
          have hqtlt : q < t := lt_of_le_of_ne hq hqt
          exact ⟨hym, excursionInf_le_leftLim_aux f hf hqtlt⟩
      calc
        volume.real Ct ≤ volume.real (Icc m (Function.leftLim f t) ∪ {f t}) :=
          measureReal_mono hsub hUnion_fin
        _ ≤ volume.real (Icc m (Function.leftLim f t)) + volume.real {f t} :=
          measureReal_union_le _ _
        _ = Function.leftLim f t - m := by
          have hsing : volume.real ({f t} : Set ℝ) = 0 := by
            simp [Measure.real]
          rw [Real.volume_real_Icc_of_le hml, hsing, add_zero]
    have hA_sub_Rs : A ⊆ Rs := by
      rw [← hAB]
      exact inter_subset_left
    have hA_sub_Rt : A ⊆ Rt := inter_subset_left
    have hb_le_a : volume.real A ≤ volume.real Rs :=
      measureReal_mono hA_sub_Rs hRs_fin
    have hb_le_c : volume.real A ≤ volume.real Rt :=
      measureReal_mono hA_sub_Rt hRt_fin
    have hRs_decomp : Rs = A ∪ Cs := by
      rw [← hAB]
      ext y
      simp only [Cs, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
      constructor
      · intro hy
        by_cases hlt : y < m
        · exact Or.inl ⟨hy, hlt⟩
        · exact Or.inr ⟨hy, le_of_not_gt hlt⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    have hRt_decomp : Rt = A ∪ Ct := by
      ext y
      simp only [A, Ct, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
      constructor
      · intro hy
        by_cases hlt : y < m
        · exact Or.inl ⟨hy, hlt⟩
        · exact Or.inr ⟨hy, le_of_not_gt hlt⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    have hR_le : volume.real Rs ≤ volume.real A + volume.real Cs := by
      calc
        volume.real Rs = volume.real (A ∪ Cs) := by rw [hRs_decomp]
        _ ≤ volume.real A + volume.real Cs := measureReal_union_le _ _
    have hT_le : volume.real Rt ≤ volume.real A + volume.real Ct := by
      calc
        volume.real Rt = volume.real (A ∪ Ct) := by rw [hRt_decomp]
        _ ≤ volume.real A + volume.real Ct := measureReal_union_le _ _
    have hdiff1 : volume.real Rs - volume.real Rt ≤ f s - m := by
      linarith [hR_le, hCs_bound, hb_le_c]
    have hdiff2 : volume.real Rt - volume.real Rs ≤ Function.leftLim f t - m := by
      linarith [hT_le, hCt_bound, hb_le_a]
    change |volume.real Rs - volume.real Rt| ≤
      max (f s - m) (Function.leftLim f t - m)
    rw [abs_le]
    constructor
    · have hmax : Function.leftLim f t - m ≤
          max (f s - m) (Function.leftLim f t - m) := le_max_right _ _
      linarith
    · have hmax : f s - m ≤ max (f s - m) (Function.leftLim f t - m) := le_max_left _ _
      linarith

private lemma tendsto_of_abs_sub_le_zero {α : Type*} {l : Filter α} {u b : α → ℝ} {a : ℝ}
    (hb : Tendsto b l (𝓝 0)) (h : ∀ᶠ x in l, |u x - a| ≤ b x) :
    Tendsto u l (𝓝 a) := by
  have habs : Tendsto (fun x => |u x - a|) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => abs_nonneg _) h
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.dist_eq] using habs

theorem continuous_continuousPart (hf : IsLoopExcursion f) : Continuous (continuousPart f) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have hpath : Tendsto (fun s : I => pathInf f s t) (𝓝[<] t)
        (𝓝 (Function.leftLim f t)) := tendsto_pathInf_left hf t
    have hf_left : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) :=
      (isCadlag f).tendsto_nhdsLT_leftLim t
    have hbound : Tendsto (fun s : I =>
        max (f s - pathInf f s t) (Function.leftLim f t - pathInf f s t))
        (𝓝[<] t) (𝓝 0) := by
      have h1 : Tendsto (fun s : I => f s - pathInf f s t) (𝓝[<] t) (𝓝 0) := by
        have := hf_left.sub hpath
        simpa using this
      have h2 : Tendsto (fun s : I => Function.leftLim f t - pathInf f s t)
          (𝓝[<] t) (𝓝 0) := by
        have hconst : Tendsto (fun _ : I => Function.leftLim f t) (𝓝[<] t)
            (𝓝 (Function.leftLim f t)) := tendsto_const_nhds
        have := hconst.sub hpath
        simpa using this
      simpa using h1.max h2
    apply tendsto_of_abs_sub_le_zero hbound
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact continuousPart_abs_sub_le hf (le_of_lt (show s < t from hs))
  · have hpath : Tendsto (fun s : I => pathInf f t s) (𝓝[>] t) (𝓝 (f t)) := by
      have hcontIci : ContinuousWithinAt (fun s : I => pathInf f t s) (Ici t) t :=
        (continuousOn_excursionInf_aux f hf t) t le_rfl
      have htend := ((continuousWithinAt_Ioi_iff_Ici).mpr hcontIci).tendsto
      have hself : pathInf f t t = f t := excursionInf_self_aux f t
      simpa [hself] using htend
    have hf_right : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
      ((isCadlag f).isRightContinuous t).tendsto
    have hleftLim_right : Tendsto (fun s : I => Function.leftLim f s) (𝓝[>] t)
        (𝓝 (f t)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hpath hf_right
        (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact excursionInf_le_leftLim_aux f hf hs)
        (Eventually.of_forall fun s => hf.2.2.2 s)
    have hbound : Tendsto (fun s : I =>
        max (f t - pathInf f t s) (Function.leftLim f s - pathInf f t s))
        (𝓝[>] t) (𝓝 0) := by
      have h1 : Tendsto (fun s : I => f t - pathInf f t s) (𝓝[>] t) (𝓝 0) := by
        have hconst : Tendsto (fun _ : I => f t) (𝓝[>] t) (𝓝 (f t)) := tendsto_const_nhds
        have := hconst.sub hpath
        simpa using this
      have h2 : Tendsto (fun s : I => Function.leftLim f s - pathInf f t s)
          (𝓝[>] t) (𝓝 0) := by
        have := hleftLim_right.sub hpath
        simpa using this
      simpa using h1.max h2
    apply tendsto_of_abs_sub_le_zero hbound
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hle := continuousPart_abs_sub_le hf (le_of_lt (show t < s from hs))
    rw [abs_sub_comm]
    exact hle

theorem sInf_continuousPart (hf : IsLoopExcursion f) {s t : I} (hst : s ≤ t) :
    sInf (continuousPart f '' Icc s t) = volume.real (infRange f t ∩ Iic (pathInf f s t)) := by
  let m := pathInf f s t
  let Rt := infRange f t
  let A := Rt ∩ Iio m
  let R := Rt ∩ Iic m
  have hR_eq_A : volume.real R = volume.real A := by
    have hRt_fin := infRange_finite hf t
    have hR_fin : volume R ≠ ∞ := measure_ne_top_of_subset inter_subset_left hRt_fin
    have hA_sub_R : A ⊆ R := by
      intro y hy
      exact ⟨hy.1, hy.2.le⟩
    have hR_sub : R ⊆ A ∪ {m} := by
      intro y hy
      by_cases hlt : y < m
      · exact Or.inl ⟨hy.1, hlt⟩
      · right
        have hyeq : y = m := le_antisymm hy.2 (le_of_not_gt hlt)
        simp [hyeq]
    have hUnion_fin : volume (A ∪ {m}) ≠ ∞ := by
      have hRt_sub := infRange_subset_Icc hf t
      have hms : m ≤ f t :=
        excursionInf_le_aux f hf (s := s) (t := t) (u := t) ⟨hst, le_rfl⟩
      apply measure_ne_top_of_subset ?_ (by simp [Real.volume_Icc] :
        volume (Icc 0 (f t)) ≠ ∞)
      intro y hy
      rcases hy with hy | hy
      · exact hRt_sub hy.1
      · have hyeq : y = m := by simpa using hy
        subst y
        exact ⟨le_excursionInf_aux f hst fun u _ => hf.2.2.1 u, hms⟩
    apply le_antisymm
    · calc
        volume.real R ≤ volume.real (A ∪ {m}) := measureReal_mono hR_sub hUnion_fin
        _ ≤ volume.real A + volume.real {m} := measureReal_union_le _ _
        _ = volume.real A := by
          have hsing : volume.real ({m} : Set ℝ) = 0 := by
            simp [Measure.real]
          rw [hsing, add_zero]
    · exact measureReal_mono hA_sub_R hR_fin
  have himage_ne : (continuousPart f '' Icc s t).Nonempty :=
    ⟨continuousPart f s, s, ⟨le_rfl, hst⟩, rfl⟩
  have himage_bdd : BddBelow (continuousPart f '' Icc s t) := by
    refine ⟨0, ?_⟩
    rintro y ⟨q, _, rfl⟩
    exact measureReal_nonneg
  have hlow : volume.real A ≤ sInf (continuousPart f '' Icc s t) := by
    apply le_csInf himage_ne
    rintro y ⟨q, hq, rfl⟩
    have hqt : q ≤ t := hq.2
    have hms : m ≤ pathInf f q t :=
      excursionInf_mono_left_aux f hf hq.1 hqt
    have hEq := infRange_inter_Iio_pathInf_aux hf hqt
    have hAeq : infRange f q ∩ Iio m = A := by
      calc
        infRange f q ∩ Iio m =
            (infRange f q ∩ Iio (pathInf f q t)) ∩ Iio m := by
          ext z
          simp only [mem_inter_iff, mem_Iio]
          constructor
          · rintro ⟨hzR, hzm⟩
            exact ⟨⟨hzR, lt_of_lt_of_le hzm hms⟩, hzm⟩
          · rintro ⟨⟨hzR, _⟩, hzm⟩
            exact ⟨hzR, hzm⟩
        _ = (infRange f t ∩ Iio (pathInf f q t)) ∩ Iio m := by rw [hEq]
        _ = A := by
          ext z
          simp only [A, mem_inter_iff, mem_Iio]
          constructor
          · rintro ⟨⟨hzR, _⟩, hzm⟩
            exact ⟨hzR, hzm⟩
          · rintro ⟨hzR, hzm⟩
            exact ⟨⟨hzR, lt_of_lt_of_le hzm hms⟩, hzm⟩
    have hfin := infRange_finite hf q
    have hle : volume.real (infRange f q ∩ Iio m) ≤ volume.real (infRange f q) :=
      measureReal_mono inter_subset_left hfin
    have hleA : volume.real A ≤ volume.real (infRange f q) := by
      rw [← hAeq]
      exact hle
    simpa [continuousPart, infRange] using hleA
  have hhigh : sInf (continuousPart f '' Icc s t) ≤ volume.real A := by
    have hSne : (f '' Icc s t).Nonempty := excursionImage_nonempty_aux f hst
    have hSbdd : BddBelow (f '' Icc s t) := excursionImage_bddBelow_aux f hf s t
    obtain ⟨u, hu_anti, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf hSne hSbdd
    have hu_lim_m : Tendsto u atTop (𝓝 m) := by
      simpa [m, pathInf] using hu_lim
    have hstep : ∀ n, sInf (continuousPart f '' Icc s t) ≤
        volume.real A + (u n - m) := by
      intro n
      obtain ⟨q, hq, hfuq⟩ := hu_mem n
      have hq_t : q ≤ t := hq.2
      have hms_q : m ≤ pathInf f q t :=
        excursionInf_mono_left_aux f hf hq.1 hq_t
      have hEq := infRange_inter_Iio_pathInf_aux hf hq_t
      have hAeq : infRange f q ∩ Iio m = A := by
        calc
          infRange f q ∩ Iio m =
              (infRange f q ∩ Iio (pathInf f q t)) ∩ Iio m := by
            ext z
            simp only [mem_inter_iff, mem_Iio]
            constructor
            · rintro ⟨hzR, hzm⟩
              exact ⟨⟨hzR, lt_of_lt_of_le hzm hms_q⟩, hzm⟩
            · rintro ⟨⟨hzR, _⟩, hzm⟩
              exact ⟨hzR, hzm⟩
          _ = (infRange f t ∩ Iio (pathInf f q t)) ∩ Iio m := by rw [hEq]
          _ = A := by
            ext z
            simp only [A, mem_inter_iff, mem_Iio]
            constructor
            · rintro ⟨⟨hzR, _⟩, hzm⟩
              exact ⟨hzR, hzm⟩
            · rintro ⟨hzR, hzm⟩
              exact ⟨⟨hzR, lt_of_lt_of_le hzm hms_q⟩, hzm⟩
      have hmq : m ≤ f q :=
        excursionInf_le_aux f hf (s := s) (t := t) (u := q) hq
      have hQ_sub := infRange_subset_Icc hf q
      have hQle : continuousPart f q ≤
          volume.real (infRange f q ∩ Iio m) +
            volume.real (infRange f q ∩ Ici m) := by
        have hdecomp : infRange f q =
            (infRange f q ∩ Iio m) ∪ (infRange f q ∩ Ici m) := by
          ext z
          simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ici]
          constructor
          · intro hz
            by_cases hlt : z < m
            · exact Or.inl ⟨hz, hlt⟩
            · exact Or.inr ⟨hz, le_of_not_gt hlt⟩
          · rintro (h | h)
            · exact h.1
            · exact h.1
        calc
          continuousPart f q = volume.real (infRange f q) := rfl
          _ = volume.real ((infRange f q ∩ Iio m) ∪ (infRange f q ∩ Ici m)) :=
            congrArg volume.real hdecomp
          _ ≤ volume.real (infRange f q ∩ Iio m) +
              volume.real (infRange f q ∩ Ici m) := measureReal_union_le _ _
      have hIci_bound : volume.real (infRange f q ∩ Ici m) ≤ f q - m := by
        have hsub : infRange f q ∩ Ici m ⊆ Icc m (f q) := by
          rintro z ⟨hzQ, hzm⟩
          exact ⟨hzm, (hQ_sub hzQ).2⟩
        calc
          volume.real (infRange f q ∩ Ici m) ≤ volume.real (Icc m (f q)) :=
            measureReal_mono hsub (by simp [Real.volume_Icc])
          _ = f q - m := Real.volume_real_Icc_of_le hmq
      have hC_le : continuousPart f q ≤ volume.real A + (f q - m) := by
        have hEqA : volume.real (infRange f q ∩ Iio m) = volume.real A := by rw [hAeq]
        linarith [hQle, hIci_bound, hEqA]
      have hle_inf : sInf (continuousPart f '' Icc s t) ≤ continuousPart f q :=
        csInf_le himage_bdd ⟨q, hq, rfl⟩
      have hfu : f q = u n := hfuq
      calc
        sInf (continuousPart f '' Icc s t) ≤ continuousPart f q := hle_inf
        _ ≤ volume.real A + (f q - m) := hC_le
        _ = volume.real A + (u n - m) := by rw [hfu]
    have hb_tend : Tendsto (fun n => volume.real A + (u n - m)) atTop
        (𝓝 (volume.real A)) := by
      have := (hu_lim_m.sub_const m).const_add (volume.real A)
      simpa using this
    exact ge_of_tendsto hb_tend (Eventually.of_forall hstep)
  calc
    sInf (continuousPart f '' Icc s t) = volume.real A := le_antisymm hhigh hlow
    _ = volume.real R := hR_eq_A.symm

theorem infRange_inter_Iio_pathInf (hf : IsLoopExcursion f) {s t : I} (hst : s ≤ t) :
    infRange f s ∩ Iio (pathInf f s t) = infRange f t ∩ Iio (pathInf f s t) :=
  infRange_inter_Iio_pathInf_aux hf hst

end LevyMaps
