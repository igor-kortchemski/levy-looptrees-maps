module

public import LevyMaps.Statements.PathLooptree
public import LevyMaps.Geometry.TreeCoding
public import BGW.Looptrees.CircleMetric
public import BGW.Skorokhod.StepApprox
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.LeftRight

/-!
# The looptree distance of an arbitrary path

For a càdlàg path on `[0,1]` without negative jumps, not necessarily an excursion, the looptree
distance is the sum over all jumps of the distances on the cycles, plus `a` times the tree distance
of the continuous part.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory
open BGW.Skorokhod
open scoped unitInterval Topology ENNReal NNReal Classical

variable {f : D 1 ℝ}

private lemma nhdsLT_neBot_of_pos_path {r : I} (hr : (0 : I) < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma pathImage_nonempty {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private lemma pathImage_bddBelow (s t : I) : BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma pathInf_le {s t u : I} (hu : u ∈ Icc s t) : pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (pathImage_bddBelow s t) ⟨u, hu, rfl⟩

private lemma le_pathInf {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf (pathImage_nonempty hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

private lemma pathInf_self (t : I) : pathInf f t t = f t := by
  apply le_antisymm
  · exact pathInf_le ⟨le_rfl, le_rfl⟩
  · exact le_pathInf le_rfl fun u hu => by
      have : u = t := le_antisymm hu.2 hu.1
      rw [this]

private lemma pathInf_mono_left {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    pathInf f r t ≤ pathInf f s t := by
  apply le_pathInf hst
  intro u hu
  exact pathInf_le ⟨hrs.trans hu.1, hu.2⟩

private lemma pathInf_antitone_right {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    pathInf f r t ≤ pathInf f r s := by
  apply le_pathInf hrs
  intro u hu
  exact pathInf_le ⟨hu.1, hu.2.trans hst⟩

private lemma pathInf_split {q s t : I} (hqs : q ≤ s) (hst : s ≤ t) :
    pathInf f q t = min (pathInf f q s) (pathInf f s t) := by
  apply le_antisymm
  · apply le_min
    · exact le_pathInf hqs fun u hu => pathInf_le ⟨hu.1, hu.2.trans hst⟩
    · exact le_pathInf hst fun u hu => pathInf_le ⟨hqs.trans hu.1, hu.2⟩
  · apply le_pathInf (hqs.trans hst)
    intro u hu
    by_cases hus : u ≤ s
    · exact (min_le_left _ _).trans (pathInf_le ⟨hu.1, hus⟩)
    · have hsu : s ≤ u := le_of_not_ge hus
      exact (min_le_right _ _).trans (pathInf_le ⟨hsu, hu.2⟩)

private lemma leftLim_zero_path (f : D 1 ℝ) : Function.leftLim f 0 = f 0 :=
  leftLim_eq_of_isBot (fun b : I => b.2.1)

private lemma pathInf_le_leftLim {r s : I} (hrs : r < s) :
    pathInf f r s ≤ Function.leftLim f s := by
  have hs : (0 : I) < s := lt_of_le_of_lt bot_le hrs
  have hnebot : NeBot (𝓝[<] s) := nhdsLT_neBot_of_pos_path hs
  let _ := hnebot
  apply ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim s)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrs)]
    with u hus hru
  exact pathInf_le ⟨hru.le, hus.le⟩

private noncomputable def pathInfExt (f : D 1 ℝ) (t : I) (s : I) : ℝ :=
  if s ≤ t then pathInf f s t else f t

private lemma pathInfExt_monotone (f : D 1 ℝ) (t : I) : Monotone (pathInfExt f t) := by
  intro s u hsu
  by_cases hut : u ≤ t
  · have hst : s ≤ t := hsu.trans hut
    simp only [pathInfExt, hst, hut, ↓reduceIte]
    exact pathInf_mono_left hsu hut
  · have htu : t < u := lt_of_not_ge hut
    by_cases hst : s ≤ t
    · simp only [pathInfExt, hst, hut, ↓reduceIte]
      exact pathInf_le ⟨hst, le_rfl⟩
    · have hts : t < s := lt_of_not_ge hst
      simp only [pathInfExt, hst, hut, ↓reduceIte]
      exact le_rfl

private lemma tendsto_pathInf_left (hf : NoNegJump f) (t : I) :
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
        apply le_pathInf hs.2.le
        intro v hv
        by_cases hvt : v < t
        · exact (hu_sub ⟨hs.1.trans_le hv.1, hvt⟩).le
        · have hveq : v = t := le_antisymm hv.2 (le_of_not_gt hvt)
          subst v
          exact hcl.le.trans (hf t)
      exact lt_of_lt_of_le hbc hle
    · intro b hb
      have hf_event : ∀ᶠ u in 𝓝[<] t, f u < b :=
        ((isCadlag f).tendsto_nhdsLT_leftLim t).eventually (Iio_mem_nhds hb)
      obtain ⟨u, hut, hu_sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' htpos).mp hf_event
      filter_upwards [Ioo_mem_nhdsLT hut] with s hs
      exact lt_of_le_of_lt
        (pathInf_le (s := s) (t := t) (u := s) ⟨le_rfl, hs.2.le⟩)
        (hu_sub hs)

private lemma continuousWithinAt_pathInf_left (f : D 1 ℝ) {r t : I} (hrt : r < t) :
    ContinuousWithinAt (fun s : I => pathInf f s t) (Ici r) r := by
  have hrightF : ContinuousWithinAt f (Ici r) r :=
    (continuousWithinAt_Ioi_iff_Ici).mp ((isCadlag f).isRightContinuous r)
  rw [ContinuousWithinAt]
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)]
      with s hs hst
    exact lt_of_lt_of_le hb (pathInf_mono_left hs hst.le)
  · intro b hb
    obtain ⟨y, hy_mem, hy_lt⟩ :=
      exists_lt_of_csInf_lt (pathImage_nonempty (f := f) hrt.le)
        (s := f '' Icc r t) hb
    obtain ⟨u, hu_mem, rfl⟩ := hy_mem
    rcases lt_or_eq_of_le hu_mem.1 with hru | hru
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hru)] with s hs
      exact lt_of_le_of_lt
        (pathInf_le (s := s) (t := t) (u := u) ⟨hs.le, hu_mem.2⟩) hy_lt
    · have hur : u = r := hru.symm
      subst u
      have hf_ev : ∀ᶠ s in 𝓝[Ici r] r, f s < b :=
        hrightF.eventually (Iio_mem_nhds hy_lt)
      have hst_ev : ∀ᶠ s in 𝓝[Ici r] r, s < t :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)
      filter_upwards [hf_ev, hst_ev] with s hs hst
      exact lt_of_le_of_lt
        (pathInf_le (s := s) (t := t) (u := s) ⟨le_rfl, hst.le⟩) hs

private lemma pathInfExt_continuousWithinAt (f : D 1 ℝ) (t : I) {r : I}
    (hrt : r < t) : ContinuousWithinAt (pathInfExt f t) (Ici r) r := by
  have hpath := continuousWithinAt_pathInf_left f hrt
  refine hpath.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)] with s hs
    simp only [pathInfExt]
    rw [ite_eq_left (show s ≤ t from hs.le)]
  · simp only [pathInfExt]
    rw [ite_eq_left hrt.le]

private lemma leftLim_pathInfExt_le (f : D 1 ℝ) (hf : NoNegJump f) (t : I) {r : I}
    (hr0 : (0 : I) < r) (hrt : r ≤ t) :
    Function.leftLim (pathInfExt f t) r =
      min (Function.leftLim f r) (pathInf f r t) := by
  let g := pathInfExt f t
  have hg : Monotone g := pathInfExt_monotone f t
  have hEq1 : g =ᶠ[𝓝[<] r] (fun s : I => pathInf f s t) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : s ≤ t := hs.le.trans hrt
    simp [g, pathInfExt, hst]
  have hEq2 : (fun s : I => pathInf f s t) =ᶠ[𝓝[<] r]
      (fun s : I => min (pathInf f s r) (pathInf f r t)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pathInf_split hs.le hrt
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
  have hnebot : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos_path hr0
  let _ := hnebot
  exact tendsto_nhds_unique (hg.tendsto_leftLim r) htend_g

private lemma leftLim_pathInfExt_gt (f : D 1 ℝ) (t : I) {r : I} (htr : t < r) :
    Function.leftLim (pathInfExt f t) r = f t := by
  let g := pathInfExt f t
  have hg : Monotone g := pathInfExt_monotone f t
  have hev : g =ᶠ[𝓝[<] r] (fun _ : I => f t) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htr)] with s hs
    have hst : ¬ s ≤ t := not_le_of_gt (show t < s from hs)
    simp only [g, pathInfExt]
    rw [ite_eq_right hst]
  have hconst : Tendsto g (𝓝[<] r) (𝓝 (f t)) :=
    (tendsto_const_nhds (x := f t)).congr' hev.symm
  have hrpos : (0 : I) < r := lt_of_le_of_lt bot_le htr
  have hnebot : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos_path hrpos
  let _ := hnebot
  exact tendsto_nhds_unique (hg.tendsto_leftLim r) hconst

private lemma residual_nonneg (hf : NoNegJump f) (r t : I) : 0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [pathInf_self]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma residual_le_jump (hf : NoNegJump f) (r t : I) :
    residual f r t ≤ f r - Function.leftLim f r := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · have hle : pathInf f r t ≤ f r := pathInf_le ⟨le_rfl, hprec.1.le⟩
      linarith
    · subst r
      rw [pathInf_self]
  · exact sub_nonneg.mpr (hf r)

private lemma residual_mem_Icc (hf : NoNegJump f) (r t : I) :
    residual f r t ∈ Icc 0 (f r - Function.leftLim f r) :=
  ⟨residual_nonneg hf r t, residual_le_jump hf r t⟩

private lemma residual_eq_zero_of_lt {r t : I} (htr : t < r) : residual f r t = 0 := by
  unfold residual
  have hprec : ¬ Prec f r t := fun h => (not_lt_of_gt htr) h.1
  have hne : r ≠ t := htr.ne'
  rw [ite_eq_right (by simp [hprec, hne])]

private lemma residual_eq_posPart (hf : NoNegJump f) {r t : I} (hrt : r ≤ t) :
    residual f r t = max (pathInf f r t - Function.leftLim f r) 0 := by
  unfold residual
  by_cases hprec : Prec f r t
  · rw [ite_eq_left (Or.inl hprec), max_eq_left (sub_nonneg.mpr hprec.2)]
  · by_cases hreq : r = t
    · subst r
      rw [ite_eq_left (Or.inr rfl), pathInf_self, max_eq_left (sub_nonneg.mpr (hf t))]
    · have hlt : r < t := lt_of_le_of_ne hrt hreq
      rw [ite_eq_right (by simp [hprec, hreq])]
      have hnotle : ¬ Function.leftLim f r ≤ pathInf f r t := fun hle => hprec ⟨hlt, hle⟩
      have hlt' : pathInf f r t < Function.leftLim f r := lt_of_not_ge hnotle
      rw [max_eq_right (sub_nonpos.mpr hlt'.le)]

private lemma residual_zero_left (f : D 1 ℝ) (t : I) : residual f 0 t = 0 := by
  by_cases ht0 : t = 0
  · subst t
    unfold residual
    rw [ite_eq_left (Or.inr rfl), pathInf_self, leftLim_zero_path f, sub_self]
  · have hle : pathInf f 0 t ≤ f 0 := pathInf_le ⟨le_rfl, bot_le⟩
    by_cases hprec : Prec f 0 t
    · have hge : f 0 ≤ pathInf f 0 t := by
        simpa [leftLim_zero_path f] using hprec.2
      unfold residual
      rw [ite_eq_left (Or.inl hprec), leftLim_zero_path f]
      linarith
    · have hne : (0 : I) ≠ t := fun h => ht0 h.symm
      unfold residual
      rw [ite_eq_right (by simp [hprec, hne])]

private lemma pathInfExt_sub_leftLim (f : D 1 ℝ) (hf : NoNegJump f) (t r : I) :
    pathInfExt f t r - Function.leftLim (pathInfExt f t) r = residual f r t := by
  by_cases hr0 : r = 0
  · subst r
    have hleft0 : Function.leftLim (pathInfExt f t) (0 : I) = pathInfExt f t (0 : I) :=
      leftLim_eq_of_isBot (f := pathInfExt f t) (a := (0 : I)) (fun b : I => b.2.1)
    rw [hleft0, sub_self]
    exact (residual_zero_left f t).symm
  · have hrpos : (0 : I) < r := bot_lt_iff_ne_bot.mpr hr0
    by_cases hrt : r ≤ t
    · have hleft := leftLim_pathInfExt_le f hf t hrpos hrt
      have hri : pathInfExt f t r = pathInf f r t := by simp [pathInfExt, hrt]
      rw [hri, hleft, residual_eq_posPart hf hrt]
      rcases le_total (Function.leftLim f r) (pathInf f r t) with hle | hle
      · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
      · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
    · have htr : t < r := lt_of_not_ge hrt
      have hleft := leftLim_pathInfExt_gt f t htr
      have hri : pathInfExt f t r = f t := by simp [pathInfExt, hrt]
      rw [hri, hleft, sub_self, residual_eq_zero_of_lt htr]

private theorem monotone_range_add_tsum_gen (g : I → ℝ) (t : I) (hmono : Monotone g)
    (hright : ∀ r : I, r < t → ContinuousWithinAt g (Ici r) r) :
    Summable (fun r : I => if r ≤ t then g r - Function.leftLim g r else 0) ∧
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
  have hGne : volume G ≠ ∞ := measure_ne_top_of_subset hGsub hIcc_fin
  have hsummNN : Summable (fun r : I => (Real.toNNReal (jump r) : ℝ)) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    rw [show (fun r : I => ((Real.toNNReal (jump r) : ℝ≥0) : ℝ≥0∞)) =
        fun r => ENNReal.ofReal (jump r) from rfl]
    rw [← hGmeasure]
    exact hGne
  have hsumm : Summable jump := by
    have hEq : (fun r : I => (Real.toNNReal (jump r) : ℝ)) = jump := by
      funext r
      exact Real.coe_toNNReal (jump r) (hjump_nonneg r)
    rwa [hEq] at hsummNN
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
  have hGfin : volume G ≠ ∞ := hGne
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
  refine ⟨hsumm, ?_⟩
  rw [hmain, hGreal]

private def pathInfRange (f : D 1 ℝ) (t : I) : Set ℝ :=
  (fun s => pathInf f s t) '' Iic t

private lemma pathInfRange_subset_Icc (f : D 1 ℝ) (t : I) :
    pathInfRange f t ⊆ Icc (pathInf f 0 1) (f t) := by
  rintro y ⟨q, hq, rfl⟩
  constructor
  · apply le_pathInf hq
    intro u hu
    exact pathInf_le ⟨le_trans (show (0 : ℝ) ≤ (q : ℝ) from q.2.1)
      (show (q : ℝ) ≤ (u : ℝ) from hu.1),
      le_trans (show (u : ℝ) ≤ (t : ℝ) from hu.2)
      (show (t : ℝ) ≤ 1 from t.2.2)⟩
  · exact pathInf_le ⟨hq, le_rfl⟩

private lemma pathInfRange_finite (f : D 1 ℝ) (t : I) :
    volume (pathInfRange f t) ≠ ∞ := by
  apply measure_ne_top_of_subset (pathInfRange_subset_Icc f t)
  simp [Real.volume_Icc]

private lemma pathInfRange_inter_Iio (f : D 1 ℝ) {s t : I} (hst : s ≤ t) :
    pathInfRange f s ∩ Iio (pathInf f s t) = pathInfRange f t ∩ Iio (pathInf f s t) := by
  ext y
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hy⟩
    dsimp only at hy ⊢
    have hqst : q ≤ s := hq
    have hsplit := pathInf_split (f := f) hqst hst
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
      have hle : pathInf f s t ≤ pathInf f q t := pathInf_mono_left hsq hq
      linarith
    have hsplit := pathInf_split (f := f) hqst hst
    have hy' := hy_lt
    rw [hsplit] at hy'
    have hlt : pathInf f q s < pathInf f s t := by
      rcases min_lt_iff.mp hy' with h | h
      · exact h
      · exact (lt_irrefl _ h).elim
    have hpath : pathInf f q s = pathInf f q t := by
      rw [hsplit, min_eq_left hlt.le]
    exact ⟨⟨q, hqst, hpath⟩, hy⟩

private lemma continuousPart_abs_sub_le (hf : NoNegJump f) {s t : I} (hst : s ≤ t) :
    |continuousPart f s - continuousPart f t| ≤
      max (f s - pathInf f s t) (Function.leftLim f t - pathInf f s t) := by
  rcases eq_or_lt_of_le hst with hseq | hstlt
  · subst t
    have hself : pathInf f s s = f s := pathInf_self s
    have hsub : f s - pathInf f s s = 0 := by rw [hself, sub_self]
    have hleftsub : Function.leftLim f s - pathInf f s s ≤ 0 := by
      rw [hself]
      exact sub_nonpos.mpr (hf s)
    rw [sub_self, abs_zero, hsub, max_eq_left hleftsub]
  · let m := pathInf f s t
    let Rs := pathInfRange f s
    let Rt := pathInfRange f t
    let A := Rt ∩ Iio m
    let Cs := Rs ∩ Ici m
    let Ct := Rt ∩ Ici m
    have hAB : Rs ∩ Iio m = A := pathInfRange_inter_Iio f hst
    have hms : m ≤ f s := pathInf_le ⟨le_rfl, hst⟩
    have hml : m ≤ Function.leftLim f t := pathInf_le_leftLim hstlt
    have hRs_fin := pathInfRange_finite f s
    have hRt_fin := pathInfRange_finite f t
    have hCs_bound : volume.real Cs ≤ f s - m := by
      have hsub : Cs ⊆ Icc m (f s) := by
        rintro y ⟨hyR, hym⟩
        exact ⟨hym, (pathInfRange_subset_Icc f s hyR).2⟩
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
        · exact ⟨hy.1, hy.2.trans (hf t)⟩
        · have hyeq : y = f t := by simpa using hy
          subst y
          exact ⟨hml.trans (hf t), le_rfl⟩
      have hsub : Ct ⊆ Icc m (Function.leftLim f t) ∪ {f t} := by
        rintro y ⟨⟨q, hq, rfl⟩, hym⟩
        dsimp only at hym ⊢
        by_cases hqt : q = t
        · right
          subst q
          exact pathInf_self t
        · left
          have hqtlt : q < t := lt_of_le_of_ne hq hqt
          exact ⟨hym, pathInf_le_leftLim hqtlt⟩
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

private lemma exists_path_lt_of_pathInf_lt (hf : NoNegJump f)
    {r t : I} (hrt : r < t) {b : ℝ} (hb : pathInf f r t < b) :
    ∃ u : I, r ≤ u ∧ u < t ∧ f u < b := by
  by_contra! h
  have hnebot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_pos_path (lt_of_le_of_lt bot_le hrt)
  let _ := hnebot
  have hbLeft : b ≤ Function.leftLim f t := by
    apply ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim t)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrt)]
      with u hut hru
    exact h u hru.le hut
  have hbInf : b ≤ pathInf f r t := by
    apply le_pathInf hrt.le
    intro u hu
    rcases hu.2.eq_or_lt with hut | hut
    · subst u
      exact hbLeft.trans (hf t)
    · exact h u hu.1 hut
  exact (not_le_of_gt hb) hbInf

private lemma continuousOn_pathInf_right (hf : NoNegJump f) (r : I) :
    ContinuousOn (fun s : I => pathInf f r s) (Ici r) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hright⟩ := exists_right_oscillation f t (half_pos hε)
  have hright_case (s : I) (hs : r ≤ s) (hts : t < s)
      (hclose : dist s t < δ) : dist (pathInf f r s) (pathInf f r t) < ε := by
    have hreal : (s : ℝ) - t < δ := by
      have hdist : |(s : ℝ) - t| < δ := by
        simpa [Real.dist_eq, Subtype.dist_eq] using hclose
      exact (abs_lt.mp hdist).2
    have hupper : pathInf f r s ≤ pathInf f r t :=
      pathInf_antitone_right ht hts.le
    have hlower : pathInf f r t - ε / 2 ≤ pathInf f r s := by
      apply le_pathInf (ht.trans hts.le)
      intro u hu
      by_cases hut : u ≤ t
      · have hmin := pathInf_le (f := f) (s := r) (t := t) (u := u) ⟨hu.1, hut⟩
        linarith
      · have htu : t ≤ u := le_of_not_ge hut
        have hnut : (u : ℝ) < t + δ := by
          have hus : (u : ℝ) ≤ s := hu.2
          linarith
        have hdist := hright u htu hnut
        rw [Real.dist_eq] at hdist
        have hmin := pathInf_le (f := f) (s := r) (t := t) (u := t) ⟨ht, le_rfl⟩
        have habs := (abs_lt.mp hdist).1
        linarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)]
    calc
      -(pathInf f r s - pathInf f r t) =
          pathInf f r t - pathInf f r s := by ring
      _ ≤ ε / 2 := by linarith only [hlower]
      _ < ε := by linarith
  by_cases hrt : r < t
  · obtain ⟨u, hru, hut, hfu⟩ := exists_path_lt_of_pathInf_lt hf hrt
      (show pathInf f r t < pathInf f r t + ε by linarith)
    refine ⟨min δ ((t : ℝ) - u), lt_min hδ (sub_pos.mpr hut), ?_⟩
    intro s hs hclose
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hreal : (t : ℝ) - s < (t : ℝ) - u := by
        have hdist : |(s : ℝ) - t| < min δ ((t : ℝ) - u) := by
          simpa [Real.dist_eq, Subtype.dist_eq] using hclose
        have hneg := (abs_lt.mp hdist).1
        have hmin := min_le_right δ ((t : ℝ) - u)
        linarith
      have hus : u ≤ s := by
        change (u : ℝ) ≤ s
        linarith only [hreal]
      have hupper : pathInf f r s ≤ f u := pathInf_le ⟨hru, hus⟩
      have hlower : pathInf f r t ≤ pathInf f r s :=
        pathInf_antitone_right hs hst.le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
      linarith
    · simpa only [dist_self] using hε
    · exact hright_case s hs hts (hclose.trans_le (min_le_left _ _))
  · have htr : t ≤ r := le_of_not_gt hrt
    refine ⟨δ, hδ, ?_⟩
    intro s hs hclose
    have hts : t ≤ s := htr.trans hs
    rcases hts.eq_or_lt with heq | hlt
    · have : s = t := heq.symm
      subst s
      simpa only [dist_self] using hε
    · exact hright_case s hs hlt hclose

/-- The residuals at a time are summable. -/
theorem NoNegJump.summable_residual (hf : NoNegJump f) (t : I) :
    Summable fun r : I => residual f r t := by
  have h := (monotone_range_add_tsum_gen (pathInfExt f t) t (pathInfExt_monotone f t)
    (fun r hr => pathInfExt_continuousWithinAt f t hr)).1
  refine h.congr ?_
  intro r
  by_cases hrt : r ≤ t
  · simp only [hrt, ↓reduceIte]
    exact pathInfExt_sub_leftLim f hf t r
  · simp only [hrt, ↓reduceIte]
    have h2 : pathInfExt f t r - Function.leftLim (pathInfExt f t) r = 0 := by
      rw [pathInfExt_sub_leftLim f hf t r, residual_eq_zero_of_lt (lt_of_not_ge hrt)]
    rw [← pathInfExt_sub_leftLim f hf t r]
    exact h2.symm

/-- `C_t + ∑_r R_r^t = f(t) - inf_{[0,t]} f`. -/
theorem NoNegJump.continuousPart_add_tsum_residual (hf : NoNegJump f) (t : I) :
    continuousPart f t + ∑' r : I, residual f r t = f t - pathInf f 0 t := by
  have hgen := (monotone_range_add_tsum_gen (pathInfExt f t) t (pathInfExt_monotone f t)
    (fun r hr => pathInfExt_continuousWithinAt f t hr)).2
  have ht : pathInfExt f t t = f t := by
    simp only [pathInfExt]
    rw [ite_eq_left le_rfl, pathInf_self]
  have h0 : pathInfExt f t 0 = pathInf f 0 t := by
    simp [pathInfExt]
  have himg : pathInfExt f t '' Iic t = (fun s : I => pathInf f s t) '' Iic t := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by simp [pathInfExt, show s ≤ t from hs]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by simp [pathInfExt, show s ≤ t from hs]⟩
  have hsum : (∑' r : I, if r ≤ t then
      pathInfExt f t r - Function.leftLim (pathInfExt f t) r else 0) =
      ∑' r : I, residual f r t := by
    apply tsum_congr
    intro r
    by_cases hrt : r ≤ t
    · simp only [hrt, ↓reduceIte]
      exact pathInfExt_sub_leftLim f hf t r
    · simp only [hrt, ↓reduceIte]
      have h2 : pathInfExt f t r - Function.leftLim (pathInfExt f t) r = 0 := by
        rw [pathInfExt_sub_leftLim f hf t r, residual_eq_zero_of_lt (lt_of_not_ge hrt)]
      rw [← pathInfExt_sub_leftLim f hf t r]
      exact h2.symm
  rw [ht, h0, himg, hsum] at hgen
  simpa [continuousPart] using hgen.symm

/-- The continuous part is continuous. -/
theorem NoNegJump.continuous_continuousPart (hf : NoNegJump f) : Continuous (continuousPart f) := by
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
        continuousOn_pathInf_right hf t t le_rfl
      have htend := ((continuousWithinAt_Ioi_iff_Ici).mpr hcontIci).tendsto
      have hself : pathInf f t t = f t := pathInf_self t
      simpa [hself] using htend
    have hf_right : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
      ((isCadlag f).isRightContinuous t).tendsto
    have hleftLim_right : Tendsto (fun s : I => Function.leftLim f s) (𝓝[>] t)
        (𝓝 (f t)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hpath hf_right
        (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact pathInf_le_leftLim hs)
        (Eventually.of_forall fun s => hf s)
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

private lemma pathInfExt_image_Iic (f : D 1 ℝ) {s t : I} (hst : s ≤ t) :
    pathInfExt f t '' Iic s = pathInfRange f t ∩ Iic (pathInf f s t) := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqt : q ≤ t := hq.trans hst
    have hle : pathInf f q t ≤ pathInf f s t := pathInf_mono_left hq hst
    exact ⟨⟨q, hqt, by simp [pathInfExt, hqt]⟩, by simpa [pathInfExt, hqt] using hle⟩
  · rintro ⟨⟨q, hq, rfl⟩, hy⟩
    by_cases hqs : q ≤ s
    · exact ⟨q, hqs, by simp [pathInfExt, show q ≤ t from hq]⟩
    · have hsq : s < q := lt_of_not_ge hqs
      have hge : pathInf f s t ≤ pathInf f q t := pathInf_mono_left hsq.le hq
      have heq : pathInf f q t = pathInf f s t := le_antisymm hy hge
      exact ⟨s, le_rfl, by simp [pathInfExt, hst, heq]⟩

private lemma pathInfExt_image_Iic_self (f : D 1 ℝ) (t : I) :
    pathInfExt f t '' Iic t = pathInfRange f t := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, by simp [pathInfExt, show q ≤ t from hq]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, by simp [pathInfExt, show q ≤ t from hq]⟩

private lemma sInf_continuousPart (_hf : NoNegJump f) {s t : I} (hst : s ≤ t) :
    sInf (continuousPart f '' Icc s t) =
      volume.real (pathInfRange f t ∩ Iic (pathInf f s t)) := by
  let m := pathInf f s t
  let Rt := pathInfRange f t
  let A := Rt ∩ Iio m
  let R := Rt ∩ Iic m
  have hm_mem_Icc : m ∈ Icc (pathInf f 0 1) (f t) := by
    constructor
    · apply le_pathInf hst
      intro u hu
      exact pathInf_le ⟨le_trans (show (0 : ℝ) ≤ (s : ℝ) from s.2.1)
        (show (s : ℝ) ≤ (u : ℝ) from hu.1),
        le_trans (show (u : ℝ) ≤ (t : ℝ) from hu.2)
        (show (t : ℝ) ≤ 1 from t.2.2)⟩
    · exact pathInf_le ⟨hst, le_rfl⟩
  have hR_eq_A : volume.real R = volume.real A := by
    have hRt_fin := pathInfRange_finite f t
    have hR_fin : volume R ≠ ∞ := measure_ne_top_of_subset inter_subset_left hRt_fin
    have hA_sub_R : A ⊆ R := fun y hy => ⟨hy.1, hy.2.le⟩
    have hR_sub : R ⊆ A ∪ {m} := by
      intro y hy
      by_cases hlt : y < m
      · exact Or.inl ⟨hy.1, hlt⟩
      · right
        have hyeq : y = m := le_antisymm hy.2 (le_of_not_gt hlt)
        simp [hyeq]
    have hUnion_fin : volume (A ∪ {m}) ≠ ∞ := by
      have hRt_sub := pathInfRange_subset_Icc f t
      apply measure_ne_top_of_subset ?_ (by simp [Real.volume_Icc] :
        volume (Icc (pathInf f 0 1) (f t)) ≠ ∞)
      intro y hy
      rcases hy with hy | hy
      · exact hRt_sub hy.1
      · have hyeq : y = m := by simpa using hy
        subst y
        exact hm_mem_Icc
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
    have hms : m ≤ pathInf f q t := pathInf_mono_left hq.1 hqt
    have hEq := pathInfRange_inter_Iio f hqt
    have hAeq : pathInfRange f q ∩ Iio m = A := by
      calc
        pathInfRange f q ∩ Iio m =
            (pathInfRange f q ∩ Iio (pathInf f q t)) ∩ Iio m := by
          ext z
          simp only [mem_inter_iff, mem_Iio]
          constructor
          · rintro ⟨hzR, hzm⟩
            exact ⟨⟨hzR, lt_of_lt_of_le hzm hms⟩, hzm⟩
          · rintro ⟨⟨hzR, _⟩, hzm⟩
            exact ⟨hzR, hzm⟩
        _ = (pathInfRange f t ∩ Iio (pathInf f q t)) ∩ Iio m := by rw [hEq]
        _ = A := by
          ext z
          simp only [A, mem_inter_iff, mem_Iio]
          constructor
          · rintro ⟨⟨hzR, _⟩, hzm⟩
            exact ⟨hzR, hzm⟩
          · rintro ⟨hzR, hzm⟩
            exact ⟨⟨hzR, lt_of_lt_of_le hzm hms⟩, hzm⟩
    have hfin := pathInfRange_finite f q
    have hle : volume.real (pathInfRange f q ∩ Iio m) ≤
        volume.real (pathInfRange f q) :=
      measureReal_mono inter_subset_left hfin
    have hleA : volume.real A ≤ volume.real (pathInfRange f q) := by
      rw [← hAeq]
      exact hle
    simpa [continuousPart, pathInfRange] using hleA
  have hhigh : sInf (continuousPart f '' Icc s t) ≤ volume.real A := by
    have hSne : (f '' Icc s t).Nonempty := pathImage_nonempty hst
    have hSbdd : BddBelow (f '' Icc s t) := pathImage_bddBelow s t
    obtain ⟨u, hu_anti, hu_lim, hu_mem⟩ := exists_seq_tendsto_sInf hSne hSbdd
    have hu_lim_m : Tendsto u atTop (𝓝 m) := by
      simpa [m, pathInf] using hu_lim
    have hstep : ∀ n, sInf (continuousPart f '' Icc s t) ≤
        volume.real A + (u n - m) := by
      intro n
      obtain ⟨q, hq, hfuq⟩ := hu_mem n
      have hq_t : q ≤ t := hq.2
      have hms_q : m ≤ pathInf f q t := pathInf_mono_left hq.1 hq_t
      have hEq := pathInfRange_inter_Iio f hq_t
      have hAeq : pathInfRange f q ∩ Iio m = A := by
        calc
          pathInfRange f q ∩ Iio m =
              (pathInfRange f q ∩ Iio (pathInf f q t)) ∩ Iio m := by
            ext z
            simp only [mem_inter_iff, mem_Iio]
            constructor
            · rintro ⟨hzR, hzm⟩
              exact ⟨⟨hzR, lt_of_lt_of_le hzm hms_q⟩, hzm⟩
            · rintro ⟨⟨hzR, _⟩, hzm⟩
              exact ⟨hzR, hzm⟩
          _ = (pathInfRange f t ∩ Iio (pathInf f q t)) ∩ Iio m := by rw [hEq]
          _ = A := by
            ext z
            simp only [A, mem_inter_iff, mem_Iio]
            constructor
            · rintro ⟨⟨hzR, _⟩, hzm⟩
              exact ⟨hzR, hzm⟩
            · rintro ⟨hzR, hzm⟩
              exact ⟨⟨hzR, lt_of_lt_of_le hzm hms_q⟩, hzm⟩
      have hmq : m ≤ f q := pathInf_le hq
      have hQ_sub := pathInfRange_subset_Icc f q
      have hQle : continuousPart f q ≤
          volume.real (pathInfRange f q ∩ Iio m) +
            volume.real (pathInfRange f q ∩ Ici m) := by
        have hdecomp : pathInfRange f q =
            (pathInfRange f q ∩ Iio m) ∪ (pathInfRange f q ∩ Ici m) := by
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
          continuousPart f q = volume.real (pathInfRange f q) := rfl
          _ = volume.real ((pathInfRange f q ∩ Iio m) ∪
              (pathInfRange f q ∩ Ici m)) := congrArg volume.real hdecomp
          _ ≤ volume.real (pathInfRange f q ∩ Iio m) +
              volume.real (pathInfRange f q ∩ Ici m) := measureReal_union_le _ _
      have hIci_bound : volume.real (pathInfRange f q ∩ Ici m) ≤ f q - m := by
        have hsub : pathInfRange f q ∩ Ici m ⊆ Icc m (f q) := by
          rintro z ⟨hzQ, hzm⟩
          exact ⟨hzm, (hQ_sub hzQ).2⟩
        calc
          volume.real (pathInfRange f q ∩ Ici m) ≤ volume.real (Icc m (f q)) :=
            measureReal_mono hsub (by simp [Real.volume_Icc])
          _ = f q - m := Real.volume_real_Icc_of_le hmq
      have hC_le : continuousPart f q ≤ volume.real A + (f q - m) := by
        have hEqA : volume.real (pathInfRange f q ∩ Iio m) = volume.real A := by rw [hAeq]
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

private lemma tsum_residual_le_eq (hf : NoNegJump f) {s t : I} (hst : s ≤ t) :
    (∑' r : I, if r ≤ s then residual f r t else 0) =
      pathInf f s t - pathInf f 0 t -
        volume.real (pathInfRange f t ∩ Iic (pathInf f s t)) := by
  have hgen := (monotone_range_add_tsum_gen (pathInfExt f t) s (pathInfExt_monotone f t)
    (fun r hr => pathInfExt_continuousWithinAt f t (lt_of_lt_of_le hr hst))).2
  have hs : pathInfExt f t s = pathInf f s t := by simp [pathInfExt, hst]
  have h0 : pathInfExt f t 0 = pathInf f 0 t := by simp [pathInfExt]
  have himg : pathInfExt f t '' Iic s = pathInfRange f t ∩ Iic (pathInf f s t) :=
    pathInfExt_image_Iic f hst
  have hsum : (∑' r : I, if r ≤ s then
      pathInfExt f t r - Function.leftLim (pathInfExt f t) r else 0) =
      ∑' r : I, if r ≤ s then residual f r t else 0 := by
    apply tsum_congr
    intro r
    by_cases hrs : r ≤ s
    · simp only [hrs, ↓reduceIte]
      exact pathInfExt_sub_leftLim f hf t r
    · simp only [hrs, ↓reduceIte]
  rw [hs, h0, himg, hsum] at hgen
  linarith

private lemma abs_sub_eq_add_sub_two_mul_min {a b : ℝ} :
    |a - b| = a + b - 2 * min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

private lemma continuousPartDist_nonneg (f : D 1 ℝ) (s t : I) :
    0 ≤ continuousPartDist f s t := by
  unfold continuousPartDist
  have hbdd : BddBelow (continuousPart f '' uIcc s t) := ⟨0, by
    rintro y ⟨q, _, rfl⟩
    exact measureReal_nonneg⟩
  have hs : sInf (continuousPart f '' uIcc s t) ≤ continuousPart f s :=
    csInf_le hbdd ⟨s, left_mem_uIcc, rfl⟩
  have ht : sInf (continuousPart f '' uIcc s t) ≤ continuousPart f t :=
    csInf_le hbdd ⟨t, right_mem_uIcc, rfl⟩
  linarith

/-- For `s ≤ t`, `d_C(s,t) + ∑_r |R_r^s - R_r^t|` is the sum of the heights of `f(s)` and `f(t)` above
their common level. -/
theorem NoNegJump.continuousPartDist_add_tsum (hf : NoNegJump f) {s t : I} (hst : s ≤ t) :
    continuousPartDist f s t + ∑' r : I, |residual f r s - residual f r t| =
      f s - max (pathInf f 0 s) (pathInf f s t) + (f t - pathInf f s t) := by
  rcases eq_or_lt_of_le hst with hseq | hstlt
  · subst t
    have hC : continuousPartDist f s s = 0 := by
      unfold continuousPartDist
      have himg : continuousPart f '' uIcc s s = {continuousPart f s} := by
        rw [uIcc_self]
        ext y
        simp
      rw [himg, csInf_singleton]
      ring
    have hmax : max (pathInf f 0 s) (pathInf f s s) = f s := by
      rw [pathInf_self]
      exact max_eq_right (pathInf_le (s := (0 : I)) (t := s) (u := s) ⟨bot_le, le_rfl⟩)
    have hsum : (∑' r : I, |residual f r s - residual f r s|) = 0 := by
      simp [sub_self]
    rw [hC, hsum, zero_add, hmax, pathInf_self]
    ring
  · let Rs : I → ℝ := fun r => residual f r s
    let Rt : I → ℝ := fun r => residual f r t
    let m := pathInf f s t
    let Is := pathInf f 0 s
    let It := pathInf f 0 t
    change continuousPartDist f s t + (∑' r : I, |Rs r - Rt r|) =
      f s - max Is m + (f t - m)
    have hRs_sum := NoNegJump.summable_residual hf s
    have hRt_sum := NoNegJump.summable_residual hf t
    have hmin_sum : Summable (fun r : I => min (Rs r) (Rt r)) :=
      hRt_sum.of_nonneg_of_le
        (fun r => le_min (residual_nonneg hf r s) (residual_nonneg hf r t))
        (fun r => min_le_right _ _)
    have hmin_point : ∀ r : I, min (Rs r) (Rt r) = if r ≤ s then Rt r else 0 := by
      intro r
      by_cases hrs : r ≤ s
      · rw [ite_eq_left hrs]
        have hle : Rt r ≤ Rs r := by
          have hinf : pathInf f r t ≤ pathInf f r s := pathInf_antitone_right hrs hst
          simp only [Rt, Rs]
          rw [residual_eq_posPart hf hrs, residual_eq_posPart hf (hrs.trans hst)]
          exact max_le_max_right 0 (by linarith)
        exact min_eq_right hle
      · rw [ite_eq_right hrs]
        have hzero : Rs r = 0 := by
          simp only [Rs]
          exact residual_eq_zero_of_lt (lt_of_not_ge hrs)
        rw [hzero]
        exact min_eq_left (residual_nonneg hf r t)
    have hsum_min_res :
        (∑' r : I, if r ≤ s then Rt r else 0) =
          m - It - volume.real (pathInfRange f t ∩ Iic m) := by
      simpa [Rt, m, It] using tsum_residual_le_eq hf hst
    have hsum_abs :
        (∑' r : I, |Rs r - Rt r|) =
          (∑' r : I, Rs r) + (∑' r : I, Rt r) -
            2 * ∑' r : I, min (Rs r) (Rt r) := by
      calc
        (∑' r : I, |Rs r - Rt r|) =
            ∑' r : I, (Rs r + Rt r - 2 * min (Rs r) (Rt r)) := by
          apply tsum_congr
          intro r
          exact abs_sub_eq_add_sub_two_mul_min
        _ = (∑' r : I, (Rs r + Rt r)) - ∑' r : I, (2 * min (Rs r) (Rt r)) :=
          (hRs_sum.add hRt_sum).tsum_sub (hmin_sum.mul_left 2)
        _ = ((∑' r : I, Rs r) + (∑' r : I, Rt r)) -
              2 * ∑' r : I, min (Rs r) (Rt r) := by
          rw [hRs_sum.tsum_add hRt_sum, ← tsum_mul_left]
    have hsum_min :
        (∑' r : I, min (Rs r) (Rt r)) =
          m - It - volume.real (pathInfRange f t ∩ Iic m) := by
      rw [show (∑' r : I, min (Rs r) (Rt r)) =
          ∑' r : I, if r ≤ s then Rt r else 0 from tsum_congr hmin_point]
      exact hsum_min_res
    have hCs : continuousPart f s + (∑' r : I, Rs r) = f s - Is := by
      simpa [Rs, Is] using NoNegJump.continuousPart_add_tsum_residual hf s
    have hCt : continuousPart f t + (∑' r : I, Rt r) = f t - It := by
      simpa [Rt, It] using NoNegJump.continuousPart_add_tsum_residual hf t
    have hV : sInf (continuousPart f '' uIcc s t) =
        volume.real (pathInfRange f t ∩ Iic m) := by
      rw [uIcc_of_le hst]
      exact sInf_continuousPart hf hst
    have hDC : continuousPartDist f s t + (∑' r : I, |Rs r - Rt r|) =
        (f s - Is) + (f t - It) - 2 * (m - It) := by
      have hDCdef : continuousPartDist f s t =
          continuousPart f s + continuousPart f t -
            2 * volume.real (pathInfRange f t ∩ Iic m) := by
        unfold continuousPartDist
        rw [hV]
      rw [hDCdef, hsum_abs, hsum_min]
      linarith [hCs, hCt]
    have hsplit0 : It = min Is m := by
      simp only [It, Is, m]
      exact pathInf_split (f := f) (q := (0 : I)) bot_le hst
    rw [hDC, hsplit0]
    rcases le_total Is m with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]
      ring
    · rw [max_eq_left hle, min_eq_right hle]
      ring

private def loopPartDist (f : D 1 ℝ) (s t : I) : ℝ :=
  ∑' r : I, cycleDist f r (residual f r s) (residual f r t)

private lemma cycleDist_eq_loopCircleDist (f : D 1 ℝ) (r : I) (a b : ℝ) :
    cycleDist f r a b =
      BGW.Looptrees.loopCircleDist (f r - Function.leftLim f r) a b := rfl

private lemma cycleDist_nonneg (hf : NoNegJump f) (r s t : I) :
    0 ≤ cycleDist f r (residual f r s) (residual f r t) := by
  rw [cycleDist_eq_loopCircleDist]
  exact (BGW.Looptrees.loopCircleDist_laws _ (sub_nonneg.mpr (hf r)) _ _ _
    (residual_mem_Icc hf r s) (residual_mem_Icc hf r t) (residual_mem_Icc hf r t)).1

private lemma cycleDist_self (hf : NoNegJump f) (r s : I) :
    cycleDist f r (residual f r s) (residual f r s) = 0 := by
  rw [cycleDist_eq_loopCircleDist]
  exact (BGW.Looptrees.loopCircleDist_laws _ (sub_nonneg.mpr (hf r)) _ _ _
    (residual_mem_Icc hf r s) (residual_mem_Icc hf r s) (residual_mem_Icc hf r s)).2.1

private lemma cycleDist_comm (hf : NoNegJump f) (r s t : I) :
    cycleDist f r (residual f r s) (residual f r t) =
      cycleDist f r (residual f r t) (residual f r s) := by
  rw [cycleDist_eq_loopCircleDist, cycleDist_eq_loopCircleDist]
  exact (BGW.Looptrees.loopCircleDist_laws _ (sub_nonneg.mpr (hf r)) _ _ _
    (residual_mem_Icc hf r s) (residual_mem_Icc hf r t) (residual_mem_Icc hf r s)).2.2.1

private lemma cycleDist_triangle (hf : NoNegJump f) (r s t u : I) :
    cycleDist f r (residual f r s) (residual f r u) ≤
      cycleDist f r (residual f r s) (residual f r t) +
        cycleDist f r (residual f r t) (residual f r u) := by
  rw [cycleDist_eq_loopCircleDist, cycleDist_eq_loopCircleDist,
    cycleDist_eq_loopCircleDist]
  exact (BGW.Looptrees.loopCircleDist_laws _ (sub_nonneg.mpr (hf r)) _ _ _
    (residual_mem_Icc hf r s) (residual_mem_Icc hf r t)
    (residual_mem_Icc hf r u)).2.2.2.1

private lemma cycleDist_le_abs (hf : NoNegJump f) (r s t : I) :
    cycleDist f r (residual f r s) (residual f r t) ≤
      |residual f r s - residual f r t| := by
  rw [cycleDist_eq_loopCircleDist]
  exact (BGW.Looptrees.loopCircleDist_laws _ (sub_nonneg.mpr (hf r)) _ _ _
    (residual_mem_Icc hf r s) (residual_mem_Icc hf r t) (residual_mem_Icc hf r t)).2.2.2.2

private lemma summable_loopTerm (hf : NoNegJump f) (s t : I) :
    Summable (fun r : I =>
      cycleDist f r (residual f r s) (residual f r t)) := by
  have habs : Summable (fun r : I => |residual f r s - residual f r t|) :=
    ((NoNegJump.summable_residual hf s).sub
      (NoNegJump.summable_residual hf t)).abs
  exact habs.of_nonneg_of_le
    (fun r => cycleDist_nonneg hf r s t)
    (fun r => cycleDist_le_abs hf r s t)

private lemma loopPartDist_self (hf : NoNegJump f) (s : I) :
    loopPartDist f s s = 0 := by
  unfold loopPartDist
  have hterm : ∀ r : I,
      cycleDist f r (residual f r s) (residual f r s) = 0 :=
    fun r => cycleDist_self hf r s
  simp [hterm]

private lemma loopPartDist_comm (hf : NoNegJump f) (s t : I) :
    loopPartDist f s t = loopPartDist f t s := by
  unfold loopPartDist
  apply tsum_congr
  intro r
  exact cycleDist_comm hf r s t

private lemma loopPartDist_triangle (hf : NoNegJump f) (s t u : I) :
    loopPartDist f s u ≤ loopPartDist f s t + loopPartDist f t u := by
  unfold loopPartDist
  calc
    (∑' r : I, cycleDist f r (residual f r s) (residual f r u)) ≤
        ∑' r : I, (cycleDist f r (residual f r s) (residual f r t) +
          cycleDist f r (residual f r t) (residual f r u)) :=
      (summable_loopTerm hf s u).tsum_le_tsum
        (fun r => cycleDist_triangle hf r s t u)
        ((summable_loopTerm hf s t).add (summable_loopTerm hf t u))
    _ = (∑' r : I, cycleDist f r (residual f r s) (residual f r t)) +
        ∑' r : I, cycleDist f r (residual f r t) (residual f r u) :=
      (summable_loopTerm hf s t).tsum_add (summable_loopTerm hf t u)

private lemma loopPartDist_le_excluding_t (hf : NoNegJump f) {s t : I} (hst : s < t) :
    loopPartDist f s t ≤
      ∑' r : I, if r = t then 0 else |residual f r s - residual f r t| := by
  let g : I → ℝ := fun r => if r = t then 0 else |residual f r s - residual f r t|
  have hsum_abs : Summable (fun r : I => |residual f r s - residual f r t|) :=
    ((NoNegJump.summable_residual hf s).sub
      (NoNegJump.summable_residual hf t)).abs
  have hsum_g : Summable g := by
    apply hsum_abs.of_nonneg_of_le
    · intro r
      dsimp [g]
      split_ifs with h
      · exact le_rfl
      · exact abs_nonneg _
    · intro r
      dsimp [g]
      split_ifs with h
      · exact abs_nonneg _
      · exact le_rfl
  unfold loopPartDist
  apply (summable_loopTerm hf s t).tsum_le_tsum
  · intro r
    by_cases hrt : r = t
    · subst r
      rw [ite_eq_left rfl]
      have hRs : residual f t s = 0 := residual_eq_zero_of_lt hst
      have hRt : residual f t t = f t - Function.leftLim f t := by
        unfold residual
        rw [ite_eq_left (Or.inr rfl), pathInf_self]
      rw [hRs, hRt, cycleDist_eq_loopCircleDist]
      have hL : 0 ≤ f t - Function.leftLim f t := sub_nonneg.mpr (hf t)
      have hmem0 : (0 : ℝ) ∈ Icc 0 (f t - Function.leftLim f t) := ⟨le_rfl, hL⟩
      have hmemL : f t - Function.leftLim f t ∈ Icc 0 (f t - Function.leftLim f t) :=
        ⟨hL, le_rfl⟩
      exact le_of_eq (BGW.Looptrees.loopCircleDist_endpoints _ hL 0 _
        hmem0 hmemL).1
    · rw [ite_eq_right hrt]
      exact cycleDist_le_abs hf r s t
  · exact hsum_g

private lemma continuousPartDist_add_tsum_excluding (hf : NoNegJump f) {s t : I}
    (hst : s < t) :
    continuousPartDist f s t +
      (∑' r : I, if r = t then 0 else |residual f r s - residual f r t|) =
    f s - max (pathInf f 0 s) (pathInf f s t) + Function.leftLim f t - pathInf f s t := by
  let g : I → ℝ := fun r => |residual f r s - residual f r t|
  let g' : I → ℝ := fun r => if r = t then 0 else g r
  let single : I → ℝ := fun r => if r = t then g t else 0
  have hsum_abs : Summable g :=
    ((NoNegJump.summable_residual hf s).sub
      (NoNegJump.summable_residual hf t)).abs
  have hsingle : Summable single := (hasSum_ite_eq t (g t)).summable
  have hg' : Summable g' := by
    have hsub : g' = fun r => g r - single r := by
      funext r
      by_cases hrt : r = t
      · subst r
        simp [g', single]
      · simp [g', single, hrt]
    rw [hsub]
    exact hsum_abs.sub hsingle
  have hdecomp : (∑' r : I, g r) =
      (∑' r : I, single r) + ∑' r : I, g' r := by
    calc
      (∑' r : I, g r) = ∑' r : I, (single r + g' r) := by
        apply tsum_congr
        intro r
        by_cases hrt : r = t
        · subst r
          simp [g', single]
        · simp [g', single, hrt]
      _ = (∑' r : I, single r) + ∑' r : I, g' r :=
        hsingle.tsum_add hg'
  have hsingle_tsum : (∑' r : I, single r) = g t := by
    simp [single]
  have hg_t : g t = f t - Function.leftLim f t := by
    simp only [g]
    have hRs : residual f t s = 0 := residual_eq_zero_of_lt hst
    have hRt : residual f t t = f t - Function.leftLim f t := by
      unfold residual
      rw [ite_eq_left (Or.inr rfl), pathInf_self]
    rw [hRs, hRt, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hf t))]
  have hH := NoNegJump.continuousPartDist_add_tsum hf hst.le
  have hg_eq : (∑' r : I, g r) = g t + (∑' r : I, g' r) := by
    rw [hdecomp, hsingle_tsum]
  have hH' : continuousPartDist f s t + (g t + (∑' r : I, g' r)) =
      f s - max (pathInf f 0 s) (pathInf f s t) + (f t - pathInf f s t) := by
    rw [← hg_eq]
    exact hH
  change continuousPartDist f s t + (∑' r : I, g' r) =
    f s - max (pathInf f 0 s) (pathInf f s t) + Function.leftLim f t - pathInf f s t
  linarith [hH', hg_t]

/-- For `s < t`, the distance is at most `max 1 a` times `f(s) + f(t-) - 2 inf_{[s,t]} f`. -/
theorem NoNegJump.pathLoopDist_le (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a) {s t : I} (hst : s < t) :
    pathLoopDist a f s t ≤
      max 1 a * (f s + Function.leftLim f t - 2 * pathInf f s t) := by
  let m := pathInf f s t
  let B' := f s - max (pathInf f 0 s) m + Function.leftLim f t - m
  let B := f s + Function.leftLim f t - 2 * m
  have hdecomp := continuousPartDist_add_tsum_excluding hf hst
  have hloop := loopPartDist_le_excluding_t hf hst
  have hdc : 0 ≤ continuousPartDist f s t := continuousPartDist_nonneg f s t
  have hdc_le : continuousPartDist f s t ≤ B' := by
    change continuousPartDist f s t +
      (∑' r : I, if r = t then 0 else |residual f r s - residual f r t|) = B' at hdecomp
    have hsum_nonneg :
        0 ≤ (∑' r : I, if r = t then 0 else |residual f r s - residual f r t|) :=
      tsum_nonneg fun r => by
        split_ifs with h
        · exact le_rfl
        · exact abs_nonneg _
    linarith
  have hB'_nonneg : 0 ≤ B' := le_trans hdc hdc_le
  have hB'_le_B : B' ≤ B := by
    dsimp [B', B]
    have : m ≤ max (pathInf f 0 s) m := le_max_right _ _
    linarith
  have hsum_eq :
      (∑' r : I, if r = t then 0 else |residual f r s - residual f r t|) =
        B' - continuousPartDist f s t := by
    change continuousPartDist f s t +
      (∑' r : I, if r = t then 0 else |residual f r s - residual f r t|) = B' at hdecomp
    linarith
  have hkey : loopPartDist f s t + a * continuousPartDist f s t ≤
      B' + (a - 1) * continuousPartDist f s t := by
    have h := hloop.trans_eq hsum_eq
    nlinarith
  change loopPartDist f s t + a * continuousPartDist f s t ≤ max 1 a * B
  rcases le_total a 1 with ha1 | ha1
  · have hmax : max 1 a = 1 := max_eq_left ha1
    rw [hmax, one_mul]
    have hmul : (a - 1) * continuousPartDist f s t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hdc
    linarith [hkey, hB'_le_B]
  · have hmax : max 1 a = a := max_eq_right ha1
    rw [hmax]
    have hmul : (a - 1) * continuousPartDist f s t ≤ (a - 1) * B' :=
      mul_le_mul_of_nonneg_left hdc_le (by linarith)
    have hBa : a * B' ≤ a * B := mul_le_mul_of_nonneg_left hB'_le_B ha
    linarith [hkey, hmul, hBa]

private lemma loopPartDist_nonneg (hf : NoNegJump f) (s t : I) :
    0 ≤ loopPartDist f s t := by
  unfold loopPartDist
  exact tsum_nonneg fun r => cycleDist_nonneg hf r s t

private lemma loopPartDist_le_control (hf : NoNegJump f) {s t : I} (hst : s < t) :
    loopPartDist f s t ≤ f s + Function.leftLim f t - 2 * pathInf f s t := by
  have h := NoNegJump.pathLoopDist_le hf (a := 0) le_rfl hst
  simpa [pathLoopDist, loopPartDist] using h

private lemma continuousAt_loopPartDist_same (hf : NoNegJump f) (a : I) :
    ContinuousAt (fun t : I => loopPartDist f a t) a := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have hleftLim : Tendsto (fun t : I => f t + Function.leftLim f a - 2 * pathInf f t a)
        (𝓝[<] a) (𝓝 0) := by
      have hf_left : Tendsto f (𝓝[<] a) (𝓝 (Function.leftLim f a)) :=
        (isCadlag f).tendsto_nhdsLT_leftLim a
      have hpath_left : Tendsto (fun t : I => pathInf f t a) (𝓝[<] a)
          (𝓝 (Function.leftLim f a)) := tendsto_pathInf_left hf a
      have h := ((hf_left.add (tendsto_const_nhds (x := Function.leftLim f a))).sub
        (hpath_left.const_mul 2))
      have hlim : Function.leftLim f a + Function.leftLim f a -
          2 * Function.leftLim f a = 0 := by ring
      rw [hlim] at h
      exact h
    have hsq : Tendsto (fun t : I => loopPartDist f a t) (𝓝[Iio a] a) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds (x := (0 : ℝ))) hleftLim
        (Eventually.of_forall fun t => loopPartDist_nonneg hf a t) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hsymm := loopPartDist_comm hf a t
      rw [hsymm]
      exact loopPartDist_le_control hf ht
    have h0 : loopPartDist f a a = 0 := loopPartDist_self hf a
    rw [ContinuousWithinAt, h0]
    exact hsq
  · have hpath_right : Tendsto (fun t : I => pathInf f a t) (𝓝[>] a) (𝓝 (f a)) := by
      have hcontIci : ContinuousWithinAt (fun s : I => pathInf f a s) (Ici a) a :=
        continuousOn_pathInf_right hf a a le_rfl
      have htend := ((continuousWithinAt_Ioi_iff_Ici).mpr hcontIci).tendsto
      simpa [pathInf_self a] using htend
    have hf_right : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
      ((isCadlag f).isRightContinuous a).tendsto
    have hleftLim_right : Tendsto (fun t : I => Function.leftLim f t) (𝓝[>] a)
        (𝓝 (f a)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hpath_right hf_right
        (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact pathInf_le_leftLim ht)
        (Eventually.of_forall fun t => hf t)
    have hbound : Tendsto (fun t : I => f a + Function.leftLim f t - 2 * pathInf f a t)
        (𝓝[>] a) (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := f a)).add hleftLim_right).sub
        (hpath_right.const_mul 2)
      have hlim : f a + f a - 2 * f a = 0 := by ring
      rw [hlim] at h
      exact h
    have hsq : Tendsto (fun t : I => loopPartDist f a t) (𝓝[>] a) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds (x := (0 : ℝ))) hbound
        (Eventually.of_forall fun t => loopPartDist_nonneg hf a t) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact loopPartDist_le_control hf ht
    have h0 : loopPartDist f a a = 0 := loopPartDist_self hf a
    rw [ContinuousWithinAt, h0]
    exact hsq

private lemma continuous_loopPartDist (hf : NoNegJump f) :
    Continuous (fun p : I × I => loopPartDist f p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  have ha : Tendsto (fun p : I × I => loopPartDist f a p.1) (𝓝 (a, b)) (𝓝 0) := by
    have h : ContinuousAt (fun p : I × I => loopPartDist f a p.1) (a, b) :=
      (continuousAt_loopPartDist_same hf a).fst'
    change Tendsto (fun p : I × I => loopPartDist f a p.1) (𝓝 (a, b))
      (𝓝 (loopPartDist f a a)) at h
    simpa [loopPartDist_self hf a] using h
  have hb : Tendsto (fun p : I × I => loopPartDist f b p.2) (𝓝 (a, b)) (𝓝 0) := by
    have h : ContinuousAt (fun p : I × I => loopPartDist f b p.2) (a, b) :=
      (continuousAt_loopPartDist_same hf b).snd'
    change Tendsto (fun p : I × I => loopPartDist f b p.2) (𝓝 (a, b))
      (𝓝 (loopPartDist f b b)) at h
    simpa [loopPartDist_self hf b] using h
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (by simpa using ha.add hb)
  rw [Real.dist_eq]
  have h₁ := loopPartDist_triangle hf p.1 a p.2
  have h₂ := loopPartDist_triangle hf a b p.2
  have h₃ := loopPartDist_triangle hf a p.1 b
  have h₄ := loopPartDist_triangle hf p.1 p.2 b
  have hc₁ := loopPartDist_comm hf p.1 a
  have hc₂ := loopPartDist_comm hf p.2 b
  calc
    |loopPartDist f p.1 p.2 - loopPartDist f a b| ≤
        loopPartDist f a p.1 + loopPartDist f b p.2 := by
      apply abs_le.mpr
      constructor <;> linarith
    _ = loopPartDist f a p.1 + loopPartDist f b p.2 := rfl

/-- The looptree distance of a path without negative jumps is a continuous pseudo-distance. -/
theorem NoNegJump.exists_pathLoopDist (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a) :
    ∃ d : CodedMetricMeasure.ContinuousPseudometric I, d.distance = pathLoopDist a f := by
  let C : C(I, ℝ) := ⟨continuousPart f, NoNegJump.continuous_continuousPart hf⟩
  let d : CodedMetricMeasure.ContinuousPseudometric I :=
    { distance := fun s t => loopPartDist f s t + a * TreeCoding.treeDist C s t
      self := fun s => by
        simp [loopPartDist_self hf s, TreeCoding.treeDist_self]
      comm := fun s t => by
        rw [loopPartDist_comm hf s t, TreeCoding.treeDist_comm C s t]
      triangle := fun s t u => by
        have hloop := loopPartDist_triangle hf s t u
        have htree := mul_le_mul_of_nonneg_left (TreeCoding.treeDist_triangle C s t u) ha
        linarith
      continuous_distance :=
        (continuous_loopPartDist hf).add
          (continuous_const.mul (TreeCoding.continuous_treeDist C)) }
  refine ⟨d, ?_⟩
  funext s t
  have htree : TreeCoding.treeDist C s t = continuousPartDist f s t := rfl
  change loopPartDist f s t + a * TreeCoding.treeDist C s t =
    (∑' r : I, cycleDist f r (residual f r s) (residual f r t)) +
      a * continuousPartDist f s t
  rw [htree]
  rfl

end LevyMaps
