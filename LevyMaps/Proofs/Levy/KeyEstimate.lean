module

public import LevyMaps.Proofs.Levy.Compensation
public import LevyMaps.Proofs.Levy.Record

/-! # The records of the Lévy process are wide -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod Set Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}


private lemma nhdsLT_neBot_of_pos_nnreal {r : ℝ≥0} (hr : 0 < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : ℝ≥0), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

/-- A monotone right-continuous function on `ℝ≥0` has range measure plus jumps equal to its
total increase; moreover the jump series is summable. -/
private theorem monotone_range_add_tsum_nnreal_aux (g : ℝ≥0 → ℝ) (t : ℝ≥0) (hmono : Monotone g)
    (hright : ∀ r : ℝ≥0, r < t → ContinuousWithinAt g (Ici r) r) :
    (g t - g 0 = volume.real (g '' Icc 0 t) +
        ∑' r : ℝ≥0, if 0 < r ∧ r ≤ t then g r - Function.leftLim g r else 0) ∧
      Summable (fun r : ℝ≥0 =>
        if 0 < r ∧ r ≤ t then g r - Function.leftLim g r else 0) := by
  classical
  let jump : ℝ≥0 → ℝ := fun r =>
    if 0 < r ∧ r ≤ t then g r - Function.leftLim g r else 0
  have hleft_le : ∀ r, Function.leftLim g r ≤ g r := fun r => hmono.leftLim_le le_rfl
  have hjump_nonneg : ∀ r, 0 ≤ jump r := by
    intro r
    by_cases hr : 0 < r ∧ r ≤ t
    · simp [jump, hr, sub_nonneg.mpr (hleft_le r)]
    · simp [jump, hr]
  let J : Set ℝ≥0 := {r | 0 < r ∧ r ≤ t ∧ Function.leftLim g r < g r}
  have hJcount : J.Countable := by
    refine hmono.countable_not_continuousAt.mono ?_
    intro r hr hcont
    have hcontIio : ContinuousWithinAt g (Iio r) r :=
      hcont.continuousWithinAt.mono fun x _ => trivial
    have hleft : Function.leftLim g r = g r :=
      (hmono.continuousWithinAt_Iio_iff_leftLim_eq).mp hcontIio
    exact (ne_of_lt hr.2.2) hleft
  let gap : ℝ≥0 → Set ℝ := fun r => Ioo (Function.leftLim g r) (g r)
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
          simp [jump, r.2.1, r.2.2.1]
        rw [Real.volume_Ioo, hjr]
  have hGmeasure : volume G = ∑' r : ℝ≥0, ENNReal.ofReal (jump r) := by
    calc
      volume G = ∑' r : J, ENNReal.ofReal (jump r) := hGmeasure_sub
      _ = ∑' r : ℝ≥0, if r ∈ J then ENNReal.ofReal (jump r) else 0 := by
        simpa [Set.indicator] using
          (tsum_subtype J (fun r : ℝ≥0 => ENNReal.ofReal (jump r)))
      _ = ∑' r : ℝ≥0, ENNReal.ofReal (jump r) := by
        apply tsum_congr
        intro r
        by_cases hr : r ∈ J
        · simp [hr]
        · have hjr0 : jump r = 0 := by
            simp only [jump]
            by_cases hrt : 0 < r ∧ r ≤ t
            · have hnotlt : ¬ Function.leftLim g r < g r := fun hlt => hr ⟨hrt.1, hrt.2, hlt⟩
              have heq : Function.leftLim g r = g r :=
                le_antisymm (hleft_le r) (not_lt.mp hnotlt)
              simp [hrt, heq]
            · simp [hrt]
          simp [hr, hjr0]
  let E : Set ℝ := Function.leftLim g '' J
  have hEcount : E.Countable := by
    simpa [E] using hJcount.image (fun r : ℝ≥0 => Function.leftLim g r)
  have hEmeasure : volume E = 0 := hEcount.measure_zero volume
  have hEreal : volume.real E = 0 := by
    simp [Measure.real, hEmeasure]
  have hcover : Icc (g 0) (g t) ⊆ (g '' Icc 0 t) ∪ G ∪ E := by
    intro y hy
    by_cases hyR : y ∈ g '' Icc 0 t
    · exact Or.inl (Or.inl hyR)
    · by_cases hyG : y ∈ G
      · exact Or.inl (Or.inr hyG)
      · right
        have hy0 : g 0 < y := by
          apply lt_of_le_of_ne hy.1
          intro heq
          exact hyR ⟨0, ⟨le_rfl, bot_le⟩, heq⟩
        have hyt : y < g t := by
          apply lt_of_le_of_ne hy.2
          intro heq
          exact hyR ⟨t, ⟨bot_le, le_rfl⟩, heq.symm⟩
        let S : Set ℝ≥0 := {s | s ≤ t ∧ y < g s}
        have hSne : S.Nonempty := ⟨t, le_rfl, hyt⟩
        have hSbdd : BddBelow S := ⟨0, fun x _ => bot_le⟩
        let r : ℝ≥0 := sInf S
        have htS : t ∈ S := ⟨le_rfl, hyt⟩
        have hr_le_t : r ≤ t := csInf_le hSbdd htS
        have hbelow : ∀ s : ℝ≥0, s < r → g s ≤ y := by
          intro s hsr
          have hst : s ≤ t := hsr.le.trans hr_le_t
          have hsnot : s ∉ S := fun hs => not_lt_of_ge (csInf_le hSbdd hs) hsr
          exact le_of_not_gt fun hys => hsnot ⟨hst, hys⟩
        have hy_le_gr : y ≤ g r := by
          rcases lt_or_eq_of_le hr_le_t with hrt | hreq
          · obtain ⟨u, hu_anti, hu_mem, hu_lim⟩ := exists_seq_strictAnti_tendsto' hrt
            have huS : ∀ n, u n ∈ S := by
              intro n
              have hlt : r < u n := (hu_mem n).1
              obtain ⟨v, hvS, hvlt⟩ := (csInf_lt_iff hSbdd hSne).mp hlt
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
          exact hyR ⟨r, ⟨bot_le, hr_le_t⟩, heq.symm⟩
        have hrpos : (0 : ℝ≥0) < r := by
          apply bot_lt_iff_ne_bot.mpr
          intro hr0
          have hgr0 : g r = g 0 := by rw [hr0]; rfl
          linarith
        have hnebot : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos_nnreal hrpos
        have hleft_le_y : Function.leftLim g r ≤ y := by
          let _ := hnebot
          apply le_of_tendsto (hmono.tendsto_leftLim r)
          filter_upwards [self_mem_nhdsWithin] with s hsr
          exact hbelow s hsr
        have hleft_eq_y : Function.leftLim g r = y := by
          by_contra hne
          have hlt : Function.leftLim g r < y := lt_of_le_of_ne hleft_le_y hne
          have hrJ : r ∈ J := ⟨hrpos, hr_le_t, hlt.trans hy_gr⟩
          have hyGap : y ∈ Ioo (Function.leftLim g r) (g r) := ⟨hlt, hy_gr⟩
          apply hyG
          simp only [G, Set.mem_iUnion, exists_prop]
          exact ⟨r, hrJ, hyGap⟩
        have hrJ : r ∈ J := ⟨hrpos, hr_le_t, hleft_eq_y ▸ hy_gr⟩
        simp only [E, Set.mem_image]
        exact ⟨r, hrJ, hleft_eq_y⟩
  have hRsub : g '' Icc 0 t ⊆ Icc (g 0) (g t) := by
    rintro y ⟨s, hs, rfl⟩
    exact ⟨hmono bot_le, hmono hs.2⟩
  have hGsub : G ⊆ Icc (g 0) (g t) := by
    intro y hy
    simp only [G, Set.mem_iUnion, exists_prop] at hy
    obtain ⟨r, hrJ, hyL, hyU⟩ := hy
    have hr_le : r ≤ t := hrJ.2.1
    have hleft_ge : g 0 ≤ Function.leftLim g r := by
      exact hmono.le_leftLim (bot_lt_iff_ne_bot.mpr (ne_of_gt hrJ.1))
    exact ⟨hleft_ge.trans hyL.le, hyU.le.trans (hmono hr_le)⟩
  have hEsub : E ⊆ Icc (g 0) (g t) := by
    intro y hy
    simp only [E, Set.mem_image] at hy
    obtain ⟨r, hrJ, rfl⟩ := hy
    have hr_le : r ≤ t := hrJ.2.1
    have hleft_ge : g 0 ≤ Function.leftLim g r := by
      exact hmono.le_leftLim (bot_lt_iff_ne_bot.mpr (ne_of_gt hrJ.1))
    exact ⟨hleft_ge, (hleft_le r).trans (hmono hr_le)⟩
  have hRGdisj : Disjoint (g '' Icc 0 t) G := by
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
  have hUnion_fin : volume ((g '' Icc 0 t) ∪ G ∪ E) ≠ ∞ :=
    measure_ne_top_of_subset (by
      intro y hy
      rcases hy with h | h
      · rcases h with h | h
        · exact hRsub h
        · exact hGsub h
      · exact hEsub h) hIcc_fin
  have hle_total : g t - g 0 ≤ volume.real (g '' Icc 0 t) + volume.real G := by
    calc
      g t - g 0 = volume.real (Icc (g 0) (g t)) :=
        (Real.volume_real_Icc_of_le (hmono bot_le)).symm
      _ ≤ volume.real ((g '' Icc 0 t) ∪ G ∪ E) := measureReal_mono hcover hUnion_fin
      _ = volume.real (((g '' Icc 0 t) ∪ G) ∪ E) := rfl
      _ ≤ volume.real ((g '' Icc 0 t) ∪ G) + volume.real E := measureReal_union_le _ _
      _ ≤ (volume.real (g '' Icc 0 t) + volume.real G) + volume.real E :=
        add_le_add (measureReal_union_le _ _) le_rfl
      _ = volume.real (g '' Icc 0 t) + volume.real G := by rw [hEreal, add_zero]
  have hDiff_fin : volume (Icc (g 0) (g t) \ G) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset hIcc_fin
  have hRsubDiff : g '' Icc 0 t ⊆ Icc (g 0) (g t) \ G := by
    intro y hy
    exact ⟨hRsub hy, fun hyG => Set.disjoint_left.mp hRGdisj hy hyG⟩
  have hRleDiff : volume.real (g '' Icc 0 t) ≤ volume.real (Icc (g 0) (g t) \ G) :=
    measureReal_mono hRsubDiff hDiff_fin
  have hGfin : volume G ≠ ∞ := measure_ne_top_of_subset hGsub hIcc_fin
  have hadd := measureReal_add_sdiff (μ := volume) (s := G) (t := Icc (g 0) (g t))
    hGmeas hGfin hIcc_fin
  have hunion : G ∪ Icc (g 0) (g t) = Icc (g 0) (g t) := union_eq_right.mpr hGsub
  rw [hunion] at hadd
  have hge_total : volume.real (g '' Icc 0 t) + volume.real G ≤ g t - g 0 := by
    calc
      volume.real (g '' Icc 0 t) + volume.real G = volume.real G + volume.real (g '' Icc 0 t) := by
        ring
      _ ≤ volume.real G + volume.real (Icc (g 0) (g t) \ G) :=
        add_le_add le_rfl hRleDiff
      _ = volume.real (Icc (g 0) (g t)) := hadd
      _ = g t - g 0 := Real.volume_real_Icc_of_le (hmono bot_le)
  have hGreal : volume.real G = ∑' r : ℝ≥0, jump r := by
    calc
      volume.real G = (volume G).toReal := rfl
      _ = (∑' r : ℝ≥0, ENNReal.ofReal (jump r)).toReal := by rw [hGmeasure]
      _ = ∑' r : ℝ≥0, (ENNReal.ofReal (jump r)).toReal :=
        ENNReal.tsum_toReal_eq fun r => ENNReal.ofReal_ne_top
      _ = ∑' r : ℝ≥0, jump r := by
        apply tsum_congr
        intro r
        exact ENNReal.toReal_ofReal (hjump_nonneg r)
  have hmain : g t - g 0 = volume.real (g '' Icc 0 t) +
      ∑' r : ℝ≥0, if 0 < r ∧ r ≤ t then g r - Function.leftLim g r else 0 := by
    change g t - g 0 = volume.real (g '' Icc 0 t) + ∑' r : ℝ≥0, jump r
    rw [← hGreal]
    exact le_antisymm hle_total hge_total
  have hGne_top : (∑' r : ℝ≥0, ENNReal.ofReal (jump r)) ≠ ∞ := by
    rw [← hGmeasure]
    exact measure_ne_top_of_subset hGsub hIcc_fin
  have hsumm : Summable jump := by
    have h := ENNReal.summable_toReal hGne_top
    have h_eq : (fun r : ℝ≥0 => (ENNReal.ofReal (jump r)).toReal) = jump := by
      funext r
      exact ENNReal.toReal_ofReal (hjump_nonneg r)
    rwa [h_eq] at h
  exact ⟨hmain, hsumm⟩


private lemma runSup_bddAbove (f : DLoc) (t : ℝ≥0) :
    BddAbove ((fun s => DLoc.eval s f) '' Icc 0 t) :=
  (isBounded_image_of_isCadlag_of_isCompact f.2 isCompact_Icc).bddAbove

private lemma eval_le_runSup (f : DLoc) (t : ℝ≥0) : DLoc.eval t f ≤ runSup f t := by
  unfold runSup
  exact le_csSup (runSup_bddAbove f t) ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩

private lemma runSup_monotone (f : DLoc) : Monotone (runSup f) := by
  intro s t hst
  unfold runSup
  refine csSup_le ?_ ?_
  · exact ⟨DLoc.eval 0 f, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
  · rintro y ⟨u, hu, rfl⟩
    exact le_csSup (runSup_bddAbove f t) ⟨u, ⟨hu.1, hu.2.trans hst⟩, rfl⟩

private lemma runSup_zero (f : DLoc) : runSup f 0 = DLoc.eval 0 f := by
  unfold runSup
  have h : (fun s => DLoc.eval s f) '' Icc 0 0 = {DLoc.eval 0 f} := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : s = 0 := le_antisymm hs.2 hs.1
      subst s
      simp
    · intro hy
      exact ⟨0, ⟨le_rfl, le_rfl⟩, by simpa using hy.symm⟩
  rw [h]
  simp

private lemma runSup_continuousWithinAt_Ici (f : DLoc) (t : ℝ≥0) :
    ContinuousWithinAt (runSup f) (Ici t) t := by
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ha.trans_le (runSup_monotone f hs)
  · intro b hb
    let c := (runSup f t + b) / 2
    have hltc : runSup f t < c := by simp [c]; linarith
    have hcb : c < b := by simp [c]; linarith
    have hyt : DLoc.eval t f < c := lt_of_le_of_lt (eval_le_runSup f t) hltc
    have hcont : ∀ᶠ u in 𝓝[>] t, DLoc.eval u f < c :=
      (f.2.isRightContinuous t).eventually (Iio_mem_nhds hyt)
    rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at hcont
    obtain ⟨b', htb', hsub⟩ := hcont
    have hIio : Iio b' ∈ 𝓝[Ici t] t := nhdsWithin_le_nhds (Iio_mem_nhds htb')
    filter_upwards [self_mem_nhdsWithin, hIio] with s hs hs'
    have hle_c : runSup f s ≤ c := by
      refine csSup_le ?_ ?_
      · exact ⟨DLoc.eval 0 f, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
      · rintro y ⟨u, hu, rfl⟩
        rcases lt_or_ge u t with hut | htu
        · exact (eval_le_runSup f u).trans
            ((runSup_monotone f hut.le).trans hltc.le)
        · rcases eq_or_lt_of_le htu with rfl | hltu
          · exact hyt.le
          · exact (hsub ⟨hltu, hu.2.trans_lt hs'⟩).le
    exact hle_c.trans_lt hcb

private lemma runSup_eq_max_leftLim_eval (f : DLoc) (r : ℝ≥0) (_hr : 0 < r) :
    runSup f r = max (Function.leftLim (runSup f) r) (DLoc.eval r f) := by
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨DLoc.eval 0 f, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
    · rintro y ⟨u, hu, rfl⟩
      rcases lt_or_ge u r with hur | hur
      · have hle : DLoc.eval u f ≤ runSup f u := eval_le_runSup f u
        have hsu : runSup f u ≤ Function.leftLim (runSup f) r :=
          (runSup_monotone f).le_leftLim hur
        exact hle.trans (hsu.trans (le_max_left _ _))
      · rcases eq_or_lt_of_le hur with rfl | hltu
        · exact le_max_right _ _
        · exact (lt_irrefl r (lt_of_lt_of_le hltu hu.2)).elim
  · apply max_le
    · exact (runSup_monotone f).leftLim_le le_rfl
    · exact eval_le_runSup f r

private lemma recordOvershoot_eq_sub_leftLim (f : DLoc) (r : ℝ≥0) (hr : 0 < r) :
    recordOvershoot f r = runSup f r - Function.leftLim (runSup f) r := by
  unfold recordOvershoot
  rw [runSup_eq_max_leftLim_eval f r hr]
  rcases le_total (Function.leftLim (runSup f) r) (DLoc.eval r f) with h | h
  · rw [max_eq_right h]
    rw [max_eq_right (sub_nonneg.mpr h)]
  · rw [max_eq_left h]
    have hnonpos : DLoc.eval r f - Function.leftLim (runSup f) r ≤ 0 := by linarith
    rw [max_eq_left hnonpos, sub_self]

private lemma leftLim_sub_leftLim (f g : ℝ≥0 → ℝ) {r : ℝ≥0} (hr : 0 < r)
    (hf : Tendsto f (𝓝[<] r) (𝓝 (Function.leftLim f r)))
    (hg : Tendsto g (𝓝[<] r) (𝓝 (Function.leftLim g r))) :
    Function.leftLim (fun s => f s - g s) r =
      Function.leftLim f r - Function.leftLim g r := by
  have hne : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos_nnreal hr
  exact leftLim_eq_of_tendsto (hf.sub hg)

private lemma leftLim_eval_le_leftLim_runSup (f : DLoc) (r : ℝ≥0) (hr : 0 < r) :
    Function.leftLim (fun s => DLoc.eval s f) r ≤ Function.leftLim (runSup f) r := by
  have hne : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos_nnreal hr
  exact le_of_tendsto_of_tendsto (f.2.tendsto_nhdsLT_leftLim r)
    ((runSup_monotone f).tendsto_leftLim r)
    (Eventually.of_forall fun s => eval_le_runSup f s)

private lemma leftLim_runSup_sub_eval (f : DLoc) (r : ℝ≥0) (hr : 0 < r) :
    Function.leftLim (fun s => runSup f s - DLoc.eval s f) r =
      Function.leftLim (runSup f) r -
        Function.leftLim (fun s => DLoc.eval s f) r :=
  leftLim_sub_leftLim _ _ hr ((runSup_monotone f).tendsto_leftLim r)
    (f.2.tendsto_nhdsLT_leftLim r)

private lemma pathJump_sub_recordOvershoot_nonneg (f : DLoc)
    (hno : ∀ r : ℝ≥0,
      Function.leftLim (fun s => DLoc.eval s f) r ≤ DLoc.eval r f)
    (r : ℝ≥0) (hr : 0 < r) :
    0 ≤ pathJump f r - recordOvershoot f r := by
  unfold pathJump recordOvershoot
  have hsl : Function.leftLim (fun s => DLoc.eval s f) r ≤
      Function.leftLim (runSup f) r := leftLim_eval_le_leftLim_runSup f r hr
  rcases le_total (DLoc.eval r f) (Function.leftLim (runSup f) r) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have := hno r
    linarith
  · rw [max_eq_right (sub_nonneg.mpr h)]
    have := hno r
    linarith

private lemma recordOvershoot_pos_iff (f : DLoc) (r : ℝ≥0) (_hr : 0 < r) :
    0 < recordOvershoot f r ↔ Function.leftLim (runSup f) r < DLoc.eval r f := by
  unfold recordOvershoot
  constructor
  · intro h
    by_contra hnot
    have hle : DLoc.eval r f - Function.leftLim (runSup f) r ≤ 0 := by linarith
    rw [max_eq_left hle] at h
    exact lt_irrefl 0 h
  · intro h
    exact lt_max_of_lt_right (sub_pos.mpr h)

private lemma pathJump_sub_recordOvershoot_eq_leftLim (f : DLoc) (r : ℝ≥0)
    (hrec : Function.leftLim (runSup f) r < DLoc.eval r f) :
    pathJump f r - recordOvershoot f r =
      Function.leftLim (runSup f) r -
        Function.leftLim (fun s => DLoc.eval s f) r := by
  unfold pathJump recordOvershoot
  rw [max_eq_right (sub_pos.mpr hrec).le]
  ring

/-- A clipped identity on `[lo, hi]`. -/
private def clip01 (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma continuous_clip01 : Continuous clip01 := by
  unfold clip01
  fun_prop

private lemma clip01_nonneg (u : ℝ) : 0 ≤ clip01 u := le_max_left _ _

private lemma clip01_le_one (u : ℝ) : clip01 u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma clip01_eq_one_of_one_le {u : ℝ} (hu : 1 ≤ u) : clip01 u = 1 := by
  unfold clip01
  rw [min_eq_left hu, max_eq_right zero_le_one]

private lemma clip01_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : clip01 u = 0 := by
  unfold clip01
  have hmin : min 1 u ≤ 0 := (min_le_right _ _).trans hu
  rw [max_eq_left hmin]

/-- Decreasing continuous ramp from `1` below `lo` to `0` above `hi`. -/
private noncomputable def rampDown (lo hi : ℝ) (z : ℝ) : ℝ := clip01 ((hi - z) / (hi - lo))

/-- Increasing continuous ramp from `0` below `lo` to `1` above `hi`. -/
private noncomputable def rampUp (lo hi : ℝ) (y : ℝ) : ℝ := clip01 ((y - lo) / (hi - lo))

private lemma continuous_rampDown (lo hi : ℝ) : Continuous (rampDown lo hi) := by
  unfold rampDown
  exact continuous_clip01.comp ((continuous_const.sub continuous_id).div_const _)

private lemma continuous_rampUp (lo hi : ℝ) : Continuous (rampUp lo hi) := by
  unfold rampUp
  exact continuous_clip01.comp ((continuous_id.sub continuous_const).div_const _)

private lemma rampDown_nonneg (lo hi z : ℝ) : 0 ≤ rampDown lo hi z :=
  clip01_nonneg _

private lemma rampDown_le_one (lo hi z : ℝ) : rampDown lo hi z ≤ 1 :=
  clip01_le_one _

private lemma rampUp_nonneg (lo hi z : ℝ) : 0 ≤ rampUp lo hi z :=
  clip01_nonneg _

private lemma rampUp_le_one (lo hi z : ℝ) : rampUp lo hi z ≤ 1 :=
  clip01_le_one _

private lemma rampDown_eq_one_of_le {lo hi z : ℝ} (hlo : lo < hi) (hz : z ≤ lo) :
    rampDown lo hi z = 1 := by
  unfold rampDown
  apply clip01_eq_one_of_one_le
  have hden : 0 < hi - lo := sub_pos.mpr hlo
  rw [one_le_div hden]
  linarith

private lemma rampDown_eq_zero_of_le {lo hi z : ℝ} (hlo : lo < hi) (hz : hi ≤ z) :
    rampDown lo hi z = 0 := by
  unfold rampDown
  apply clip01_eq_zero_of_nonpos
  have hden : 0 < hi - lo := sub_pos.mpr hlo
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

private lemma rampUp_eq_zero_of_le {lo hi z : ℝ} (hlo : lo < hi) (hz : z ≤ lo) :
    rampUp lo hi z = 0 := by
  unfold rampUp
  apply clip01_eq_zero_of_nonpos
  have hden : 0 < hi - lo := sub_pos.mpr hlo
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

private lemma rampUp_eq_one_of_le {lo hi z : ℝ} (hlo : lo < hi) (hz : hi ≤ z) :
    rampUp lo hi z = 1 := by
  unfold rampUp
  apply clip01_eq_one_of_one_le
  have hden : 0 < hi - lo := sub_pos.mpr hlo
  rw [one_le_div hden]
  linarith

/-- The dyadic jump test function for scale `yj`. -/
private noncomputable def dyadicB (yj y : ℝ) : ℝ :=
  max 0 (min (min y yj) (min (2 * y - yj / 2) (2 * yj - y)))

private lemma continuous_dyadicB (yj : ℝ) : Continuous (dyadicB yj) := by
  unfold dyadicB
  fun_prop

private lemma dyadicB_nonneg (yj y : ℝ) : 0 ≤ dyadicB yj y := le_max_left _ _

private lemma dyadicB_le (yj y : ℝ) (hyj : 0 ≤ yj) : dyadicB yj y ≤ yj := by
  unfold dyadicB
  apply max_le hyj
  exact (min_le_left _ _).trans (min_le_right _ _)

private lemma dyadicB_eq_self {yj y : ℝ} (hyj : 0 < yj) (hlo : yj / 2 ≤ y) (hhi : y ≤ yj) :
    dyadicB yj y = y := by
  unfold dyadicB
  have h1 : y ≤ yj := hhi
  have h2 : y ≤ 2 * y - yj / 2 := by linarith
  have h3 : y ≤ 2 * yj - y := by linarith
  have hmin : min (min y yj) (min (2 * y - yj / 2) (2 * yj - y)) = y := by
    have hinner : y ≤ min (2 * y - yj / 2) (2 * yj - y) := le_min h2 h3
    rw [min_eq_left h1, min_eq_left hinner]
  rw [hmin]
  exact max_eq_right (by linarith : (0 : ℝ) ≤ y)

private lemma dyadicB_eq_zero_of_le {yj y : ℝ} (hlo : y ≤ yj / 4) :
    dyadicB yj y = 0 := by
  unfold dyadicB
  have h : 2 * y - yj / 2 ≤ 0 := by linarith
  have hmin : min (min y yj) (min (2 * y - yj / 2) (2 * yj - y)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans h)
  exact max_eq_left hmin

private lemma dyadicB_eq_zero_of_ge {yj y : ℝ} (hhi : 2 * yj ≤ y) :
    dyadicB yj y = 0 := by
  unfold dyadicB
  have h : 2 * yj - y ≤ 0 := by linarith
  have hmin : min (min y yj) (min (2 * y - yj / 2) (2 * yj - y)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans h)
  exact max_eq_left hmin

private lemma tendsto_dyadicB_atTop (yj : ℝ) :
    Tendsto (dyadicB yj) atTop (𝓝 0) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (2 * yj)] with y hy
  exact (dyadicB_eq_zero_of_ge hy).symm

private lemma kernel_hasDerivAt (v : ℝ) :
    HasDerivAt LevyKernel.kernel (1 - Real.exp (-v)) v := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-v)) v := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_id v).neg
  have h2 : HasDerivAt (fun s : ℝ => s) 1 v := hasDerivAt_id v
  have h := (h1.sub_const 1).add h2
  change HasDerivAt (fun s : ℝ => Real.exp (-s) - 1 + s) (1 - Real.exp (-v)) v
  convert h using 1
  ring

private lemma kernel_two_mul_le {u : ℝ} (hu : 0 ≤ u) :
    LevyKernel.kernel (2 * u) ≤ 4 * LevyKernel.kernel u := by
  let f : ℝ → ℝ := fun v => 4 * LevyKernel.kernel v - LevyKernel.kernel (2 * v)
  have hf : ∀ v : ℝ, HasDerivAt f (2 * (1 - Real.exp (-v)) ^ 2) v := by
    intro v
    have h1 : HasDerivAt (fun s : ℝ => 4 * LevyKernel.kernel s)
        (4 * (1 - Real.exp (-v))) v := (kernel_hasDerivAt v).const_mul 4
    have h2 : HasDerivAt (fun s : ℝ => LevyKernel.kernel (2 * s))
        (2 * (1 - Real.exp (-(2 * v)))) v := by
      have hc : HasDerivAt (fun s : ℝ => 2 * s) 2 v := by
        simpa using (hasDerivAt_id v).const_mul 2
      have hcomp := (kernel_hasDerivAt (2 * v)).comp v hc
      simpa [Function.comp_def, mul_comm] using hcomp
    have h := h1.sub h2
    have hexp : Real.exp (-(2 * v)) = Real.exp (-v) ^ 2 := by
      rw [show -(2 * v) = 2 * (-v) by ring]
      exact Real.exp_nat_mul (-v) 2
    convert h using 1
    rw [hexp]
    ring
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun v => (hf v).differentiableAt
    · intro v
      rw [(hf v).deriv]
      nlinarith [sq_nonneg (1 - Real.exp (-v))]
  have h0 : f 0 = 0 := by simp [f, LevyKernel.kernel]
  have hle := hmono hu
  rw [h0] at hle
  dsimp [f] at hle
  linarith

private lemma exists_psi_two_mul_le (hT : T.Admissible) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ l : ℝ, L ≤ l →
      0 < T.psi l ∧ T.psi (2 * l) ≤ 7 * T.psi l := by
  obtain ⟨Lpos, hLpos1, hLpos, _⟩ := exists_psi_pos_strictMonoOn hT
  have hdiv := tendsto_psi_div_atTop hT
  have hev : ∀ᶠ l : ℝ in atTop, 2 * |T.d| ≤ T.psi l / l :=
    hdiv.eventually (eventually_ge_atTop (2 * |T.d|))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L1, hL1⟩ := hev
  refine ⟨max (max 1 L1) Lpos, le_trans (le_max_left 1 L1) (le_max_left _ _), ?_⟩
  intro l hl
  have hl1 : 1 ≤ l := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hl)
  have hlpos : 0 < l := lt_of_lt_of_le zero_lt_one hl1
  have hbase : 2 * |T.d| ≤ T.psi l / l :=
    hL1 l (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hl))
  have hpos : 0 < T.psi l :=
    hLpos l (le_trans (le_max_right _ _) hl)
  refine ⟨hpos, ?_⟩
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := by
    have h := measure_eq_zero_iff_ae_notMem.mp hT.measure_Iic_zero
    filter_upwards [h] with r hr
    exact (not_le.mp hr).le
  have hint : Integrable LevyKernel.truncation T.π := hT.integrable_min
  have hIl : Integrable (fun r => LevyKernel.kernel (l * r)) T.π :=
    LevyKernel.integrable_kernel_mul hlpos.le hsupp hint
  have hI2l : Integrable (fun r => LevyKernel.kernel ((2 * l) * r)) T.π :=
    LevyKernel.integrable_kernel_mul (by positivity : 0 ≤ 2 * l) hsupp hint
  have hJ : ∫ r, LevyKernel.kernel ((2 * l) * r) ∂T.π ≤
      4 * ∫ r, LevyKernel.kernel (l * r) ∂T.π := by
    have hI4 : Integrable (fun r => 4 * LevyKernel.kernel (l * r)) T.π := hIl.const_mul 4
    have hle := integral_mono_ae hI2l hI4 (by
      filter_upwards [hsupp] with r hr
      have h2 : (2 * l) * r = 2 * (l * r) := by ring
      rw [h2]
      exact kernel_two_mul_le (mul_nonneg hlpos.le hr))
    rw [integral_const_mul] at hle
    exact hle
  have hpsi_l : T.psi l =
      -T.d * l + T.β * l ^ 2 + ∫ r, LevyKernel.kernel (l * r) ∂T.π := by
    simp [LevyTriple.psi, LaplaceExponent.tripletExponent, LaplaceExponent.jumpPart]
  have hpsi_2l : T.psi (2 * l) =
      -T.d * (2 * l) + T.β * (2 * l) ^ 2 +
        ∫ r, LevyKernel.kernel ((2 * l) * r) ∂T.π := by
    simp [LevyTriple.psi, LaplaceExponent.tripletExponent, LaplaceExponent.jumpPart]
  have hdrift : |T.d| * l ≤ T.psi l / 2 := by
    rw [le_div_iff₀ hlpos] at hbase
    nlinarith [mul_comm l (|T.d|)]
  have hβ : 0 ≤ T.β * l ^ 2 := mul_nonneg hT.beta_nonneg (sq_nonneg l)
  have habs : T.d * l ≤ |T.d| * l :=
    mul_le_mul_of_nonneg_right (le_abs_self T.d) hlpos.le
  have hβker : T.β * l ^ 2 + ∫ r, LevyKernel.kernel (l * r) ∂T.π =
      T.psi l + T.d * l := by
    rw [hpsi_l]
    ring
  calc
    T.psi (2 * l) = -T.d * (2 * l) + T.β * (2 * l) ^ 2 +
        ∫ r, LevyKernel.kernel ((2 * l) * r) ∂T.π := hpsi_2l
    _ ≤ 2 * |T.d| * l + 4 * (T.β * l ^ 2) +
        4 * ∫ r, LevyKernel.kernel (l * r) ∂T.π := by
      have hdrift2 : -T.d * (2 * l) ≤ 2 * |T.d| * l := by
        have hneg : -|T.d| * l ≤ T.d * l :=
          mul_le_mul_of_nonneg_right (neg_abs_le T.d) hlpos.le
        nlinarith
      have hbeta2 : T.β * (2 * l) ^ 2 = 4 * (T.β * l ^ 2) := by ring
      nlinarith
    _ = 2 * |T.d| * l +
        4 * (T.β * l ^ 2 + ∫ r, LevyKernel.kernel (l * r) ∂T.π) := by ring
    _ = 2 * |T.d| * l + 4 * (T.psi l + T.d * l) := by rw [hβker]
    _ ≤ 2 * |T.d| * l + 4 * (T.psi l + |T.d| * l) := by nlinarith
    _ ≤ 7 * T.psi l := by nlinarith

private lemma exists_scaled_bounds (hT : T.Admissible) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 < C ∧ ∀ x : ℝ, 0 < x → x ≤ x₀ →
      T.π.real (Ioi (x / 2)) ≤ C * T.psi x⁻¹ ∧
        (2 * x)⁻¹ ^ 2 * (∫ y in Ioc 0 (4 * x), y ^ 2 ∂T.π) ≤ C * T.psi x⁻¹ := by
  obtain ⟨y₀, Ctail, hy₀pos, hCtailpos, htail⟩ := exists_tail_add_moment_le_psi hT
  obtain ⟨L, hL1, hpsi2⟩ := exists_psi_two_mul_le hT
  let x₀ : ℝ := min (y₀ / 2) (1 / (2 * L))
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hx₀pos : 0 < x₀ := lt_min (half_pos hy₀pos) (by positivity)
  refine ⟨x₀, 7 * Ctail, hx₀pos, by positivity, ?_⟩
  intro x hx hxle
  have hx_y : x ≤ y₀ / 2 := hxle.trans (min_le_left _ _)
  have hx_L : x ≤ 1 / (2 * L) := hxle.trans (min_le_right _ _)
  have hx_y0 : x / 2 ≤ y₀ := by linarith
  have h2x_y0 : 2 * x ≤ y₀ := by linarith
  have hinv_ge : L ≤ x⁻¹ := by
    have hxL : x * (2 * L) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hx_L (by positivity : 0 ≤ 2 * L)
      field_simp at this ⊢
      exact this
    have hxL' : L * x ≤ 1 / 2 := by nlinarith
    have : L ≤ (1 / 2) / x := (le_div_iff₀ hx).mpr hxL'
    have hhalf : (1 / 2) / x ≤ x⁻¹ := by
      rw [div_eq_mul_inv]
      nlinarith [inv_pos.mpr hx]
    exact this.trans hhalf
  have hinv2_ge : L ≤ (2 * x)⁻¹ := by
    have hx2 : 2 * x ≤ 1 / L := by
      have := mul_le_mul_of_nonneg_right hx_L (by positivity : 0 ≤ 2 * L)
      field_simp at this ⊢
      nlinarith
    have h2Lx : 2 * L * x ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hx_L (by positivity : 0 ≤ 2 * L)
      field_simp at this ⊢
      exact this
    rw [inv_eq_one_div]
    exact (le_div_iff₀ (by positivity : 0 < 2 * x)).mpr (by nlinarith)
  have htail_x := htail (x / 2) (by positivity) hx_y0
  have htail_part : T.π.real (Ioi (x / 2)) ≤ Ctail * T.psi ((x / 2)⁻¹) := by
    have hnonneg : 0 ≤ (x / 2)⁻¹ ^ 2 *
        (∫ y in Ioc 0 (2 * (x / 2)), y ^ 2 ∂T.π) := by
      have hsq : 0 ≤ ∫ y in Ioc 0 (2 * (x / 2)), y ^ 2 ∂T.π :=
        integral_nonneg (fun y => sq_nonneg y)
      positivity
    nlinarith [htail_x, hnonneg]
  have hhalfinv : (x / 2)⁻¹ = 2 * x⁻¹ := by field_simp
  have hpsi_tail := (hpsi2 x⁻¹ hinv_ge).2
  rw [hhalfinv] at htail_part
  have htail_bound : T.π.real (Ioi (x / 2)) ≤ 7 * Ctail * T.psi x⁻¹ := by
    have hpos := (hpsi2 x⁻¹ hinv_ge).1
    nlinarith
  have hmoment_x := htail (2 * x) (by positivity) h2x_y0
  have hmoment_part : (2 * x)⁻¹ ^ 2 * (∫ y in Ioc 0 (4 * x), y ^ 2 ∂T.π) ≤
      Ctail * T.psi ((2 * x)⁻¹) := by
    have hIoc : 2 * (2 * x) = 4 * x := by ring
    rw [hIoc] at hmoment_x
    have htailnn : 0 ≤ T.π.real (Ioi (2 * x)) := measureReal_nonneg
    nlinarith [hmoment_x, htailnn]
  have h2inv : 2 * (2 * x)⁻¹ = x⁻¹ := by field_simp
  have hpsi_moment := (hpsi2 (2 * x)⁻¹ hinv2_ge).2
  rw [h2inv] at hpsi_moment
  have hmoment_pos := (hpsi2 (2 * x)⁻¹ hinv2_ge).1
  have hmoment_bound :
      (2 * x)⁻¹ ^ 2 * (∫ y in Ioc 0 (4 * x), y ^ 2 ∂T.π) ≤ 7 * Ctail * T.psi x⁻¹ := by
    have hleψ : T.psi (2 * x)⁻¹ ≤ T.psi x⁻¹ := by
      have hmul := mul_psi_le_psi_mul hT (c := 2) (l := (2 * x)⁻¹) (by norm_num) (by positivity)
      rw [h2inv] at hmul
      nlinarith [hpsi_moment, hmoment_pos]
    nlinarith
  exact ⟨htail_bound, hmoment_bound⟩


private lemma measurable_eval_rawFiltration {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[DLoc.rawFiltration t] (DLoc.eval s) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (DLoc.eval s) inferInstance ≤
    ⨆ r ≤ t, MeasurableSpace.comap (DLoc.eval r) inferInstance
  exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)

private lemma measurable_runSup_joint {Ω : Type*} [MeasurableSpace Ω] (X : Ω → DLoc)
    (hX : Measurable X) :
    Measurable (fun p : ℝ≥0 × Ω => runSup (X p.2) p.1) := by
  apply measurable_of_Ioi
  intro c
  have hY : Measurable (fun p : ℝ≥0 × Ω => DLoc.eval p.1 (X p.2)) := by
    have hpair : Measurable (fun p : ℝ≥0 × Ω => (X p.2, p.1)) :=
      (hX.comp measurable_snd).prodMk measurable_fst
    have := DLoc.measurable_eval₂.comp hpair
    simpa [Function.comp_def, DLoc.eval] using this
  let Q := {q : ℚ // 0 ≤ (q : ℝ)}
  have hset : {p : ℝ≥0 × Ω | c < runSup (X p.2) p.1} =
      {p | c < DLoc.eval p.1 (X p.2)} ∪
        ⋃ q : Q, {p | (q : ℝ) < (p.1 : ℝ) ∧
          c < DLoc.eval (Real.toNNReal (q : ℝ)) (X p.2)} := by
    ext p
    constructor
    · intro hp
      change c < sSup ((fun s => DLoc.eval s (X p.2)) '' Icc 0 p.1) at hp
      have hne : ((fun s => DLoc.eval s (X p.2)) '' Icc 0 p.1).Nonempty :=
        ⟨DLoc.eval 0 (X p.2), ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
      obtain ⟨y, hy, hcy⟩ :=
        (lt_csSup_iff (runSup_bddAbove (X p.2) p.1) hne).mp hp
      obtain ⟨u, hu, rfl⟩ := hy
      by_cases hup : u = p.1
      · exact Or.inl (by simpa [hup] using hcy)
      · have hult : u < p.1 := lt_of_le_of_ne hu.2 hup
        have hcont : ∀ᶠ v in 𝓝[>] u, c < DLoc.eval v (X p.2) :=
          ((X p.2).2.isRightContinuous u).eventually (Ioi_mem_nhds hcy)
        rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at hcont
        obtain ⟨b', hub', hsub⟩ := hcont
        let m : ℝ≥0 := min b' p.1
        have hum : u < m := lt_min hub' hult
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) < (m : ℝ) by
          exact_mod_cast hum)
        have hq0 : 0 ≤ (q : ℝ) := le_trans u.2 hq1.le
        let q' : Q := ⟨q, hq0⟩
        refine Or.inr ?_
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨q', ?_, ?_⟩
        · have hq_lt_m : (q : ℝ) < (m : ℝ) := hq2
          have hm_le_p : (m : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast min_le_right b' p.1
          linarith
        · have hq_lt_m : (q : ℝ) < (m : ℝ) := hq2
          have hm_le_b : (m : ℝ) ≤ (b' : ℝ) := by exact_mod_cast min_le_left b' p.1
          have hq_lt_b : (q : ℝ) < (b' : ℝ) := by linarith
          have hq_eq : (Real.toNNReal (q : ℝ) : ℝ) = (q : ℝ) :=
            Real.coe_toNNReal (q : ℝ) hq0
          have hmem : Real.toNNReal (q : ℝ) ∈ Ioo u b' := by
            constructor
            · apply NNReal.coe_lt_coe.mp
              rw [hq_eq]
              exact hq1
            · apply NNReal.coe_lt_coe.mp
              rw [hq_eq]
              exact hq_lt_b
          have := hsub hmem
          simpa [DLoc.eval] using this
    · intro hp
      rcases hp with hp | hp
      · exact lt_of_lt_of_le hp (eval_le_runSup (X p.2) p.1)
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hp
        obtain ⟨q, hq1, hq2⟩ := hp
        have hq0 : 0 ≤ (q : ℝ) := q.2
        have hq_eq : (Real.toNNReal (q : ℝ) : ℝ) = (q : ℝ) :=
          Real.coe_toNNReal (q : ℝ) hq0
        have hle : Real.toNNReal (q : ℝ) ≤ p.1 := by
          apply NNReal.coe_le_coe.mp
          rw [hq_eq]
          exact hq1.le
        have hleS : DLoc.eval (Real.toNNReal (q : ℝ)) (X p.2) ≤ runSup (X p.2) p.1 :=
          le_csSup (runSup_bddAbove (X p.2) p.1)
            ⟨Real.toNNReal (q : ℝ), ⟨bot_le, hle⟩, rfl⟩
        exact lt_of_lt_of_le hq2 hleS
  change MeasurableSet {p : ℝ≥0 × Ω | c < runSup (X p.2) p.1}
  rw [hset]
  apply MeasurableSet.union
  · exact measurableSet_Ioi.preimage hY
  · apply MeasurableSet.iUnion
    intro q
    apply MeasurableSet.inter
    · exact measurableSet_Ioi.preimage (measurable_subtype_coe.comp measurable_fst)
    · have hYq : Measurable (fun p : ℝ≥0 × Ω =>
          DLoc.eval (Real.toNNReal (q.1 : ℝ)) (X p.2)) :=
        ((DLoc.measurable_eval (Real.toNNReal (q.1 : ℝ))).comp hX).comp measurable_snd
      exact measurableSet_Ioi.preimage hYq

private lemma measurable_runSup_rawFiltration (s : ℝ≥0) :
    Measurable[DLoc.rawFiltration s] (fun f : DLoc => runSup f s) := by
  apply measurable_of_Ioi
  intro c
  let Q := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < (s : ℝ)}
  have hset : {f : DLoc | c < runSup f s} =
      {f | c < DLoc.eval s f} ∪
        ⋃ q : Q, {f | c < DLoc.eval (Real.toNNReal (q.1 : ℝ)) f} := by
    ext f
    constructor
    · intro hp
      change c < sSup ((fun u => DLoc.eval u f) '' Icc 0 s) at hp
      have hne : ((fun u => DLoc.eval u f) '' Icc 0 s).Nonempty :=
        ⟨DLoc.eval 0 f, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
      obtain ⟨y, hy, hcy⟩ := (lt_csSup_iff (runSup_bddAbove f s) hne).mp hp
      obtain ⟨u, hu, rfl⟩ := hy
      by_cases hus : u = s
      · exact Or.inl (by simpa [hus] using hcy)
      · have hult : u < s := lt_of_le_of_ne hu.2 hus
        have hcont : ∀ᶠ v in 𝓝[>] u, c < DLoc.eval v f :=
          (f.2.isRightContinuous u).eventually (Ioi_mem_nhds hcy)
        rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset] at hcont
        obtain ⟨b', hub', hsub⟩ := hcont
        let m : ℝ≥0 := min b' s
        have hum : u < m := lt_min hub' hult
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) < (m : ℝ) by
          exact_mod_cast hum)
        have hq0 : 0 ≤ (q : ℝ) := le_trans u.2 hq1.le
        have hq_lt_s : (q : ℝ) < (s : ℝ) := by
          have hq_lt_m : (q : ℝ) < (m : ℝ) := hq2
          have hm_le_s : (m : ℝ) ≤ (s : ℝ) := by exact_mod_cast min_le_right b' s
          linarith
        let q' : Q := ⟨q, hq0, hq_lt_s⟩
        refine Or.inr ?_
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨q', ?_⟩
        have hq_lt_m : (q : ℝ) < (m : ℝ) := hq2
        have hm_le_b : (m : ℝ) ≤ (b' : ℝ) := by exact_mod_cast min_le_left b' s
        have hq_lt_b : (q : ℝ) < (b' : ℝ) := by linarith
        have hq_eq : (Real.toNNReal (q : ℝ) : ℝ) = (q : ℝ) :=
          Real.coe_toNNReal (q : ℝ) hq0
        have hmem : Real.toNNReal (q : ℝ) ∈ Ioo u b' := by
          constructor
          · apply NNReal.coe_lt_coe.mp
            rw [hq_eq]
            exact hq1
          · apply NNReal.coe_lt_coe.mp
            rw [hq_eq]
            exact hq_lt_b
        simpa [DLoc.eval] using hsub hmem
    · intro hp
      rcases hp with hp | hp
      · exact lt_of_lt_of_le hp (eval_le_runSup f s)
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hp
        obtain ⟨q, hq⟩ := hp
        have hq_eq : (Real.toNNReal (q.1 : ℝ) : ℝ) = (q.1 : ℝ) :=
          Real.coe_toNNReal (q.1 : ℝ) q.2.1
        have hle : Real.toNNReal (q.1 : ℝ) ≤ s := by
          apply NNReal.coe_le_coe.mp
          rw [hq_eq]
          exact q.2.2.le
        have hleS : DLoc.eval (Real.toNNReal (q.1 : ℝ)) f ≤ runSup f s :=
          le_csSup (runSup_bddAbove f s)
            ⟨Real.toNNReal (q.1 : ℝ), ⟨bot_le, hle⟩, rfl⟩
        exact lt_of_lt_of_le hq hleS
  change MeasurableSet[DLoc.rawFiltration s] {f : DLoc | c < runSup f s}
  rw [hset]
  apply MeasurableSet.union
  · exact measurableSet_Ioi.preimage (measurable_eval_rawFiltration le_rfl)
  · apply MeasurableSet.iUnion
    intro q
    have hqeq : (Real.toNNReal (q.1 : ℝ) : ℝ) = (q.1 : ℝ) :=
      Real.coe_toNNReal (q.1 : ℝ) q.2.1
    have hle : Real.toNNReal (q.1 : ℝ) ≤ s := by
      apply NNReal.coe_le_coe.mp
      rw [hqeq]
      exact q.2.2.le
    exact measurableSet_Ioi.preimage (measurable_eval_rawFiltration hle)

private lemma measurable_H_path (s : ℝ≥0) (x : ℝ) (a : ℝ → ℝ) (ha : Continuous a) :
    Measurable[DLoc.rawFiltration s]
      (fun f : DLoc => if runSup f s ≤ x then a (runSup f s - DLoc.eval s f) else 0) := by
  have hS := measurable_runSup_rawFiltration s
  have hY : Measurable[DLoc.rawFiltration s] (fun f : DLoc => DLoc.eval s f) :=
    measurable_eval_rawFiltration le_rfl
  have hZ : Measurable[DLoc.rawFiltration s] (fun f : DLoc => runSup f s - DLoc.eval s f) :=
    hS.sub hY
  exact Measurable.ite (hS measurableSet_Iic) (ha.measurable.comp hZ) measurable_const

private lemma tendsto_indicator_runSup_left (f : DLoc) (x : ℝ) (a : ℝ → ℝ)
    (ha : Continuous a) (r : ℝ≥0) (hr : 0 < r) :
    Tendsto (fun s => if runSup f s ≤ x then a (runSup f s - DLoc.eval s f) else 0)
      (𝓝[<] r)
      (𝓝 (if Function.leftLim (runSup f) r ≤ x then
        a (Function.leftLim (runSup f) r -
          Function.leftLim (fun s => DLoc.eval s f) r) else 0)) := by
  have hne : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos_nnreal hr
  have hSlim : Tendsto (runSup f) (𝓝[<] r) (𝓝 (Function.leftLim (runSup f) r)) :=
    (runSup_monotone f).tendsto_leftLim r
  have hYlim : Tendsto (fun s => DLoc.eval s f) (𝓝[<] r)
      (𝓝 (Function.leftLim (fun s => DLoc.eval s f) r)) :=
    f.2.tendsto_nhdsLT_leftLim r
  have hZlim : Tendsto (fun s => runSup f s - DLoc.eval s f) (𝓝[<] r)
      (𝓝 (Function.leftLim (runSup f) r -
          Function.leftLim (fun s => DLoc.eval s f) r)) := hSlim.sub hYlim
  by_cases hle : Function.leftLim (runSup f) r ≤ x
  · rw [ite_eq_left hle]
    have heq : (fun s => if runSup f s ≤ x then
        a (runSup f s - DLoc.eval s f) else 0) =ᶠ[𝓝[<] r]
        (fun s => a (runSup f s - DLoc.eval s f)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hSs : runSup f s ≤ Function.leftLim (runSup f) r :=
        (runSup_monotone f).le_leftLim hs
      rw [ite_eq_left (hSs.trans hle)]
    exact (ha.continuousAt.tendsto.comp hZlim).congr' heq.symm
  · rw [ite_eq_right hle]
    have hgt : x < Function.leftLim (runSup f) r := lt_of_not_ge hle
    let c := (x + Function.leftLim (runSup f) r) / 2
    have hxc : x < c := by simp [c]; linarith
    have hcl : c < Function.leftLim (runSup f) r := by simp [c]; linarith
    have hev : ∀ᶠ s in 𝓝[<] r, c < runSup f s :=
      hSlim.eventually (Ioi_mem_nhds hcl)
    have heq : (fun s => if runSup f s ≤ x then
        a (runSup f s - DLoc.eval s f) else 0) =ᶠ[𝓝[<] r] (fun _ => (0 : ℝ)) := by
      filter_upwards [hev] with s hs
      rw [ite_eq_right (not_le.mpr (lt_trans hxc hs))]
    exact (tendsto_congr' heq).2 tendsto_const_nhds

private lemma leftLim_indicator_runSup (f : DLoc) (x : ℝ) (a : ℝ → ℝ)
    (ha : Continuous a) (r : ℝ≥0) (hr : 0 < r) :
    Function.leftLim (fun s => if runSup f s ≤ x then a (runSup f s - DLoc.eval s f) else 0) r =
      if Function.leftLim (runSup f) r ≤ x then
        a (Function.leftLim (runSup f) r -
          Function.leftLim (fun s => DLoc.eval s f) r) else 0 := by
  have hne : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos_nnreal hr
  exact leftLim_eq_of_tendsto (tendsto_indicator_runSup_left f x a ha r hr)

private lemma lintegral_H_le_volume (f : DLoc) (x M : ℝ) (a : ℝ → ℝ)
    (_hM : 0 ≤ M) (ha0 : ∀ z, 0 ≤ a z) (ha1 : ∀ z, a z ≤ 1)
    (hasupp : ∀ z, M < z → a z = 0) (K : ℝ≥0) :
    ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
        ENNReal.ofReal ((if runSup f s.toNNReal ≤ x then
          a (runSup f s.toNNReal - DLoc.eval s.toNNReal f) else 0)) ≤
      volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup f s.toNNReal ≤ x ∧
        runSup f s.toNNReal - DLoc.eval s.toNNReal f ∈ Icc 0 M} := by
  let F : ℝ → ℝ := fun s => if runSup f s.toNNReal ≤ x then
    a (runSup f s.toNNReal - DLoc.eval s.toNNReal f) else 0
  let Tset : Set ℝ := {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup f s.toNNReal ≤ x ∧
    runSup f s.toNNReal - DLoc.eval s.toNNReal f ∈ Icc 0 M}
  have hSmeas : Measurable (fun s : ℝ => runSup f s.toNNReal) :=
    (runSup_monotone f).measurable.comp continuous_real_toNNReal.measurable
  have hYmeas : Measurable (fun s : ℝ => DLoc.eval s.toNNReal f) := by
    have hpair : Measurable (fun s : ℝ => (f, s.toNNReal)) :=
      measurable_const.prodMk continuous_real_toNNReal.measurable
    have hcomp := DLoc.measurable_eval₂.comp hpair
    simpa [Function.comp_def, DLoc.eval] using hcomp
  have hZmeas : Measurable (fun s : ℝ =>
      runSup f s.toNNReal - DLoc.eval s.toNNReal f) := hSmeas.sub hYmeas
  have hTmeas : MeasurableSet Tset := by
    have hEq : Tset = Icc (0 : ℝ) (K : ℝ) ∩
        (fun s : ℝ => runSup f s.toNNReal) ⁻¹' Iic x ∩
        (fun s : ℝ => runSup f s.toNNReal - DLoc.eval s.toNNReal f) ⁻¹' Icc (0 : ℝ) M := by
      ext s
      simp only [Tset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_preimage]
      tauto
    rw [hEq]
    exact MeasurableSet.inter (MeasurableSet.inter measurableSet_Icc
      (hSmeas measurableSet_Iic))
      (hZmeas (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) M)))
  have hpoint : ∀ s : ℝ,
      (Icc (0 : ℝ) (K : ℝ)).indicator (fun s => ENNReal.ofReal (F s)) s ≤
        Tset.indicator (fun _ => (1 : ℝ≥0∞)) s := by
    intro s
    by_cases hsK : s ∈ Icc (0 : ℝ) (K : ℝ)
    · rw [Set.indicator_of_mem hsK]
      by_cases hcond : s ∈ Tset
      · rw [Set.indicator_of_mem hcond]
        have hF0 : 0 ≤ F s := by
          dsimp [F]
          split_ifs
          · exact ha0 _
          · exact le_rfl
        have hF1 : F s ≤ 1 := by
          dsimp [F]
          split_ifs
          · exact ha1 _
          · norm_num
        simpa using ENNReal.ofReal_le_one.mpr (by linarith : F s ≤ 1)
      · rw [Set.indicator_of_notMem hcond]
        have hF0 : F s = 0 := by
          dsimp [F, Tset] at hcond ⊢
          split_ifs with hle
          · have hz0 : 0 ≤ runSup f s.toNNReal - DLoc.eval s.toNNReal f :=
              sub_nonneg.mpr (eval_le_runSup f s.toNNReal)
            have hzM : M < runSup f s.toNNReal - DLoc.eval s.toNNReal f := by
              by_contra hnot
              have hzle : runSup f s.toNNReal - DLoc.eval s.toNNReal f ≤ M := le_of_not_gt hnot
              apply hcond
              exact ⟨hsK.1, hsK.2, hle, hz0, hzle⟩
            exact hasupp _ hzM
          · rfl
        simp [hF0]
    · rw [Set.indicator_of_notMem hsK]
      have hnotT : s ∉ Tset := fun h => hsK ⟨h.1, h.2.1⟩
      rw [Set.indicator_of_notMem hnotT]
  calc
    ∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal (F s)
        = ∫⁻ s, (Icc (0 : ℝ) (K : ℝ)).indicator (fun s => ENNReal.ofReal (F s)) s :=
          (lintegral_indicator measurableSet_Icc _).symm
    _ ≤ ∫⁻ s, Tset.indicator (fun _ => (1 : ℝ≥0∞)) s := lintegral_mono hpoint
    _ = volume Tset := lintegral_indicator_one hTmeas


private noncomputable def dyadY (x : ℝ) (j : ℕ) : ℝ := 2 * x * (1 / 2 : ℝ) ^ j

private lemma dyadY_pos {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 < dyadY x j := by
  unfold dyadY
  positivity

private lemma dyadY_zero (x : ℝ) : dyadY x 0 = 2 * x := by
  unfold dyadY
  simp

private lemma dyadY_succ (x : ℝ) (j : ℕ) : dyadY x (j + 1) = dyadY x j / 2 := by
  unfold dyadY
  rw [pow_succ]
  ring

private lemma dyadY_add_four (x : ℝ) (j : ℕ) : dyadY x (j + 4) = dyadY x j / 16 := by
  unfold dyadY
  rw [pow_add]
  norm_num
  ring

private lemma dyadY_le_zero (x : ℝ) (hx : 0 < x) (j : ℕ) : dyadY x j ≤ 2 * x := by
  unfold dyadY
  have hpow : (1 / 2 : ℝ) ^ j ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

private lemma tendsto_dyadY_zero (x : ℝ) : Tendsto (dyadY x) atTop (𝓝 0) := by
  have hpow : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hfun : dyadY x = fun j : ℕ => (2 * x) * (1 / 2 : ℝ) ^ j := by
    funext j
    unfold dyadY
    rw [mul_assoc]
  rw [hfun]
  simpa using (tendsto_const_nhds (x := (2 * x : ℝ))).mul hpow

private lemma exists_dyadic_index (x : ℝ) (hx : 0 < x) {y : ℝ} (hy0 : 0 < y)
    (hy : y ≤ 2 * x) :
    ∃ j : ℕ, y ≤ dyadY x j ∧ dyadY x (j + 1) < y := by
  have htarget : 0 < y / (2 * x) := by positivity
  have htow := (tendsto_dyadY_zero x).eventually (Iio_mem_nhds hy0)
  rw [eventually_atTop] at htow
  obtain ⟨N, hN⟩ := htow
  have hex : ∃ m : ℕ, dyadY x m < y := ⟨N, hN N le_rfl⟩
  let m := Nat.find hex
  have hm_spec : dyadY x m < y := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hnot
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hnot
    have hmspec0 : dyadY x 0 < y := by simpa [hm0] using hm_spec
    rw [dyadY_zero] at hmspec0
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hmin : ¬ dyadY x (m - 1) < y := by
      apply Nat.find_min hex
      exact Nat.sub_lt hm_pos zero_lt_one
    exact le_of_not_gt hmin
  · rw [Nat.sub_add_cancel hm_pos]
    exact hm_spec

private lemma lintegral_rampUp_le_tail (hT : T.Admissible) {x C : ℝ} (hx : 0 < x)
    (hC : T.π.real (Ioi (x / 2)) ≤ C * T.psi x⁻¹) :
    ∫⁻ r, ENNReal.ofReal (rampUp (x / 2) x r) ∂T.π ≤
      ENNReal.ofReal (C * T.psi x⁻¹) := by
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := by
    have h := measure_eq_zero_iff_ae_notMem.mp hT.measure_Iic_zero
    filter_upwards [h] with r hr
    exact (not_le.mp hr).le
  have hπfin : T.π (Ioi (x / 2)) ≠ ∞ :=
    ne_of_lt (LevyTailControl.tailMeasure_lt_top (by positivity) hsupp hT.integrable_min)
  have hle : ∀ r : ℝ, ENNReal.ofReal (rampUp (x / 2) x r) ≤
      (Ioi (x / 2)).indicator (fun _ => (1 : ℝ≥0∞)) r := by
    intro r
    by_cases hr : r ≤ x / 2
    · rw [rampUp_eq_zero_of_le (by linarith) hr]
      have hnot : r ∉ Ioi (x / 2) := not_lt.mpr hr
      simp [Set.indicator_of_notMem hnot]
    · have hmem : r ∈ Ioi (x / 2) := lt_of_not_ge hr
      rw [Set.indicator_of_mem hmem]
      have h0 : 0 ≤ rampUp (x / 2) x r := rampUp_nonneg _ _ _
      have h1 : rampUp (x / 2) x r ≤ 1 := rampUp_le_one _ _ _
      simpa using ENNReal.ofReal_le_one.mpr h1
  calc
    ∫⁻ r, ENNReal.ofReal (rampUp (x / 2) x r) ∂T.π
      ≤ ∫⁻ r, (Ioi (x / 2)).indicator (fun _ => (1 : ℝ≥0∞)) r ∂T.π :=
        lintegral_mono hle
    _ = T.π (Ioi (x / 2)) := lintegral_indicator_one measurableSet_Ioi
    _ = ENNReal.ofReal (T.π.real (Ioi (x / 2))) := (ofReal_measureReal hπfin).symm
    _ ≤ ENNReal.ofReal (C * T.psi x⁻¹) := ENNReal.ofReal_le_ofReal hC

private lemma lintegral_dyadicB_le (μ : Measure ℝ) {yj : ℝ} (hyj : 0 < yj) :
    ∫⁻ r, ENNReal.ofReal (dyadicB yj r) ∂μ ≤
      ENNReal.ofReal (16 / yj) *
        ∫⁻ r in Icc (yj / 4) (2 * yj), ENNReal.ofReal (r ^ 2) ∂μ := by
  let I : Set ℝ := Icc (yj / 4) (2 * yj)
  have hle : ∀ r : ℝ, ENNReal.ofReal (dyadicB yj r) ≤
      ENNReal.ofReal (16 / yj) * I.indicator (fun r => ENNReal.ofReal (r ^ 2)) r := by
    intro r
    by_cases hr : r ∈ I
    · rw [Set.indicator_of_mem hr]
      have hb : dyadicB yj r ≤ yj := dyadicB_le yj r hyj.le
      have hrge : yj / 4 ≤ r := hr.1
      have hineq : yj ≤ (16 / yj) * r ^ 2 := by
        field_simp [ne_of_gt hyj]
        nlinarith [hrge, hyj]
      have hprod : ENNReal.ofReal (16 / yj) * ENNReal.ofReal (r ^ 2) =
          ENNReal.ofReal ((16 / yj) * r ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity)]
      rw [hprod]
      exact ENNReal.ofReal_le_ofReal (hb.trans hineq)
    · have hnot : r < yj / 4 ∨ 2 * yj < r := by
        by_cases h1 : r < yj / 4
        · exact Or.inl h1
        · right
          have hlo : yj / 4 ≤ r := le_of_not_gt h1
          have hhi : ¬ r ≤ 2 * yj := fun hhi => hr ⟨hlo, hhi⟩
          exact lt_of_not_ge hhi
      have hb0 : dyadicB yj r = 0 := by
        rcases hnot with hlt | hgt
        · exact dyadicB_eq_zero_of_le hlt.le
        · exact dyadicB_eq_zero_of_ge hgt.le
      rw [hb0, ENNReal.ofReal_zero, Set.indicator_of_notMem hr, mul_zero]
  calc
    ∫⁻ r, ENNReal.ofReal (dyadicB yj r) ∂μ
      ≤ ∫⁻ r, ENNReal.ofReal (16 / yj) *
          I.indicator (fun r => ENNReal.ofReal (r ^ 2)) r ∂μ := lintegral_mono hle
    _ = ENNReal.ofReal (16 / yj) *
          ∫⁻ r, I.indicator (fun r => ENNReal.ofReal (r ^ 2)) r ∂μ := by
        have hmeas : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 2)) :=
          ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable
        rw [lintegral_const_mul _ (hmeas.indicator measurableSet_Icc)]
    _ = ENNReal.ofReal (16 / yj) *
          ∫⁻ r in I, ENNReal.ofReal (r ^ 2) ∂μ := by
        rw [lintegral_indicator measurableSet_Icc]

private lemma dyadic_lintegral_sum_le (μ : Measure ℝ) {x : ℝ} (hx : 0 < x)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∑' j : ℕ, ∫⁻ r in Icc (dyadY x j / 4) (2 * dyadY x j), f r ∂μ ≤
      4 * ∫⁻ r in Ioc 0 (4 * x), f r ∂μ := by
  let I : ℕ → Set ℝ := fun j => Icc (dyadY x j / 4) (2 * dyadY x j)
  let S : Set ℝ := Ioc 0 (4 * x)
  have hImeas : ∀ j, MeasurableSet (I j) := fun _ => measurableSet_Icc
  have hint : ∀ j, ∫⁻ r in I j, f r ∂μ = ∫⁻ r, (I j).indicator f r ∂μ :=
    fun j => (lintegral_indicator (hImeas j) f).symm
  have hIsub : ∀ j, I j ⊆ S := by
    intro j r hr
    have hyj : 0 < dyadY x j := dyadY_pos hx j
    constructor
    · linarith [hr.1, hyj]
    · have hle : dyadY x j ≤ 2 * x := dyadY_le_zero x hx j
      linarith [hr.2, hle]
  have hsum_swap :
      ∑' j : ℕ, ∫⁻ r in I j, f r ∂μ =
        ∫⁻ r, ∑' j : ℕ, (I j).indicator f r ∂μ := by
    simp_rw [hint]
    exact (lintegral_tsum fun j =>
      (hf.indicator (hImeas j)).aemeasurable).symm
  have hpoint : ∀ r : ℝ, ∑' j : ℕ, (I j).indicator f r ≤
      4 * S.indicator f r := by
    intro r
    by_cases hrS : r ∈ S
    · let Tset : Set ℕ := {j | r ∈ I j}
      have hTfin : Tset.Finite := by
        have htow := (tendsto_dyadY_zero x).eventually
          (Iio_mem_nhds (half_pos hrS.1))
        rw [eventually_atTop] at htow
        obtain ⟨N, hN⟩ := htow
        apply (finite_lt_nat N).subset
        intro j hj
        by_contra hnot
        have hNj : N ≤ j := le_of_not_gt hnot
        have hdy : dyadY x j < r / 2 := hN j hNj
        have hrle : r ≤ 2 * dyadY x j := hj.2
        linarith
      have hcard : Tset.ncard ≤ 4 := by
        have key : ∀ a b : ℕ, a ∈ Tset → b ∈ Tset → a < b → a % 4 = b % 4 → False := by
          intro a b ha hb hab hmod
          have hmodEq : a ≡ b [MOD 4] := hmod
          have hdvd : 4 ∣ b - a := (Nat.modEq_iff_dvd' hab.le).mp hmodEq
          have hle4 : a + 4 ≤ b := by
            have hpos : 0 < b - a := Nat.sub_pos_of_lt hab
            have hle : 4 ≤ b - a := Nat.le_of_dvd hpos hdvd
            omega
          have hyble : dyadY x b ≤ dyadY x (a + 4) := by
            unfold dyadY
            have hpow : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 4) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hle4
            nlinarith [hx]
          have hyj4 : dyadY x (a + 4) = dyadY x a / 16 := dyadY_add_four x a
          have hyapos : 0 < dyadY x a := dyadY_pos hx a
          have hrge : dyadY x a / 4 ≤ r := ha.1
          have hrle : r ≤ 2 * dyadY x b := hb.2
          nlinarith
        have hinj : Set.InjOn
            (fun j : ℕ => (⟨j % 4, Nat.mod_lt j (by norm_num)⟩ : Fin 4)) Tset := by
          intro j hj k hk hmod
          have hmod' : j % 4 = k % 4 := congrArg Fin.val hmod
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact key j k hj hk hlt hmod'
          · exact key k j hk hj hgt hmod'.symm
        have := Set.ncard_le_ncard_of_injOn
          (fun j : ℕ => (⟨j % 4, Nat.mod_lt j (by norm_num)⟩ : Fin 4))
          (s := Tset) (t := (Set.univ : Set (Fin 4)))
          (by intro a _; simp) hinj (Set.finite_univ)
        simpa using this
      let F := hTfin.toFinset
      have htsum : ∑' j : ℕ, (I j).indicator f r = (Tset.ncard : ℝ≥0∞) * f r := by
        have hzero : ∀ j ∉ F, (I j).indicator f r = 0 := by
          intro j hj
          have hjn : j ∉ Tset := by
            intro hmem
            exact hj (by simpa [F] using hmem)
          have hrnot : r ∉ I j := by simpa [Tset] using hjn
          simp [Set.indicator, hrnot]
        rw [tsum_eq_sum (s := F) hzero]
        have heq : ∀ j ∈ F, (I j).indicator f r = f r := by
          intro j hj
          have hmem : j ∈ Tset := by simpa [F] using hj
          have hmemI : r ∈ I j := by simpa [Tset] using hmem
          simp [Set.indicator, hmemI]
        rw [Finset.sum_congr rfl heq]
        have hFcard : F.card = Tset.ncard := by
          simpa [F] using (Set.ncard_eq_toFinset_card Tset hTfin).symm
        rw [Finset.sum_const, hFcard]
        simp [nsmul_eq_mul]
      calc
        ∑' j : ℕ, (I j).indicator f r
          = (Tset.ncard : ℝ≥0∞) * f r := htsum
        _ ≤ (4 : ℝ≥0∞) * f r := by
          gcongr
          exact_mod_cast hcard
        _ = 4 * S.indicator f r := by rw [Set.indicator_of_mem hrS]
    · have hnotI : ∀ j, r ∉ I j := by
        intro j hj
        exact hrS (hIsub j hj)
      have hleft : ∑' j : ℕ, (I j).indicator f r = 0 := by
        rw [ENNReal.tsum_eq_zero]
        intro j
        have hrnot : r ∉ I j := hnotI j
        simp [Set.indicator, hrnot]
      rw [hleft]
      have hSnot : r ∉ S := hrS
      simp [Set.indicator_of_notMem hSnot]
  calc
    ∑' j : ℕ, ∫⁻ r in I j, f r ∂μ
      = ∫⁻ r, ∑' j : ℕ, (I j).indicator f r ∂μ := hsum_swap
    _ ≤ ∫⁻ r, 4 * S.indicator f r ∂μ := lintegral_mono hpoint
    _ = 4 * ∫⁻ r, S.indicator f r ∂μ := by
        rw [lintegral_const_mul 4 (hf.indicator measurableSet_Ioc)]
    _ = 4 * ∫⁻ r in S, f r ∂μ := by
        rw [lintegral_indicator measurableSet_Ioc]


private lemma recordOvershoot_nonneg (f : DLoc) (r : ℝ≥0) : 0 ≤ recordOvershoot f r :=
  le_max_left _ _

private lemma recordWidth_min_nonneg (f : DLoc)
    (hno : ∀ r : ℝ≥0,
      Function.leftLim (fun s => DLoc.eval s f) r ≤ DLoc.eval r f)
    {r : ℝ≥0} (hr : 0 < r) :
    0 ≤ min (recordOvershoot f r) (pathJump f r - recordOvershoot f r) :=
  le_min (recordOvershoot_nonneg f r)
    (pathJump_sub_recordOvershoot_nonneg f hno r hr)

private lemma summable_runSup_jumps (f : DLoc) (t : ℝ≥0) :
    Summable (fun r : ℝ≥0 =>
      if 0 < r ∧ r ≤ t then runSup f r - Function.leftLim (runSup f) r else 0) :=
  (monotone_range_add_tsum_nnreal_aux (runSup f) t (runSup_monotone f)
    (fun r _ => runSup_continuousWithinAt_Ici f r)).2

private lemma summable_recordWidth_min (f : DLoc)
    (hno : ∀ r : ℝ≥0,
      Function.leftLim (fun s => DLoc.eval s f) r ≤ DLoc.eval r f)
    (t : ℝ≥0) :
    Summable (fun r : ℝ≥0 =>
      if 0 < r ∧ r ≤ t then
        min (recordOvershoot f r) (pathJump f r - recordOvershoot f r)
      else 0) := by
  let g : ℝ≥0 → ℝ := fun r =>
    if 0 < r ∧ r ≤ t then
      min (recordOvershoot f r) (pathJump f r - recordOvershoot f r)
    else 0
  let j : ℝ≥0 → ℝ := fun r =>
    if 0 < r ∧ r ≤ t then runSup f r - Function.leftLim (runSup f) r else 0
  have hsumj : Summable j := by
    simpa [j] using summable_runSup_jumps f t
  change Summable g
  refine Summable.of_nonneg_of_le (f := j) ?_ ?_ hsumj
  · intro r
    by_cases hr : 0 < r ∧ r ≤ t
    · have hg : g r = min (recordOvershoot f r) (pathJump f r - recordOvershoot f r) :=
        ite_eq_left hr
      rw [hg]
      exact recordWidth_min_nonneg f hno hr.1
    · have hg : g r = 0 := ite_eq_right hr
      rw [hg]
  · intro r
    by_cases hr : 0 < r ∧ r ≤ t
    · have hg : g r = min (recordOvershoot f r) (pathJump f r - recordOvershoot f r) :=
        ite_eq_left hr
      have hj : j r = runSup f r - Function.leftLim (runSup f) r := ite_eq_left hr
      rw [hg, hj, ← recordOvershoot_eq_sub_leftLim f r hr.1]
      exact min_le_left _ _
    · have hg : g r = 0 := ite_eq_right hr
      have hj : j r = 0 := ite_eq_right hr
      rw [hg, hj]

private lemma recordWidth_nonneg_of_no_neg (f : DLoc)
    (hno : ∀ r : ℝ≥0,
      Function.leftLim (fun s => DLoc.eval s f) r ≤ DLoc.eval r f)
    (t : ℝ≥0) : 0 ≤ recordWidth f t := by
  unfold recordWidth
  have hsum : 0 ≤ ∑' r : ℝ≥0,
      if 0 < r ∧ r ≤ t then
        min (recordOvershoot f r) (pathJump f r - recordOvershoot f r)
      else 0 := by
    apply tsum_nonneg
    intro r
    by_cases hr : 0 < r ∧ r ≤ t
    · rw [ite_eq_left hr]
      exact recordWidth_min_nonneg f hno hr.1
    · rw [ite_eq_right hr]
  have hvol : 0 ≤ volume.real (runSup f '' Icc 0 t) := measureReal_nonneg
  linarith

private lemma recordWidth_mono_of_no_neg (f : DLoc)
    (hno : ∀ r : ℝ≥0,
      Function.leftLim (fun s => DLoc.eval s f) r ≤ DLoc.eval r f)
    {t u : ℝ≥0} (htu : t ≤ u) :
    recordWidth f t ≤ recordWidth f u := by
  have hS := runSup_monotone f
  have hsub : runSup f '' Icc 0 t ⊆ runSup f '' Icc 0 u :=
    Set.image_mono (Icc_subset_Icc_right htu)
  have hfin : volume (runSup f '' Icc 0 u) ≠ ∞ := by
    have hsubIcc : runSup f '' Icc 0 u ⊆ Icc (runSup f 0) (runSup f u) := by
      rintro y ⟨x, hx, rfl⟩
      exact ⟨hS bot_le, hS hx.2⟩
    exact measure_ne_top_of_subset hsubIcc (by simp [Real.volume_Icc])
  have hvol : volume.real (runSup f '' Icc 0 t) ≤ volume.real (runSup f '' Icc 0 u) :=
    measureReal_mono hsub hfin
  let ft : ℝ≥0 → ℝ := fun r =>
    if 0 < r ∧ r ≤ t then
      min (recordOvershoot f r) (pathJump f r - recordOvershoot f r)
    else 0
  let fu : ℝ≥0 → ℝ := fun r =>
    if 0 < r ∧ r ≤ u then
      min (recordOvershoot f r) (pathJump f r - recordOvershoot f r)
    else 0
  have hsumm_u : Summable fu := summable_recordWidth_min f hno u
  have hle : ∀ r, ft r ≤ fu r := by
    intro r
    by_cases hru : 0 < r ∧ r ≤ u
    · by_cases hrt : 0 < r ∧ r ≤ t
      · simp only [ft, fu]
        rw [ite_eq_left hrt, ite_eq_left hru]
      · have hrt0 : ft r = 0 := by
          simp only [ft]
          rw [ite_eq_right hrt]
        rw [hrt0]
        simp only [fu]
        rw [ite_eq_left hru]
        exact recordWidth_min_nonneg f hno hru.1
    · have hrt : ¬ (0 < r ∧ r ≤ t) := fun h => hru ⟨h.1, h.2.trans htu⟩
      simp only [ft, fu]
      rw [ite_eq_right hrt, ite_eq_right hru]
  have hnonneg_ft : ∀ r, 0 ≤ ft r := by
    intro r
    by_cases hrt : 0 < r ∧ r ≤ t
    · simp only [ft]
      rw [ite_eq_left hrt]
      exact recordWidth_min_nonneg f hno hrt.1
    · simp [ft, hrt]
  have hsumm_t : Summable ft := Summable.of_nonneg_of_le hnonneg_ft hle hsumm_u
  have hsum_le : ∑' r : ℝ≥0, ft r ≤ ∑' r : ℝ≥0, fu r :=
    hsumm_t.tsum_le_tsum hle hsumm_u
  change volume.real (runSup f '' Icc 0 t) + ∑' r : ℝ≥0,
      (if 0 < r ∧ r ≤ t then
        min (recordOvershoot f r) (pathJump f r - recordOvershoot f r) else 0) ≤
    volume.real (runSup f '' Icc 0 u) + ∑' r : ℝ≥0,
      (if 0 < r ∧ r ≤ u then
        min (recordOvershoot f r) (pathJump f r - recordOvershoot f r) else 0)
  exact add_le_add hvol hsum_le

private lemma deterministic_case (f : DLoc) (h0 : DLoc.eval 0 f = 0)
    (hno : ∀ r : ℝ≥0,
      Function.leftLim (fun s => DLoc.eval s f) r ≤ DLoc.eval r f)
    {K : ℝ≥0} {x κ : ℝ} (hx : 0 < x) (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 16)
    {s : ℝ≥0} (hsK : s ≤ K) (hS : x < runSup f s)
    (hW : recordWidth f s ≤ κ * x) :
    (∃ r : ℝ≥0, 0 < r ∧ r ≤ K ∧
       Function.leftLim (runSup f) r ≤ x ∧
       Function.leftLim (fun u => runSup f u - DLoc.eval u f) r ≤ κ * x ∧
       x < DLoc.eval r f - Function.leftLim (fun u => DLoc.eval u f) r) ∨
    (ENNReal.ofReal (x / 2) ≤ ∑' r : Ioc (0 : ℝ≥0) K,
        ENNReal.ofReal (if Function.leftLim (runSup f) r ≤ x ∧
             DLoc.eval r f - Function.leftLim (fun u => DLoc.eval u f) r ≤ 2 * x ∧
             Function.leftLim (fun u => runSup f u - DLoc.eval u f) r ≤ Real.sqrt κ *
               (DLoc.eval r f - Function.leftLim (fun u => DLoc.eval u f) r)
           then DLoc.eval r f - Function.leftLim (fun u => DLoc.eval u f) r else 0)) := by
  let S := runSup f
  let Y : ℝ≥0 → ℝ := fun u => DLoc.eval u f
  let Z : ℝ≥0 → ℝ := fun u => S u - Y u
  let w : ℝ≥0 → ℝ := fun r => recordOvershoot f r
  let z : ℝ≥0 → ℝ := fun r => pathJump f r - recordOvershoot f r
  let term : ℝ≥0 → ℝ≥0 → ℝ := fun t r =>
    if 0 < r ∧ r ≤ t then min (w r) (z r) else 0
  let jumpS : ℝ≥0 → ℝ≥0 → ℝ := fun t r =>
    if 0 < r ∧ r ≤ t then S r - Function.leftLim S r else 0
  have hSmono : Monotone S := runSup_monotone f
  have hS0 : S 0 = 0 := by
    dsimp [S]
    rw [runSup_zero, h0]
  have hZnonneg : ∀ u, 0 ≤ Z u := fun u =>
    sub_nonneg.mpr (eval_le_runSup f u)
  have hw_nonneg : ∀ r, 0 ≤ w r := fun r => recordOvershoot_nonneg f r
  have hz_nonneg : ∀ r, 0 < r → 0 ≤ z r := fun r hr =>
    pathJump_sub_recordOvershoot_nonneg f hno r hr
  have hz_eq_left : ∀ r, 0 < r → 0 < w r →
      z r = Function.leftLim (fun u => S u - Y u) r := by
    intro r hr hwpos
    dsimp [z]
    have hrec : Function.leftLim S r < Y r := (recordOvershoot_pos_iff f r hr).mp hwpos
    rw [pathJump_sub_recordOvershoot_eq_leftLim f r hrec]
    rw [leftLim_runSup_sub_eval f r hr]
  have hstep : ∀ t : ℝ≥0, S t = volume.real (S '' Icc 0 t) + ∑' r : ℝ≥0, jumpS t r := by
    intro t
    have h := (monotone_range_add_tsum_nnreal_aux S t hSmono
      (fun r _ => runSup_continuousWithinAt_Ici f r)).1
    rw [hS0, sub_zero] at h
    simpa [jumpS] using h
  have hsumm_jump : ∀ t : ℝ≥0, Summable (jumpS t) := by
    intro t
    simpa [jumpS] using summable_runSup_jumps f t
  have hmin_nonneg : ∀ t r, 0 ≤ term t r := by
    intro t r
    by_cases hcond : 0 < r ∧ r ≤ t
    · simp only [term]
      rw [ite_eq_left hcond]
      exact recordWidth_min_nonneg f hno hcond.1
    · simp [term, hcond]
  have hsumm_term : ∀ t : ℝ≥0, Summable (term t) := by
    intro t
    simpa [term, w, z] using summable_recordWidth_min f hno t
  let A : Set ℝ≥0 := {t | x < S t}
  have hAne : A.Nonempty := ⟨s, hS⟩
  have hAbdd : BddBelow A := ⟨0, fun _ _ => bot_le⟩
  let σ : ℝ≥0 := sInf A
  have hσleS : σ ≤ s := csInf_le hAbdd hS
  have hσleK : σ ≤ K := hσleS.trans hsK
  have hbelowσ : ∀ t : ℝ≥0, t < σ → S t ≤ x := by
    intro t ht
    by_contra hnot
    have hxSt : x < S t := lt_of_not_ge hnot
    have hσt : σ ≤ t := csInf_le hAbdd hxSt
    exact (not_lt_of_ge hσt) ht
  have hSσ_ge : x ≤ S σ := by
    by_contra hnot
    have hSσlt : S σ < x := lt_of_not_ge hnot
    have hcont : ContinuousWithinAt S (Ici σ) σ := runSup_continuousWithinAt_Ici f σ
    have hev : ∀ᶠ t in 𝓝[Ici σ] σ, S t < x :=
      hcont.eventually (Iio_mem_nhds hSσlt)
    obtain ⟨u, _hu_anti, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hAne hAbdd
    have hWithin : Tendsto u atTop (𝓝[Ici σ] σ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hu_tend, Eventually.of_forall ?_⟩
      intro n
      exact csInf_le hAbdd (hu_mem n)
    have hevSeq : ∀ᶠ n in atTop, S (u n) < x := hWithin.eventually hev
    rw [eventually_atTop] at hevSeq
    obtain ⟨N, hN⟩ := hevSeq
    have hSn : x < S (u N) := hu_mem N
    have hlt : S (u N) < x := hN N le_rfl
    linarith
  have hσpos : 0 < σ := by
    have hne : σ ≠ 0 := by
      intro hzero
      have hSσ0 : S σ = 0 := by rw [hzero]; exact hS0
      linarith
    exact bot_lt_iff_ne_bot.mpr hne
  have hSleft_le_of_le : ∀ {r : ℝ≥0}, 0 < r → r ≤ σ →
      Function.leftLim S r ≤ x := by
    intro r hr0 hrσ
    have hne : NeBot (𝓝[<] r) := nhdsLT_neBot_of_pos_nnreal hr0
    apply le_of_tendsto (hSmono.tendsto_leftLim r)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbelowσ t (lt_of_lt_of_le ht hrσ)
  have hWσ : recordWidth f σ ≤ κ * x :=
    (recordWidth_mono_of_no_neg f hno hσleS).trans hW
  have hsumm_minσ : Summable (term σ) := hsumm_term σ
  have hW_eq : recordWidth f σ = volume.real (S '' Icc 0 σ) + ∑' r : ℝ≥0, term σ r := rfl
  have hmin_sum_nonneg : 0 ≤ ∑' r : ℝ≥0, term σ r :=
    tsum_nonneg (hmin_nonneg σ)
  have hrange_le : volume.real (S '' Icc 0 σ) ≤ κ * x := by
    linarith [hW_eq, hmin_sum_nonneg]
  have hsumS_ge : x - κ * x ≤ ∑' r : ℝ≥0, jumpS σ r := by
    have hs := hstep σ
    linarith [hSσ_ge, hrange_le]
  have hsumS_eq_sw : ∑' r : ℝ≥0, jumpS σ r =
      ∑' r : ℝ≥0, (if 0 < r ∧ r ≤ σ then w r else 0) := by
    apply tsum_congr
    intro r
    by_cases hcond : 0 < r ∧ r ≤ σ
    · have hL : jumpS σ r = S r - Function.leftLim S r := ite_eq_left hcond
      have hR : (if 0 < r ∧ r ≤ σ then w r else 0) = w r := ite_eq_left hcond
      rw [hL, hR]
      change S r - Function.leftLim S r = recordOvershoot f r
      exact (recordOvershoot_eq_sub_leftLim f r hcond.1).symm
    · have hL : jumpS σ r = 0 := ite_eq_right hcond
      have hR : (if 0 < r ∧ r ≤ σ then w r else 0) = 0 := ite_eq_right hcond
      rw [hL, hR]
  let Sw : ℝ≥0 → ℝ := fun r => if 0 < r ∧ r ≤ σ then w r else 0
  let Sgood : ℝ≥0 → ℝ := fun r =>
    if 0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r then w r else 0
  let Sbad : ℝ≥0 → ℝ := fun r =>
    if 0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r then w r else 0
  have hSw_eq_sum : ∀ r, Sw r = Sgood r + Sbad r := by
    intro r
    by_cases hcond : 0 < r ∧ r ≤ σ
    · by_cases hle : z r ≤ Real.sqrt κ * w r
      · have hnotlt : ¬ Real.sqrt κ * w r < z r := not_lt.mpr hle
        have hA : Sw r = w r := ite_eq_left hcond
        have hB : Sgood r = w r :=
          ite_eq_left (show 0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r from ⟨hcond.1, hcond.2, hle⟩)
        have hC : Sbad r = 0 :=
          ite_eq_right (show ¬ (0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r) from
            fun h => hnotlt h.2.2)
        rw [hA, hB, hC, add_zero]
      · have hlt : Real.sqrt κ * w r < z r := lt_of_not_ge hle
        have hA : Sw r = w r := ite_eq_left hcond
        have hB : Sgood r = 0 :=
          ite_eq_right (show ¬ (0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r) from
            fun h => hle h.2.2)
        have hC : Sbad r = w r :=
          ite_eq_left (show 0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r from ⟨hcond.1, hcond.2, hlt⟩)
        rw [hA, hB, hC, zero_add]
    · have hA : Sw r = 0 := ite_eq_right hcond
      have h1 : ¬ (0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      have h2 : ¬ (0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      have hB : Sgood r = 0 := ite_eq_right h1
      have hC : Sbad r = 0 := ite_eq_right h2
      rw [hA, hB, hC, add_zero]
  have hSgood_nonneg : ∀ r, 0 ≤ Sgood r := by
    intro r
    by_cases hcond : 0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r
    · have h : Sgood r = w r := ite_eq_left hcond
      rw [h]
      exact hw_nonneg r
    · have h : Sgood r = 0 := ite_eq_right hcond
      rw [h]
  have hSbad_nonneg : ∀ r, 0 ≤ Sbad r := by
    intro r
    by_cases hcond : 0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r
    · have h : Sbad r = w r := ite_eq_left hcond
      rw [h]
      exact hw_nonneg r
    · have h : Sbad r = 0 := ite_eq_right hcond
      rw [h]
  have hSgood_le : ∀ r, Sgood r ≤ Sw r := by
    intro r
    by_cases hcond : 0 < r ∧ r ≤ σ
    · by_cases hle : z r ≤ Real.sqrt κ * w r
      · have hA : Sw r = w r := ite_eq_left hcond
        have hB : Sgood r = w r :=
          ite_eq_left (show 0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r from ⟨hcond.1, hcond.2, hle⟩)
        rw [hA, hB]
      · have hA : Sw r = w r := ite_eq_left hcond
        have hB : Sgood r = 0 :=
          ite_eq_right (show ¬ (0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r) from
            fun h => hle h.2.2)
        rw [hA, hB]
        exact hw_nonneg r
    · have hA : Sw r = 0 := ite_eq_right hcond
      have h1 : ¬ (0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      have hB : Sgood r = 0 := ite_eq_right h1
      rw [hA, hB]
  have hSbad_le : ∀ r, Sbad r ≤ Sw r := by
    intro r
    by_cases hcond : 0 < r ∧ r ≤ σ
    · by_cases hlt : Real.sqrt κ * w r < z r
      · have hA : Sw r = w r := ite_eq_left hcond
        have hB : Sbad r = w r :=
          ite_eq_left (show 0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r from ⟨hcond.1, hcond.2, hlt⟩)
        rw [hA, hB]
      · have hA : Sw r = w r := ite_eq_left hcond
        have hB : Sbad r = 0 :=
          ite_eq_right (show ¬ (0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r) from
            fun h => hlt h.2.2)
        rw [hA, hB]
        exact hw_nonneg r
    · have hA : Sw r = 0 := ite_eq_right hcond
      have h1 : ¬ (0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      have hB : Sbad r = 0 := ite_eq_right h1
      rw [hA, hB]
  have hsumm_Sw : Summable Sw := by
    have h := hsumm_jump σ
    have heq : jumpS σ = Sw := by
      funext r
      by_cases hcond : 0 < r ∧ r ≤ σ
      · simp only [jumpS, Sw]
        rw [ite_eq_left hcond, ite_eq_left hcond]
        exact (recordOvershoot_eq_sub_leftLim f r hcond.1).symm
      · simp only [jumpS, Sw]
        rw [ite_eq_right hcond, ite_eq_right hcond]
    rwa [heq] at h
  have hSgood_sum : Summable Sgood :=
    Summable.of_nonneg_of_le hSgood_nonneg hSgood_le hsumm_Sw
  have hSbad_sum : Summable Sbad :=
    Summable.of_nonneg_of_le hSbad_nonneg hSbad_le hsumm_Sw
  have hsum_Sw_eq : (∑' r : ℝ≥0, Sgood r) + (∑' r : ℝ≥0, Sbad r) =
      ∑' r : ℝ≥0, jumpS σ r := by
    calc
      (∑' r : ℝ≥0, Sgood r) + (∑' r : ℝ≥0, Sbad r)
          = ∑' r : ℝ≥0, (Sgood r + Sbad r) := (hSgood_sum.tsum_add hSbad_sum).symm
      _ = ∑' r : ℝ≥0, Sw r := tsum_congr (fun r => (hSw_eq_sum r).symm)
      _ = ∑' r : ℝ≥0, jumpS σ r := by simpa [Sw] using hsumS_eq_sw.symm
  have hsum_term_le : ∑' r : ℝ≥0, term σ r ≤ κ * x := by
    have hvol_nn : 0 ≤ volume.real (S '' Icc 0 σ) := measureReal_nonneg
    linarith [hW_eq, hWσ]
  have hsqrt_le_one : Real.sqrt κ ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hκ])
  have hz_le_kx_of_good : ∀ r : ℝ≥0, 0 < r → r ≤ σ →
      z r ≤ Real.sqrt κ * w r → z r ≤ κ * x := by
    intro r hr0 hrσ hzle
    have hz_le_w : z r ≤ w r :=
      hzle.trans (by nlinarith [hw_nonneg r, hsqrt_le_one, Real.sqrt_nonneg κ])
    have hterm_val : term σ r = z r := by
      have hc : 0 < r ∧ r ≤ σ := ⟨hr0, hrσ⟩
      have h1 : term σ r = min (w r) (z r) := ite_eq_left hc
      rw [h1, min_eq_right hz_le_w]
    have hterm_le_sum : term σ r ≤ ∑' s : ℝ≥0, term σ s := by
      have := hsumm_minσ.sum_le_tsum ({r} : Finset ℝ≥0)
        (fun s _ => hmin_nonneg σ s)
      simpa using this
    linarith [hterm_val ▸ hterm_le_sum, hsum_term_le]
  have hbad_term_le : ∀ r : ℝ≥0, Real.sqrt κ * Sbad r ≤ term σ r := by
    intro r
    by_cases hcond : 0 < r ∧ r ≤ σ
    · by_cases hbad : Real.sqrt κ * w r < z r
      · have hSbad_val : Sbad r = w r :=
          ite_eq_left (show 0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r from
            ⟨hcond.1, hcond.2, hbad⟩)
        have hterm_val : term σ r = min (w r) (z r) := ite_eq_left hcond
        rw [hSbad_val, hterm_val]
        apply le_min
        · nlinarith [hw_nonneg r, hsqrt_le_one, Real.sqrt_nonneg κ]
        · exact hbad.le
      · have hnot : ¬ (0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r) :=
          fun h => hbad h.2.2
        have hSbad_val : Sbad r = 0 := ite_eq_right hnot
        rw [hSbad_val, mul_zero]
        exact hmin_nonneg σ r
    · have hnot : ¬ (0 < r ∧ r ≤ σ ∧ Real.sqrt κ * w r < z r) :=
        fun h => hcond ⟨h.1, h.2.1⟩
      have hSbad_val : Sbad r = 0 := ite_eq_right hnot
      rw [hSbad_val, mul_zero]
      exact hmin_nonneg σ r
  have hbad_bound : Real.sqrt κ * (∑' r : ℝ≥0, Sbad r) ≤ κ * x := by
    calc
      Real.sqrt κ * (∑' r : ℝ≥0, Sbad r)
          = ∑' r : ℝ≥0, Real.sqrt κ * Sbad r :=
            (hSbad_sum.tsum_mul_left (Real.sqrt κ)).symm
      _ ≤ ∑' r : ℝ≥0, term σ r :=
            (hSbad_sum.mul_left (Real.sqrt κ)).tsum_le_tsum hbad_term_le hsumm_minσ
      _ ≤ κ * x := hsum_term_le
  have hsqrtpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hsqsqrt : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ0.le
  have hbad_ge : ∑' r : ℝ≥0, Sbad r ≤ Real.sqrt κ * x := by
    have h1 : ∑' r : ℝ≥0, Sbad r ≤ (κ * x) / Real.sqrt κ :=
      (le_div_iff₀ hsqrtpos).mpr (by rw [mul_comm]; exact hbad_bound)
    have h2 : (κ * x) / Real.sqrt κ = Real.sqrt κ * x := by
      field_simp [ne_of_gt hsqrtpos]
      nlinarith [hsqsqrt]
    rwa [h2] at h1
  have hsqrt_le_quarter : Real.sqrt κ ≤ 1 / 4 := by
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ0.le
    nlinarith [Real.sqrt_nonneg κ, hsq, hκ]
  have hgood_ge : x / 2 ≤ ∑' r : ℝ≥0, Sgood r := by
    nlinarith [hsumS_ge, hsum_Sw_eq, hbad_ge, hκ, hsqrt_le_quarter, hx]
  by_cases hA : ∃ r : ℝ≥0, 0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r ∧ x < w r
  · left
    obtain ⟨r, hr0, hrσ, hzle, hwx⟩ := hA
    have hK : r ≤ K := hrσ.trans hσleK
    have hSleft : Function.leftLim (runSup f) r ≤ x := hSleft_le_of_le hr0 hrσ
    have hwpos : 0 < w r := lt_trans hx hwx
    have hzleft : Function.leftLim (fun u => S u - Y u) r = z r :=
      (hz_eq_left r hr0 hwpos).symm
    have hz_kx : z r ≤ κ * x := hz_le_kx_of_good r hr0 hrσ hzle
    have hZleft : Function.leftLim (fun u => runSup f u - DLoc.eval u f) r ≤ κ * x := by
      change Function.leftLim (fun u => S u - Y u) r ≤ κ * x
      rw [hzleft]
      exact hz_kx
    have hΔY : x < DLoc.eval r f - Function.leftLim (fun u => DLoc.eval u f) r := by
      have h1 : Y r - Function.leftLim Y r = z r + w r := by
        dsimp [z, w, pathJump]
        ring
      linarith [hwx, hz_nonneg r hr0]
    exact ⟨r, hr0, hK, hSleft, hZleft, hΔY⟩
  · right
    let Ftarget : ℝ≥0 → ℝ := fun r =>
      if Function.leftLim S r ≤ x ∧
         Y r - Function.leftLim Y r ≤ 2 * x ∧
         Function.leftLim (fun u => S u - Y u) r ≤
           Real.sqrt κ * (Y r - Function.leftLim Y r)
      then Y r - Function.leftLim Y r else 0
    have hFnonneg : ∀ r : ℝ≥0, 0 ≤ Ftarget r := by
      intro r
      by_cases hc : Function.leftLim S r ≤ x ∧
         Y r - Function.leftLim Y r ≤ 2 * x ∧
         Function.leftLim (fun u => S u - Y u) r ≤
           Real.sqrt κ * (Y r - Function.leftLim Y r)
      · have hv : Ftarget r = Y r - Function.leftLim Y r := ite_eq_left hc
        rw [hv]
        exact sub_nonneg.mpr (hno r)
      · have hv : Ftarget r = 0 := ite_eq_right hc
        rw [hv]
    have hpoint : ∀ r : ℝ≥0, ENNReal.ofReal (Sgood r) ≤
        (Ioc (0 : ℝ≥0) K).indicator (fun r => ENNReal.ofReal (Ftarget r)) r := by
      intro r
      by_cases hgood : 0 < r ∧ r ≤ σ ∧ z r ≤ Real.sqrt κ * w r
      · have hrin : r ∈ Ioc (0 : ℝ≥0) K := ⟨hgood.1, hgood.2.1.trans hσleK⟩
        rw [Set.indicator_of_mem hrin]
        have hSgood_val : Sgood r = w r := ite_eq_left hgood
        have hw_le_F : w r ≤ Ftarget r := by
          by_cases hwpos : 0 < w r
          · have hSleft := hSleft_le_of_le hgood.1 hgood.2.1
            have hz_kx := hz_le_kx_of_good r hgood.1 hgood.2.1 hgood.2.2
            have hw_le_x : w r ≤ x :=
              le_of_not_gt (fun hxw => hA ⟨r, hgood.1, hgood.2.1, hgood.2.2, hxw⟩)
            have hzleft : Function.leftLim (fun u => S u - Y u) r = z r :=
              (hz_eq_left r hgood.1 hwpos).symm
            have hΔY_eq : Y r - Function.leftLim Y r = z r + w r := by
              dsimp [z, w, pathJump]
              ring
            have hzleΔ : Function.leftLim (fun u => S u - Y u) r ≤
                Real.sqrt κ * (Y r - Function.leftLim Y r) := by
              rw [hzleft, hΔY_eq]
              have hw0 := hw_nonneg r
              nlinarith [hgood.2.2, hsqrt_le_one, Real.sqrt_nonneg κ, hw0]
            have hΔle : Y r - Function.leftLim Y r ≤ 2 * x := by
              rw [hΔY_eq]
              have hκx : κ * x ≤ x := by nlinarith [hκ, hx, hκ0]
              linarith
            have hFcond : Function.leftLim S r ≤ x ∧
               Y r - Function.leftLim Y r ≤ 2 * x ∧
               Function.leftLim (fun u => S u - Y u) r ≤
                 Real.sqrt κ * (Y r - Function.leftLim Y r) := ⟨hSleft, hΔle, hzleΔ⟩
            have hFval : Ftarget r = Y r - Function.leftLim Y r := ite_eq_left hFcond
            rw [hFval, hΔY_eq]
            have hz0 : 0 ≤ z r := hz_nonneg r hgood.1
            linarith
          · have hw0 : w r = 0 := le_antisymm (le_of_not_gt hwpos) (hw_nonneg r)
            rw [hw0]
            exact hFnonneg r
        rw [hSgood_val]
        exact ENNReal.ofReal_le_ofReal hw_le_F
      · have hS0 : Sgood r = 0 := ite_eq_right hgood
        rw [hS0, ENNReal.ofReal_zero]
        exact zero_le
    have hsum_ofReal :
        ENNReal.ofReal (∑' r : ℝ≥0, Sgood r) =
          ∑' r : ℝ≥0, ENNReal.ofReal (Sgood r) :=
      ENNReal.ofReal_tsum_of_nonneg hSgood_nonneg hSgood_sum
    have hmain :
        ENNReal.ofReal (x / 2) ≤
          ∑' r : Ioc (0 : ℝ≥0) K, ENNReal.ofReal (Ftarget r) := by
      calc
        ENNReal.ofReal (x / 2)
            ≤ ENNReal.ofReal (∑' r : ℝ≥0, Sgood r) := ENNReal.ofReal_le_ofReal hgood_ge
        _ = ∑' r : ℝ≥0, ENNReal.ofReal (Sgood r) := hsum_ofReal
        _ ≤ ∑' r : ℝ≥0,
              (Ioc (0 : ℝ≥0) K).indicator (fun r => ENNReal.ofReal (Ftarget r)) r :=
            ENNReal.tsum_le_tsum hpoint
        _ = ∑' r : Ioc (0 : ℝ≥0) K, ENNReal.ofReal (Ftarget r) := by
            simpa [Set.indicator] using
              (tsum_subtype (Ioc (0 : ℝ≥0) K)
                (fun r => ENNReal.ofReal (Ftarget r))).symm
    simpa [Ftarget, S, Y] using hmain


private lemma tendsto_rampUp_atTop (lo hi : ℝ) (hlo : lo < hi) :
    Tendsto (rampUp lo hi) atTop (𝓝 1) := by
  have hev : ∀ᶠ y in atTop, hi ≤ y := eventually_ge_atTop hi
  have heq : (fun _ : ℝ => (1 : ℝ)) =ᶠ[atTop] rampUp lo hi := by
    filter_upwards [hev] with y hy
    exact (rampUp_eq_one_of_le hlo hy).symm
  exact (tendsto_congr' heq).mp tendsto_const_nhds

private lemma ennreal_ofReal_mul_max {C q : ℝ} (hq : 0 ≤ q) :
    ENNReal.ofReal (C * q) = ENNReal.ofReal (max C 0 * q) := by
  by_cases hC : 0 ≤ C
  · rw [max_eq_left hC]
  · have hneg : C < 0 := lt_of_not_ge hC
    have h1 : C * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hq
    have h2 : max C 0 * q = 0 := by simp [max_eq_right hneg.le]
    rw [ENNReal.ofReal_of_nonpos h1, h2, ENNReal.ofReal_zero]

private lemma integrableOn_sq_Ioc (hT : T.Admissible) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y : ℝ => y ^ 2) (Ioc 0 (4 * x)) T.π := by
  let M0 : ℝ := 4 * x
  have hM0pos : 0 < M0 := by positivity
  let C : ℝ := max 1 M0
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCM : M0 ≤ C := le_max_right _ _
  have hBig : Integrable (fun y : ℝ => C * min y (y ^ 2)) (T.π.restrict (Ioc 0 M0)) :=
    (hT.integrable_min.const_mul C).integrableOn
  have hmeas : AEStronglyMeasurable (fun y : ℝ => y ^ 2) (T.π.restrict (Ioc 0 M0)) :=
    (continuous_pow 2).aestronglyMeasurable
  have hbound : (fun y : ℝ => ‖y ^ 2‖) ≤ᵐ[T.π.restrict (Ioc 0 M0)]
      (fun y : ℝ => C * min y (y ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]
    rcases le_or_gt y 1 with hle1 | hgt1
    · have hy0 : 0 ≤ y := hy.1.le
      have hsq_le : y ^ 2 ≤ y := by nlinarith [hy0, hle1]
      have hmin : min y (y ^ 2) = y ^ 2 := min_eq_right hsq_le
      rw [hmin]
      nlinarith [sq_nonneg y]
    · have hmin : min y (y ^ 2) = y := by
        apply min_eq_left
        have hy1 : 1 ≤ y := hgt1.le
        nlinarith [hy1, hy.1]
      rw [hmin]
      have hsq : y ^ 2 = y * y := sq y
      have hy_le_M : y ≤ M0 := hy.2
      have hy0 : 0 ≤ y := hy.1.le
      nlinarith [hy0, hy_le_M, hCM]
  exact hBig.mono' hmeas hbound

private lemma lintegral_sq_Ioc_eq (hT : T.Admissible) {x : ℝ} (hx : 0 < x) :
    ∫⁻ y in Ioc 0 (4 * x), ENNReal.ofReal (y ^ 2) ∂T.π =
      ENNReal.ofReal (∫ y in Ioc 0 (4 * x), y ^ 2 ∂T.π) := by
  have hint : Integrable (fun y : ℝ => y ^ 2) (T.π.restrict (Ioc 0 (4 * x))) :=
    integrableOn_sq_Ioc hT hx
  exact (ofReal_integral_eq_lintegral_ofReal (μ := T.π.restrict (Ioc 0 (4 * x)))
    hint (Eventually.of_forall fun y => sq_nonneg y)).symm

/-- With probability at least `1 - C √κ`, the width of the records of `X` exceeds `κ x` as soon as
its running supremum exceeds `x`. The hypothesis `hocc` is the occupation bound. -/
theorem exists_measure_recordWidth_le (hT : T.Admissible) (hX : IsLevyProcess T X P) {C₀ x₁ : ℝ}
    (hx₁ : 0 < x₁)
    (hocc : ∀ x : ℝ, 0 < x → x ≤ x₁ → ∀ (K : ℝ≥0) (c d : ℝ), 0 ≤ c → c < d →
      ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
          runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Icc c d} ∂P ≤
        ENNReal.ofReal (C₀ * (d - c) / (x * T.psi x⁻¹))) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ ∀ (K : ℝ≥0) (x κ : ℝ), 0 < x → x ≤ x₀ → 0 < κ → κ ≤ 1 / 16 →
      P {ω | ∃ s ≤ K, x < runSup (X ω) s ∧ recordWidth (X ω) s ≤ κ * x} ≤
        ENNReal.ofReal (C * Real.sqrt κ) := by
  classical
  obtain ⟨xb, Cb, hxbpos, hCbpos, hbounds⟩ := exists_scaled_bounds hT
  obtain ⟨Lpsi, hLpsi1, hpsi_scale⟩ := exists_psi_two_mul_le hT
  have hLpsipos : 0 < Lpsi := lt_of_lt_of_le zero_lt_one hLpsi1
  let C0 : ℝ := max C₀ 0
  have hC0nonneg : 0 ≤ C0 := le_max_right _ _
  let x₀ : ℝ := min (min x₁ xb) (1 / Lpsi)
  have hx₀pos : 0 < x₀ := lt_min (lt_min hx₁ hxbpos) (by positivity)
  let CA : ℝ := 2 * C0 * Cb
  let CB : ℝ := 1024 * C0 * Cb
  let C : ℝ := max 1 (CA + CB)
  have hCA_nonneg : 0 ≤ CA := by positivity
  have hCB_nonneg : 0 ≤ CB := by positivity
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, x₀, hCpos, hx₀pos, ?_⟩
  intro K x κ hx hxle hκ0 hκ
  have hx_x1 : x ≤ x₁ := hxle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx_xb : x ≤ xb := hxle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx_L : x ≤ 1 / Lpsi := hxle.trans (min_le_right _ _)
  have hψpos : 0 < T.psi x⁻¹ := by
    have hLle : Lpsi ≤ x⁻¹ := by
      have hxL : x * Lpsi ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hx_L hLpsipos.le
        field_simp at this ⊢
        exact this
      rw [inv_eq_one_div]
      exact (le_div_iff₀ hx).mpr (by nlinarith [hxL])
    exact (hpsi_scale x⁻¹ hLle).1
  have hsqrtpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  have hsqrt_nonneg : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
  have hκ_le_sqrt : κ ≤ Real.sqrt κ := by
    apply (Real.le_sqrt hκ0.le hκ0.le).mpr
    calc
      κ ^ 2 = κ * κ := sq κ
      _ ≤ κ * 1 := mul_le_mul_of_nonneg_left (by linarith : κ ≤ 1) hκ0.le
      _ = κ := mul_one κ
  have hκ_le_one : κ ≤ 1 := by linarith
  have hC0eq : ∀ q : ℝ, 0 ≤ q → ENNReal.ofReal (C₀ * q) = ENNReal.ofReal (C0 * q) := by
    intro q hq
    simpa [C0] using ennreal_ofReal_mul_max (C := C₀) (q := q) hq
  let Good : Set Ω := {ω | DLoc.eval 0 (X ω) = 0 ∧ ∀ r : ℝ≥0,
    Function.leftLim (fun s => DLoc.eval s (X ω)) r ≤ DLoc.eval r (X ω)}
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good := by
    filter_upwards [hX.start, ae_leftLim_le hT hX] with ω h0 hno
    exact ⟨h0, hno⟩
  have hGood_compl : P Goodᶜ = 0 := by
    have := ae_iff.mp hGood_ae
    simpa [Good, Set.compl_ofPred] using this
  let EA : Set Ω := {ω | ∃ r : ℝ≥0, 0 < r ∧ r ≤ K ∧
    Function.leftLim (runSup (X ω)) r ≤ x ∧
    Function.leftLim (fun u => runSup (X ω) u - DLoc.eval u (X ω)) r ≤ κ * x ∧
    x < DLoc.eval r (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r}
  let EB : Set Ω := {ω | ENNReal.ofReal (x / 2) ≤
    ∑' r : Ioc (0 : ℝ≥0) K, ENNReal.ofReal
      (if Function.leftLim (runSup (X ω)) r ≤ x ∧
           DLoc.eval r (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r ≤ 2 * x ∧
           Function.leftLim (fun u => runSup (X ω) u - DLoc.eval u (X ω)) r ≤
             Real.sqrt κ * (DLoc.eval r (X ω) -
               Function.leftLim (fun u => DLoc.eval u (X ω)) r)
       then DLoc.eval r (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r else 0)}
  let E : Set Ω := {ω | ∃ s : ℝ≥0, s ≤ K ∧ x < runSup (X ω) s ∧
    recordWidth (X ω) s ≤ κ * x}
  have hEsub : E ⊆ Goodᶜ ∪ (EA ∪ EB) := by
    intro ω hω
    by_cases hG : ω ∈ Good
    · rcases hω with ⟨s, hsK, hS, hW⟩
      rcases hG with ⟨h0, hno⟩
      rcases deterministic_case (X ω) h0 hno hx hκ0 hκ hsK hS hW with hA | hB
      · exact Or.inr (Or.inl hA)
      · exact Or.inr (Or.inr hB)
    · exact Or.inl hG
  -- Case A
  let aA : ℝ → ℝ := fun z => rampDown (κ * x) (2 * κ * x) z
  let bA : ℝ → ℝ := fun y => rampUp (x / 2) x y
  have haAcont : Continuous aA := continuous_rampDown _ _
  have hbAcont : Continuous bA := continuous_rampUp _ _
  have hloA : κ * x < 2 * κ * x := by nlinarith [hκ0, hx]
  let HA : ℝ≥0 → Ω → ℝ := fun s ω =>
    if runSup (X ω) s ≤ x then
      aA (runSup (X ω) s - DLoc.eval s (X ω)) else 0
  have hHA0 : ∀ s ω, 0 ≤ HA s ω := by
    intro s ω
    by_cases hc : runSup (X ω) s ≤ x
    · have h : HA s ω = aA (runSup (X ω) s - DLoc.eval s (X ω)) := ite_eq_left hc
      rw [h]
      exact rampDown_nonneg _ _ _
    · have h : HA s ω = 0 := ite_eq_right hc
      rw [h]
  have hHAM : ∀ s ω, HA s ω ≤ 1 := by
    intro s ω
    by_cases hc : runSup (X ω) s ≤ x
    · have h : HA s ω = aA (runSup (X ω) s - DLoc.eval s (X ω)) := ite_eq_left hc
      rw [h]
      exact rampDown_le_one _ _ _
    · have h : HA s ω = 0 := ite_eq_right hc
      rw [h]
      norm_num
  have hHmeas : Measurable (Function.uncurry HA) := by
    have hSjoint : Measurable (fun p : ℝ≥0 × Ω => runSup (X p.2) p.1) :=
      measurable_runSup_joint X hX.measurable
    have hYjoint : Measurable (fun p : ℝ≥0 × Ω => DLoc.eval p.1 (X p.2)) := by
      have hpair : Measurable (fun p : ℝ≥0 × Ω => (X p.2, p.1)) :=
        (hX.measurable.comp measurable_snd).prodMk measurable_fst
      have := DLoc.measurable_eval₂.comp hpair
      simpa [Function.comp_def, DLoc.eval] using this
    have hZjoint := hSjoint.sub hYjoint
    have hite : Measurable (fun p : ℝ≥0 × Ω =>
        if runSup (X p.2) p.1 ≤ x then
          aA (runSup (X p.2) p.1 - DLoc.eval p.1 (X p.2)) else 0) :=
      Measurable.ite (hSjoint measurableSet_Iic)
        (haAcont.measurable.comp hZjoint) measurable_const
    change Measurable (fun p : ℝ≥0 × Ω => HA p.1 p.2)
    exact hite
  have hHadapted : ∀ s, Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s)] (HA s) := by
    intro s
    have hpath : Measurable[DLoc.rawFiltration s]
        (fun f : DLoc => if runSup f s ≤ x then aA (runSup f s - DLoc.eval s f) else 0) :=
      measurable_H_path s x aA haAcont
    have hXraw : Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s),
        DLoc.rawFiltration s] X :=
      measurable_iff_comap_le.mpr le_rfl
    have hcomp := hpath.comp hXraw
    simpa [HA, Function.comp_def] using hcomp
  have hHleft : ∀ ω, ∀ t : ℝ≥0, 0 < t →
      ∃ l, Tendsto (fun s => HA s ω) (𝓝[<] t) (𝓝 l) := by
    intro ω t ht
    exact ⟨_, tendsto_indicator_runSup_left (X ω) x aA haAcont t ht⟩
  obtain ⟨JA, hJAmeas, hJA_dom, hJA_int⟩ :=
    exists_measurable_ge_tsum_jump hT hX (b := bA) hbAcont
      (fun y => rampUp_nonneg _ _ y) (a := x / 2) (half_pos hx)
      (fun y hy => rampUp_eq_zero_of_le (by linarith) hy) (L := 1)
      (tendsto_rampUp_atTop (x / 2) x (by linarith))
      (H := HA) (M := 1) hHA0 hHAM hHmeas hHadapted hHleft K
  have hEA_bound : P EA ≤ ENNReal.ofReal (CA * Real.sqrt κ) := by
    let NDomA : Set Ω := {ω | ¬ (∑' r : Ioc (0 : ℝ≥0) K,
      ENNReal.ofReal (Function.leftLim (fun s => HA s ω) r *
        bA (DLoc.eval r (X ω) -
          Function.leftLim (fun s => DLoc.eval s (X ω)) r)) ≤ JA ω)}
    have hNDomA : P NDomA = 0 := by
      have := ae_iff.mp hJA_dom
      simpa [NDomA] using this
    let NA : Set Ω := Goodᶜ ∪ NDomA
    have hNA : P NA = 0 := measure_union_null hGood_compl hNDomA
    have hsub : EA ⊆ {ω | (1 : ℝ≥0∞) ≤ JA ω} ∪ NA := by
      intro ω hω
      by_cases hG : ω ∈ Good
      · by_cases hdom : ∑' r : Ioc (0 : ℝ≥0) K,
          ENNReal.ofReal (Function.leftLim (fun s => HA s ω) r *
            bA (DLoc.eval r (X ω) -
              Function.leftLim (fun s => DLoc.eval s (X ω)) r)) ≤ JA ω
        · left
          rcases hω with ⟨r, hr0, hrK, hSl, hZl, hΔ⟩
          have hleft : Function.leftLim (fun s => HA s ω) r = 1 := by
            have hbase := leftLim_indicator_runSup (X ω) x aA haAcont r hr0
            have hSle : Function.leftLim (runSup (X ω)) r ≤ x := hSl
            have hZeq : Function.leftLim (fun u => runSup (X ω) u - DLoc.eval u (X ω)) r =
                Function.leftLim (runSup (X ω)) r -
                  Function.leftLim (fun u => DLoc.eval u (X ω)) r := by
              have hfun_eq : (fun u => runSup (X ω) u - DLoc.eval u (X ω)) =
                  (fun u => runSup (X ω) u - DLoc.eval u (X ω)) := rfl
              exact leftLim_runSup_sub_eval (X ω) r hr0
            have harg_le : Function.leftLim (runSup (X ω)) r -
                Function.leftLim (fun u => DLoc.eval u (X ω)) r ≤ κ * x := by
              rw [← hZeq]
              exact hZl
            have ha1 : aA (Function.leftLim (runSup (X ω)) r -
                Function.leftLim (fun u => DLoc.eval u (X ω)) r) = 1 := by
              exact rampDown_eq_one_of_le hloA harg_le
            rw [hbase, ite_eq_left hSle]
            exact ha1
          have hΔY : x ≤ DLoc.eval r (X ω) -
              Function.leftLim (fun u => DLoc.eval u (X ω)) r := hΔ.le
          have hb1 : bA (DLoc.eval r (X ω) -
              Function.leftLim (fun u => DLoc.eval u (X ω)) r) = 1 := by
            exact rampUp_eq_one_of_le (by linarith) hΔY
          let fterm : Ioc (0 : ℝ≥0) K → ℝ≥0∞ := fun q =>
            ENNReal.ofReal (Function.leftLim (fun s => HA s ω) q.1 *
              bA (DLoc.eval q.1 (X ω) -
                Function.leftLim (fun s => DLoc.eval s (X ω)) q.1))
          have hterm : fterm ⟨r, ⟨hr0, hrK⟩⟩ = 1 := by
            simp only [fterm, hleft, hb1, one_mul, ENNReal.ofReal_one]
          have hle := ENNReal.le_tsum (f := fterm) (a := (⟨r, ⟨hr0, hrK⟩⟩ : Ioc (0 : ℝ≥0) K))
          rw [hterm] at hle
          exact le_trans hle hdom
        · right
          exact Or.inr hdom
      · exact Or.inr (Or.inl hG)
    have hmarkov : P {ω | (1 : ℝ≥0∞) ≤ JA ω} ≤ ∫⁻ ω, JA ω ∂P := by
      have hbase : (1 : ℝ≥0∞) * P {ω | (1 : ℝ≥0∞) ≤ JA ω} ≤ ∫⁻ ω, JA ω ∂P :=
        mul_meas_ge_le_lintegral (μ := P) hJAmeas (1 : ℝ≥0∞)
      simpa using hbase
    have hIHA : ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
        ENNReal.ofReal (HA s.toNNReal ω)) ∂P ≤
        ENNReal.ofReal ((2 * C0 * κ) / T.psi x⁻¹) := by
      have hinner : ∀ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (HA s.toNNReal ω)) ≤
          volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
            runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Icc 0 (2 * κ * x)} := by
        intro ω
        have h := lintegral_H_le_volume (X ω) x (2 * κ * x) aA
          (by positivity) (fun z => rampDown_nonneg _ _ z)
          (fun z => rampDown_le_one _ _ z)
          (fun z hz => rampDown_eq_zero_of_le hloA hz.le) K
        simpa [HA] using h
      have hbound := hocc x hx hx_x1 K 0 (2 * κ * x) le_rfl (by positivity)
      have hC0eq_q : ENNReal.ofReal (C₀ * ((2 * κ * x) - 0) / (x * T.psi x⁻¹)) =
          ENNReal.ofReal (C0 * ((2 * κ * x) / (x * T.psi x⁻¹))) := by
        have hq0 : 0 ≤ (2 * κ * x) / (x * T.psi x⁻¹) := by positivity
        have hq : C₀ * ((2 * κ * x) - 0) / (x * T.psi x⁻¹) = C₀ * ((2 * κ * x) / (x * T.psi x⁻¹)) := by
          ring
        rw [hq]
        exact hC0eq _ hq0
      have hq_simp : C0 * ((2 * κ * x) / (x * T.psi x⁻¹)) =
          (2 * C0 * κ) / T.psi x⁻¹ := by
        field_simp [ne_of_gt hx, ne_of_gt hψpos]
      calc
        ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal (HA s.toNNReal ω)) ∂P
            ≤ ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
                runSup (X ω) s.toNNReal ≤ x ∧
                runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
                  Icc 0 (2 * κ * x)} ∂P := lintegral_mono hinner
        _ ≤ ENNReal.ofReal (C₀ * ((2 * κ * x) - 0) / (x * T.psi x⁻¹)) := hbound
        _ = ENNReal.ofReal (C0 * ((2 * κ * x) / (x * T.psi x⁻¹))) := hC0eq_q
        _ = ENNReal.ofReal ((2 * C0 * κ) / T.psi x⁻¹) := by rw [hq_simp]
    have hIbA : ∫⁻ r, ENNReal.ofReal (bA r) ∂T.π ≤
        ENNReal.ofReal (Cb * T.psi x⁻¹) := by
      have htail := (hbounds x hx hx_xb).1
      have h := lintegral_rampUp_le_tail hT (C := Cb) hx htail
      simpa [bA] using h
    calc
      P EA ≤ P ({ω | (1 : ℝ≥0∞) ≤ JA ω} ∪ NA) := measure_mono hsub
      _ ≤ P {ω | (1 : ℝ≥0∞) ≤ JA ω} + P NA := measure_union_le _ _
      _ = P {ω | (1 : ℝ≥0∞) ≤ JA ω} := by rw [hNA, add_zero]
      _ ≤ ∫⁻ ω, JA ω ∂P := hmarkov
      _ ≤ (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
            ENNReal.ofReal (HA s.toNNReal ω)) ∂P) *
          (∫⁻ r, ENNReal.ofReal (bA r) ∂T.π) := hJA_int
      _ ≤ ENNReal.ofReal ((2 * C0 * κ) / T.psi x⁻¹) *
          ENNReal.ofReal (Cb * T.psi x⁻¹) := by gcongr
      _ = ENNReal.ofReal (((2 * C0 * κ) / T.psi x⁻¹) * (Cb * T.psi x⁻¹)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 * C0 * Cb * κ) := by
          congr 1
          field_simp [ne_of_gt hψpos]
      _ ≤ ENNReal.ofReal (CA * Real.sqrt κ) := by
          apply ENNReal.ofReal_le_ofReal
          have hκsqrt := hκ_le_sqrt
          nlinarith [hCA_nonneg]
  -- Case B
  have hJB_exists : ∀ j : ℕ, ∃ J : Ω → ℝ≥0∞, Measurable J ∧
      (∀ᵐ ω ∂P, (∑' r : Ioc (0 : ℝ≥0) K,
        ENNReal.ofReal (Function.leftLim (fun s => (fun s' ω' =>
          if runSup (X ω') s' ≤ x then
            rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j)
              (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s ω) r *
          dyadicB (dyadY x j) (DLoc.eval r (X ω) -
            Function.leftLim (fun s => DLoc.eval s (X ω)) r))) ≤ J ω) ∧
      (∫⁻ ω, J ω ∂P ≤
        (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal
          ((fun s' ω' => if runSup (X ω') s' ≤ x then
            rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j)
              (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s.toNNReal ω)) ∂P) *
        (∫⁻ r, ENNReal.ofReal (dyadicB (dyadY x j) r) ∂T.π)) := by
    intro j
    let yj : ℝ := dyadY x j
    have hyj : 0 < yj := dyadY_pos hx j
    let aj : ℝ → ℝ := fun z => rampDown (Real.sqrt κ * yj) (2 * Real.sqrt κ * yj) z
    let Hj : ℝ≥0 → Ω → ℝ := fun s ω =>
      if runSup (X ω) s ≤ x then
        aj (runSup (X ω) s - DLoc.eval s (X ω)) else 0
    have hajcont : Continuous aj := continuous_rampDown _ _
    have hloj : Real.sqrt κ * yj < 2 * Real.sqrt κ * yj := by nlinarith [hsqrtpos, hyj]
    have hHj0 : ∀ s ω, 0 ≤ Hj s ω := by
      intro s ω
      by_cases hc : runSup (X ω) s ≤ x
      · have h : Hj s ω = aj (runSup (X ω) s - DLoc.eval s (X ω)) := ite_eq_left hc
        rw [h]
        exact rampDown_nonneg _ _ _
      · have h : Hj s ω = 0 := ite_eq_right hc
        rw [h]
    have hHjM : ∀ s ω, Hj s ω ≤ 1 := by
      intro s ω
      by_cases hc : runSup (X ω) s ≤ x
      · have h : Hj s ω = aj (runSup (X ω) s - DLoc.eval s (X ω)) := ite_eq_left hc
        rw [h]
        exact rampDown_le_one _ _ _
      · have h : Hj s ω = 0 := ite_eq_right hc
        rw [h]
        norm_num
    have hHjmeas : Measurable (Function.uncurry Hj) := by
      have hSjoint : Measurable (fun p : ℝ≥0 × Ω => runSup (X p.2) p.1) :=
        measurable_runSup_joint X hX.measurable
      have hYjoint : Measurable (fun p : ℝ≥0 × Ω => DLoc.eval p.1 (X p.2)) := by
        have hpair : Measurable (fun p : ℝ≥0 × Ω => (X p.2, p.1)) :=
          (hX.measurable.comp measurable_snd).prodMk measurable_fst
        have := DLoc.measurable_eval₂.comp hpair
        simpa [Function.comp_def, DLoc.eval] using this
      have hZjoint := hSjoint.sub hYjoint
      have hite : Measurable (fun p : ℝ≥0 × Ω =>
          if runSup (X p.2) p.1 ≤ x then
            aj (runSup (X p.2) p.1 - DLoc.eval p.1 (X p.2)) else 0) :=
        Measurable.ite (hSjoint measurableSet_Iic)
          (hajcont.measurable.comp hZjoint) measurable_const
      change Measurable (fun p : ℝ≥0 × Ω => Hj p.1 p.2)
      exact hite
    have hHjadapted : ∀ s, Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s)] (Hj s) := by
      intro s
      have hpath : Measurable[DLoc.rawFiltration s]
          (fun f : DLoc => if runSup f s ≤ x then aj (runSup f s - DLoc.eval s f) else 0) :=
        measurable_H_path s x aj hajcont
      have hXraw : Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s),
          DLoc.rawFiltration s] X :=
        measurable_iff_comap_le.mpr le_rfl
      have hcomp := hpath.comp hXraw
      simpa [Hj, Function.comp_def] using hcomp
    have hHjleft : ∀ ω, ∀ t : ℝ≥0, 0 < t →
        ∃ l, Tendsto (fun s => Hj s ω) (𝓝[<] t) (𝓝 l) := by
      intro ω t ht
      exact ⟨_, tendsto_indicator_runSup_left (X ω) x aj hajcont t ht⟩
    exact exists_measurable_ge_tsum_jump hT hX (b := dyadicB yj)
      (continuous_dyadicB yj) (fun y => dyadicB_nonneg yj y)
      (a := yj / 4) (by positivity)
      (fun y hy => dyadicB_eq_zero_of_le hy) (L := 0)
      (tendsto_dyadicB_atTop yj)
      (H := Hj) (M := 1) hHj0 hHjM hHjmeas hHjadapted hHjleft K
  choose J hJmeas hJdom hJint using hJB_exists
  let JB : Ω → ℝ≥0∞ := fun ω => ∑' j : ℕ, J j ω
  have hJBmeas : Measurable JB := by
    simp_rw [JB, ENNReal.tsum_eq_iSup_sum]
    exact Measurable.iSup fun F => F.measurable_fun_sum (fun j _ => hJmeas j)
  have hJdom_all : ∀ᵐ ω ∂P, ∀ j : ℕ,
      (∑' r : Ioc (0 : ℝ≥0) K,
        ENNReal.ofReal (Function.leftLim (fun s => (fun s' ω' =>
          if runSup (X ω') s' ≤ x then
            rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j)
              (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s ω) r *
          dyadicB (dyadY x j) (DLoc.eval r (X ω) -
            Function.leftLim (fun s => DLoc.eval s (X ω)) r))) ≤ J j ω := by
    rw [ae_all_iff]
    exact fun j => hJdom j
  have hEB_bound : P EB ≤ ENNReal.ofReal (CB * Real.sqrt κ) := by
    let NDomB : Set Ω := {ω | ¬ ∀ j : ℕ,
      (∑' r : Ioc (0 : ℝ≥0) K,
        ENNReal.ofReal (Function.leftLim (fun s => (fun s' ω' =>
          if runSup (X ω') s' ≤ x then
            rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j)
              (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s ω) r *
          dyadicB (dyadY x j) (DLoc.eval r (X ω) -
            Function.leftLim (fun s => DLoc.eval s (X ω)) r))) ≤ J j ω}
    have hNDomB : P NDomB = 0 := by
      have := ae_iff.mp hJdom_all
      simpa [NDomB] using this
    let NB : Set Ω := Goodᶜ ∪ NDomB
    have hNB : P NB = 0 := measure_union_null hGood_compl hNDomB
    have hsub : EB ⊆ {ω | ENNReal.ofReal (x / 2) ≤ JB ω} ∪ NB := by
      intro ω hω
      by_cases hG : ω ∈ Good
      · by_cases hdom : ∀ j : ℕ,
          (∑' r : Ioc (0 : ℝ≥0) K,
            ENNReal.ofReal (Function.leftLim (fun s => (fun s' ω' =>
              if runSup (X ω') s' ≤ x then
                rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j)
                  (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s ω) r *
              dyadicB (dyadY x j) (DLoc.eval r (X ω) -
                Function.leftLim (fun s => DLoc.eval s (X ω)) r))) ≤ J j ω
        · left
          have hG' := hG
          rcases hG' with ⟨h0, hno⟩
          have hterm_ge : ∀ r : Ioc (0 : ℝ≥0) K,
              ENNReal.ofReal (if Function.leftLim (runSup (X ω)) r.1 ≤ x ∧
                   DLoc.eval r.1 (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 ≤ 2 * x ∧
                   Function.leftLim (fun u => runSup (X ω) u - DLoc.eval u (X ω)) r.1 ≤
                     Real.sqrt κ * (DLoc.eval r.1 (X ω) -
                       Function.leftLim (fun u => DLoc.eval u (X ω)) r.1)
                 then DLoc.eval r.1 (X ω) -
                   Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 else 0) ≤
              ∑' j : ℕ, ENNReal.ofReal (Function.leftLim (fun s => (fun s' ω' =>
                if runSup (X ω') s' ≤ x then
                  rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j)
                    (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s ω) r.1 *
                dyadicB (dyadY x j) (DLoc.eval r.1 (X ω) -
                  Function.leftLim (fun s => DLoc.eval s (X ω)) r.1)) := by
            intro r
            by_cases hcond : Function.leftLim (runSup (X ω)) r.1 ≤ x ∧
                 DLoc.eval r.1 (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 ≤ 2 * x ∧
                 Function.leftLim (fun u => runSup (X ω) u - DLoc.eval u (X ω)) r.1 ≤
                   Real.sqrt κ * (DLoc.eval r.1 (X ω) -
                     Function.leftLim (fun u => DLoc.eval u (X ω)) r.1)
            · have hGval : (if Function.leftLim (runSup (X ω)) r.1 ≤ x ∧
                   DLoc.eval r.1 (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 ≤ 2 * x ∧
                   Function.leftLim (fun u => runSup (X ω) u - DLoc.eval u (X ω)) r.1 ≤
                     Real.sqrt κ * (DLoc.eval r.1 (X ω) -
                       Function.leftLim (fun u => DLoc.eval u (X ω)) r.1)
                 then DLoc.eval r.1 (X ω) -
                   Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 else 0) =
                 DLoc.eval r.1 (X ω) -
                   Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 := ite_eq_left hcond
              rw [hGval]
              set y : ℝ := DLoc.eval r.1 (X ω) -
                Function.leftLim (fun u => DLoc.eval u (X ω)) r.1
              have hy_le_2x : y ≤ 2 * x := hcond.2.1
              have hy_nonneg : 0 ≤ y := sub_nonneg.mpr (hno r.1)
              by_cases hypos : 0 < y
              · obtain ⟨j, hyj_ge, hyj_lt⟩ := exists_dyadic_index x hx hypos hy_le_2x
                let termj : ℕ → ℝ≥0∞ := fun j' =>
                  ENNReal.ofReal (Function.leftLim (fun s => (fun s' ω' =>
                    if runSup (X ω') s' ≤ x then
                      rampDown (Real.sqrt κ * dyadY x j') (2 * Real.sqrt κ * dyadY x j')
                        (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s ω) r.1 *
                    dyadicB (dyadY x j') (DLoc.eval r.1 (X ω) -
                      Function.leftLim (fun s => DLoc.eval s (X ω)) r.1))
                have hsingle : termj j = ENNReal.ofReal y := by
                  have hleft_val : Function.leftLim (fun s => (fun s' ω' =>
                      if runSup (X ω') s' ≤ x then
                        rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j)
                          (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s ω) r.1 = 1 := by
                    have hbase := leftLim_indicator_runSup (X ω) x
                      (rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j))
                      (continuous_rampDown _ _) r.1 r.2.1
                    have hZeq := leftLim_runSup_sub_eval (X ω) r.1 r.2.1
                    have hZle : Function.leftLim (runSup (X ω)) r.1 -
                        Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 ≤
                        Real.sqrt κ * dyadY x j := by
                      rw [← hZeq]
                      have h1 := hcond.2.2
                      have h2 : y ≤ dyadY x j := hyj_ge
                      nlinarith [h1, hsqrt_nonneg]
                    have ha1 : rampDown (Real.sqrt κ * dyadY x j)
                        (2 * Real.sqrt κ * dyadY x j)
                        (Function.leftLim (runSup (X ω)) r.1 -
                          Function.leftLim (fun u => DLoc.eval u (X ω)) r.1) = 1 :=
                      rampDown_eq_one_of_le (by nlinarith [hsqrtpos, dyadY_pos hx j]) hZle
                    rw [hbase, ite_eq_left hcond.1]
                    exact ha1
                  have hb_val : dyadicB (dyadY x j) y = y := by
                    apply dyadicB_eq_self (dyadY_pos hx j)
                    · have hsucc := dyadY_succ x j
                      nlinarith [hyj_lt]
                    · exact hyj_ge
                  simp only [termj, hleft_val, one_mul]
                  change ENNReal.ofReal (dyadicB (dyadY x j) y) = ENNReal.ofReal y
                  rw [hb_val]
                calc
                  ENNReal.ofReal y = termj j := hsingle.symm
                  _ ≤ ∑' j' : ℕ, termj j' :=
                    ENNReal.le_tsum (f := termj) j
              · have hy0 : y = 0 := le_antisymm (le_of_not_gt hypos) hy_nonneg
                rw [hy0, ENNReal.ofReal_zero]
                exact zero_le
            · have hGval : (if Function.leftLim (runSup (X ω)) r.1 ≤ x ∧
                  DLoc.eval r.1 (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 ≤ 2 * x ∧
                  Function.leftLim (fun u => runSup (X ω) u - DLoc.eval u (X ω)) r.1 ≤
                    Real.sqrt κ * (DLoc.eval r.1 (X ω) -
                      Function.leftLim (fun u => DLoc.eval u (X ω)) r.1)
                then DLoc.eval r.1 (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 else 0) = 0 := ite_eq_right hcond
              rw [hGval, ENNReal.ofReal_zero]
              exact zero_le
          have hEB_sum : ENNReal.ofReal (x / 2) ≤
              ∑' r : Ioc (0 : ℝ≥0) K, ENNReal.ofReal
                (if Function.leftLim (runSup (X ω)) r.1 ≤ x ∧
                     DLoc.eval r.1 (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 ≤ 2 * x ∧
                     Function.leftLim (fun u => runSup (X ω) u - DLoc.eval u (X ω)) r.1 ≤
                       Real.sqrt κ * (DLoc.eval r.1 (X ω) -
                         Function.leftLim (fun u => DLoc.eval u (X ω)) r.1)
                 then DLoc.eval r.1 (X ω) -
                   Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 else 0) := by
            simpa [EB, Set.mem_ofPred_eq] using hω
          calc
            ENNReal.ofReal (x / 2)
                ≤ ∑' r : Ioc (0 : ℝ≥0) K, ENNReal.ofReal
                    (if Function.leftLim (runSup (X ω)) r.1 ≤ x ∧
                         DLoc.eval r.1 (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 ≤ 2 * x ∧
                         Function.leftLim (fun u => runSup (X ω) u - DLoc.eval u (X ω)) r.1 ≤
                           Real.sqrt κ * (DLoc.eval r.1 (X ω) -
                             Function.leftLim (fun u => DLoc.eval u (X ω)) r.1)
                     then DLoc.eval r.1 (X ω) -
                       Function.leftLim (fun u => DLoc.eval u (X ω)) r.1 else 0) := hEB_sum
            _ ≤ ∑' r : Ioc (0 : ℝ≥0) K, ∑' j : ℕ, ENNReal.ofReal
                  (Function.leftLim (fun s => (fun s' ω' =>
                    if runSup (X ω') s' ≤ x then
                      rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j)
                        (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s ω) r.1 *
                    dyadicB (dyadY x j) (DLoc.eval r.1 (X ω) -
                      Function.leftLim (fun s => DLoc.eval s (X ω)) r.1)) :=
                  ENNReal.tsum_le_tsum hterm_ge
            _ = ∑' j : ℕ, ∑' r : Ioc (0 : ℝ≥0) K, ENNReal.ofReal
                  (Function.leftLim (fun s => (fun s' ω' =>
                    if runSup (X ω') s' ≤ x then
                      rampDown (Real.sqrt κ * dyadY x j) (2 * Real.sqrt κ * dyadY x j)
                        (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s ω) r.1 *
                    dyadicB (dyadY x j) (DLoc.eval r.1 (X ω) -
                      Function.leftLim (fun s => DLoc.eval s (X ω)) r.1)) :=
                  ENNReal.tsum_comm
            _ ≤ ∑' j : ℕ, J j ω := ENNReal.tsum_le_tsum hdom
            _ = JB ω := rfl
        · right
          exact Or.inr hdom
      · exact Or.inr (Or.inl hG)
    have ha_pos : ENNReal.ofReal (x / 2) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have ha_top : ENNReal.ofReal (x / 2) ≠ ∞ := ENNReal.ofReal_ne_top
    have hmarkov : P {ω | ENNReal.ofReal (x / 2) ≤ JB ω} ≤
        (ENNReal.ofReal (x / 2))⁻¹ * ∫⁻ ω, JB ω ∂P := by
      have hmul : ENNReal.ofReal (x / 2) *
          P {ω | ENNReal.ofReal (x / 2) ≤ JB ω} ≤ ∫⁻ ω, JB ω ∂P :=
        mul_meas_ge_le_lintegral (μ := P) hJBmeas (ENNReal.ofReal (x / 2))
      calc
        P {ω | ENNReal.ofReal (x / 2) ≤ JB ω}
            = 1 * P {ω | ENNReal.ofReal (x / 2) ≤ JB ω} := (one_mul _).symm
        _ = ((ENNReal.ofReal (x / 2))⁻¹ * ENNReal.ofReal (x / 2)) *
              P {ω | ENNReal.ofReal (x / 2) ≤ JB ω} := by
              rw [ENNReal.inv_mul_cancel ha_pos ha_top]
        _ = (ENNReal.ofReal (x / 2))⁻¹ *
              (ENNReal.ofReal (x / 2) * P {ω | ENNReal.ofReal (x / 2) ≤ JB ω}) := by
              rw [mul_assoc]
        _ ≤ (ENNReal.ofReal (x / 2))⁻¹ * ∫⁻ ω, JB ω ∂P := by gcongr
    have hJint_sum : ∫⁻ ω, JB ω ∂P =
        ∑' j : ℕ, ∫⁻ ω, J j ω ∂P := by
      simp_rw [JB]
      exact lintegral_tsum fun j => (hJmeas j).aemeasurable
    have hJ_bounds : ∫⁻ ω, JB ω ∂P ≤
        ENNReal.ofReal (512 * C0 * Cb * Real.sqrt κ * x) := by
      let L : ℕ → ℝ≥0∞ := fun j =>
        ∫⁻ r in Icc (dyadY x j / 4) (2 * dyadY x j), ENNReal.ofReal (r ^ 2) ∂T.π
      have hsingle : ∀ j : ℕ, ∫⁻ ω, J j ω ∂P ≤
          ENNReal.ofReal (32 * C0 * Real.sqrt κ / (x * T.psi x⁻¹)) * L j := by
        intro j
        let yj := dyadY x j
        have hyj : 0 < yj := dyadY_pos hx j
        have hIHj : (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal
            ((fun s' ω' => if runSup (X ω') s' ≤ x then
              rampDown (Real.sqrt κ * yj) (2 * Real.sqrt κ * yj)
                (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s.toNNReal ω)) ∂P) ≤
            ENNReal.ofReal (C0 * ((2 * Real.sqrt κ * yj) / (x * T.psi x⁻¹))) := by
          have hinner : ∀ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal
              ((fun s' ω' => if runSup (X ω') s' ≤ x then
                rampDown (Real.sqrt κ * yj) (2 * Real.sqrt κ * yj)
                  (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s.toNNReal ω)) ≤
              volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
                runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
                  Icc 0 (2 * Real.sqrt κ * yj)} := by
            intro ω
            have h := lintegral_H_le_volume (X ω) x (2 * Real.sqrt κ * yj)
              (fun z => rampDown (Real.sqrt κ * yj) (2 * Real.sqrt κ * yj) z)
              (by positivity)
              (fun z => rampDown_nonneg _ _ z)
              (fun z => rampDown_le_one _ _ z)
              (fun z hz => rampDown_eq_zero_of_le (by nlinarith [hsqrtpos, hyj]) hz.le) K
            simpa using h
          have hbound := hocc x hx hx_x1 K 0 (2 * Real.sqrt κ * yj) le_rfl (by positivity)
          have hC0eq_q : ENNReal.ofReal (C₀ * ((2 * Real.sqrt κ * yj) - 0) /
                (x * T.psi x⁻¹)) =
              ENNReal.ofReal (C0 * ((2 * Real.sqrt κ * yj) / (x * T.psi x⁻¹))) := by
            have hq0 : 0 ≤ (2 * Real.sqrt κ * yj) / (x * T.psi x⁻¹) := by positivity
            have hq : C₀ * ((2 * Real.sqrt κ * yj) - 0) / (x * T.psi x⁻¹) =
                C₀ * ((2 * Real.sqrt κ * yj) / (x * T.psi x⁻¹)) := by ring
            rw [hq]
            exact hC0eq _ hq0
          calc
            (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal
              ((fun s' ω' => if runSup (X ω') s' ≤ x then
                rampDown (Real.sqrt κ * yj) (2 * Real.sqrt κ * yj)
                  (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s.toNNReal ω)) ∂P)
                ≤ ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
                    runSup (X ω) s.toNNReal ≤ x ∧
                    runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
                      Icc 0 (2 * Real.sqrt κ * yj)} ∂P := lintegral_mono hinner
            _ ≤ ENNReal.ofReal (C₀ * ((2 * Real.sqrt κ * yj) - 0) /
                  (x * T.psi x⁻¹)) := hbound
            _ = ENNReal.ofReal (C0 * ((2 * Real.sqrt κ * yj) / (x * T.psi x⁻¹))) := hC0eq_q
        have hIbj : (∫⁻ r, ENNReal.ofReal (dyadicB yj r) ∂T.π) ≤
            ENNReal.ofReal (16 / yj) * L j := by
          simpa [L, yj] using lintegral_dyadicB_le T.π hyj
        calc
          ∫⁻ ω, J j ω ∂P
              ≤ (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal
                  ((fun s' ω' => if runSup (X ω') s' ≤ x then
                    rampDown (Real.sqrt κ * yj) (2 * Real.sqrt κ * yj)
                      (runSup (X ω') s' - DLoc.eval s' (X ω')) else 0) s.toNNReal ω)) ∂P) *
                (∫⁻ r, ENNReal.ofReal (dyadicB yj r) ∂T.π) := hJint j
          _ ≤ ENNReal.ofReal (C0 * ((2 * Real.sqrt κ * yj) / (x * T.psi x⁻¹))) *
                (ENNReal.ofReal (16 / yj) * L j) := by gcongr
          _ = ENNReal.ofReal (32 * C0 * Real.sqrt κ / (x * T.psi x⁻¹)) * L j := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              field_simp [ne_of_gt hyj, ne_of_gt hx, ne_of_gt hψpos]
              ring
      have hObound : ∑' j : ℕ, L j ≤
          4 * ∫⁻ y in Ioc 0 (4 * x), ENNReal.ofReal (y ^ 2) ∂T.π := by
        have hf : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ 2)) :=
          ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable
        simpa [L] using dyadic_lintegral_sum_le T.π hx hf
      have hMbound : (∫⁻ y in Ioc 0 (4 * x), ENNReal.ofReal (y ^ 2) ∂T.π) ≤
          ENNReal.ofReal (4 * x ^ 2 * (Cb * T.psi x⁻¹)) := by
        rw [lintegral_sq_Ioc_eq hT hx]
        apply ENNReal.ofReal_le_ofReal
        have hmoment := (hbounds x hx hx_xb).2
        have hpos : 0 < (2 * x) ^ 2 := by positivity
        have hid : (2 * x) ^ 2 * ((2 * x)⁻¹) ^ 2 = 1 := by field_simp
        calc
          (∫ y in Ioc 0 (4 * x), y ^ 2 ∂T.π)
              = ((2 * x) ^ 2 * ((2 * x)⁻¹) ^ 2) *
                  (∫ y in Ioc 0 (4 * x), y ^ 2 ∂T.π) := by rw [hid, one_mul]
          _ = (2 * x) ^ 2 * (((2 * x)⁻¹) ^ 2 *
                (∫ y in Ioc 0 (4 * x), y ^ 2 ∂T.π)) := by ring
          _ ≤ (2 * x) ^ 2 * (Cb * T.psi x⁻¹) :=
                mul_le_mul_of_nonneg_left hmoment (by positivity)
          _ = 4 * x ^ 2 * (Cb * T.psi x⁻¹) := by ring
      calc
        ∫⁻ ω, JB ω ∂P = ∑' j : ℕ, ∫⁻ ω, J j ω ∂P := hJint_sum
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (32 * C0 * Real.sqrt κ / (x * T.psi x⁻¹)) * L j :=
            ENNReal.tsum_le_tsum hsingle
        _ = ENNReal.ofReal (32 * C0 * Real.sqrt κ / (x * T.psi x⁻¹)) * ∑' j : ℕ, L j :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (32 * C0 * Real.sqrt κ / (x * T.psi x⁻¹)) *
              (4 * ∫⁻ y in Ioc 0 (4 * x), ENNReal.ofReal (y ^ 2) ∂T.π) := by gcongr
        _ ≤ ENNReal.ofReal (32 * C0 * Real.sqrt κ / (x * T.psi x⁻¹)) *
              (4 * ENNReal.ofReal (4 * x ^ 2 * (Cb * T.psi x⁻¹))) := by gcongr
        _ = ENNReal.ofReal (512 * C0 * Cb * Real.sqrt κ * x) := by
            have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
            have hA0 : 0 ≤ 32 * C0 * Real.sqrt κ / (x * T.psi x⁻¹) := by positivity
            have hB0 : 0 ≤ 4 * x ^ 2 * (Cb * T.psi x⁻¹) := by positivity
            rw [h4, ← mul_assoc, ← ENNReal.ofReal_mul hA0,
              ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * C0 * Real.sqrt κ /
                (x * T.psi x⁻¹) * 4)]
            congr 1
            field_simp [ne_of_gt hx, ne_of_gt hψpos]
            ring
    calc
      P EB ≤ P ({ω | ENNReal.ofReal (x / 2) ≤ JB ω} ∪ NB) := measure_mono hsub
      _ ≤ P {ω | ENNReal.ofReal (x / 2) ≤ JB ω} + P NB := measure_union_le _ _
      _ = P {ω | ENNReal.ofReal (x / 2) ≤ JB ω} := by rw [hNB, add_zero]
      _ ≤ (ENNReal.ofReal (x / 2))⁻¹ * ∫⁻ ω, JB ω ∂P := hmarkov
      _ ≤ (ENNReal.ofReal (x / 2))⁻¹ * ENNReal.ofReal (512 * C0 * Cb * Real.sqrt κ * x) := by
          gcongr
      _ = ENNReal.ofReal (CB * Real.sqrt κ) := by
          have hinv : (ENNReal.ofReal (x / 2))⁻¹ = ENNReal.ofReal ((x / 2)⁻¹) := by
            rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
          rw [hinv, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hxhalf : (x / 2)⁻¹ = 2 / x := by field_simp
          rw [hxhalf]
          dsimp [CB]
          field_simp [ne_of_gt hx]
          ring
  calc
    P E ≤ P (Goodᶜ ∪ (EA ∪ EB)) := measure_mono hEsub
    _ ≤ P Goodᶜ + P (EA ∪ EB) := measure_union_le _ _
    _ = P (EA ∪ EB) := by rw [hGood_compl, zero_add]
    _ ≤ P EA + P EB := measure_union_le _ _
    _ ≤ ENNReal.ofReal (CA * Real.sqrt κ) + ENNReal.ofReal (CB * Real.sqrt κ) :=
        add_le_add hEA_bound hEB_bound
    _ = ENNReal.ofReal ((CA + CB) * Real.sqrt κ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (C * Real.sqrt κ) := by
        apply ENNReal.ofReal_le_ofReal
        have hCAB : CA + CB ≤ C := le_max_right _ _
        nlinarith [hsqrt_nonneg]

end LevyMaps
