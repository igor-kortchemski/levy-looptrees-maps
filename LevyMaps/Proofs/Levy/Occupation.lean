module

public import LevyMaps.Proofs.Levy.ExponentGrowth
public import LevyMaps.Proofs.Levy.FirstPassage
public import LevyMaps.Proofs.Levy.Record
public import LevyMaps.Proofs.Levy.Reversal

/-! # Occupation bound for the process reflected at its running supremum -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod Set Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}


/-! ## Helper facts for the running supremum and infimum -/

private lemma DLoc_bddAbove_image (f : DLoc) (t : ℝ≥0) :
    BddAbove ((fun s => DLoc.eval s f) '' Set.Icc 0 t) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range (DLoc.restrict t f))
  refine ⟨C, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  have hmem : (DLoc.restrict t f) ⟨(s : ℝ), s.2, by exact_mod_cast hs.2⟩ ∈
      Set.range (DLoc.restrict t f) := ⟨_, rfl⟩
  have hle : ‖(DLoc.restrict t f) ⟨(s : ℝ), s.2, by exact_mod_cast hs.2⟩‖ ≤ C := hC _ hmem
  change ‖DLoc.eval s f‖ ≤ C at hle
  rw [Real.norm_eq_abs] at hle
  exact (le_abs_self (DLoc.eval s f)).trans hle

private lemma DLoc_bddBelow_image_occ (f : DLoc) (t : ℝ≥0) :
    BddBelow ((fun s => DLoc.eval s f) '' Set.Icc 0 t) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range (DLoc.restrict t f))
  refine ⟨-C, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  have hmem : (DLoc.restrict t f) ⟨(s : ℝ), s.2, by exact_mod_cast hs.2⟩ ∈
      Set.range (DLoc.restrict t f) := ⟨_, rfl⟩
  have hle : ‖(DLoc.restrict t f) ⟨(s : ℝ), s.2, by exact_mod_cast hs.2⟩‖ ≤ C := hC _ hmem
  change ‖DLoc.eval s f‖ ≤ C at hle
  rw [Real.norm_eq_abs] at hle
  linarith [neg_abs_le (DLoc.eval s f)]

private lemma eval_le_runSup (f : DLoc) {s t : ℝ≥0} (hst : s ≤ t) :
    DLoc.eval s f ≤ runSup f t := by
  exact le_csSup (DLoc_bddAbove_image f t) ⟨s, ⟨bot_le, hst⟩, rfl⟩

private lemma le_runSup (f : DLoc) (t : ℝ≥0) {a : ℝ}
    (h : ∀ s ≤ t, DLoc.eval s f ≤ a) : runSup f t ≤ a := by
  exact csSup_le ⟨DLoc.eval 0 f, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ (by
    rintro y ⟨s, hs, rfl⟩
    exact h s hs.2)

private lemma runSup_mono (f : DLoc) : Monotone (runSup f) := by
  intro s t hst
  exact le_runSup f s fun u hu => eval_le_runSup f (hu.trans hst)

private lemma runSup_zero (f : DLoc) : runSup f 0 = DLoc.eval 0 f := by
  apply le_antisymm (le_runSup f 0 fun s hs => by
    have hs0 : s = 0 := le_antisymm hs bot_le
    rw [hs0])
    (eval_le_runSup f le_rfl)

private lemma runInf_le_eval_occ (f : DLoc) {s t : ℝ≥0} (hst : s ≤ t) :
    runInf f t ≤ DLoc.eval s f := by
  exact csInf_le (DLoc_bddBelow_image_occ f t) ⟨s, ⟨bot_le, hst⟩, rfl⟩

private lemma ciSup_restrict_eq_runSup (f : DLoc) (t : ℝ≥0) :
    (⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t f u) = runSup f t := by
  let g : Set.Icc (0 : ℝ) (t : ℝ) → ℝ := fun u => DLoc.restrict t f u
  have : Nonempty (Set.Icc (0 : ℝ) (t : ℝ)) := ⟨⟨0, le_rfl, t.2⟩⟩
  have himg : g '' Set.univ = (fun s : ℝ≥0 => DLoc.eval s f) '' Set.Icc 0 t := by
    ext x
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨⟨u.1, u.2.1⟩, ⟨bot_le, by exact_mod_cast u.2.2⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s.1, s.2, by exact_mod_cast hs.2⟩, Set.mem_univ _, rfl⟩
  have hbdd_img : BddAbove (g '' Set.univ) := by
    rw [himg]
    exact DLoc_bddAbove_image f t
  have hbdd : BddAbove (range g) := by
    rw [← Set.image_univ]
    exact hbdd_img
  change (⨆ u, g u) = runSup f t
  rw [runSup, ← himg]
  apply le_antisymm
  · apply ciSup_le
    intro u
    exact le_csSup hbdd_img ⟨u, Set.mem_univ _, rfl⟩
  · apply csSup_le (Set.univ_nonempty.image g)
    rintro x ⟨u, -, rfl⟩
    exact le_ciSup hbdd u

private lemma ciInf_restrict_eq_runInf (f : DLoc) (t : ℝ≥0) :
    (⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t f u) = runInf f t := by
  let g : Set.Icc (0 : ℝ) (t : ℝ) → ℝ := fun u => DLoc.restrict t f u
  have : Nonempty (Set.Icc (0 : ℝ) (t : ℝ)) := ⟨⟨0, le_rfl, t.2⟩⟩
  have himg : g '' Set.univ = (fun s : ℝ≥0 => DLoc.eval s f) '' Set.Icc 0 t := by
    ext x
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨⟨u.1, u.2.1⟩, ⟨bot_le, by exact_mod_cast u.2.2⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s.1, s.2, by exact_mod_cast hs.2⟩, Set.mem_univ _, rfl⟩
  have hbdd_img : BddBelow (g '' Set.univ) := by
    rw [himg]
    exact DLoc_bddBelow_image_occ f t
  have hbdd : BddBelow (range g) := by
    rw [← Set.image_univ]
    exact hbdd_img
  change (⨅ u, g u) = runInf f t
  rw [runInf, ← himg]
  apply le_antisymm
  · apply le_csInf (Set.univ_nonempty.image g)
    rintro x ⟨u, -, rfl⟩
    exact ciInf_le hbdd u
  · apply le_ciInf
    intro u
    exact csInf_le hbdd_img ⟨u, Set.mem_univ _, rfl⟩

/-- The running supremum over `[0,t]` is the supremum of the values at rational times in `[0,t]`,
with the terminal value `f t` used outside that range. -/
private lemma runSup_eq_iSup_rat (f : DLoc) (t : ℝ≥0) :
    runSup f t = ⨆ q : ℚ, (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then
      DLoc.eval (Real.toNNReal q) f else DLoc.eval t f) := by
  let h : ℚ → ℝ := fun q =>
    if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then DLoc.eval (Real.toNNReal q) f else DLoc.eval t f
  have hbdd : BddAbove (range h) := by
    obtain ⟨B, hB⟩ := DLoc_bddAbove_image f t
    refine ⟨B, ?_⟩
    rintro y ⟨q, rfl⟩
    dsimp only [h]
    split_ifs with hq
    · exact hB ⟨Real.toNNReal q, ⟨bot_le, by
        rw [← NNReal.coe_le_coe]
        rw [Real.coe_toNNReal _ hq.1]
        exact hq.2⟩, rfl⟩
    · exact hB ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩
  apply le_antisymm
  · apply le_runSup f t
    intro u hu
    by_cases hut : u = t
    · obtain ⟨q, hq⟩ := exists_rat_gt (u : ℝ)
      have hq' : ¬ (0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)) := by
        intro hcon
        exact not_le.mpr hq (hut ▸ hcon.2)
      have hterm : h q = DLoc.eval u f := by
        dsimp only [h]
        rw [ite_eq_right hq', hut]
      rw [← hterm]
      exact le_ciSup hbdd q
    · have hut' : (u : ℝ) < (t : ℝ) := by
        exact_mod_cast lt_of_le_of_ne hu hut
      apply le_of_forall_lt
      intro c hc
      have hcont := f.2.isRightContinuous u
      have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] u, c < DLoc.eval s f :=
        hcont.eventually (isOpen_Ioi.mem_nhds hc)
      have hset : {s : ℝ≥0 | c < DLoc.eval s f} ∈ 𝓝[>] u := hev
      rw [(nhdsGT_basis u).mem_iff] at hset
      obtain ⟨b, hub, hb⟩ := hset
      have hmin : (u : ℝ) < min (t : ℝ) (b : ℝ) := lt_min hut' hub
      obtain ⟨q, hqu, hqb⟩ := exists_rat_btwn hmin
      have hq_ge0 : 0 ≤ (q : ℝ) := le_trans (NNReal.coe_nonneg u) hqu.le
      have hq_le_t : (q : ℝ) ≤ (t : ℝ) := le_of_lt (lt_of_lt_of_le hqb (min_le_left _ _))
      have hq_lt_b : (q : ℝ) < (b : ℝ) := lt_of_lt_of_le hqb (min_le_right _ _)
      have hcond : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) := ⟨hq_ge0, hq_le_t⟩
      have hterm : h q = DLoc.eval (Real.toNNReal q) f := by
        dsimp only [h]
        rw [ite_eq_left hcond]
      have hq_gt : u < Real.toNNReal q := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq_ge0]
        exact hqu
      have hq_lt_b' : (Real.toNNReal q : ℝ≥0) < b := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq_ge0]
        exact hq_lt_b
      have hval : c < DLoc.eval (Real.toNNReal q) f := hb ⟨hq_gt, hq_lt_b'⟩
      have hgoal : DLoc.eval (Real.toNNReal q) f ≤ ⨆ q : ℚ, h q := by
        rw [← hterm]
        exact le_ciSup hbdd q
      exact hval.trans_le hgoal
  · apply ciSup_le
    intro q
    split_ifs with hq
    · exact eval_le_runSup f (by
        rw [← NNReal.coe_le_coe]
        rw [Real.coe_toNNReal _ hq.1]
        exact hq.2)
    · exact eval_le_runSup f le_rfl

/-- The running infimum over `[0,t]` is the infimum of the values at rational times in `[0,t]`,
with the terminal value `f t` used outside that range. -/
private lemma runInf_eq_iInf_rat (f : DLoc) (t : ℝ≥0) :
    runInf f t = ⨅ q : ℚ, (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then
      DLoc.eval (Real.toNNReal q) f else DLoc.eval t f) := by
  let h : ℚ → ℝ := fun q =>
    if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then DLoc.eval (Real.toNNReal q) f else DLoc.eval t f
  have hbdd : BddBelow (range h) := by
    obtain ⟨B, hB⟩ := DLoc_bddBelow_image_occ f t
    refine ⟨B, ?_⟩
    rintro y ⟨q, rfl⟩
    dsimp only [h]
    split_ifs with hq
    · exact hB ⟨Real.toNNReal q, ⟨bot_le, by
        rw [← NNReal.coe_le_coe]
        rw [Real.coe_toNNReal _ hq.1]
        exact hq.2⟩, rfl⟩
    · exact hB ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩
  apply le_antisymm
  · apply le_ciInf
    intro q
    split_ifs with hq
    · exact runInf_le_eval_occ f (by
        rw [← NNReal.coe_le_coe]
        rw [Real.coe_toNNReal _ hq.1]
        exact hq.2)
    · exact runInf_le_eval_occ f le_rfl
  · refine le_csInf ⟨DLoc.eval 0 f, ?_⟩ ?_
    · exact ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
    · rintro x ⟨u, hu, rfl⟩
      by_cases hut : u = t
      · obtain ⟨q, hq⟩ := exists_rat_gt (u : ℝ)
        have hq' : ¬ (0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)) := by
          intro hcon
          exact not_le.mpr hq (hut ▸ hcon.2)
        have hterm : h q = DLoc.eval u f := by
          dsimp only [h]
          rw [ite_eq_right hq', hut]
        change (⨅ q : ℚ, h q) ≤ DLoc.eval u f
        rw [← hterm]
        exact ciInf_le hbdd q
      · have hut' : (u : ℝ) < (t : ℝ) := by
          exact_mod_cast lt_of_le_of_ne hu.2 hut
        apply le_of_forall_gt
        intro c hc
        have hcont := f.2.isRightContinuous u
        have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] u, DLoc.eval s f < c :=
          hcont.eventually (isOpen_Iio.mem_nhds hc)
        have hset : {s : ℝ≥0 | DLoc.eval s f < c} ∈ 𝓝[>] u := hev
        rw [(nhdsGT_basis u).mem_iff] at hset
        obtain ⟨b, hub, hb⟩ := hset
        have hmin : (u : ℝ) < min (t : ℝ) (b : ℝ) := lt_min hut' hub
        obtain ⟨q, hqu, hqb⟩ := exists_rat_btwn hmin
        have hq_ge0 : 0 ≤ (q : ℝ) := le_trans (NNReal.coe_nonneg u) hqu.le
        have hq_le_t : (q : ℝ) ≤ (t : ℝ) := le_of_lt (lt_of_lt_of_le hqb (min_le_left _ _))
        have hq_lt_b : (q : ℝ) < (b : ℝ) := lt_of_lt_of_le hqb (min_le_right _ _)
        have hcond : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) := ⟨hq_ge0, hq_le_t⟩
        have hterm : h q = DLoc.eval (Real.toNNReal q) f := by
          dsimp only [h]
          rw [ite_eq_left hcond]
        have hq_gt : u < Real.toNNReal q := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq_ge0]
          exact hqu
        have hq_lt_b' : (Real.toNNReal q : ℝ≥0) < b := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq_ge0]
          exact hq_lt_b
        have hval : DLoc.eval (Real.toNNReal q) f < c := hb ⟨hq_gt, hq_lt_b'⟩
        have hgoal : (⨅ q : ℚ, h q) ≤ DLoc.eval (Real.toNNReal q) f := by
          rw [← hterm]
          exact ciInf_le hbdd q
        exact hgoal.trans_lt hval

private lemma measurable_runSup_fixed (t : ℝ≥0) :
    Measurable (fun f : DLoc => runSup f t) := by
  classical
  have hfun : (fun f : DLoc => runSup f t) = fun f => ⨆ q : ℚ,
      (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then
        DLoc.eval (Real.toNNReal q) f else DLoc.eval t f) := by
    funext f
    exact runSup_eq_iSup_rat f t
  rw [hfun]
  apply Measurable.iSup
  intro q
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)
  · simp only [ite_eq_left hq]
    exact DLoc.measurable_eval _
  · simp only [ite_eq_right hq]
    exact DLoc.measurable_eval t

private lemma measurable_runInf_fixed (t : ℝ≥0) :
    Measurable (fun f : DLoc => runInf f t) := by
  classical
  have hfun : (fun f : DLoc => runInf f t) = fun f => ⨅ q : ℚ,
      (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then
        DLoc.eval (Real.toNNReal q) f else DLoc.eval t f) := by
    funext f
    exact runInf_eq_iInf_rat f t
  rw [hfun]
  apply Measurable.iInf
  intro q
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)
  · simp only [ite_eq_left hq]
    exact DLoc.measurable_eval _
  · simp only [ite_eq_right hq]
    exact DLoc.measurable_eval t

private lemma measurable_runSup_uncurry {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → DLoc) (hY : Measurable Y) :
    Measurable (fun p : Ω × ℝ≥0 => runSup (Y p.1) p.2) := by
  classical
  have hfun : (fun p : Ω × ℝ≥0 => runSup (Y p.1) p.2) = fun p => ⨆ q : ℚ,
      (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2 : ℝ) then
        DLoc.eval (Real.toNNReal q) (Y p.1) else DLoc.eval p.2 (Y p.1)) := by
    funext p
    exact runSup_eq_iSup_rat (Y p.1) p.2
  rw [hfun]
  apply Measurable.iSup
  intro q
  let s : Set (Ω × ℝ≥0) := {p | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2 : ℝ)}
  have hs : MeasurableSet s := by
    dsimp only [s]
    by_cases hq : 0 ≤ (q : ℝ)
    · have hset : {p : Ω × ℝ≥0 | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2 : ℝ)} =
          {p : Ω × ℝ≥0 | (q : ℝ) ≤ (p.2 : ℝ)} := by
        ext p
        simp [hq]
      rw [hset]
      exact measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd)
    · have hset : {p : Ω × ℝ≥0 | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2 : ℝ)} = ∅ := by
        ext p
        simp [hq]
      rw [hset]
      exact MeasurableSet.empty
  have h1 : Measurable (fun p : Ω × ℝ≥0 => DLoc.eval (Real.toNNReal q) (Y p.1)) :=
    (DLoc.measurable_eval (Real.toNNReal q)).comp (hY.comp measurable_fst)
  have h2 : Measurable (fun p : Ω × ℝ≥0 => DLoc.eval p.2 (Y p.1)) :=
    DLoc.measurable_eval₂.comp ((hY.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.ite hs h1 h2

private lemma measurable_runInf_uncurry {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → DLoc) (hY : Measurable Y) :
    Measurable (fun p : Ω × ℝ≥0 => runInf (Y p.1) p.2) := by
  classical
  have hfun : (fun p : Ω × ℝ≥0 => runInf (Y p.1) p.2) = fun p => ⨅ q : ℚ,
      (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2 : ℝ) then
        DLoc.eval (Real.toNNReal q) (Y p.1) else DLoc.eval p.2 (Y p.1)) := by
    funext p
    exact runInf_eq_iInf_rat (Y p.1) p.2
  rw [hfun]
  apply Measurable.iInf
  intro q
  let s : Set (Ω × ℝ≥0) := {p | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2 : ℝ)}
  have hs : MeasurableSet s := by
    dsimp only [s]
    by_cases hq : 0 ≤ (q : ℝ)
    · have hset : {p : Ω × ℝ≥0 | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2 : ℝ)} =
          {p : Ω × ℝ≥0 | (q : ℝ) ≤ (p.2 : ℝ)} := by
        ext p
        simp [hq]
      rw [hset]
      exact measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd)
    · have hset : {p : Ω × ℝ≥0 | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2 : ℝ)} = ∅ := by
        ext p
        simp [hq]
      rw [hset]
      exact MeasurableSet.empty
  have h1 : Measurable (fun p : Ω × ℝ≥0 => DLoc.eval (Real.toNNReal q) (Y p.1)) :=
    (DLoc.measurable_eval (Real.toNNReal q)).comp (hY.comp measurable_fst)
  have h2 : Measurable (fun p : Ω × ℝ≥0 => DLoc.eval p.2 (Y p.1)) :=
    DLoc.measurable_eval₂.comp ((hY.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.ite hs h1 h2

private lemma volume_eq_Ioc (K : ℝ≥0) (p : ℝ → Prop) :
    volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ p s} =
      volume {s : ℝ | s ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ p s} := by
  let A : Set ℝ := {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ p s}
  let B : Set ℝ := {s : ℝ | s ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ p s}
  have hBA : B ⊆ A := by
    intro s hs
    exact ⟨hs.1.1.le, hs.1.2, hs.2⟩
  have hAB : A ⊆ B ∪ {0} := by
    intro s hs
    by_cases hs0 : s = 0
    · exact Or.inr hs0
    · left
      exact ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2.1⟩, hs.2.2⟩
  apply le_antisymm
  · calc volume A ≤ volume (B ∪ {0}) := measure_mono hAB
      _ ≤ volume B + volume ({0} : Set ℝ) := measure_union_le B {0}
      _ = volume B := by rw [Real.volume_singleton, add_zero]
  · exact measure_mono hBA

/-- The expected occupation time of a Borel set in the plane by `(S, S - X)` equals that by
`(X - I, -I)`. -/
private lemma lintegral_volume_runSup_eq_runInf
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (K : ℝ≥0) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        (runSup (X ω) s.toNNReal,
          runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω)) ∈ A} ∂P =
      ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        (DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal,
          -runInf (X ω) s.toNNReal) ∈ A} ∂P := by
  classical
  let F : Ω × ℝ≥0 → ℝ × ℝ := fun p =>
    (runSup (X p.1) p.2, runSup (X p.1) p.2 - DLoc.eval p.2 (X p.1))
  let G : Ω × ℝ≥0 → ℝ × ℝ := fun p =>
    (DLoc.eval p.2 (X p.1) - runInf (X p.1) p.2, -runInf (X p.1) p.2)
  have hFmeas : Measurable F := by
    have hsup := measurable_runSup_uncurry X hX.measurable
    have heval : Measurable (fun p : Ω × ℝ≥0 => DLoc.eval p.2 (X p.1)) :=
      DLoc.measurable_eval₂.comp
        ((hX.measurable.comp measurable_fst).prodMk measurable_snd)
    exact hsup.prodMk (hsup.sub heval)
  have hGmeas : Measurable G := by
    have hinf := measurable_runInf_uncurry X hX.measurable
    have heval : Measurable (fun p : Ω × ℝ≥0 => DLoc.eval p.2 (X p.1)) :=
      DLoc.measurable_eval₂.comp
        ((hX.measurable.comp measurable_fst).prodMk measurable_snd)
    exact (heval.sub hinf).prodMk hinf.neg
  let Fℝ : Ω × ℝ → ℝ × ℝ := fun p => F (p.1, Real.toNNReal p.2)
  let Gℝ : Ω × ℝ → ℝ × ℝ := fun p => G (p.1, Real.toNNReal p.2)
  have hFℝ : Measurable Fℝ :=
    hFmeas.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  have hGℝ : Measurable Gℝ :=
    hGmeas.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))
  let EF : Set (Ω × ℝ) := {p | p.2 ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ Fℝ p ∈ A}
  let EG : Set (Ω × ℝ) := {p | p.2 ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ Gℝ p ∈ A}
  have hEF : MeasurableSet EF :=
    (measurable_snd measurableSet_Ioc).inter (hA.preimage hFℝ)
  have hEG : MeasurableSet EG :=
    (measurable_snd measurableSet_Ioc).inter (hA.preimage hGℝ)
  let indF : Ω × ℝ → ℝ≥0∞ := EF.indicator (fun _ => 1)
  let indG : Ω × ℝ → ℝ≥0∞ := EG.indicator (fun _ => 1)
  have hindF : Measurable indF := measurable_const.indicator hEF
  have hindG : Measurable indG := measurable_const.indicator hEG
  have hsecF (ω : Ω) : MeasurableSet {s : ℝ | (ω, s) ∈ EF} :=
    hEF.preimage (measurable_const.prodMk measurable_id)
  have hsecG (ω : Ω) : MeasurableSet {s : ℝ | (ω, s) ∈ EG} :=
    hEG.preimage (measurable_const.prodMk measurable_id)
  have hinnerF (ω : Ω) :
      ∫⁻ s, indF (ω, s) ∂volume =
        volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ Fℝ (ω, s) ∈ A} := by
    calc
      ∫⁻ s, indF (ω, s) ∂volume
          = ∫⁻ s, ({s : ℝ | (ω, s) ∈ EF}).indicator (1 : ℝ → ℝ≥0∞) s ∂volume := by
              apply lintegral_congr
              intro s
              by_cases hmem : (ω, s) ∈ EF <;> simp [indF, hmem]
      _ = volume {s : ℝ | (ω, s) ∈ EF} :=
              lintegral_indicator_one (μ := volume) (hsecF ω)
      _ = volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ Fℝ (ω, s) ∈ A} := by
              have hset : {s : ℝ | (ω, s) ∈ EF} =
                  {s : ℝ | s ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ Fℝ (ω, s) ∈ A} := rfl
              rw [hset, volume_eq_Ioc]
  have hinnerG (ω : Ω) :
      ∫⁻ s, indG (ω, s) ∂volume =
        volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ Gℝ (ω, s) ∈ A} := by
    calc
      ∫⁻ s, indG (ω, s) ∂volume
          = ∫⁻ s, ({s : ℝ | (ω, s) ∈ EG}).indicator (1 : ℝ → ℝ≥0∞) s ∂volume := by
              apply lintegral_congr
              intro s
              by_cases hmem : (ω, s) ∈ EG <;> simp [indG, hmem]
      _ = volume {s : ℝ | (ω, s) ∈ EG} :=
              lintegral_indicator_one (μ := volume) (hsecG ω)
      _ = volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ Gℝ (ω, s) ∈ A} := by
              have hset : {s : ℝ | (ω, s) ∈ EG} =
                  {s : ℝ | s ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ Gℝ (ω, s) ∈ A} := rfl
              rw [hset, volume_eq_Ioc]
  have hlaw (t : ℝ≥0) :
      P.map (fun ω => (runSup (X ω) t, runSup (X ω) t - DLoc.eval t (X ω))) =
        P.map (fun ω => (DLoc.eval t (X ω) - runInf (X ω) t, -runInf (X ω) t)) := by
    have h := hX.map_iSup_eq_map_iInf hT t
    have hf : (fun ω => ((⨆ u, DLoc.restrict t (X ω) u),
        (⨆ u, DLoc.restrict t (X ω) u) - DLoc.eval t (X ω))) =
        fun ω => (runSup (X ω) t, runSup (X ω) t - DLoc.eval t (X ω)) := by
      funext ω
      rw [ciSup_restrict_eq_runSup]
    have hg : (fun ω => (DLoc.eval t (X ω) - (⨅ u, DLoc.restrict t (X ω) u),
        -(⨅ u, DLoc.restrict t (X ω) u))) =
        fun ω => (DLoc.eval t (X ω) - runInf (X ω) t, -runInf (X ω) t) := by
      funext ω
      rw [ciInf_restrict_eq_runInf]
    rw [hf, hg] at h
    exact h
  have hinner_eq (s : ℝ) :
      ∫⁻ ω, indF (ω, s) ∂P = ∫⁻ ω, indG (ω, s) ∂P := by
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (K : ℝ)
    · let t : ℝ≥0 := Real.toNNReal s
      have hFs : Measurable (fun ω : Ω => Fℝ (ω, s)) :=
        hFℝ.comp (measurable_id.prodMk measurable_const)
      have hGs : Measurable (fun ω : Ω => Gℝ (ω, s)) :=
        hGℝ.comp (measurable_id.prodMk measurable_const)
      have hsecF' : MeasurableSet {ω : Ω | Fℝ (ω, s) ∈ A} := hA.preimage hFs
      have hsecG' : MeasurableSet {ω : Ω | Gℝ (ω, s) ∈ A} := hA.preimage hGs
      have h1 : ∫⁻ ω, indF (ω, s) ∂P = P {ω : Ω | Fℝ (ω, s) ∈ A} := by
        calc
          ∫⁻ ω, indF (ω, s) ∂P
              = ∫⁻ ω, ({ω : Ω | Fℝ (ω, s) ∈ A}).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
                  apply lintegral_congr
                  intro ω
                  have hmem : (ω, s) ∈ EF ↔ Fℝ (ω, s) ∈ A := by
                    change (s ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ Fℝ (ω, s) ∈ A) ↔
                      Fℝ (ω, s) ∈ A
                    rw [and_iff_right hs]
                  by_cases hA' : Fℝ (ω, s) ∈ A <;> simp [indF, hmem, hA']
          _ = P {ω : Ω | Fℝ (ω, s) ∈ A} :=
                  lintegral_indicator_one (μ := P) hsecF'
      have h2 : ∫⁻ ω, indG (ω, s) ∂P = P {ω : Ω | Gℝ (ω, s) ∈ A} := by
        calc
          ∫⁻ ω, indG (ω, s) ∂P
              = ∫⁻ ω, ({ω : Ω | Gℝ (ω, s) ∈ A}).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
                  apply lintegral_congr
                  intro ω
                  have hmem : (ω, s) ∈ EG ↔ Gℝ (ω, s) ∈ A := by
                    change (s ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ Gℝ (ω, s) ∈ A) ↔
                      Gℝ (ω, s) ∈ A
                    rw [and_iff_right hs]
                  by_cases hA' : Gℝ (ω, s) ∈ A <;> simp [indG, hmem, hA']
          _ = P {ω : Ω | Gℝ (ω, s) ∈ A} :=
                  lintegral_indicator_one (μ := P) hsecG'
      rw [h1, h2]
      have hFseq : (fun ω : Ω => Fℝ (ω, s)) =
          fun ω => (runSup (X ω) t, runSup (X ω) t - DLoc.eval t (X ω)) := rfl
      have hGseq : (fun ω : Ω => Gℝ (ω, s)) =
          fun ω => (DLoc.eval t (X ω) - runInf (X ω) t, -runInf (X ω) t) := rfl
      calc
        P {ω : Ω | Fℝ (ω, s) ∈ A}
            = P ((fun ω : Ω => Fℝ (ω, s)) ⁻¹' A) := rfl
        _ = (P.map (fun ω : Ω => Fℝ (ω, s))) A :=
              (Measure.map_apply hFs hA).symm
        _ = (P.map (fun ω : Ω => Gℝ (ω, s))) A := by
              rw [hFseq, hGseq, hlaw t]
        _ = P ((fun ω : Ω => Gℝ (ω, s)) ⁻¹' A) :=
              Measure.map_apply hGs hA
        _ = P {ω : Ω | Gℝ (ω, s) ∈ A} := rfl
    · have h0 : ∀ ω : Ω, indF (ω, s) = 0 := by
        intro ω
        have hnot : (ω, s) ∉ EF := fun hmem => hs hmem.1
        simp [indF, hnot]
      have h0' : ∀ ω : Ω, indG (ω, s) = 0 := by
        intro ω
        have hnot : (ω, s) ∉ EG := fun hmem => hs hmem.1
        simp [indG, hnot]
      simp only [h0, h0', lintegral_zero]
  calc
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        (runSup (X ω) s.toNNReal,
          runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω)) ∈ A} ∂P
        = ∫⁻ ω, ∫⁻ s, indF (ω, s) ∂volume ∂P := by
          apply lintegral_congr
          intro ω
          rw [← hinnerF ω]
    _ = ∫⁻ s, ∫⁻ ω, indF (ω, s) ∂P ∂volume :=
          lintegral_lintegral_swap (μ := P) (ν := volume)
            (f := fun ω s => indF (ω, s)) hindF.aemeasurable
    _ = ∫⁻ s, ∫⁻ ω, indG (ω, s) ∂P ∂volume := by
          apply lintegral_congr
          intro s
          exact hinner_eq s
    _ = ∫⁻ ω, ∫⁻ s, indG (ω, s) ∂volume ∂P :=
          (lintegral_lintegral_swap (μ := P) (ν := volume)
            (f := fun ω s => indG (ω, s)) hindG.aemeasurable).symm
    _ = ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        (DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal,
          -runInf (X ω) s.toNNReal) ∈ A} ∂P := by
          apply lintegral_congr
          intro ω
          rw [← hinnerG ω]

private lemma lintegral_volume_runSup_mem_Ioc_le
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {l a b : ℝ} (hl : 0 < l) (hψ : 0 < T.psi l) (ha : 0 ≤ a) (hab : a < b)
    (y : ℝ) (K : ℝ≥0) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ y ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Ioc a b} ∂P ≤
      ENNReal.ofReal (Real.exp (l * y) * (Real.exp (l * (b - a)) - 1) / T.psi l) *
        P {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -a} := by
  have hA : MeasurableSet (Set.Iic y ×ˢ Set.Ioc a b) :=
    measurableSet_Iic.prod measurableSet_Ioc
  have hEq := lintegral_volume_runSup_eq_runInf hT hX K hA
  have hleft : (∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
      (runSup (X ω) s.toNNReal,
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω)) ∈
          Set.Iic y ×ˢ Set.Ioc a b} ∂P) =
      ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ y ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Ioc a b} ∂P := by
    apply lintegral_congr
    intro ω
    apply congrArg volume
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic, Set.mem_Ioc]
  have hright : (∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
      (DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal,
        -runInf (X ω) s.toNNReal) ∈ Set.Iic y ×ˢ Set.Ioc a b} ∂P) =
      ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        -runInf (X ω) s.toNNReal ∈ Set.Ioc a b ∧
        DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ y} ∂P := by
    apply lintegral_congr
    intro ω
    apply congrArg volume
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic, Set.mem_Ioc]
    tauto
  rw [← hleft, hEq, hright]
  exact lintegral_volume_runInf_mem_Ioc_le hT hX hl hψ ha hab y K

private lemma lintegral_volume_runSup_mem_Icc_le
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {l b : ℝ} (hl : 0 < l) (hψ : 0 < T.psi l) (hb : 0 < b)
    (y : ℝ) (K : ℝ≥0) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ y ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc 0 b} ∂P ≤
      ENNReal.ofReal (Real.exp (l * y) * (Real.exp (l * b) - 1) / T.psi l) := by
  have hA : MeasurableSet (Set.Iic y ×ˢ Set.Icc (0 : ℝ) b) :=
    measurableSet_Iic.prod measurableSet_Icc
  have hEq := lintegral_volume_runSup_eq_runInf hT hX K hA
  have hleft : (∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
      (runSup (X ω) s.toNNReal,
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω)) ∈
          Set.Iic y ×ˢ Set.Icc (0 : ℝ) b} ∂P) =
      ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ y ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc 0 b} ∂P := by
    apply lintegral_congr
    intro ω
    apply congrArg volume
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
  have hright : (∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
      (DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal,
        -runInf (X ω) s.toNNReal) ∈ Set.Iic y ×ˢ Set.Icc (0 : ℝ) b} ∂P) =
      ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        -runInf (X ω) s.toNNReal ∈ Set.Icc 0 b ∧
        DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ y} ∂P := by
    apply lintegral_congr
    intro ω
    apply congrArg volume
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
    tauto
  rw [← hleft, hEq, hright]
  exact lintegral_volume_runInf_mem_Icc_le hT hX hl hψ hb y K

private lemma exp_sub_one_le_exp_mul {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    Real.exp u - 1 ≤ Real.exp 2 * u := by
  have hconv : Real.exp u ≤ (1 - u / 2) * Real.exp 0 + (u / 2) * Real.exp 2 := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
      (by linarith) (by linarith) (by ring : (1 - u / 2) + u / 2 = 1)
    have harg : (1 - u / 2) * 0 + u / 2 * 2 = u := by ring
    simpa [harg, smul_eq_mul] using h
  rw [Real.exp_zero, mul_one] at hconv
  nlinarith [Real.exp_pos 2, hu0]

private lemma exp_coeff_le_linear {ψ x c d δ : ℝ} (hx : 0 < x) (hψ : 0 < ψ)
    (hd : d - c ≤ x) (hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 2 * (d - c)) :
    Real.exp (x⁻¹ * x) * (Real.exp (x⁻¹ * δ) - 1) / ψ ≤
      2 * Real.exp 3 * (d - c) / (x * ψ) := by
  have hlx : x⁻¹ * x = 1 := by field_simp [ne_of_gt hx]
  have hmul0 : 0 ≤ x⁻¹ * δ := mul_nonneg (inv_pos.mpr hx).le hδ0
  have hmul2 : x⁻¹ * δ ≤ 2 := by
    have h : x⁻¹ * δ ≤ 2 * (d - c) / x := by
      have h' : x⁻¹ * δ ≤ x⁻¹ * (2 * (d - c)) :=
        mul_le_mul_of_nonneg_left hδ2 (inv_pos.mpr hx).le
      have h2 : x⁻¹ * (2 * (d - c)) = 2 * (d - c) / x := by ring
      rwa [h2] at h'
    have hr2 : 2 * (d - c) / x ≤ 2 := by
      rw [mul_div_assoc]
      linarith [(div_le_one hx).mpr hd]
    exact h.trans hr2
  have hexp : Real.exp (x⁻¹ * δ) - 1 ≤ Real.exp 2 * (x⁻¹ * δ) :=
    exp_sub_one_le_exp_mul hmul0 hmul2
  have hδle : x⁻¹ * δ ≤ 2 * (d - c) / x := by
    have h : x⁻¹ * δ ≤ x⁻¹ * (2 * (d - c)) :=
      mul_le_mul_of_nonneg_left hδ2 (inv_pos.mpr hx).le
    have h2 : x⁻¹ * (2 * (d - c)) = 2 * (d - c) / x := by ring
    rwa [h2] at h
  rw [hlx]
  calc Real.exp 1 * (Real.exp (x⁻¹ * δ) - 1) / ψ
      ≤ Real.exp 1 * (Real.exp 2 * (x⁻¹ * δ)) / ψ := by
        apply div_le_div_of_nonneg_right _ hψ.le
        apply mul_le_mul_of_nonneg_left hexp (Real.exp_pos 1).le
    _ ≤ Real.exp 1 * (Real.exp 2 * (2 * (d - c) / x)) / ψ := by
        apply div_le_div_of_nonneg_right _ hψ.le
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
        exact mul_le_mul_of_nonneg_left hδle (Real.exp_pos 2).le
    _ = 2 * Real.exp 3 * (d - c) / (x * ψ) := by
        have hxne : x ≠ 0 := ne_of_gt hx
        have hψne : ψ ≠ 0 := ne_of_gt hψ
        have h3 : Real.exp 1 * Real.exp 2 = Real.exp 3 := by
          rw [← Real.exp_add]
          norm_num
        field_simp [hxne, hψne]
        rw [h3]
        ring

private lemma lintegral_volume_runSup_Ioc_short_le
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {x : ℝ} (hx : 0 < x) (hψ : 0 < T.psi x⁻¹)
    {c d : ℝ} (hcd : c < d) (hd : d - c ≤ x) (h2c : 0 ≤ 2 * c - d)
    (K : ℝ≥0) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P ≤
      ENNReal.ofReal (2 * Real.exp 3 * (d - c) / (x * T.psi x⁻¹)) *
        P {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -(2 * c - d)} := by
  let l : ℝ := x⁻¹
  have hl : 0 < l := inv_pos.mpr hx
  have hlψ : 0 < T.psi l := hψ
  let a : ℝ := 2 * c - d
  have ha : 0 ≤ a := h2c
  have hab : a < d := by
    dsimp only [a]
    linarith
  have hac : a < c := by
    dsimp only [a]
    linarith
  have hsub : (∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P)
      ≤ ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Ioc a d} ∂P := by
    apply lintegral_mono
    intro ω
    apply measure_mono
    intro s hs
    rcases hs with ⟨hs0, hsK, hsup, hIcc⟩
    exact ⟨hs0, hsK, hsup, lt_of_lt_of_le hac hIcc.1, hIcc.2⟩
  have hbound := lintegral_volume_runSup_mem_Ioc_le hT hX
    (a := a) (b := d) (l := l) (y := x) hl hlψ ha hab K
  have hδ0 : 0 ≤ d - a := by dsimp only [a]; linarith
  have hδ2 : d - a ≤ 2 * (d - c) := by
    dsimp only [a]
    linarith
  have hcoef : Real.exp (l * x) * (Real.exp (l * (d - a)) - 1) / T.psi l
      ≤ 2 * Real.exp 3 * (d - c) / (x * T.psi l) :=
    exp_coeff_le_linear hx hlψ hd hδ0 hδ2
  calc
    (∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P)
        ≤ ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
            runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Ioc a d} ∂P := hsub
    _ ≤ ENNReal.ofReal (Real.exp (l * x) * (Real.exp (l * (d - a)) - 1) / T.psi l) *
          P {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -a} := hbound
    _ ≤ ENNReal.ofReal (2 * Real.exp 3 * (d - c) / (x * T.psi l)) *
          P {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -a} := by
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _

private lemma lintegral_volume_runSup_Icc_short_le
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {x : ℝ} (hx : 0 < x) (hψ : 0 < T.psi x⁻¹)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d - c ≤ x) (h2c : 2 * c - d < 0)
    (K : ℝ≥0) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P ≤
      ENNReal.ofReal (2 * Real.exp 3 * (d - c) / (x * T.psi x⁻¹)) := by
  let l : ℝ := x⁻¹
  have hl : 0 < l := inv_pos.mpr hx
  have hlψ : 0 < T.psi l := hψ
  have hdpos : 0 < d := by linarith
  have hdle : d ≤ 2 * (d - c) := by linarith
  have hsub : (∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P)
      ≤ ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc 0 d} ∂P := by
    apply lintegral_mono
    intro ω
    apply measure_mono
    intro s hs
    rcases hs with ⟨hs0, hsK, hsup, hIcc⟩
    exact ⟨hs0, hsK, hsup, hc.trans hIcc.1, hIcc.2⟩
  have hbound := lintegral_volume_runSup_mem_Icc_le hT hX
    (b := d) (l := l) (y := x) hl hlψ hdpos K
  have hδ0 : 0 ≤ d := hdpos.le
  have hδ2 : d ≤ 2 * (d - c) := hdle
  have hcoef : Real.exp (l * x) * (Real.exp (l * d) - 1) / T.psi l
      ≤ 2 * Real.exp 3 * (d - c) / (x * T.psi l) :=
    exp_coeff_le_linear hx hlψ hd hδ0 hδ2
  calc
    (∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P)
        ≤ ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
            runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc 0 d} ∂P := hsub
    _ ≤ ENNReal.ofReal (Real.exp (l * x) * (Real.exp (l * d) - 1) / T.psi l) := hbound
    _ ≤ ENNReal.ofReal (2 * Real.exp 3 * (d - c) / (x * T.psi l)) :=
        ENNReal.ofReal_le_ofReal hcoef


omit [IsProbabilityMeasure P] in
private lemma measurable_runSup_pair (hX : IsLevyProcess T X P) :
    Measurable (fun p : Ω × ℝ =>
      (runSup (X p.1) p.2.toNNReal,
        runSup (X p.1) p.2.toNNReal - DLoc.eval p.2.toNNReal (X p.1))) := by
  have hsup := measurable_runSup_uncurry X hX.measurable
  have heval : Measurable (fun p : Ω × ℝ≥0 => DLoc.eval p.2 (X p.1)) :=
    DLoc.measurable_eval₂.comp ((hX.measurable.comp measurable_fst).prodMk measurable_snd)
  have hpair : Measurable (fun q : Ω × ℝ≥0 =>
      (runSup (X q.1) q.2, runSup (X q.1) q.2 - DLoc.eval q.2 (X q.1))) :=
    hsup.prodMk (hsup.sub heval)
  exact hpair.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))

omit [IsProbabilityMeasure P] in
private lemma measurable_volume_runSup_mem (hX : IsLevyProcess T X P) (K : ℝ≥0)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω : Ω => volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
      (runSup (X ω) s.toNNReal,
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω)) ∈ A}) := by
  let F : Ω × ℝ → ℝ × ℝ := fun p =>
    (runSup (X p.1) p.2.toNNReal,
      runSup (X p.1) p.2.toNNReal - DLoc.eval p.2.toNNReal (X p.1))
  have hF : Measurable F := measurable_runSup_pair hX
  let E : Set (Ω × ℝ) := {p | p.2 ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ F p ∈ A}
  have hE : MeasurableSet E :=
    (measurable_snd measurableSet_Ioc).inter (hA.preimage hF)
  let ind : Ω × ℝ → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hind : Measurable ind := measurable_const.indicator hE
  have hmeas : Measurable (fun ω : Ω => ∫⁻ s, ind (ω, s) ∂volume) :=
    hind.lintegral_prod_right'
  have hEq : (fun ω : Ω => volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ F (ω, s) ∈ A}) =
      fun ω => ∫⁻ s, ind (ω, s) ∂volume := by
    funext ω
    calc volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ F (ω, s) ∈ A}
        = volume {s : ℝ | s ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ F (ω, s) ∈ A} :=
            volume_eq_Ioc K (fun s => F (ω, s) ∈ A)
      _ = volume {s : ℝ | (ω, s) ∈ E} := rfl
      _ = ∫⁻ s, ind (ω, s) ∂volume := by
            have hsec : MeasurableSet {s : ℝ | (ω, s) ∈ E} :=
              hE.preimage (measurable_const.prodMk measurable_id)
            rw [← lintegral_indicator_one (μ := volume) hsec]
            apply lintegral_congr
            intro s
            by_cases hmem : (ω, s) ∈ E <;> simp [ind, hmem]
  rw [hEq]
  exact hmeas

omit [IsProbabilityMeasure P] in
private lemma lintegral_volume_runSup_Icc_union_le
    (hX : IsLevyProcess T X P) (K : ℝ≥0) {x c d : ℝ} (n : ℕ)
    (hx : 0 < x) (hcd : c < d) (hcover : d ≤ c + n * x) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P ≤
      ∑ j ∈ Finset.range n,
        ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
          runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
            Set.Icc (c + j * x) (c + (j + 1) * x)} ∂P := by
  classical
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hcover
    linarith
  have hset_cover : ∀ ω : Ω,
      {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ⊆
      ⋃ j ∈ Finset.range n, {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
          Set.Icc (c + j * x) (c + (j + 1) * x)} := by
    intro ω s hs
    rcases hs with ⟨hs0, hsK, hsup, hIcc⟩
    have hylow : c ≤ runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) := hIcc.1
    have hyhigh : runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ≤ d := hIcc.2
    let y : ℝ := runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω)
    let j : ℕ := min (Nat.floor ((y - c) / x)) (n - 1)
    have hjmem : j ∈ Finset.range n := Finset.mem_range.mpr (by
      have : j ≤ n - 1 := min_le_right _ _
      omega)
    refine Set.mem_iUnion₂.mpr ⟨j, hjmem, ?_⟩
    have hylow' : c + j * x ≤ y := by
      have h1 : (j : ℝ) ≤ (y - c) / x := by
        have hfloor : ((Nat.floor ((y - c) / x) : ℕ) : ℝ) ≤ (y - c) / x :=
          Nat.floor_le (div_nonneg (sub_nonneg.mpr hylow) hx.le)
        have hjle : (j : ℝ) ≤ ((Nat.floor ((y - c) / x) : ℕ) : ℝ) := by
          exact_mod_cast min_le_left (Nat.floor ((y - c) / x)) (n - 1)
        exact hjle.trans hfloor
      have hmul : j * x ≤ (y - c) / x * x := mul_le_mul_of_nonneg_right h1 hx.le
      rw [div_mul_cancel₀ _ (ne_of_gt hx)] at hmul
      linarith
    have hyhigh' : y ≤ c + (j + 1) * x := by
      by_cases hmin : Nat.floor ((y - c) / x) ≤ n - 1
      · have hj : j = Nat.floor ((y - c) / x) := min_eq_left hmin
        have hlt := Nat.lt_floor_add_one ((y - c) / x)
        have hlt' : (y - c) / x < ((j + 1 : ℕ) : ℝ) := by
          rw [hj]
          exact_mod_cast hlt
        have hmul : (y - c) / x * x < ((j + 1 : ℕ) : ℝ) * x :=
          mul_lt_mul_of_pos_right hlt' hx
        rw [div_mul_cancel₀ _ (ne_of_gt hx)] at hmul
        have hcast : (((j + 1 : ℕ) : ℝ)) * x = (j : ℝ) * x + x := by push_cast; ring
        linarith
      · have hlt : n - 1 < Nat.floor ((y - c) / x) := by omega
        have hj : j = n - 1 := min_eq_right (le_of_lt hlt)
        have hcast2 : (j : ℝ) + 1 = (n : ℝ) := by
          rw [hj]
          norm_cast
          omega
        have hle : y ≤ c + (n : ℝ) * x := by linarith [hcover, hyhigh]
        have hceq : c + ((j : ℝ) + 1) * x = c + (n : ℝ) * x := by rw [hcast2]
        linarith
    exact ⟨hs0, hsK, hsup, hylow', hyhigh'⟩
  have hmeas_j (j : ℕ) : Measurable (fun ω : Ω => volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
      runSup (X ω) s.toNNReal ≤ x ∧
      runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
        Set.Icc (c + j * x) (c + (j + 1) * x)}) := by
    have hA : MeasurableSet (Set.Iic x ×ˢ Set.Icc (c + j * x) (c + (j + 1) * x)) :=
      measurableSet_Iic.prod measurableSet_Icc
    simpa only [Set.mem_prod, Set.mem_Iic, Set.mem_Icc] using
      measurable_volume_runSup_mem hX K hA
  calc
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P
        ≤ ∫⁻ ω, volume (⋃ j ∈ Finset.range n,
            {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
              runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
                Set.Icc (c + j * x) (c + (j + 1) * x)}) ∂P :=
          lintegral_mono fun ω => measure_mono (hset_cover ω)
    _ ≤ ∫⁻ ω, ∑ j ∈ Finset.range n,
          volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
            runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
              Set.Icc (c + j * x) (c + (j + 1) * x)} ∂P := by
          apply lintegral_mono
          intro ω
          exact measure_biUnion_finset_le _ _
    _ = ∑ j ∈ Finset.range n,
          ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
            runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
              Set.Icc (c + j * x) (c + (j + 1) * x)} ∂P := by
          rw [lintegral_finsetSum]
          intro j _
          exact hmeas_j j

private lemma lintegral_volume_runSup_short_le
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {x c d : ℝ} (hx : 0 < x) (hψ : 0 < T.psi x⁻¹)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d - c ≤ x) (K : ℝ≥0) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
        runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P ≤
      ENNReal.ofReal (2 * Real.exp 3 * (d - c) / (x * T.psi x⁻¹)) := by
  by_cases h2c : 0 ≤ 2 * c - d
  · have h := lintegral_volume_runSup_Ioc_short_le hT hX hx hψ hcd hd h2c K
    refine h.trans ?_
    calc ENNReal.ofReal (2 * Real.exp 3 * (d - c) / (x * T.psi x⁻¹)) *
          P {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -(2 * c - d)}
        ≤ ENNReal.ofReal (2 * Real.exp 3 * (d - c) / (x * T.psi x⁻¹)) * 1 :=
            mul_le_mul_right prob_le_one _
      _ = ENNReal.ofReal (2 * Real.exp 3 * (d - c) / (x * T.psi x⁻¹)) := by rw [mul_one]
  · exact lintegral_volume_runSup_Icc_short_le hT hX hx hψ hc hcd hd (lt_of_not_ge h2c) K


/-- The mean time spent by `S - X` in `[c, d]` while the running supremum `S` is at most `x` is at
most a constant times `(d - c) / (x ψ(1/x))`, for small `x`. -/
theorem exists_lintegral_volume_runSup_le (hT : T.Admissible) (hX : IsLevyProcess T X P) :
    ∃ C₀ x₁ : ℝ, 0 < C₀ ∧ 0 < x₁ ∧
      ∀ x : ℝ, 0 < x → x ≤ x₁ → ∀ (K : ℝ≥0) (c d : ℝ), 0 ≤ c → c < d →
        ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
            runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Icc c d} ∂P ≤
          ENNReal.ofReal (C₀ * (d - c) / (x * T.psi x⁻¹)) := by
  obtain ⟨L, hL1, hψpos, -⟩ := exists_psi_pos_strictMonoOn hT
  have hLpos : 0 < L := by linarith
  refine ⟨4 * Real.exp 3, L⁻¹, by positivity, inv_pos.mpr hLpos, ?_⟩
  intro x hx hx1 K c d hc hcd
  have hψ : 0 < T.psi x⁻¹ := by
    apply hψpos (x⁻¹)
    have hxL : x * L ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hx1 hLpos.le
      rwa [inv_mul_cancel₀ (ne_of_gt hLpos)] at h
    rw [← one_div]
    exact (le_div_iff₀ hx).mpr (by simpa [mul_comm] using hxL)
  by_cases hd : d - c ≤ x
  · refine (lintegral_volume_runSup_short_le hT hX hx hψ hc hcd hd K).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 < x * T.psi x⁻¹ := mul_pos hx hψ
    have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd.le
    have hcoef : 2 * Real.exp 3 * (d - c) ≤ 4 * Real.exp 3 * (d - c) := by
      nlinarith [Real.exp_pos 3]
    exact div_le_div_of_nonneg_right hcoef hpos.le
  · have hgt : x < d - c := lt_of_not_ge hd
    let n : ℕ := Nat.ceil ((d - c) / x)
    have hcover : d ≤ c + (n : ℝ) * x := by
      have hle : (d - c) / x ≤ (n : ℝ) := Nat.le_ceil _
      have hmul : (d - c) / x * x ≤ (n : ℝ) * x :=
        mul_le_mul_of_nonneg_right hle hx.le
      rw [div_mul_cancel₀ _ (ne_of_gt hx)] at hmul
      linarith
    have hunion := lintegral_volume_runSup_Icc_union_le hX K n hx hcd hcover
    have hsum_le : ∑ j ∈ Finset.range n,
        (∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
          runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
            Set.Icc (c + j * x) (c + (j + 1) * x)} ∂P)
        ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) := by
      apply Finset.sum_le_sum
      intro j _
      have hcj : 0 ≤ c + (j : ℝ) * x := by
        have : 0 ≤ (j : ℝ) * x := mul_nonneg (Nat.cast_nonneg j) hx.le
        linarith
      have hcdj : c + (j : ℝ) * x < c + (j + 1) * x := by
        have : (0 : ℝ) < x := hx
        linarith
      have hdj : (c + (j + 1) * x) - (c + (j : ℝ) * x) ≤ x := by
        linarith
      have hshort := lintegral_volume_runSup_short_le hT hX hx hψ hcj hcdj hdj K
      have hcoef : 2 * Real.exp 3 * ((c + (j + 1) * x) - (c + (j : ℝ) * x)) /
          (x * T.psi x⁻¹) = 2 * Real.exp 3 / T.psi x⁻¹ := by
        have hsub : (c + (j + 1) * x) - (c + (j : ℝ) * x) = x := by
          ring
        rw [hsub]
        field_simp [ne_of_gt hx, ne_of_gt hψ]
      rw [hcoef] at hshort
      exact hshort
    have hconst : ∑ _j ∈ Finset.range n, ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹)
        = (n : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    have hnle : (n : ℝ) ≤ 2 * (d - c) / x := by
      have hceil : (n : ℝ) < (d - c) / x + 1 := by
        have := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hcd.le) hx.le)
        simpa [n] using this
      have hratio : 1 < (d - c) / x := (one_lt_div hx).mpr hgt
      have hnle' : (n : ℝ) ≤ 2 * ((d - c) / x) := by linarith
      rwa [mul_div_assoc]
    calc
      ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
          runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈ Set.Icc c d} ∂P
          ≤ ∑ j ∈ Finset.range n,
              ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x ∧
                runSup (X ω) s.toNNReal - DLoc.eval s.toNNReal (X ω) ∈
                  Set.Icc (c + j * x) (c + (j + 1) * x)} ∂P := hunion
      _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) := hsum_le
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) := hconst
      _ ≤ ENNReal.ofReal (4 * Real.exp 3 * (d - c) / (x * T.psi x⁻¹)) := by
          rw [← ENNReal.ofReal_natCast n]
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          apply ENNReal.ofReal_le_ofReal
          have hC : 0 < 2 * Real.exp 3 / T.psi x⁻¹ := by positivity
          have hmul := mul_le_mul_of_nonneg_right hnle hC.le
          have heq : (2 * (d - c) / x) * (2 * Real.exp 3 / T.psi x⁻¹)
              = 4 * Real.exp 3 * (d - c) / (x * T.psi x⁻¹) := by
            field_simp [ne_of_gt hx, ne_of_gt hψ]
            ring
          rwa [heq] at hmul

omit [IsProbabilityMeasure P] in
private lemma measurable_runInf_pair (hX : IsLevyProcess T X P) :
    Measurable (fun p : Ω × ℝ =>
      (DLoc.eval p.2.toNNReal (X p.1) - runInf (X p.1) p.2.toNNReal,
        -runInf (X p.1) p.2.toNNReal)) := by
  have hinf := measurable_runInf_uncurry X hX.measurable
  have heval : Measurable (fun p : Ω × ℝ≥0 => DLoc.eval p.2 (X p.1)) :=
    DLoc.measurable_eval₂.comp ((hX.measurable.comp measurable_fst).prodMk measurable_snd)
  have hpair : Measurable (fun q : Ω × ℝ≥0 =>
      (DLoc.eval q.2 (X q.1) - runInf (X q.1) q.2, -runInf (X q.1) q.2)) :=
    (heval.sub hinf).prodMk hinf.neg
  exact hpair.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))

omit [IsProbabilityMeasure P] in
private lemma measurable_volume_runInf_mem (hX : IsLevyProcess T X P) (K : ℝ≥0)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω : Ω => volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
      (DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal,
        -runInf (X ω) s.toNNReal) ∈ A}) := by
  let F : Ω × ℝ → ℝ × ℝ := fun p =>
    (DLoc.eval p.2.toNNReal (X p.1) - runInf (X p.1) p.2.toNNReal,
      -runInf (X p.1) p.2.toNNReal)
  have hF : Measurable F := measurable_runInf_pair hX
  let E : Set (Ω × ℝ) := {p | p.2 ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ F p ∈ A}
  have hE : MeasurableSet E :=
    (measurable_snd measurableSet_Ioc).inter (hA.preimage hF)
  let ind : Ω × ℝ → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hind : Measurable ind := measurable_const.indicator hE
  have hmeas : Measurable (fun ω : Ω => ∫⁻ s, ind (ω, s) ∂volume) :=
    hind.lintegral_prod_right'
  have hEq : (fun ω : Ω => volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ F (ω, s) ∈ A}) =
      fun ω => ∫⁻ s, ind (ω, s) ∂volume := by
    funext ω
    calc volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ F (ω, s) ∈ A}
        = volume {s : ℝ | s ∈ Set.Ioc (0 : ℝ) (K : ℝ) ∧ F (ω, s) ∈ A} :=
            volume_eq_Ioc K (fun s => F (ω, s) ∈ A)
      _ = volume {s : ℝ | (ω, s) ∈ E} := rfl
      _ = ∫⁻ s, ind (ω, s) ∂volume := by
            have hsec : MeasurableSet {s : ℝ | (ω, s) ∈ E} :=
              hE.preimage (measurable_const.prodMk measurable_id)
            rw [← lintegral_indicator_one (μ := volume) hsec]
            apply lintegral_congr
            intro s
            by_cases hmem : (ω, s) ∈ E <;> simp [ind, hmem]
  rw [hEq]
  exact hmeas

private lemma lintegral_volume_runSup_le_runInf
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (K : ℝ≥0) {x : ℝ} :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x} ∂P =
      ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ∂P := by
  have hA : MeasurableSet (Set.Iic x ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  have h := lintegral_volume_runSup_eq_runInf hT hX K hA
  simpa only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true] using h

omit [IsProbabilityMeasure P] in
private lemma lintegral_volume_runInf_le_tsum (hX : IsLevyProcess T X P) (K : ℝ≥0)
    {x : ℝ} (hx : 0 < x) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ∂P ≤
      ∑' j : ℕ, ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        -runInf (X ω) s.toNNReal ∈ Set.Icc ((j : ℝ) * x) (((j : ℝ) + 1) * x) ∧
        DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ∂P := by
  let S : Ω → Set ℝ := fun ω => {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
    DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x}
  let A : ℕ → Ω → Set ℝ := fun j ω => {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
    -runInf (X ω) s.toNNReal ∈ Set.Icc ((j : ℝ) * x) (((j : ℝ) + 1) * x) ∧
    DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x}
  change ∫⁻ ω, volume (S ω) ∂P ≤ ∑' j : ℕ, ∫⁻ ω, volume (A j ω) ∂P
  have hcover : ∀ᵐ ω ∂P, S ω ⊆ ⋃ j : ℕ, A j ω := by
    filter_upwards [hX.start] with ω hω
    intro s hs
    rcases hs with ⟨hs0, hsK, hdraw⟩
    let y : ℝ := -runInf (X ω) s.toNNReal
    have hy0 : 0 ≤ y := by
      have hle : runInf (X ω) s.toNNReal ≤ DLoc.eval 0 (X ω) :=
        runInf_le_eval_occ (X ω) (bot_le : (0 : ℝ≥0) ≤ s.toNNReal)
      rw [hω] at hle
      dsimp only [y]
      linarith
    let j : ℕ := Nat.floor (y / x)
    have h1 : (j : ℝ) * x ≤ y := by
      have hfloor : (j : ℝ) ≤ y / x := Nat.floor_le (div_nonneg hy0 hx.le)
      have hmul := mul_le_mul_of_nonneg_right hfloor hx.le
      rw [div_mul_cancel₀ _ (ne_of_gt hx)] at hmul
      exact hmul
    have h2 : y ≤ ((j : ℝ) + 1) * x := by
      have hlt : y / x < (j : ℝ) + 1 := by
        simpa [j] using Nat.lt_floor_add_one (y / x)
      have hmul := mul_lt_mul_of_pos_right hlt hx
      rw [div_mul_cancel₀ _ (ne_of_gt hx)] at hmul
      linarith
    have hmem : s ∈ A j ω := by
      refine ⟨hs0, hsK, ?_, hdraw⟩
      exact ⟨h1, h2⟩
    exact Set.mem_iUnion.mpr ⟨j, hmem⟩
  have hmeas (j : ℕ) : Measurable (fun ω : Ω => volume (A j ω)) := by
    have hA : MeasurableSet (Set.Iic x ×ˢ Set.Icc ((j : ℝ) * x) (((j : ℝ) + 1) * x)) :=
      measurableSet_Iic.prod measurableSet_Icc
    simpa only [A, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic, Set.mem_Icc, and_comm] using
      measurable_volume_runInf_mem hX K hA
  have hae : ∀ᵐ ω ∂P, volume (S ω) ≤ ∑' j : ℕ, volume (A j ω) := by
    filter_upwards [hcover] with ω hsub
    exact (measure_mono hsub).trans (measure_iUnion_le _)
  calc
    ∫⁻ ω, volume (S ω) ∂P
        ≤ ∫⁻ ω, ∑' j : ℕ, volume (A j ω) ∂P := lintegral_mono_ae hae
    _ = ∑' j : ℕ, ∫⁻ ω, volume (A j ω) ∂P := by
        rw [lintegral_tsum]
        intro j
        exact (hmeas j).aemeasurable

private lemma lintegral_volume_runInf_tsum_le
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {K : ℝ≥0} {L : ℝ} (hLpos : 0 < L) (hψL : 0 < T.psi L)
    {x : ℝ} (hx : 0 < x) (hψx : 0 < T.psi x⁻¹) :
    ∑' j : ℕ, ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        -runInf (X ω) s.toNNReal ∈ Set.Icc ((j : ℝ) * x) (((j : ℝ) + 1) * x) ∧
        DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ∂P ≤
      ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) *
        ENNReal.ofReal (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x))) := by
  let C : ℝ≥0∞ := ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹)
  let I : ℕ → ℝ≥0∞ := fun j => ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
    -runInf (X ω) s.toNNReal ∈ Set.Icc ((j : ℝ) * x) (((j : ℝ) + 1) * x) ∧
    DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ∂P
  change ∑' j : ℕ, I j ≤ C * ENNReal.ofReal
    (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x)))
  have hI0 : I 0 ≤ C := by
    have h := lintegral_volume_runInf_mem_Icc_le hT hX
      (l := x⁻¹) (b := x) (hl := inv_pos.mpr hx) (hψ := hψx) (hb := hx) (x := x) (K := K)
    have h' : I 0 ≤ ENNReal.ofReal
        (Real.exp (x⁻¹ * x) * (Real.exp (x⁻¹ * x) - 1) / T.psi x⁻¹) := by
      simpa [I] using h
    refine h'.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hcoef := exp_coeff_le_linear (c := 0) (d := x) (δ := x)
      (ψ := T.psi x⁻¹) hx hψx (by linarith) hx.le (by linarith)
    have hsimp : 2 * Real.exp 3 * (x - 0) / (x * T.psi x⁻¹) = 2 * Real.exp 3 / T.psi x⁻¹ := by
      field_simp [ne_of_gt hx, ne_of_gt hψx]
      ring
    rwa [hsimp] at hcoef
  have hI_succ (k : ℕ) : I (k + 1) ≤
      C * ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L - L * ((k : ℝ) * x))) := by
    let A' : Ω → Set ℝ := fun ω => {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
      -runInf (X ω) s.toNNReal ∈ Set.Ioc ((k : ℝ) * x) (((k + 2 : ℕ) : ℝ) * x) ∧
      DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x}
    have hsub : ∀ ω, {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        -runInf (X ω) s.toNNReal ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * x) ((((k + 1 : ℕ) : ℝ) + 1) * x) ∧
        DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ⊆ A' ω := by
      intro ω s hs
      rcases hs with ⟨hs0, hsK, hIcc, hdraw⟩
      have hgt : (k : ℝ) * x < -runInf (X ω) s.toNNReal := by
        have hle : (k : ℝ) * x < ((k + 1 : ℕ) : ℝ) * x := by
          have : (0 : ℝ) < x := hx
          push_cast
          nlinarith
        exact lt_of_lt_of_le hle hIcc.1
      have hle2 : -runInf (X ω) s.toNNReal ≤ ((k + 2 : ℕ) : ℝ) * x := by
        have hcast : (((k + 1 : ℕ) : ℝ) + 1) * x = ((k + 2 : ℕ) : ℝ) * x := by
          push_cast
          ring
        exact hIcc.2.trans (le_of_eq hcast)
      exact ⟨hs0, hsK, ⟨hgt, hle2⟩, hdraw⟩
    have hbound := lintegral_volume_runInf_mem_Ioc_le hT hX
      (l := x⁻¹) (a := (k : ℝ) * x) (b := ((k + 2 : ℕ) : ℝ) * x)
      (hl := inv_pos.mpr hx) (hψ := hψx) (ha := by positivity) (hab := by
        have : (0 : ℝ) < x := hx
        push_cast
        nlinarith) (x := x) (K := K)
    have hI_le : I (k + 1) ≤
        ENNReal.ofReal (Real.exp (x⁻¹ * x) *
          (Real.exp (x⁻¹ * (((k + 2 : ℕ) : ℝ) * x - (k : ℝ) * x)) - 1) / T.psi x⁻¹) *
          P {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -((k : ℝ) * x)} := by
      have hmono : I (k + 1) ≤ ∫⁻ ω, volume (A' ω) ∂P := by
        apply lintegral_mono
        intro ω
        exact measure_mono (hsub ω)
      simpa [I, A'] using hmono.trans hbound
    have hδ : ((k + 2 : ℕ) : ℝ) * x - (k : ℝ) * x = 2 * x := by
      push_cast
      ring
    have hcoef : Real.exp (x⁻¹ * x) *
          (Real.exp (x⁻¹ * (((k + 2 : ℕ) : ℝ) * x - (k : ℝ) * x)) - 1) / T.psi x⁻¹ ≤
        2 * Real.exp 3 / T.psi x⁻¹ := by
      rw [hδ]
      have hc := exp_coeff_le_linear (c := 0) (d := x) (δ := 2 * x)
        (ψ := T.psi x⁻¹) hx hψx (by linarith) (by linarith) (by linarith)
      have hsimp : 2 * Real.exp 3 * (x - 0) / (x * T.psi x⁻¹) = 2 * Real.exp 3 / T.psi x⁻¹ := by
        field_simp [ne_of_gt hx, ne_of_gt hψx]
        ring
      rwa [hsimp] at hc
    have hP := measure_exists_lt_le hT hX (l := L) (y := (k : ℝ) * x)
      (hl := hLpos) (hψ := hψL) K
    calc I (k + 1)
        ≤ ENNReal.ofReal (Real.exp (x⁻¹ * x) *
            (Real.exp (x⁻¹ * (((k + 2 : ℕ) : ℝ) * x - (k : ℝ) * x)) - 1) / T.psi x⁻¹) *
            P {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -((k : ℝ) * x)} := hI_le
      _ ≤ ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) *
            ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L - L * ((k : ℝ) * x))) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) hP
  let r : ℝ := Real.exp (-(L * x))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have ht : 0 < L * x := mul_pos hLpos hx
    dsimp only [r]
    rw [Real.exp_lt_one_iff]
    linarith
  have hgeo_sum : ∑' k : ℕ, ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L - L * ((k : ℝ) * x)))
      = ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L) * (1 - r)⁻¹) := by
    have hterm (k : ℕ) : Real.exp ((K : ℝ) * T.psi L - L * ((k : ℝ) * x))
        = Real.exp ((K : ℝ) * T.psi L) * r ^ k := by
      have h1 : L * ((k : ℝ) * x) = (k : ℝ) * (L * x) := by ring
      rw [h1, Real.exp_sub]
      have hk : Real.exp ((k : ℝ) * (L * x)) = (Real.exp (L * x)) ^ k :=
        Real.exp_nat_mul (L * x) k
      have hr : r = (Real.exp (L * x))⁻¹ := by
        dsimp only [r]
        rw [Real.exp_neg]
      rw [hk, hr, div_eq_mul_inv, inv_pow]
    have hsumm : Summable (fun k : ℕ => Real.exp ((K : ℝ) * T.psi L) * r ^ k) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left _
    have htsum_real : (∑' k : ℕ, Real.exp ((K : ℝ) * T.psi L) * r ^ k) =
        Real.exp ((K : ℝ) * T.psi L) * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    calc
      ∑' k : ℕ, ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L - L * ((k : ℝ) * x)))
          = ∑' k : ℕ, ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L) * r ^ k) := by
              apply tsum_congr
              intro k
              rw [hterm k]
      _ = ENNReal.ofReal (∑' k : ℕ, Real.exp ((K : ℝ) * T.psi L) * r ^ k) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm).symm
      _ = ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L) * (1 - r)⁻¹) := by rw [htsum_real]
  have hrinv : (1 - r)⁻¹ ≤ 1 + (L * x)⁻¹ := by
    have ht : 0 < L * x := mul_pos hLpos hx
    have hexp_pos : 0 < Real.exp (L * x) := Real.exp_pos _
    have hexp_gt1 : 1 < Real.exp (L * x) := Real.one_lt_exp_iff.mpr ht
    have hden : 0 < Real.exp (L * x) - 1 := sub_pos.mpr hexp_gt1
    have h1r : (1 - r)⁻¹ = 1 + (Real.exp (L * x) - 1)⁻¹ := by
      dsimp only [r]
      have h1 : 1 - Real.exp (-(L * x)) = (Real.exp (L * x) - 1) / Real.exp (L * x) := by
        rw [Real.exp_neg]
        field_simp [ne_of_gt hexp_pos]
      rw [h1]
      field_simp [ne_of_gt hden, ne_of_gt hexp_pos]
      ring
    rw [h1r]
    have hle : L * x ≤ Real.exp (L * x) - 1 := by
      have := Real.add_one_le_exp (L * x)
      linarith
    have hinv : (Real.exp (L * x) - 1)⁻¹ ≤ (L * x)⁻¹ := inv_anti₀ ht hle
    linarith
  have hsplit : ∑' j : ℕ, I j = I 0 + ∑' k : ℕ, I (k + 1) :=
    tsum_eq_zero_add' ENNReal.summable
  have hsum_le : ∑' k : ℕ, I (k + 1) ≤
      C * ∑' k : ℕ, ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L - L * ((k : ℝ) * x))) := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hI_succ
  calc
    ∑' j : ℕ, I j = I 0 + ∑' k : ℕ, I (k + 1) := hsplit
    _ ≤ C + C * ∑' k : ℕ, ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L - L * ((k : ℝ) * x))) :=
        add_le_add hI0 hsum_le
    _ = C * (1 + ENNReal.ofReal (Real.exp ((K : ℝ) * T.psi L) * (1 - r)⁻¹)) := by
        rw [hgeo_sum, mul_add, mul_one]
    _ ≤ C * ENNReal.ofReal (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + (L * x)⁻¹)) := by
        apply mul_le_mul_right
        have h1r_nonneg : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
        have hR_nonneg : 0 ≤ Real.exp ((K : ℝ) * T.psi L) * (1 - r)⁻¹ := by positivity
        rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
          ← ENNReal.ofReal_add zero_le_one hR_nonneg]
        apply ENNReal.ofReal_le_ofReal
        have hR : 0 ≤ Real.exp ((K : ℝ) * T.psi L) := (Real.exp_pos _).le
        nlinarith
    _ = C * ENNReal.ofReal (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x))) := by
        simp only [one_div]


omit [IsProbabilityMeasure P] in
private lemma runSup_pos_step_le
    (hX : IsLevyProcess T X P) {K : ℝ≥0} {x : ℝ} :
    ENNReal.ofReal (K : ℝ) * P {ω | runSup (X ω) K ≤ x} ≤
      ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x} ∂P := by
  let E : Set Ω := {ω | runSup (X ω) K ≤ x}
  have hE : MeasurableSet E :=
    measurableSet_le ((measurable_runSup_fixed K).comp hX.measurable) measurable_const
  have hpoint : E.indicator (fun _ => ENNReal.ofReal (K : ℝ)) ≤ fun ω : Ω =>
      volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x} := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hω' : runSup (X ω) K ≤ x := hω
      have hsub : Set.Icc (0 : ℝ) (K : ℝ) ⊆
          {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x} := by
        intro s hs
        have hs0 : 0 ≤ s := hs.1
        have hsK : s ≤ (K : ℝ) := hs.2
        have hst : s.toNNReal ≤ K := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]
          exact hsK
        have hmono : runSup (X ω) s.toNNReal ≤ runSup (X ω) K := runSup_mono (X ω) hst
        exact ⟨hs0, hsK, hmono.trans hω'⟩
      calc ENNReal.ofReal (K : ℝ) = volume (Set.Icc (0 : ℝ) (K : ℝ)) := by
            rw [Real.volume_Icc]
            simp
        _ ≤ volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x} :=
            measure_mono hsub
    · rw [Set.indicator_of_notMem hω]
      exact bot_le
  calc
    ENNReal.ofReal (K : ℝ) * P {ω | runSup (X ω) K ≤ x}
        = ∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal (K : ℝ)) ω ∂P := by
            rw [lintegral_indicator hE, setLIntegral_const]
    _ ≤ ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x} ∂P :=
            lintegral_mono hpoint


/-- Almost surely, the running supremum is positive at every positive time. -/
theorem ae_runSup_pos (hT : T.Admissible) (hX : IsLevyProcess T X P) :
    ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K := by
  intro K hK
  obtain ⟨L, hL1, hψpos, -⟩ := exists_psi_pos_strictMonoOn hT
  have hLpos : 0 < L := by linarith
  have hψL : 0 < T.psi L := hψpos L le_rfl
  have hKpos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr hK
  let A1 : ℝ := 2 * Real.exp 3 * (1 + Real.exp ((K : ℝ) * T.psi L)) / (K : ℝ)
  let A2 : ℝ := 2 * Real.exp 3 * Real.exp ((K : ℝ) * T.psi L) / ((K : ℝ) * L)
  let B : ℝ → ℝ := fun x => A1 * (T.psi x⁻¹)⁻¹ + A2 * (x⁻¹ * (T.psi x⁻¹)⁻¹)
  have hbound_real (x : ℝ) (hx : 0 < x) (hxL : x ≤ L⁻¹) :
      P {ω | runSup (X ω) K ≤ x} ≤ ENNReal.ofReal (B x) := by
    have hψx : 0 < T.psi x⁻¹ := by
      apply hψpos (x⁻¹)
      have hxL' : x * L ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right hxL hLpos.le
        rwa [inv_mul_cancel₀ (ne_of_gt hLpos)] at h
      rw [← one_div]
      exact (le_div_iff₀ hx).mpr (by simpa [mul_comm] using hxL')
    have hstep := runSup_pos_step_le (K := K) (x := x) hX
    have hEq := lintegral_volume_runSup_le_runInf hT hX K (x := x)
    have htsum := lintegral_volume_runInf_le_tsum hX K hx
    have hgeo := lintegral_volume_runInf_tsum_le hT hX
      (K := K) (L := L) hLpos hψL hx hψx
    have hE_le : ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
        runSup (X ω) s.toNNReal ≤ x} ∂P ≤
        ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) *
          ENNReal.ofReal (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x))) := by
      calc
        ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ runSup (X ω) s.toNNReal ≤ x} ∂P
            = ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
                DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ∂P := hEq
        _ ≤ ∑' j : ℕ, ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
              -runInf (X ω) s.toNNReal ∈ Set.Icc ((j : ℝ) * x) (((j : ℝ) + 1) * x) ∧
              DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ∂P := htsum
        _ ≤ ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) *
              ENNReal.ofReal (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x))) := hgeo
    have hmul : ENNReal.ofReal (K : ℝ) * P {ω | runSup (X ω) K ≤ x} ≤
        ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) *
          ENNReal.ofReal (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x))) :=
      hstep.trans hE_le
    have hP_le : P {ω | runSup (X ω) K ≤ x} ≤
        (ENNReal.ofReal (K : ℝ))⁻¹ *
          (ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) *
            ENNReal.ofReal (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x)))) := by
      calc P {ω | runSup (X ω) K ≤ x}
          = (ENNReal.ofReal (K : ℝ))⁻¹ *
              (ENNReal.ofReal (K : ℝ) * P {ω | runSup (X ω) K ≤ x}) := by
              rw [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hKpos)
                ENNReal.ofReal_ne_top]
        _ ≤ (ENNReal.ofReal (K : ℝ))⁻¹ *
              (ENNReal.ofReal (2 * Real.exp 3 / T.psi x⁻¹) *
                ENNReal.ofReal (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x)))) :=
              mul_le_mul_right hmul _
    refine hP_le.trans ?_
    have ha : 0 ≤ 2 * Real.exp 3 / T.psi x⁻¹ := by positivity
    have hb : 0 ≤ 1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x)) := by positivity
    rw [← ENNReal.ofReal_inv_of_pos hKpos, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_mul (inv_pos.mpr hKpos).le]
    apply ENNReal.ofReal_le_ofReal
    have hB_eq : B x = (K : ℝ)⁻¹ *
        ((2 * Real.exp 3 / T.psi x⁻¹) *
          (1 + Real.exp ((K : ℝ) * T.psi L) * (1 + 1 / (L * x)))) := by
      dsimp only [B, A1, A2]
      have hxne : x ≠ 0 := ne_of_gt hx
      have hLne : L ≠ 0 := ne_of_gt hLpos
      have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
      have hψne : T.psi x⁻¹ ≠ 0 := ne_of_gt hψx
      field_simp [hxne, hLne, hKne, hψne]
      ring
    rw [hB_eq]
  -- Limit of B at 0+
  have hpsi_atTop : Tendsto (fun l : ℝ => T.psi l) atTop atTop := by
    have h := (tendsto_psi_div_atTop hT).atTop_mul_atTop₀
      (tendsto_id : Tendsto (fun l : ℝ => l) atTop atTop)
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with l hl
    simp only [id_eq]
    field_simp [hl]
  have hinv_psi : Tendsto (fun x : ℝ => (T.psi x⁻¹)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hpsi_atTop.inv_tendsto_atTop
    exact h.comp tendsto_inv_nhdsGT_zero
  have hratio : Tendsto (fun l : ℝ => l / T.psi l) atTop (𝓝 0) := by
    have h := (tendsto_psi_div_atTop hT).inv_tendsto_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop L] with l hl
    have hψl : 0 < T.psi l := hψpos l hl
    have hlpos : 0 < l := lt_of_lt_of_le hLpos hl
    change (T.psi l / l)⁻¹ = l / T.psi l
    field_simp [ne_of_gt hψl, ne_of_gt hlpos]
  have hinv_xpsi : Tendsto (fun x : ℝ => x⁻¹ * (T.psi x⁻¹)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hratio.comp tendsto_inv_nhdsGT_zero
    refine h.congr' ?_
    filter_upwards with x
    simp only [Function.comp_apply, div_eq_mul_inv]
  have hB_tend : Tendsto (fun x : ℝ => ENNReal.ofReal (B x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hB0 : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      dsimp only [B]
      have h1 : Tendsto (fun x : ℝ => A1 * (T.psi x⁻¹)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hinv_psi.const_mul A1
      have h2 : Tendsto (fun x : ℝ => A2 * (x⁻¹ * (T.psi x⁻¹)⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hinv_xpsi.const_mul A2
      simpa using h1.add h2
    have h := ENNReal.tendsto_ofReal hB0
    simpa using h
  have hev : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
      P {ω | runSup (X ω) K ≤ 0} ≤ ENNReal.ofReal (B x) := by
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hLpos)] with x hx
    have hx0 : 0 < x := hx.1
    have hxL : x ≤ L⁻¹ := le_of_lt hx.2
    exact measure_mono (by
      intro ω hω
      exact le_trans hω hx0.le : {ω | runSup (X ω) K ≤ 0} ⊆ {ω | runSup (X ω) K ≤ x}) |>.trans
        (hbound_real x hx0 hxL)
  have hzero : P {ω | runSup (X ω) K ≤ 0} ≤ 0 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds) hB_tend hev
  have hnull : P {ω | runSup (X ω) K ≤ 0} = 0 := le_antisymm hzero bot_le
  have hae : ∀ᵐ ω ∂P, ¬ (runSup (X ω) K ≤ 0) :=
    (measure_eq_zero_iff_ae_notMem.mp hnull)
  filter_upwards [hae] with ω hω
  exact lt_of_not_ge hω

end LevyMaps
