module

public import LevyMaps.Proofs.Levy.Compensation
public import LevyMaps.Proofs.Levy.Record
public import LevyMaps.Proofs.Levy.Reversal
public import LevyMaps.Proofs.Theorem11.Bridge
public import BGW.Looptrees.LoopExcursion
public import BGW.Skorokhod.ShiftIncrement
public import BGW.Skorokhod.JumpEnumeration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! # The Vervaat transform of the bridge is an excursion -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod BGW.Looptrees
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

open Filter Topology Set
open scoped unitInterval

/-! ## Running infimum and the excursion factor -/

/-- The running infimum written as a countable infimum over rational sample times. -/
private noncomputable def excursionInf (f : DLoc) (s : ℝ≥0) : ℝ :=
  ⨅ q : ℚ, DLoc.eval (min (Real.toNNReal (q : ℝ)) s) f

private lemma bddBelow_range_restrict (f : DLoc) (s : ℝ≥0) :
    BddBelow (Set.range fun u : Set.Icc (0 : ℝ) (s : ℝ) => DLoc.restrict s f u) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range (DLoc.restrict s f))
  refine ⟨-C, ?_⟩
  rintro y ⟨u, rfl⟩
  have hle : ‖DLoc.restrict s f u‖ ≤ C := hC _ ⟨u, rfl⟩
  rw [Real.norm_eq_abs] at hle
  linarith [neg_abs_le (DLoc.restrict s f u)]

private lemma bddAbove_range_restrict (f : DLoc) (s : ℝ≥0) :
    BddAbove (Set.range fun u : Set.Icc (0 : ℝ) (s : ℝ) => DLoc.restrict s f u) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range (DLoc.restrict s f))
  refine ⟨C, ?_⟩
  rintro y ⟨u, rfl⟩
  have hle : ‖DLoc.restrict s f u‖ ≤ C := hC _ ⟨u, rfl⟩
  rw [Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans hle

private lemma bddBelow_image_eval (f : DLoc) (s : ℝ≥0) :
    BddBelow ((fun t => DLoc.eval t f) '' Set.Icc (0 : ℝ≥0) s) := by
  obtain ⟨C, hC⟩ := bddBelow_range_restrict f s
  refine ⟨C, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  let u : Set.Icc (0 : ℝ) (s : ℝ) :=
    ⟨(t : ℝ), t.2, by exact_mod_cast ht.2⟩
  exact hC (Set.mem_range_self u)

private lemma bddAbove_image_eval (f : DLoc) (s : ℝ≥0) :
    BddAbove ((fun t => DLoc.eval t f) '' Set.Icc (0 : ℝ≥0) s) := by
  obtain ⟨C, hC⟩ := bddAbove_range_restrict f s
  refine ⟨C, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  let u : Set.Icc (0 : ℝ) (s : ℝ) :=
    ⟨(t : ℝ), t.2, by exact_mod_cast ht.2⟩
  exact hC (Set.mem_range_self u)

private lemma bddBelow_excursionInf_terms (f : DLoc) (s : ℝ≥0) :
    BddBelow (Set.range fun q : ℚ => DLoc.eval (min (Real.toNNReal (q : ℝ)) s) f) := by
  obtain ⟨C, hC⟩ := bddBelow_range_restrict f s
  refine ⟨C, ?_⟩
  rintro y ⟨q, rfl⟩
  let t : ℝ≥0 := min (Real.toNNReal (q : ℝ)) s
  let u : Set.Icc (0 : ℝ) (s : ℝ) :=
    ⟨(t : ℝ), t.2, by exact_mod_cast min_le_right _ _⟩
  exact hC (Set.mem_range_self u)

private lemma excursionInf_le_eval (f : DLoc) {t s : ℝ≥0} (hts : t ≤ s) :
    excursionInf f s ≤ DLoc.eval t f := by
  rcases lt_or_eq_of_le hts with hlt | heq
  · have hq : ∀ n : ℕ, ∃ r : ℚ, (t : ℝ) < (r : ℝ) ∧
        (r : ℝ) < min (s : ℝ) ((t : ℝ) + 1 / (n + 1 : ℝ)) := by
      intro n
      apply exists_rat_btwn
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      exact lt_min (by exact_mod_cast hlt) (by linarith)
    let q : ℕ → ℚ := fun n => Classical.choose (hq n)
    have hqspec (n : ℕ) : (t : ℝ) < (q n : ℝ) ∧
        (q n : ℝ) < min (s : ℝ) ((t : ℝ) + 1 / (n + 1 : ℝ)) :=
      Classical.choose_spec (hq n)
    let a : ℕ → ℝ≥0 := fun n => Real.toNNReal (q n : ℝ)
    have ha_pos (n : ℕ) : t < a n := by
      apply Subtype.coe_lt_coe.mp
      show (t : ℝ) < Real.toNNReal (q n : ℝ)
      rw [Real.coe_toNNReal _ (le_trans t.2 (le_of_lt (hqspec n).1))]
      exact (hqspec n).1
    have ha_le (n : ℕ) : a n ≤ s := by
      apply Subtype.coe_le_coe.mp
      show Real.toNNReal (q n : ℝ) ≤ (s : ℝ)
      rw [Real.coe_toNNReal _ (le_trans t.2 (le_of_lt (hqspec n).1))]
      exact ((hqspec n).2.trans_le (min_le_left _ _)).le
    have ha_coe (n : ℕ) : (a n : ℝ) = (q n : ℝ) :=
      Real.coe_toNNReal _ (le_trans t.2 (le_of_lt (hqspec n).1))
    have ha_tendsto : Tendsto a atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      have hlow : Tendsto (fun _ : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ)) := tendsto_const_nhds
      have hhigh : Tendsto (fun n : ℕ => (t : ℝ) + 1 / (n + 1 : ℝ)) atTop (𝓝 (t : ℝ)) := by
        simpa using hlow.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hq_lim : Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 (t : ℝ)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
          (fun n => le_of_lt (hqspec n).1)
          (fun n => ((hqspec n).2.trans_le (min_le_right _ _)).le)
      have hseq : (fun n : ℕ => (a n : ℝ)) = fun n => (q n : ℝ) := by
        funext n
        exact ha_coe n
      rw [hseq]
      exact hq_lim
    have hle_n (n : ℕ) : excursionInf f s ≤ DLoc.eval (a n) f := by
      have h := ciInf_le (bddBelow_excursionInf_terms f s) (q n)
      rwa [min_eq_left (ha_le n)] at h
    have hwithin : Tendsto a atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_tendsto, Eventually.of_forall fun n => ha_pos n⟩
    have hlim : Tendsto (fun n : ℕ => DLoc.eval (a n) f) atTop (𝓝 (DLoc.eval t f)) := by
      have h := (f.2.isRightContinuous t).tendsto.comp hwithin
      simpa [DLoc.eval, Function.comp_def] using h
    exact ge_of_tendsto' hlim hle_n
  · rw [← heq]
    obtain ⟨q, hq⟩ := exists_rat_gt (t : ℝ)
    have hsq : (t : ℝ) < (q : ℝ) := hq
    have hcoe : (Real.toNNReal (q : ℝ) : ℝ) = (q : ℝ) :=
      Real.coe_toNNReal _ (le_trans t.2 hsq.le)
    have hle : t ≤ Real.toNNReal (q : ℝ) := by
      apply NNReal.coe_le_coe.mp
      calc (t : ℝ) ≤ (q : ℝ) := hsq.le
        _ = (Real.toNNReal (q : ℝ) : ℝ) := hcoe.symm
    have h := ciInf_le (bddBelow_excursionInf_terms f t) q
    rwa [min_eq_right hle] at h

private lemma le_excursionInf (f : DLoc) {s : ℝ≥0} {a : ℝ}
    (h : ∀ t ≤ s, a ≤ DLoc.eval t f) : a ≤ excursionInf f s := by
  apply le_ciInf
  intro q
  exact h (min (Real.toNNReal (q : ℝ)) s) (min_le_right _ _)

private lemma excursionInf_antitone (f : DLoc) : Antitone (excursionInf f) := by
  intro s t hst
  apply le_ciInf
  intro q
  exact excursionInf_le_eval f ((min_le_right _ _).trans hst)

private lemma excursionInf_zero (f : DLoc) : excursionInf f 0 = DLoc.eval 0 f := by
  simp [excursionInf]

private lemma excursionInf_eq_iInf_restrict (f : DLoc) (s : ℝ≥0) :
    excursionInf f s =
      ⨅ u : Set.Icc (0 : ℝ) (s : ℝ), DLoc.restrict s f u := by
  let excNonemptyIcc : Nonempty (Set.Icc (0 : ℝ) (s : ℝ)) :=
    ⟨⟨0, le_rfl, by exact_mod_cast s.2⟩⟩
  apply le_antisymm
  · apply le_ciInf
    intro u
    change excursionInf f s ≤ DLoc.eval ⟨(u : ℝ), u.2.1⟩ f
    exact excursionInf_le_eval f (by exact_mod_cast u.2.2)
  · apply le_ciInf
    intro q
    let t : ℝ≥0 := min (Real.toNNReal (q : ℝ)) s
    let u : Set.Icc (0 : ℝ) (s : ℝ) :=
      ⟨(t : ℝ), t.2, by exact_mod_cast min_le_right _ _⟩
    have h := ciInf_le (bddBelow_range_restrict f s) u
    change (⨅ u : Set.Icc (0 : ℝ) (s : ℝ), DLoc.restrict s f u) ≤ DLoc.eval t f at h
    exact h

private lemma runSup_eq_iSup_restrict (f : DLoc) (s : ℝ≥0) :
    runSup f s =
      ⨆ u : Set.Icc (0 : ℝ) (s : ℝ), DLoc.restrict s f u := by
  let excNonemptyIcc : Nonempty (Set.Icc (0 : ℝ) (s : ℝ)) :=
    ⟨⟨0, le_rfl, by exact_mod_cast s.2⟩⟩
  unfold runSup
  apply le_antisymm
  · apply csSup_le
    · exact ⟨DLoc.eval 0 f, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
    · rintro y ⟨t, ht, rfl⟩
      let u : Set.Icc (0 : ℝ) (s : ℝ) :=
        ⟨(t : ℝ), t.2, by exact_mod_cast ht.2⟩
      have h := le_ciSup (bddAbove_range_restrict f s) u
      have hu : DLoc.restrict s f u = DLoc.eval t f := rfl
      rwa [hu] at h
  · apply ciSup_le
    intro u
    have hu : DLoc.restrict s f u = DLoc.eval ⟨(u : ℝ), u.2.1⟩ f := rfl
    rw [hu]
    apply le_csSup
    · exact bddAbove_image_eval f s
    · exact ⟨⟨(u : ℝ), u.2.1⟩, ⟨u.2.1, by exact_mod_cast u.2.2⟩, rfl⟩

private lemma measurable_iSup_restrict (t : ℝ≥0) :
    Measurable (fun f : DLoc => ⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t f u) := by
  let excNonemptyIcc : Nonempty (Set.Icc (0 : ℝ) (t : ℝ)) :=
    ⟨⟨0, le_rfl, by exact_mod_cast t.2⟩⟩
  have hm := BGW.Skorokhod.measurable_iSup_eval (T := (t : ℝ))
    (J := (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ)))) Set.ordConnected_univ
  have hcomp : Measurable (fun f : DLoc =>
      ⨆ s : (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ))), DLoc.restrict t f s) :=
    hm.comp (DLoc.measurable_restrict t)
  convert hcomp using 1
  funext f
  have hb := (isBounded_range (DLoc.restrict t f)).bddAbove
  have hb' : BddAbove (Set.range (fun s : (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ))) =>
      DLoc.restrict t f s)) :=
    hb.mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  apply le_antisymm
  · exact ciSup_le fun u => le_ciSup hb' ⟨u, Set.mem_univ _⟩
  · exact ciSup_le fun u => le_ciSup hb u.1

private lemma measurable_iInf_restrict (t : ℝ≥0) :
    Measurable (fun f : DLoc => ⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t f u) := by
  let excNonemptyIcc : Nonempty (Set.Icc (0 : ℝ) (t : ℝ)) :=
    ⟨⟨0, le_rfl, by exact_mod_cast t.2⟩⟩
  have hm := BGW.Skorokhod.measurable_iInf_eval (T := (t : ℝ))
    (J := (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ)))) Set.ordConnected_univ
  have hcomp : Measurable (fun f : DLoc =>
      ⨅ s : (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ))), DLoc.restrict t f s) :=
    hm.comp (DLoc.measurable_restrict t)
  convert hcomp using 1
  funext f
  have hb := (isBounded_range (DLoc.restrict t f)).bddBelow
  have hb' : BddBelow (Set.range (fun s : (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ))) =>
      DLoc.restrict t f s)) :=
    hb.mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  apply le_antisymm
  · exact le_ciInf fun s => ciInf_le hb s.1
  · exact le_ciInf fun u => ciInf_le hb' ⟨u, Set.mem_univ _⟩

private lemma measurable_runSup_eval (t : ℝ≥0) :
    Measurable (fun f : DLoc => runSup f t) := by
  simpa only [runSup_eq_iSup_restrict] using measurable_iSup_restrict t

private lemma measurable_excursionInf_eval (t : ℝ≥0) :
    Measurable (fun f : DLoc => excursionInf f t) := by
  unfold excursionInf
  exact Measurable.iInf (fun q : ℚ => DLoc.measurable_eval _)

omit [IsProbabilityMeasure P] in
private lemma measurable_excursionInf_X (hX : IsLevyProcess T X P) (t : ℝ≥0) :
    Measurable (fun ω => excursionInf (X ω) t) := by
  unfold excursionInf
  exact Measurable.iInf (fun q : ℚ => (DLoc.measurable_eval _).comp hX.measurable)

private lemma measurable_eval_rawFiltration {s t : ℝ≥0} (hst : t ≤ s) :
    Measurable[DLoc.rawFiltration s] (DLoc.eval t) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (DLoc.eval t) inferInstance ≤
    ⨆ r ≤ s, MeasurableSpace.comap (DLoc.eval r) inferInstance
  exact le_iSup_of_le t (le_iSup_of_le hst le_rfl)

private lemma pathJump_zero (f : DLoc) : pathJump f 0 = 0 := by
  unfold pathJump
  have hbot : IsBot (0 : ℝ≥0) := fun u => u.2
  rw [leftLim_eq_of_isBot hbot]
  simp

private noncomputable def excursionH (X : Ω → DLoc) (j : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  max 0 (1 - (j : ℝ) * (DLoc.eval s (X ω) - excursionInf (X ω) s))

omit [MeasurableSpace Ω] in
private lemma excursionH_nonneg (X : Ω → DLoc) (j : ℕ) (s : ℝ≥0) (ω : Ω) :
    0 ≤ excursionH X j s ω := le_max_left _ _

omit [MeasurableSpace Ω] in
private lemma excursionH_le_one (X : Ω → DLoc) (j : ℕ) (s : ℝ≥0) (ω : Ω) :
    excursionH X j s ω ≤ 1 := by
  have hd : 0 ≤ DLoc.eval s (X ω) - excursionInf (X ω) s :=
    sub_nonneg.mpr (excursionInf_le_eval (X ω) le_rfl)
  have hmul : 0 ≤ (j : ℝ) * (DLoc.eval s (X ω) - excursionInf (X ω) s) :=
    mul_nonneg (Nat.cast_nonneg j) hd
  exact max_le (by norm_num) (by linarith)

omit [MeasurableSpace Ω] in
private lemma excursionH_antitone_j (X : Ω → DLoc) {j k : ℕ} (hjk : j ≤ k) (s : ℝ≥0) (ω : Ω) :
    excursionH X k s ω ≤ excursionH X j s ω := by
  have hd : 0 ≤ DLoc.eval s (X ω) - excursionInf (X ω) s :=
    sub_nonneg.mpr (excursionInf_le_eval (X ω) le_rfl)
  have hjkR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have hmul : (j : ℝ) * (DLoc.eval s (X ω) - excursionInf (X ω) s) ≤
      (k : ℝ) * (DLoc.eval s (X ω) - excursionInf (X ω) s) :=
    mul_le_mul_of_nonneg_right hjkR hd
  exact max_le_max le_rfl (by linarith)

omit [MeasurableSpace Ω] in
private lemma measurable_excursionH_adapted (X : Ω → DLoc) (j : ℕ) (s : ℝ≥0) :
    Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s)] (excursionH X j s) := by
  let excComap : MeasurableSpace Ω := MeasurableSpace.comap X (DLoc.rawFiltration s)
  have hX' : Measurable[excComap, DLoc.rawFiltration s] X :=
    measurable_iff_comap_le.mpr le_rfl
  have hAt : ∀ t ≤ s, Measurable[excComap] (fun ω => DLoc.eval t (X ω)) := by
    intro t ht
    exact (measurable_eval_rawFiltration ht).comp hX'
  have hEval : Measurable[excComap] (fun ω => DLoc.eval s (X ω)) := hAt s le_rfl
  have hInf : Measurable[excComap] (fun ω => excursionInf (X ω) s) := by
    unfold excursionInf
    exact Measurable.iInf fun q : ℚ =>
      hAt (min (Real.toNNReal (q : ℝ)) s) (min_le_right _ _)
  exact measurable_const.max (measurable_const.sub (measurable_const.mul (hEval.sub hInf)))

omit [IsProbabilityMeasure P] in
private lemma measurable_excursionH_uncurry (hX : IsLevyProcess T X P) (j : ℕ) :
    Measurable (Function.uncurry (excursionH X j : ℝ≥0 → Ω → ℝ)) := by
  have heval : Measurable (fun p : ℝ≥0 × Ω => DLoc.eval p.1 (X p.2)) := by
    have h := DLoc.measurable_eval₂.comp
      ((hX.measurable.comp measurable_snd).prodMk measurable_fst)
    simpa [DLoc.eval, Function.comp_def] using h
  have hInf : Measurable (fun p : ℝ≥0 × Ω => excursionInf (X p.2) p.1) := by
    unfold excursionInf
    apply Measurable.iInf
    intro q
    have hpair : Measurable (fun p : ℝ≥0 × Ω =>
        (X p.2, min (Real.toNNReal (q : ℝ)) p.1)) :=
      (hX.measurable.comp measurable_snd).prodMk (measurable_const.min measurable_fst)
    have h := DLoc.measurable_eval₂.comp hpair
    simpa [DLoc.eval, Function.comp_def] using h
  have h : Measurable (fun p : ℝ≥0 × Ω =>
      max 0 (1 - (j : ℝ) * (DLoc.eval p.1 (X p.2) - excursionInf (X p.2) p.1))) :=
    measurable_const.max
      (measurable_const.sub (measurable_const.mul (heval.sub hInf)))
  change Measurable (fun p : ℝ≥0 × Ω =>
      max 0 (1 - (j : ℝ) * (DLoc.eval p.1 (X p.2) - excursionInf (X p.2) p.1)))
  exact h

omit [IsProbabilityMeasure P] in
private lemma measurable_excursionH_fixed (hX : IsLevyProcess T X P) (j : ℕ) (s : ℝ≥0) :
    Measurable (fun ω => excursionH X j s ω) := by
  have hpair : Measurable (fun ω : Ω => (s, ω)) := measurable_const.prodMk measurable_id
  exact (measurable_excursionH_uncurry hX j).comp hpair

omit [MeasurableSpace Ω] in
private lemma excursionH_tendsto_nhdsLT (X : Ω → DLoc) (j : ℕ) (ω : Ω) :
    ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto (fun s => excursionH X j s ω) (𝓝[<] t) (𝓝 l) := by
  intro t ht
  have excNeBot : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, ht⟩
  have hg : Tendsto (fun s => DLoc.eval s (X ω)) (𝓝[<] t)
      (𝓝 (Function.leftLim (fun s => DLoc.eval s (X ω)) t)) :=
    (X ω).2.tendsto_nhdsLT_leftLim t
  have hI : Tendsto (fun s => excursionInf (X ω) s) (𝓝[<] t)
      (𝓝 (sInf (excursionInf (X ω) '' Set.Iio t))) :=
    (excursionInf_antitone (X ω)).tendsto_nhdsLT t
  let c : ℝ → ℝ := fun x => max 0 (1 - (j : ℝ) * x)
  have hc : Continuous c :=
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))
  have hlim : Tendsto (fun s => excursionH X j s ω) (𝓝[<] t) (𝓝 (c (Function.leftLim
      (fun s => DLoc.eval s (X ω)) t - sInf (excursionInf (X ω) '' Set.Iio t)))) := by
    have h := (hc.tendsto _).comp (hg.sub hI)
    simpa [Function.comp_def, c, excursionH] using h
  exact ⟨_, hlim⟩

private lemma tendsto_eval_sub_excursionInf (f : DLoc) {r : ℝ≥0} (hr : 0 < r)
    (hmin : ∀ s < r, Function.leftLim (fun u => DLoc.eval u f) r ≤ DLoc.eval s f) :
    Tendsto (fun s => DLoc.eval s f - excursionInf f s) (𝓝[<] r) (𝓝 0) := by
  have excNeBot : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, hr⟩
  have hX : Tendsto (fun s => DLoc.eval s f) (𝓝[<] r)
      (𝓝 (Function.leftLim (fun u => DLoc.eval u f) r)) :=
    f.2.tendsto_nhdsLT_leftLim r
  have hI : Tendsto (fun s => excursionInf f s) (𝓝[<] r)
      (𝓝 (Function.leftLim (fun u => DLoc.eval u f) r)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro l hl
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hle : Function.leftLim (fun u => DLoc.eval u f) r ≤ excursionInf f s :=
        le_excursionInf f (fun u hu => hmin u (lt_of_le_of_lt hu hs))
      exact lt_of_lt_of_le hl hle
    · intro m hm
      have hev : ∀ᶠ s in 𝓝[<] r, DLoc.eval s f < m :=
        hX.eventually (eventually_lt_nhds hm)
      filter_upwards [hev] with s hs
      exact lt_of_le_of_lt (excursionInf_le_eval f le_rfl) hs
  have hsub := hX.sub hI
  simpa only [sub_self] using hsub

omit [MeasurableSpace Ω] in
private lemma leftLim_excursionH_eq_one (X : Ω → DLoc) (j : ℕ) (ω : Ω) {r : ℝ≥0} (hr : 0 < r)
    (hmin : ∀ s < r, Function.leftLim (fun u => DLoc.eval u (X ω)) r ≤ DLoc.eval s (X ω)) :
    Function.leftLim (fun s => excursionH X j s ω) r = 1 := by
  have excNeBot : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, hr⟩
  have hlim := tendsto_eval_sub_excursionInf (X ω) hr hmin
  let c : ℝ → ℝ := fun x => max 0 (1 - (j : ℝ) * x)
  have hc : Continuous c :=
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))
  have hcomp : Tendsto (fun s => excursionH X j s ω) (𝓝[<] r) (𝓝 (c 0)) := by
    have h := (hc.tendsto 0).comp hlim
    simpa [Function.comp_def, c, excursionH] using h
  have hc0 : c 0 = 1 := by simp [c]
  rw [hc0] at hcomp
  exact leftLim_eq_of_tendsto hcomp

omit [MeasurableSpace Ω] in
private lemma tendsto_excursionH_nat (X : Ω → DLoc) (s : ℝ≥0) (ω : Ω) :
    Tendsto (fun j : ℕ => excursionH X j s ω) atTop
      (𝓝 (if DLoc.eval s (X ω) = excursionInf (X ω) s then (1 : ℝ) else 0)) := by
  set d : ℝ := DLoc.eval s (X ω) - excursionInf (X ω) s with hd_def
  have hd_nonneg : 0 ≤ d := sub_nonneg.mpr (excursionInf_le_eval (X ω) le_rfl)
  by_cases hd0 : d = 0
  · have hval : (if DLoc.eval s (X ω) = excursionInf (X ω) s then (1 : ℝ) else 0) = 1 := by
      rw [ite_eq_left]
      exact sub_eq_zero.mp hd0
    rw [hval]
    have hfun : (fun j : ℕ => excursionH X j s ω) = fun _ => (1 : ℝ) := by
      funext j
      rw [excursionH, show DLoc.eval s (X ω) - excursionInf (X ω) s = d from hd_def, hd0]
      simp
    rw [hfun]
    exact tendsto_const_nhds
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    have hval : (if DLoc.eval s (X ω) = excursionInf (X ω) s then (1 : ℝ) else 0) = 0 := by
      rw [ite_eq_right]
      exact fun h => hd0 (sub_eq_zero.mpr h)
    rw [hval]
    have hbig : Tendsto (fun j : ℕ => (j : ℝ) * d) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd_pos
    have hge : ∀ᶠ j : ℕ in atTop, (1 : ℝ) ≤ (j : ℝ) * d :=
      hbig.eventually (eventually_ge_atTop 1)
    have hfun : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun j : ℕ => excursionH X j s ω) := by
      filter_upwards [hge] with j hj
      rw [excursionH, show DLoc.eval s (X ω) - excursionInf (X ω) s = d from hd_def]
      rw [max_eq_left (by linarith : 1 - (j : ℝ) * d ≤ 0)]
    exact tendsto_const_nhds.congr' hfun

/-! ## The test function `b` and its integral against `π` -/

private noncomputable def ramp (a x : ℝ) : ℝ :=
  max 0 (min 1 ((2 * x - a) / a))

private lemma continuous_ramp (a : ℝ) : Continuous (ramp a) := by
  unfold ramp
  fun_prop

private lemma ramp_nonneg (a x : ℝ) : 0 ≤ ramp a x := le_max_left _ _

private lemma ramp_le_one (a x : ℝ) : ramp a x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma ramp_zero_of_le (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : x ≤ a / 2) :
    ramp a x = 0 := by
  unfold ramp
  have h1 : (2 * x - a) / a ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private lemma ramp_one_of_le (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    ramp a x = 1 := by
  unfold ramp
  have h1 : 1 ≤ (2 * x - a) / a := by
    rw [le_div_iff₀ ha]
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma ramp_tendsto_atTop (a : ℝ) (ha : 0 < a) :
    Tendsto (ramp a) atTop (𝓝 1) := by
  have hev : ramp a =ᶠ[atTop] (fun _ => (1 : ℝ)) :=
    (eventually_ge_atTop a).mono fun x hx => ramp_one_of_le a ha hx
  exact tendsto_const_nhds.congr' hev.symm

private lemma measure_Ioi_lt_top_of_admissible (hT : T.Admissible) {x : ℝ} (hx : 0 < x) :
    T.π (Ioi x) ≠ ∞ := by
  let c : ℝ := min x (x ^ 2)
  have hcpos : 0 < c := lt_min hx (by positivity)
  have hmin_ge : ∀ r ∈ Ioi x, c ≤ min r (r ^ 2) := by
    intro r hr
    have h1 : x ≤ r := le_of_lt hr
    have h2 : x ^ 2 ≤ r ^ 2 := by
      have hr0 : 0 ≤ r := (lt_trans hx hr).le
      nlinarith
    exact le_min ((min_le_left x (x ^ 2)).trans h1) ((min_le_right x (x ^ 2)).trans h2)
  have hfin : ∫⁻ r, ENNReal.ofReal (min r (r ^ 2)) ∂T.π < ∞ :=
    Integrable.lintegral_lt_top hT.integrable_min
  have hconst : ∫⁻ r in Ioi x, ENNReal.ofReal c ∂T.π =
      ENNReal.ofReal c * T.π (Ioi x) := by
    rw [lintegral_const, Measure.restrict_apply_univ]
  have hle1 : ENNReal.ofReal c * T.π (Ioi x) ≤
      ∫⁻ r in Ioi x, ENNReal.ofReal (min r (r ^ 2)) ∂T.π := by
    rw [← hconst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ENNReal.ofReal_le_ofReal (hmin_ge r hr)
  have hle2 : ∫⁻ r in Ioi x, ENNReal.ofReal (min r (r ^ 2)) ∂T.π ≤
      ∫⁻ r, ENNReal.ofReal (min r (r ^ 2)) ∂T.π :=
    setLIntegral_le_lintegral _ _
  have hlt : ENNReal.ofReal c * T.π (Ioi x) < ∞ := lt_of_le_of_lt (hle1.trans hle2) hfin
  intro htop
  rw [htop] at hlt
  have hcne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have htopmul : ENNReal.ofReal c * (∞ : ℝ≥0∞) = ∞ := ENNReal.mul_top hcne
  rw [htopmul] at hlt
  exact lt_irrefl ∞ hlt

private lemma ramp_lintegral_ne_top (hT : T.Admissible) {a : ℝ} (ha : 0 < a) :
    ∫⁻ r, ENNReal.ofReal (ramp a r) ∂T.π ≠ ∞ := by
  have hle : ∫⁻ r, ENNReal.ofReal (ramp a r) ∂T.π ≤
      ∫⁻ r, (Ioi (a / 2)).indicator (fun _ => (1 : ℝ≥0∞)) r ∂T.π := by
    apply lintegral_mono
    intro r
    by_cases hr : r ∈ Ioi (a / 2)
    · have h1 : ENNReal.ofReal (ramp a r) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (ramp_le_one a r)
      simpa [Set.indicator_of_mem hr] using h1
    · have h0 : ramp a r = 0 :=
        ramp_zero_of_le a ha (le_of_not_gt (by simpa [Ioi] using hr))
      simp [Set.indicator_of_notMem hr, h0]
  have hval : ∫⁻ r, (Ioi (a / 2)).indicator (fun _ => (1 : ℝ≥0∞)) r ∂T.π =
      T.π (Ioi (a / 2)) := by
    rw [lintegral_indicator_const measurableSet_Ioi (1 : ℝ≥0∞), one_mul]
  rw [hval] at hle
  exact ne_top_of_le_ne_top (measure_Ioi_lt_top_of_admissible hT (half_pos ha)) hle

private lemma lintegral_ofReal_excursionH_limit (hX : IsLevyProcess T X P) (t : ℝ≥0) :
    Tendsto (fun j : ℕ => ∫⁻ ω, ENNReal.ofReal (excursionH X j t ω) ∂P) atTop
      (𝓝 (P {ω : Ω | DLoc.eval t (X ω) = excursionInf (X ω) t})) := by
  have hS : MeasurableSet {ω : Ω | DLoc.eval t (X ω) = excursionInf (X ω) t} := by
    have h := (measurableSet_singleton (0 : ℝ)).preimage
      ((DLoc.measurable_eval t).comp hX.measurable |>.sub (measurable_excursionInf_X hX t))
    convert h using 1
    ext ω
    exact sub_eq_zero.symm
  have hh : ∀ j : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (excursionH X j t ω)) P := fun j =>
    (ENNReal.measurable_ofReal.comp (measurable_excursionH_fixed hX j t)).aemeasurable
  have hanti : ∀ᵐ ω ∂P, Antitone fun j : ℕ => ENNReal.ofReal (excursionH X j t ω) := by
    filter_upwards with ω
    intro j k hjk
    exact ENNReal.ofReal_le_ofReal (excursionH_antitone_j X hjk t ω)
  have h0 : (∫⁻ ω, ENNReal.ofReal (excursionH X 0 t ω) ∂P) ≠ ∞ := by
    have hfun : (fun ω => ENNReal.ofReal (excursionH X 0 t ω)) = fun _ => (1 : ℝ≥0∞) := by
      funext ω
      simp [excursionH]
    rw [hfun]
    simp
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ENNReal.ofReal (excursionH X j t ω)) atTop
      (𝓝 (({ω : Ω | DLoc.eval t (X ω) = excursionInf (X ω) t}).indicator
        (1 : Ω → ℝ≥0∞) ω)) := by
    filter_upwards with ω
    have hreal := tendsto_excursionH_nat X t ω
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hval : ENNReal.ofReal
        (if DLoc.eval t (X ω) = excursionInf (X ω) t then (1 : ℝ) else 0) =
        ({ω : Ω | DLoc.eval t (X ω) = excursionInf (X ω) t}).indicator
          (1 : Ω → ℝ≥0∞) ω := by
      by_cases hω : DLoc.eval t (X ω) = excursionInf (X ω) t <;>
        simp [Set.indicator, hω]
    rw [hval] at hcomp
    exact hcomp
  have hres := lintegral_tendsto_of_tendsto_of_antitone hh hanti h0 hlim
  rwa [lintegral_indicator_one hS] at hres

private lemma measure_eval_eq_excursionInf_zero (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hsup : ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K)
    {t : ℝ≥0} (ht : 0 < t) :
    P {ω : Ω | DLoc.eval t (X ω) = excursionInf (X ω) t} = 0 := by
  have hmeas_sup : Measurable (fun ω => ⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) :=
    (measurable_iSup_restrict t).comp hX.measurable
  have hmeas_inf : Measurable (fun ω => ⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) :=
    (measurable_iInf_restrict t).comp hX.measurable
  have hmeas_eval : Measurable (fun ω => DLoc.eval t (X ω)) :=
    (DLoc.measurable_eval t).comp hX.measurable
  let p1 : Ω → ℝ × ℝ := fun ω =>
    ((⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u),
      (⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) - DLoc.eval t (X ω))
  let p2 : Ω → ℝ × ℝ := fun ω =>
    (DLoc.eval t (X ω) - (⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u),
      -(⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u))
  have hp1 : Measurable p1 := hmeas_sup.prodMk (hmeas_sup.sub hmeas_eval)
  have hp2 : Measurable p2 := (hmeas_eval.sub hmeas_inf).prodMk hmeas_inf.neg
  have hmap := IsLevyProcess.map_iSup_eq_map_iInf hT hX t
  have hfst := congrArg (fun μ => μ.map Prod.fst) hmap
  have hleft : (P.map p1).map Prod.fst =
      P.map (fun ω => ⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) := by
    rw [Measure.map_map measurable_fst hp1]
    have hfun : Prod.fst ∘ p1 =
        fun ω => ⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u := by
      funext ω
      rfl
    rw [hfun]
  have hright : (P.map p2).map Prod.fst =
      P.map (fun ω => DLoc.eval t (X ω) -
        ⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) := by
    rw [Measure.map_map measurable_fst hp2]
    have hfun : Prod.fst ∘ p2 =
        fun ω => DLoc.eval t (X ω) -
          ⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u := by
      funext ω
      rfl
    rw [hfun]
  rw [hleft, hright] at hfst
  have hsupEq : (fun ω => ⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) =
      fun ω => runSup (X ω) t := by
    funext ω
    exact (runSup_eq_iSup_restrict (X ω) t).symm
  have hinfEq : (fun ω => DLoc.eval t (X ω) -
        ⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) =
      fun ω => DLoc.eval t (X ω) - excursionInf (X ω) t := by
    funext ω
    rw [excursionInf_eq_iInf_restrict (X ω) t]
  rw [hsupEq, hinfEq] at hfst
  have hmeas_run : Measurable (fun ω => runSup (X ω) t) :=
    (measurable_runSup_eval t).comp hX.measurable
  have hmeas_diff : Measurable (fun ω => DLoc.eval t (X ω) - excursionInf (X ω) t) :=
    hmeas_eval.sub (measurable_excursionInf_X hX t)
  have hset_eq : {ω : Ω | DLoc.eval t (X ω) = excursionInf (X ω) t} =
      {ω : Ω | DLoc.eval t (X ω) - excursionInf (X ω) t = 0} := by
    ext ω
    exact sub_eq_zero.symm
  have hmap1 : P {ω : Ω | DLoc.eval t (X ω) - excursionInf (X ω) t = 0} =
      (P.map (fun ω => DLoc.eval t (X ω) - excursionInf (X ω) t)) {0} := by
    simpa only [Set.preimage_singleton] using
      (Measure.map_apply hmeas_diff (measurableSet_singleton (0 : ℝ))).symm
  have hmap2 : (P.map (fun ω => DLoc.eval t (X ω) - excursionInf (X ω) t)) {0} =
      (P.map (fun ω => runSup (X ω) t)) {0} := by
    rw [hfst]
  have hmap3 : (P.map (fun ω => runSup (X ω) t)) {0} =
      P {ω : Ω | runSup (X ω) t = 0} := by
    simpa only [Set.preimage_singleton] using
      Measure.map_apply hmeas_run (measurableSet_singleton (0 : ℝ))
  rw [hset_eq, hmap1, hmap2, hmap3]
  have hnull : P {ω : Ω | ¬ (0 : ℝ) < runSup (X ω) t} = 0 := ae_iff.mp (hsup t ht)
  apply measure_mono_null ?_ hnull
  intro ω hω
  have h0 : runSup (X ω) t = 0 := hω
  change ¬ (0 : ℝ) < runSup (X ω) t
  rw [h0]
  exact not_lt.mpr le_rfl

private lemma tendsto_lintegral_excursionH_zero (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hsup : ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K) (K : ℝ≥0) :
    Tendsto (fun j : ℕ => ∫⁻ ω,
      (∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal (excursionH X j s.toNNReal ω)) ∂P)
      atTop (𝓝 0) := by
  let B : ℕ → ℝ → ℝ≥0∞ := fun j s =>
    ∫⁻ ω, ENNReal.ofReal (excursionH X j s.toNNReal ω) ∂P
  let F : ℝ → ℝ≥0∞ := fun s =>
    P {ω : Ω | DLoc.eval s.toNNReal (X ω) = excursionInf (X ω) s.toNNReal}
  have hmeas_f (j : ℕ) : Measurable (fun p : ℝ × Ω =>
      ENNReal.ofReal (excursionH X j p.1.toNNReal p.2)) := by
    have hcomp := (measurable_excursionH_uncurry hX j).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
    exact ENNReal.measurable_ofReal.comp hcomp
  have hB_meas (j : ℕ) : Measurable (B j) :=
    (hmeas_f j).lintegral_prod_right
  have hswap (j : ℕ) :
      (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (excursionH X j s.toNNReal ω)) ∂P) =
        ∫⁻ s in Icc (0 : ℝ) (K : ℝ), B j s := by
    have hcurry : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ) =>
        ENNReal.ofReal (excursionH X j s.toNNReal ω)) := by
      have hcomp := (measurable_excursionH_uncurry hX j).comp
        ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
      exact ENNReal.measurable_ofReal.comp hcomp
    have hlin := lintegral_lintegral_swap
      (μ := P) (ν := volume.restrict (Icc (0 : ℝ) (K : ℝ)))
      (f := fun ω s => ENNReal.ofReal (excursionH X j s.toNNReal ω))
      hcurry.aemeasurable
    simpa [B] using hlin
  have hanti : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (K : ℝ))),
      Antitone fun j : ℕ => B j s := by
    filter_upwards with s
    intro j k hjk
    exact lintegral_mono fun ω =>
      ENNReal.ofReal_le_ofReal (excursionH_antitone_j X hjk s.toNNReal ω)
  have h0fin : (∫⁻ s in Icc (0 : ℝ) (K : ℝ), B 0 s ∂volume) ≠ ∞ := by
    have hcongr : (∫⁻ s in Icc (0 : ℝ) (K : ℝ), B 0 s ∂volume) =
        ∫⁻ s in Icc (0 : ℝ) (K : ℝ), (1 : ℝ≥0∞) ∂volume := by
      apply lintegral_congr
      intro s
      simp [B, excursionH]
    rw [hcongr, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  have hlim : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (K : ℝ))),
      Tendsto (fun j : ℕ => B j s) atTop (𝓝 (F s)) := by
    filter_upwards with s
    simpa [B, F] using lintegral_ofReal_excursionH_limit hX s.toNNReal
  have hlim_int : Tendsto (fun j : ℕ => ∫⁻ s in Icc (0 : ℝ) (K : ℝ), B j s ∂volume)
      atTop (𝓝 (∫⁻ s in Icc (0 : ℝ) (K : ℝ), F s ∂volume)) :=
    lintegral_tendsto_of_tendsto_of_antitone
      (μ := volume.restrict (Icc (0 : ℝ) (K : ℝ)))
      (fun j => (hB_meas j).aemeasurable) hanti h0fin hlim
  have hpos_ae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (K : ℝ))), (0 : ℝ) < s := by
    rw [ae_iff]
    have hset : {s : ℝ | ¬ (0 : ℝ) < s} = Iic 0 := by
      ext s
      exact not_lt
    have hsubset : Iic (0 : ℝ) ∩ Icc (0 : ℝ) (K : ℝ) ⊆ ({0} : Set ℝ) := by
      intro s hs
      exact Set.mem_singleton_iff.mpr (le_antisymm hs.1 (Set.mem_Icc.mp hs.2).1)
    rw [hset, Measure.restrict_apply measurableSet_Iic]
    exact measure_mono_null hsubset Real.volume_singleton
  have hF_ae_zero : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (K : ℝ))), F s = 0 := by
    filter_upwards [hpos_ae] with s hs
    exact measure_eval_eq_excursionInf_zero hT hX hsup (Real.toNNReal_pos.mpr hs)
  have hzero_int : (∫⁻ s in Icc (0 : ℝ) (K : ℝ), F s ∂volume) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero hF_ae_zero
  rw [hzero_int] at hlim_int
  exact hlim_int.congr' (Eventually.of_forall fun j => (hswap j).symm)


/-- Almost surely, the process does not jump from its running infimum. The hypothesis `hsup` is
the positivity of the running supremum. -/
theorem ae_exists_lt_leftLim_of_jump (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hsup : ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, 0 < pathJump (X ω) r →
      ∃ s < r, DLoc.eval s (X ω) < Function.leftLim (fun s => DLoc.eval s (X ω)) r := by
  classical
  rw [ae_iff]
  let bad : Set Ω := {ω | ¬ ∀ r : ℝ≥0, 0 < pathJump (X ω) r →
      ∃ s < r, DLoc.eval s (X ω) < Function.leftLim (fun s => DLoc.eval s (X ω)) r}
  change P bad = 0
  let badEvent : ℕ → ℚ → Set Ω := fun K a =>
    {ω | ∃ r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
      (a : ℝ) < pathJump (X ω) r ∧
      ∀ s < (r : ℝ≥0),
        Function.leftLim (fun u => DLoc.eval u (X ω)) (r : ℝ≥0) ≤ DLoc.eval s (X ω)}
  have hstep : ∀ (K : ℕ) (a : ℚ), 0 < (a : ℝ) → P (badEvent K a) = 0 := by
    intro K a ha
    let b : ℝ → ℝ := ramp (a : ℝ)
    have hbcont : Continuous b := continuous_ramp (a : ℝ)
    have hbnonneg : ∀ x, 0 ≤ b x := ramp_nonneg (a : ℝ)
    have hbzero : ∀ x ≤ (a : ℝ) / 2, b x = 0 := fun x hx => ramp_zero_of_le (a : ℝ) ha hx
    have hblim : Tendsto b atTop (𝓝 1) := ramp_tendsto_atTop (a : ℝ) ha
    have hex (j : ℕ) := exists_measurable_ge_tsum_jump hT hX hbcont hbnonneg
      (show (0 : ℝ) < (a : ℝ) / 2 by positivity) hbzero hblim
      (H := excursionH X j) (M := 1)
      (fun s ω => excursionH_nonneg X j s ω)
      (fun s ω => excursionH_le_one X j s ω)
      (measurable_excursionH_uncurry hX j)
      (fun s => measurable_excursionH_adapted X j s)
      (fun ω => excursionH_tendsto_nhdsLT X j ω) (K : ℝ≥0)
    let J : ℕ → Ω → ℝ≥0∞ := fun j => Classical.choose (hex j)
    have hJ_meas (j : ℕ) : Measurable (J j) := (Classical.choose_spec (hex j)).1
    have hJ_dom (j : ℕ) : ∀ᵐ ω ∂P,
        (∑' r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
          ENNReal.ofReal (Function.leftLim (fun s => excursionH X j s ω) r *
            b (DLoc.eval r (X ω) - Function.leftLim (fun s => DLoc.eval s (X ω)) r)))
          ≤ J j ω := (Classical.choose_spec (hex j)).2.1
    have hJ_bound (j : ℕ) : ∫⁻ ω, J j ω ∂P ≤
        (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
            ENNReal.ofReal (excursionH X j s.toNNReal ω)) ∂P) *
          ∫⁻ r, ENNReal.ofReal (b r) ∂T.π := (Classical.choose_spec (hex j)).2.2
    let Ndom : ℕ → Set Ω := fun j =>
      toMeasurable P {ω | ¬ (∑' r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
        ENNReal.ofReal (Function.leftLim (fun s => excursionH X j s ω) r *
          b (DLoc.eval r (X ω) - Function.leftLim (fun s => DLoc.eval s (X ω)) r))
        ≤ J j ω)}
    have hNdom_meas (j : ℕ) : MeasurableSet (Ndom j) :=
      measurableSet_toMeasurable P _
    have hNdom_null (j : ℕ) : P (Ndom j) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp (hJ_dom j)
    have hNdom_sub (j : ℕ) :
        {ω | ¬ (∑' r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
          ENNReal.ofReal (Function.leftLim (fun s => excursionH X j s ω) r *
            b (DLoc.eval r (X ω) - Function.leftLim (fun s => DLoc.eval s (X ω)) r))
          ≤ J j ω)} ⊆ Ndom j := subset_toMeasurable P _
    let BadKA : Set Ω := ⋂ j : ℕ, ({ω | (1 : ℝ≥0∞) ≤ J j ω} ∪ Ndom j)
    have hsub : badEvent K a ⊆ BadKA := by
      intro ω hω
      simp only [BadKA, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
      intro j
      by_cases hN : ω ∈ Ndom j
      · exact Or.inr hN
      · left
        have hdom : (∑' r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
            ENNReal.ofReal (Function.leftLim (fun s => excursionH X j s ω) r *
              b (DLoc.eval r (X ω) - Function.leftLim (fun s => DLoc.eval s (X ω)) r)))
            ≤ J j ω := by
          by_contra hlt
          exact hN (hNdom_sub j hlt)
        rcases hω with ⟨r, hajump, hmin⟩
        have hrpos : (0 : ℝ≥0) < (r : ℝ≥0) := r.2.1
        have hleftH : Function.leftLim (fun s => excursionH X j s ω) (r : ℝ≥0) = 1 :=
          leftLim_excursionH_eq_one X j ω hrpos hmin
        have hb1 : b (DLoc.eval (r : ℝ≥0) (X ω) -
            Function.leftLim (fun s => DLoc.eval s (X ω)) (r : ℝ≥0)) = 1 := by
          rw [← pathJump]
          exact ramp_one_of_le (a : ℝ) ha (le_of_lt hajump)
        have hterm : ENNReal.ofReal
            (Function.leftLim (fun s => excursionH X j s ω) (r : ℝ≥0) *
              b (DLoc.eval (r : ℝ≥0) (X ω) -
                Function.leftLim (fun s => DLoc.eval s (X ω)) (r : ℝ≥0))) = 1 := by
          rw [hleftH, hb1]
          simp
        have hle := ENNReal.le_tsum
          (f := fun r' : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0) =>
            ENNReal.ofReal (Function.leftLim (fun s => excursionH X j s ω) r' *
              b (DLoc.eval r' (X ω) -
                Function.leftLim (fun s => DLoc.eval s (X ω)) r'))) r
        rw [hterm] at hle
        exact le_trans hle hdom
    have hP_bad_le (j : ℕ) : P BadKA ≤ ∫⁻ ω, J j ω ∂P := by
      have hmeasS : MeasurableSet {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} :=
        measurableSet_le measurable_const (hJ_meas j)
      calc
        P BadKA ≤ P ({ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} ∪ Ndom j) :=
          measure_mono (Set.iInter_subset _ j)
        _ ≤ P {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} + P (Ndom j) := measure_union_le _ _
        _ = P {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} := by rw [hNdom_null j, add_zero]
        _ = ∫⁻ ω, ({ω : Ω | (1 : ℝ≥0∞) ≤ J j ω}).indicator (1 : Ω → ℝ≥0∞) ω ∂P :=
          (lintegral_indicator_one hmeasS).symm
        _ ≤ ∫⁻ ω, J j ω ∂P := by
          apply lintegral_mono
          intro ω
          by_cases hω : (1 : ℝ≥0∞) ≤ J j ω
          · have hmem : ω ∈ {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} := hω
            rw [Set.indicator_of_mem hmem]
            exact hω
          · have hnot : ω ∉ {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} := hω
            rw [Set.indicator_of_notMem hnot]
            exact bot_le
    have hA_tendsto : Tendsto (fun j : ℕ =>
        ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (excursionH X j s.toNNReal ω)) ∂P) atTop (𝓝 0) :=
      tendsto_lintegral_excursionH_zero hT hX hsup (K : ℝ≥0)
    have hCtop : ∫⁻ r, ENNReal.ofReal (b r) ∂T.π ≠ ∞ :=
      ramp_lintegral_ne_top hT ha
    have hprod_tendsto : Tendsto (fun j : ℕ =>
        (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (excursionH X j s.toNNReal ω)) ∂P) *
        ∫⁻ r, ENNReal.ofReal (b r) ∂T.π) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const hA_tendsto (Or.inr hCtop)
      simpa using h
    have hBadKA_zero : P BadKA = 0 := by
      have hle0 : P BadKA ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds hprod_tendsto
          (fun j => le_trans (hP_bad_le j) (hJ_bound j))
      exact le_antisymm hle0 bot_le
    exact measure_mono_null hsub hBadKA_zero
  have hbad_sub : bad ⊆ ⋃ K : ℕ, ⋃ a : {a : ℚ // 0 < (a : ℝ)}, badEvent K a := by
    intro ω hω
    simp only [bad, Set.mem_ofPred_eq] at hω
    push Not at hω
    rcases hω with ⟨r, hjr, hmin⟩
    have hr0 : r ≠ 0 := by
      intro hzero
      subst r
      rw [pathJump_zero (X ω)] at hjr
      exact lt_irrefl 0 hjr
    have hrpos : 0 < r := lt_of_le_of_ne bot_le (Ne.symm hr0)
    obtain ⟨K, hKr⟩ : ∃ K : ℕ, r ≤ (K : ℝ≥0) := by
      refine ⟨⌈(r : ℝ)⌉₊, ?_⟩
      have h : (r : ℝ) ≤ (⌈(r : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      exact_mod_cast h
    obtain ⟨a, ha0, haj⟩ := exists_rat_btwn hjr
    refine Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr ⟨⟨a, ha0⟩, ?_⟩⟩
    exact ⟨⟨r, hrpos, hKr⟩, haj, hmin⟩
  have hnull : P (⋃ K : ℕ, ⋃ a : {a : ℚ // 0 < (a : ℝ)}, badEvent K a) = 0 := by
    apply measure_iUnion_null
    intro K
    apply measure_iUnion_null
    intro a
    exact hstep K a a.2
  exact measure_mono_null hbad_sub hnull



/-! ## The bridge scale and shifted paths -/

private noncomputable abbrev half : ℝ≥0 := NNReal.mk (1 / 2) (by norm_num)

private lemma half_coe : (half : ℝ) = 1 / 2 := rfl

private lemma half_pos : (0 : ℝ≥0) < half := by
  change (0 : ℝ) < (1 / 2 : ℝ)
  norm_num

private lemma half_lt_one : (half : ℝ) < 1 := by
  rw [half_coe]
  norm_num

/-- Rational times below `1/2` tending to `1/2`. -/
private noncomputable def halfCoverR (n : ℕ) : ℝ≥0 :=
  NNReal.mk (1 / 2 - 1 / (2 * (n + 2 : ℝ))) (by
    have hpos : (0 : ℝ) < 2 * (n + 2 : ℝ) := by positivity
    have hge : (2 : ℝ) ≤ 2 * (n + 2 : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hle : 1 / (2 * (n + 2 : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith
    linarith)

private lemma halfCoverR_coe (n : ℕ) :
    (halfCoverR n : ℝ) = 1 / 2 - 1 / (2 * (n + 2 : ℝ)) := rfl

private lemma halfCoverR_lt_half (n : ℕ) : (halfCoverR n : ℝ) < 1 / 2 := by
  rw [halfCoverR_coe]
  have hpos : (0 : ℝ) < 1 / (2 * (n + 2 : ℝ)) := by positivity
  linarith

private lemma tendsto_halfCoverR :
    Tendsto (fun n : ℕ => (halfCoverR n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
    exact tendsto_const_nhds.div_atTop hden
  have h2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 / (n + 2))) atTop (𝓝 0) := by
    simpa using h1.const_mul (1 / 2 : ℝ)
  have hfun : (fun n : ℕ => (halfCoverR n : ℝ)) =
      fun n : ℕ => (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / (n + 2)) := by
    funext n
    rw [halfCoverR_coe]
    field_simp
  rw [hfun]
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h2

private lemma leftLim_restrict_compact {T a : ℝ} (haT : a ≤ T) (g : D T ℝ)
    {t : Set.Icc (0 : ℝ) a} (ht : 0 < (t : ℝ)) :
    Function.leftLim (BGW.Skorokhod.restrict haT g) t =
      Function.leftLim g ⟨(t : ℝ), t.2.1, by linarith [t.2.2]⟩ := by
  have ha0 : 0 ≤ a := t.2.1.trans t.2.2
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) a)
      ⟨⟨0, le_rfl, ha0⟩, ht⟩
  let inc : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) T := fun s =>
    ⟨(s : ℝ), s.2.1, by linarith [s.2.2]⟩
  have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
  have hmap : Tendsto inc (𝓝[<] t) (𝓝[<] inc t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (hinc.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs
  have h1 : Tendsto (BGW.Skorokhod.restrict haT g) (𝓝[<] t)
      (𝓝 (Function.leftLim (BGW.Skorokhod.restrict haT g) t)) :=
    (isCadlag (BGW.Skorokhod.restrict haT g)).tendsto_nhdsLT_leftLim t
  have h2 : Tendsto (fun s => g (inc s)) (𝓝[<] t)
      (𝓝 (Function.leftLim g (inc t))) :=
    (isCadlag g).tendsto_nhdsLT_leftLim (inc t) |>.comp hmap
  have hsame : (fun s : Set.Icc (0 : ℝ) a => BGW.Skorokhod.restrict haT g s) =
      fun s => g (inc s) := rfl
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall (fun x => congrFun hsame x))) h2

/-- The increment path of a compact path after time `s`, on `[0, r]`. -/
private noncomputable def compactShiftInc (s r : ℝ≥0) (f : D ((s + r : ℝ≥0) : ℝ) ℝ) :
    D (r : ℝ) ℝ where
  toFun t := f ⟨(s : ℝ) + (t : ℝ), add_nonneg (NNReal.coe_nonneg s) t.2.1,
      by rw [NNReal.coe_add]; exact add_le_add_right t.2.2 (s : ℝ)⟩ -
    f ⟨(s : ℝ), NNReal.coe_nonneg s, by rw [NNReal.coe_add]; exact le_add_of_nonneg_right (NNReal.coe_nonneg r)⟩
  isCadlag' := by
    let inc : Set.Icc (0 : ℝ) (r : ℝ) → Set.Icc (0 : ℝ) ((s + r : ℝ≥0) : ℝ) := fun t =>
      ⟨(s : ℝ) + (t : ℝ), add_nonneg (NNReal.coe_nonneg s) t.2.1,
        by rw [NNReal.coe_add]; exact add_le_add_right t.2.2 (s : ℝ)⟩
    have hinc : Continuous inc :=
      Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
    have hcad : IsCadlag (f ∘ inc) := by
      constructor
      · intro x
        have hmap : Set.MapsTo inc (Set.Ioi x) (Set.Ioi (inc x)) := by
          intro y hy
          change (y : ℝ) > (x : ℝ) at hy
          change (s : ℝ) + (y : ℝ) > (s : ℝ) + (x : ℝ)
          linarith
        exact (isCadlag f).isRightContinuous (inc x) |>.comp
          (hinc.continuousAt.continuousWithinAt) hmap
      · intro x
        obtain ⟨l, hl⟩ := (isCadlag f).tendsto_nhdsLT (inc x)
        have hmem : ∀ᶠ y in 𝓝[<] x, inc y ∈ Set.Iio (inc x) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          change (y : ℝ) < (x : ℝ) at hy
          change (s : ℝ) + (y : ℝ) < (s : ℝ) + (x : ℝ)
          linarith
        have hincLeft : Tendsto inc (𝓝[<] x) (𝓝[<] (inc x)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨tendsto_nhdsWithin_of_tendsto_nhds hinc.continuousAt, hmem⟩
        exact ⟨l, hl.comp hincLeft⟩
    exact hcad.continuous_comp (g := fun y : ℝ => y - f ⟨(s : ℝ), s.2, by rw [NNReal.coe_add]; exact le_add_of_nonneg_right (NNReal.coe_nonneg r)⟩)
      (by fun_prop)

private lemma measurable_compactShiftInc (s r : ℝ≥0) :
    Measurable (compactShiftInc s r) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (compactShiftInc s r)
      (inferInstance : MeasurableSpace (D (r : ℝ) ℝ)) ≤
    (inferInstance : MeasurableSpace (D ((s + r : ℝ≥0) : ℝ) ℝ))
  rw [measurableSpace_eq_iSup_comap_eval (T := (r : ℝ)) (E := ℝ) (S := Set.univ)
    dense_univ r.2 (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t ht
  have hs0 : 0 ≤ (s : ℝ) + (t : ℝ) :=
    add_nonneg (NNReal.coe_nonneg s) t.2.1
  have hsT' : (s : ℝ) + (t : ℝ) ≤ ((s + r : ℝ≥0) : ℝ) :=
    by rw [NNReal.coe_add]; exact add_le_add_right t.2.2 (s : ℝ)
  have hdiff : Measurable (fun f : D ((s + r : ℝ≥0) : ℝ) ℝ =>
      f ⟨(s : ℝ) + (t : ℝ), hs0, hsT'⟩ - f ⟨(s : ℝ), s.2, by rw [NNReal.coe_add]; exact le_add_of_nonneg_right (NNReal.coe_nonneg r)⟩) :=
    (measurable_eval _).sub (measurable_eval _)
  simpa only [compactShiftInc, coe_mk] using hdiff.comap_le

private lemma compactShiftInc_apply (s r : ℝ≥0) (f : D ((s + r : ℝ≥0) : ℝ) ℝ)
    (t : Set.Icc (0 : ℝ) (r : ℝ)) :
    compactShiftInc s r f t = f ⟨(s : ℝ) + (t : ℝ),
      add_nonneg (NNReal.coe_nonneg s) t.2.1, by rw [NNReal.coe_add]; exact add_le_add_right t.2.2 (s : ℝ)⟩ -
        f ⟨(s : ℝ), NNReal.coe_nonneg s, by rw [NNReal.coe_add]; exact le_add_of_nonneg_right (NNReal.coe_nonneg r)⟩ := rfl

private lemma leftLim_compactShiftInc (s r : ℝ≥0) (f : D ((s + r : ℝ≥0) : ℝ) ℝ)
    {t : Set.Icc (0 : ℝ) (r : ℝ)} (ht : 0 < (t : ℝ)) :
    Function.leftLim (compactShiftInc s r f) t =
      Function.leftLim f ⟨(s : ℝ) + (t : ℝ),
        add_nonneg (NNReal.coe_nonneg s) t.2.1, by rw [NNReal.coe_add]; exact add_le_add_right t.2.2 (s : ℝ)⟩ -
        f ⟨(s : ℝ), NNReal.coe_nonneg s, by rw [NNReal.coe_add]; exact le_add_of_nonneg_right (NNReal.coe_nonneg r)⟩ := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) (r : ℝ)) ⟨⟨0, le_rfl, r.2⟩, ht⟩
  let inc : Set.Icc (0 : ℝ) (r : ℝ) → Set.Icc (0 : ℝ) ((s + r : ℝ≥0) : ℝ) := fun u =>
    ⟨(s : ℝ) + (u : ℝ), add_nonneg (NNReal.coe_nonneg s) u.2.1,
      by rw [NNReal.coe_add]; exact add_le_add_right u.2.2 (s : ℝ)⟩
  have hinc : Continuous inc :=
    Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
  have hmap : Tendsto inc (𝓝[<] t) (𝓝[<] inc t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (hinc.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change (u : ℝ) < (t : ℝ) at hu
      apply Subtype.coe_lt_coe.mp
      change (s : ℝ) + (u : ℝ) < (s : ℝ) + (t : ℝ)
      linarith
  have h1 : Tendsto (compactShiftInc s r f) (𝓝[<] t)
      (𝓝 (Function.leftLim (compactShiftInc s r f) t)) :=
    (isCadlag (compactShiftInc s r f)).tendsto_nhdsLT_leftLim t
  have h2 : Tendsto (fun u => f (inc u)) (𝓝[<] t) (𝓝 (Function.leftLim f (inc t))) :=
    (isCadlag f).tendsto_nhdsLT_leftLim (inc t) |>.comp hmap
  have hsame : (fun u : Set.Icc (0 : ℝ) (r : ℝ) => compactShiftInc s r f u) =
      fun u => f (inc u) - f ⟨(s : ℝ), s.2, by rw [NNReal.coe_add]; exact le_add_of_nonneg_right (NNReal.coe_nonneg r)⟩ := by
    funext u
    exact compactShiftInc_apply s r f u
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall (fun x => congrFun hsame x))) (h2.sub_const _)

private lemma compactShiftInc_restrict_DLoc (s r : ℝ≥0) (f : DLoc) :
    compactShiftInc s r (DLoc.restrict (s + r) f) = DLoc.restrict r (DLoc.shift s f) := by
  ext t
  rw [compactShiftInc_apply]
  have h1 : f.1 ⟨(s : ℝ) + (t : ℝ), add_nonneg (NNReal.coe_nonneg s) t.2.1⟩ =
      f.1 (s + ⟨(t : ℝ), t.2.1⟩) := rfl
  have h2 : f.1 ⟨(s : ℝ), NNReal.coe_nonneg s⟩ = f.1 s := rfl
  change f.1 ⟨(s : ℝ) + (t : ℝ), add_nonneg (NNReal.coe_nonneg s) t.2.1⟩ -
      f.1 ⟨(s : ℝ), NNReal.coe_nonneg s⟩ =
    f.1 (s + ⟨(t : ℝ), t.2.1⟩) - f.1 s
  rw [h1, h2]

private lemma compactShiftInc_restrict_eval {s r : ℝ≥0} (f : D 1 ℝ)
    (hT1 : ((s + r : ℝ≥0) : ℝ) ≤ 1) {u : Set.Icc (0 : ℝ) (r : ℝ)}
    (t : unitInterval) (ht : (t : ℝ) = (s : ℝ) + (u : ℝ)) :
    compactShiftInc s r (BGW.Skorokhod.restrict hT1 f) u =
      f t - f ⟨(s : ℝ), NNReal.coe_nonneg s,
        le_trans (by rw [NNReal.coe_add]; exact le_add_of_nonneg_right (NNReal.coe_nonneg r)) hT1⟩ := by
  have hsle : (s : ℝ) ≤ ((s + r : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add]
    exact le_add_of_nonneg_right (NNReal.coe_nonneg r)
  have hsu : (s : ℝ) + (u : ℝ) ≤ ((s + r : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add]
    exact add_le_add_right u.2.2 (s : ℝ)
  have ht1 : (s : ℝ) ≤ 1 := hsle.trans hT1
  rw [compactShiftInc_apply]
  have h1 : (BGW.Skorokhod.restrict hT1 f) ⟨(s : ℝ) + (u : ℝ),
      add_nonneg (NNReal.coe_nonneg s) u.2.1, hsu⟩ = f t := by
    change f ⟨(s : ℝ) + (u : ℝ), add_nonneg (NNReal.coe_nonneg s) u.2.1,
      hsu.trans hT1⟩ = f t
    congr 1
    apply Subtype.ext
    exact ht.symm
  have h2 : (BGW.Skorokhod.restrict hT1 f) ⟨(s : ℝ), NNReal.coe_nonneg s, hsle⟩ =
      f ⟨(s : ℝ), NNReal.coe_nonneg s, ht1⟩ := rfl
  rw [h1, h2]

private lemma compactShiftInc_restrict_leftLim {s r : ℝ≥0} (f : D 1 ℝ)
    (hT1 : ((s + r : ℝ≥0) : ℝ) ≤ 1) {u : Set.Icc (0 : ℝ) (r : ℝ)} (hu : 0 < (u : ℝ))
    (t : unitInterval) (ht : (t : ℝ) = (s : ℝ) + (u : ℝ)) :
    Function.leftLim (compactShiftInc s r (BGW.Skorokhod.restrict hT1 f)) u =
      Function.leftLim f t - f ⟨(s : ℝ), NNReal.coe_nonneg s,
        le_trans (by rw [NNReal.coe_add]; exact le_add_of_nonneg_right (NNReal.coe_nonneg r)) hT1⟩ := by
  have hsle : (s : ℝ) ≤ ((s + r : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add]
    exact le_add_of_nonneg_right (NNReal.coe_nonneg r)
  have hsu : (s : ℝ) + (u : ℝ) ≤ ((s + r : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_add]
    exact add_le_add_right u.2.2 (s : ℝ)
  have ht1 : (s : ℝ) ≤ 1 := hsle.trans hT1
  rw [leftLim_compactShiftInc s r (BGW.Skorokhod.restrict hT1 f) hu]
  have hu' : 0 < ((⟨(s : ℝ) + (u : ℝ), add_nonneg (NNReal.coe_nonneg s) u.2.1, hsu⟩ :
      Set.Icc (0 : ℝ) ((s + r : ℝ≥0) : ℝ)) : ℝ) :=
    add_pos_of_nonneg_of_pos (NNReal.coe_nonneg s) hu
  have hlim : Function.leftLim (BGW.Skorokhod.restrict hT1 f)
      ⟨(s : ℝ) + (u : ℝ), add_nonneg (NNReal.coe_nonneg s) u.2.1, hsu⟩ =
      Function.leftLim f t := by
    have h := leftLim_restrict_compact hT1 f hu'
    have heq : (⟨(s : ℝ) + (u : ℝ), add_nonneg (NNReal.coe_nonneg s) u.2.1,
        hsu.trans hT1⟩ : unitInterval) = t := by
      apply Subtype.ext
      exact ht.symm
    simpa [heq] using h
  have h2 : (BGW.Skorokhod.restrict hT1 f) ⟨(s : ℝ), NNReal.coe_nonneg s, hsle⟩ =
      f ⟨(s : ℝ), NNReal.coe_nonneg s, ht1⟩ := rfl
  rw [hlim, h2]

private lemma extendToDLoc_eval {T : ℝ≥0} (g : D (T : ℝ) ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    DLoc.eval t (BGW.Skorokhod.extendToDLoc T g) =
      g ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast ht⟩ := by
  change g ⟨min (t : ℝ) (T : ℝ), le_min (NNReal.coe_nonneg t) (NNReal.coe_nonneg T),
      min_le_right _ _⟩ = g ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast ht⟩
  congr 1
  apply Subtype.ext
  exact min_eq_left (by exact_mod_cast ht)

private lemma extendToDLoc_leftLim {T : ℝ≥0} (g : D (T : ℝ) ℝ) {t : ℝ≥0}
    (ht0 : 0 < t) (htT : t ≤ T) :
    Function.leftLim (BGW.Skorokhod.extendToDLoc T g).1 t =
      Function.leftLim g ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast htT⟩ := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, ht0⟩
  let κ : ℝ≥0 → Set.Icc (0 : ℝ) (T : ℝ) := fun u =>
    ⟨min (u : ℝ) T, le_min u.2 T.2, min_le_right _ _⟩
  have hκc : Continuous κ :=
    Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _
  have hκt : κ t = ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast htT⟩ := by
    apply Subtype.ext
    change min (t : ℝ) (T : ℝ) = (t : ℝ)
    exact min_eq_left (by exact_mod_cast htT)
  have hmap : Tendsto κ (𝓝[<] t) (𝓝[<] κ t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [hκt] using (hκc.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change (u : ℝ) < (t : ℝ) at hu
      apply Subtype.coe_lt_coe.mp
      change min (u : ℝ) (T : ℝ) < min (t : ℝ) (T : ℝ)
      have huT : (u : ℝ) ≤ (T : ℝ) := hu.le.trans (by exact_mod_cast htT)
      rw [min_eq_left huT, min_eq_left (by exact_mod_cast htT)]
      exact hu
  have h1 : Tendsto (BGW.Skorokhod.extendToDLoc T g).1 (𝓝[<] t)
      (𝓝 (Function.leftLim (BGW.Skorokhod.extendToDLoc T g).1 t)) :=
    (BGW.Skorokhod.extendToDLoc T g).2.tendsto_nhdsLT_leftLim t
  have h2 : Tendsto (fun u => g (κ u)) (𝓝[<] t)
      (𝓝 (Function.leftLim g (κ t))) :=
    (isCadlag g).tendsto_nhdsLT_leftLim (κ t) |>.comp hmap
  have hsame : (fun u : ℝ≥0 => (BGW.Skorokhod.extendToDLoc T g).1 u) =
      fun u => g (κ u) := rfl
  have hres := tendsto_nhds_unique (h1.congr' (Eventually.of_forall (fun x => congrFun hsame x))) h2
  simpa [hκt] using hres

private lemma measurable_dloc_leftLim₂ :
    Measurable (fun p : DLoc × ℝ≥0 => Function.leftLim p.1.1 p.2) := by
  have hmeas (n : ℕ) : Measurable (fun p : DLoc × ℝ≥0 =>
      DLoc.eval (Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) p.1) := by
    have hτ : Measurable (fun p : DLoc × ℝ≥0 =>
        Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) := by
      have hc : Measurable (fun p : DLoc × ℝ≥0 => (p.2 : ℝ)) :=
        measurable_coe_nnreal_real.comp measurable_snd
      have hmax : Measurable (fun p : DLoc × ℝ≥0 =>
          max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ))) :=
        measurable_const.max (hc.sub measurable_const)
      exact measurable_real_toNNReal.comp hmax
    exact DLoc.measurable_eval₂.comp (measurable_fst.prodMk hτ)
  apply measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (p : DLoc × ℝ≥0) =>
      DLoc.eval (Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) p.1) hmeas
  rw [tendsto_pi_nhds]
  intro p
  by_cases hp0 : (p.2 : ℝ) = 0
  · have hbot : IsBot p.2 := by
      intro u
      change (p.2 : ℝ) ≤ (u : ℝ)
      rw [hp0]
      exact u.2
    rw [leftLim_eq_of_isBot hbot]
    have hfun : (fun n : ℕ =>
        DLoc.eval (Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) p.1) =
        fun _ => DLoc.eval 0 p.1 := by
      funext n
      rw [hp0]
      have hle : (0 - 1 / (n + 1 : ℝ)) ≤ 0 := by
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
      rw [max_eq_left hle, Real.toNNReal_zero]
    rw [hfun]
    have hp2 : p.2 = 0 := Subtype.ext hp0
    rw [hp2]
    exact tendsto_const_nhds
  · have hp_pos : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2 (Ne.symm hp0)
    have hτ : Tendsto (fun n : ℕ =>
        Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) atTop (𝓝[<] p.2) := by
      have hval : Tendsto (fun n : ℕ => max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ))) atTop
          (𝓝 (p.2 : ℝ)) := by
        have h : Tendsto (fun n : ℕ => (p.2 : ℝ) - 1 / (n + 1 : ℝ)) atTop
            (𝓝 (p.2 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (p.2 : ℝ))).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine h.congr' ?_
        filter_upwards [h.eventually (eventually_gt_nhds hp_pos)] with n hn
        exact (max_eq_right hn.le).symm
      have hNN : Tendsto (fun n : ℕ =>
          Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) atTop (𝓝 p.2) := by
        have h := tendsto_real_toNNReal hval
        rwa [Real.toNNReal_coe] at h
      refine tendsto_nhdsWithin_iff.mpr ⟨hNN, ?_⟩
      filter_upwards with n
      apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ (le_max_left _ _)]
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      exact max_lt hp_pos (by linarith)
    have hlim := p.1.2.tendsto_nhdsLT_leftLim p.2 |>.comp hτ
    simpa only [DLoc.eval, Function.comp_def] using hlim

/-- A positive jump whose left limit is the running infimum from the left. -/
private def BadJumpOn (T : ℝ≥0) (g : D (T : ℝ) ℝ) : Prop :=
  ∃ t : Set.Icc (0 : ℝ) (T : ℝ), 0 < (t : ℝ) ∧
    0 < g t - Function.leftLim g t ∧
    ∀ s : Set.Icc (0 : ℝ) (T : ℝ), (s : ℝ) < (t : ℝ) → Function.leftLim g t ≤ g s

/-- A negative jump. -/
private def NegJumpOn (T : ℝ≥0) (g : D (T : ℝ) ℝ) : Prop :=
  ∃ t : Set.Icc (0 : ℝ) (T : ℝ), g t < Function.leftLim g t

private noncomputable def coverTime (T : ℝ≥0) (n : ℕ) (g : D (T : ℝ) ℝ) : ℝ≥0 :=
  (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)).untopD 0

private lemma measurable_coverTime (T : ℝ≥0) (n : ℕ) :
    Measurable (coverTime T n) := by
  have h : Measurable (fun g : D (T : ℝ) ℝ =>
      BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)) :=
    (BGW.Skorokhod.localJumpTimeCover_spec.1 n).comp (BGW.Skorokhod.measurable_extendToDLoc T)
  exact h.untopD 0

private def BadJumpCov (T : ℝ≥0) (n : ℕ) (g : D (T : ℝ) ℝ) : Prop :=
  let τ := coverTime T n g
  let F := BGW.Skorokhod.extendToDLoc T g
  0 < (τ : ℝ) ∧ (τ : ℝ) ≤ (T : ℝ) ∧
    0 < DLoc.eval τ F - Function.leftLim (fun s => DLoc.eval s F) τ ∧
    ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) < (τ : ℝ) →
      Function.leftLim (fun s => DLoc.eval s F) τ ≤
        DLoc.eval (Real.toNNReal (r : ℝ)) F

private def NegJumpCov (T : ℝ≥0) (n : ℕ) (g : D (T : ℝ) ℝ) : Prop :=
  let τ := coverTime T n g
  let F := BGW.Skorokhod.extendToDLoc T g
  0 < (τ : ℝ) ∧ (τ : ℝ) ≤ (T : ℝ) ∧
    DLoc.eval τ F < Function.leftLim (fun s => DLoc.eval s F) τ

private lemma measurableSet_badJumpCov (T : ℝ≥0) (n : ℕ) :
    MeasurableSet {g : D (T : ℝ) ℝ | BadJumpCov T n g} := by
  let τ : D (T : ℝ) ℝ → ℝ≥0 := coverTime T n
  let F : D (T : ℝ) ℝ → DLoc := BGW.Skorokhod.extendToDLoc T
  have hτ : Measurable τ := measurable_coverTime T n
  have hF : Measurable F := BGW.Skorokhod.measurable_extendToDLoc T
  have hτR : Measurable (fun g => (τ g : ℝ)) :=
    measurable_coe_nnreal_real.comp hτ
  have hEvalτ : Measurable (fun g => DLoc.eval (τ g) (F g)) :=
    DLoc.measurable_eval₂.comp (hF.prodMk hτ)
  have hLeftτ : Measurable (fun g =>
      Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)) := by
    have h := measurable_dloc_leftLim₂.comp (hF.prodMk hτ)
    simpa [DLoc.eval, Function.comp_def] using h
  have hEvalR (r : ℚ) : Measurable (fun g =>
      DLoc.eval (Real.toNNReal (r : ℝ)) (F g)) :=
    (DLoc.measurable_eval _).comp hF
  have h1 : MeasurableSet {g : D (T : ℝ) ℝ | 0 < (τ g : ℝ)} :=
    measurableSet_lt measurable_const hτR
  have h2 : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (T : ℝ)} :=
    measurableSet_le hτR measurable_const
  have h3 : MeasurableSet {g : D (T : ℝ) ℝ |
      0 < DLoc.eval (τ g) (F g) - Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} :=
    measurableSet_lt measurable_const (hEvalτ.sub hLeftτ)
  have h4 : MeasurableSet {g : D (T : ℝ) ℝ | ∀ r : ℚ, 0 ≤ (r : ℝ) →
      (r : ℝ) < (τ g : ℝ) →
      Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
        DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} := by
    have hset : {g : D (T : ℝ) ℝ | ∀ r : ℚ, 0 ≤ (r : ℝ) →
        (r : ℝ) < (τ g : ℝ) →
        Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} =
        ⋂ r : ℚ, {g : D (T : ℝ) ℝ | 0 ≤ (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
          Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
            DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    apply MeasurableSet.iInter
    intro r
    have hA : MeasurableSet {g : D (T : ℝ) ℝ | (r : ℝ) < 0} :=
      measurableSet_lt measurable_const measurable_const
    have hB : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (r : ℝ)} :=
      measurableSet_le hτR measurable_const
    have hC : MeasurableSet {g : D (T : ℝ) ℝ |
        Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} :=
      measurableSet_le hLeftτ (hEvalR r)
    convert hA.union (hB.union hC) using 1
    ext g
    constructor
    · intro hg
      by_cases hr0 : (r : ℝ) < 0
      · exact Or.inl hr0
      · by_cases hlt : (r : ℝ) < (τ g : ℝ)
        · exact Or.inr (Or.inr (hg (le_of_not_gt hr0) hlt))
        · exact Or.inr (Or.inl (le_of_not_gt hlt))
    · rintro (hneg | hleT | hleE)
      · intro _
        have hrneg : (r : ℝ) < 0 := hneg
        linarith
      · intro h0 hlt
        have hle : (τ g : ℝ) ≤ (r : ℝ) := hleT
        linarith
      · intro _ _
        exact hleE
  have hset : {g : D (T : ℝ) ℝ | BadJumpCov T n g} =
      {g | 0 < (τ g : ℝ)} ∩ ({g | (τ g : ℝ) ≤ (T : ℝ)} ∩
        ({g | 0 < DLoc.eval (τ g) (F g) -
            Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} ∩
          {g | ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
            Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
              DLoc.eval (Real.toNNReal (r : ℝ)) (F g)})) := by
    rfl
  rw [hset]
  exact h1.inter (h2.inter (h3.inter h4))

private lemma measurableSet_negJumpCov (T : ℝ≥0) (n : ℕ) :
    MeasurableSet {g : D (T : ℝ) ℝ | NegJumpCov T n g} := by
  let τ : D (T : ℝ) ℝ → ℝ≥0 := coverTime T n
  let F : D (T : ℝ) ℝ → DLoc := BGW.Skorokhod.extendToDLoc T
  have hτ : Measurable τ := measurable_coverTime T n
  have hF : Measurable F := BGW.Skorokhod.measurable_extendToDLoc T
  have hτR : Measurable (fun g => (τ g : ℝ)) :=
    measurable_coe_nnreal_real.comp hτ
  have hEvalτ : Measurable (fun g => DLoc.eval (τ g) (F g)) :=
    DLoc.measurable_eval₂.comp (hF.prodMk hτ)
  have hLeftτ : Measurable (fun g =>
      Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)) := by
    have h := measurable_dloc_leftLim₂.comp (hF.prodMk hτ)
    simpa [DLoc.eval, Function.comp_def] using h
  have h1 : MeasurableSet {g : D (T : ℝ) ℝ | 0 < (τ g : ℝ)} :=
    measurableSet_lt measurable_const hτR
  have h2 : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (T : ℝ)} :=
    measurableSet_le hτR measurable_const
  have h3 : MeasurableSet {g : D (T : ℝ) ℝ |
      DLoc.eval (τ g) (F g) < Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} :=
    measurableSet_lt hEvalτ hLeftτ
  have hset : {g : D (T : ℝ) ℝ | NegJumpCov T n g} =
      {g | 0 < (τ g : ℝ)} ∩ ({g | (τ g : ℝ) ≤ (T : ℝ)} ∩
        {g | DLoc.eval (τ g) (F g) <
          Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)}) := by
    rfl
  rw [hset]
  exact h1.inter (h2.inter h3)

private lemma extendToDLoc_eval_Icc {T : ℝ≥0} (g : D (T : ℝ) ℝ) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    DLoc.eval ⟨(t : ℝ), t.2.1⟩ (BGW.Skorokhod.extendToDLoc T g) = g t := by
  have h := extendToDLoc_eval g (t := ⟨(t : ℝ), t.2.1⟩) (by exact_mod_cast t.2.2)
  have he : (⟨(↑(⟨(t : ℝ), t.2.1⟩ : ℝ≥0) : ℝ), (⟨(t : ℝ), t.2.1⟩ : ℝ≥0).2,
      by exact_mod_cast t.2.2⟩ : Set.Icc (0 : ℝ) (T : ℝ)) = t := by
    apply Subtype.ext
    rfl
  exact h.trans (congrArg g he)

private lemma extendToDLoc_leftLim_Icc {T : ℝ≥0} (g : D (T : ℝ) ℝ)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) (ht : 0 < (t : ℝ)) :
    Function.leftLim (fun s => DLoc.eval s (BGW.Skorokhod.extendToDLoc T g))
        ⟨(t : ℝ), t.2.1⟩ = Function.leftLim g t := by
  have h := extendToDLoc_leftLim g (t := ⟨(t : ℝ), t.2.1⟩) ht (by exact_mod_cast t.2.2)
  have he : (⟨(↑(⟨(t : ℝ), t.2.1⟩ : ℝ≥0) : ℝ), (⟨(t : ℝ), t.2.1⟩ : ℝ≥0).2,
      by exact_mod_cast t.2.2⟩ : Set.Icc (0 : ℝ) (T : ℝ)) = t := by
    apply Subtype.ext
    rfl
  exact h.trans (congrArg (Function.leftLim g) he)

private lemma exists_rat_seq_right {x y : ℝ} (hxy : x < y) :
    ∃ q : ℕ → ℚ, (∀ n, x < (q n : ℝ) ∧ (q n : ℝ) < y) ∧
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
  have hq (n : ℕ) : ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < min y (x + 1 / (n + 1 : ℝ)) := by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact exists_rat_btwn (lt_min hxy (by linarith))
  let q : ℕ → ℚ := fun n => Classical.choose (hq n)
  have hspec (n : ℕ) : x < (q n : ℝ) ∧
      (q n : ℝ) < min y (x + 1 / (n + 1 : ℝ)) := Classical.choose_spec (hq n)
  refine ⟨q, fun n => ⟨(hspec n).1, (hspec n).2.trans_le (min_le_left _ _)⟩, ?_⟩
  have hlow : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hhigh : Tendsto (fun n : ℕ => x + 1 / (n + 1 : ℝ)) atTop (𝓝 x) := by
    simpa using hlow.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun n => le_of_lt (hspec n).1)
    (fun n => ((hspec n).2.trans_le (min_le_right _ _)).le)

private lemma badJumpOn_iff (T : ℝ≥0) (g : D (T : ℝ) ℝ) :
    BadJumpOn T g ↔ ∃ n : ℕ, BadJumpCov T n g := by
  constructor
  · rintro ⟨t, htpos, htjump, hpast⟩
    let F := BGW.Skorokhod.extendToDLoc T g
    have ht_eval : DLoc.eval ⟨(t : ℝ), t.2.1⟩ F = g t := extendToDLoc_eval_Icc g t
    have ht_lim : Function.leftLim (fun s => DLoc.eval s F) ⟨(t : ℝ), t.2.1⟩ =
        Function.leftLim g t := extendToDLoc_leftLim_Icc g t htpos
    have hne : DLoc.eval ⟨(t : ℝ), t.2.1⟩ F ≠
        Function.leftLim (fun s => DLoc.eval s F) ⟨(t : ℝ), t.2.1⟩ := by
      rw [ht_eval, ht_lim]
      exact ne_of_gt (sub_pos.mp htjump)
    obtain ⟨n, hn⟩ := BGW.Skorokhod.localJumpTimeCover_spec.2 F
      ⟨(t : ℝ), t.2.1⟩ htpos hne
    refine ⟨n, ?_⟩
    have hτ : coverTime T n g = ⟨(t : ℝ), t.2.1⟩ := by
      change (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)).untopD 0 =
        ⟨(t : ℝ), t.2.1⟩
      have hn' : BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g) =
          WithTop.some (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := hn
      rw [hn']
      rfl
    simp only [BadJumpCov]
    rw [hτ]
    refine ⟨htpos, by exact_mod_cast t.2.2, ?_, ?_⟩
    · rw [ht_eval, ht_lim]
      exact htjump
    · intro r hr0 hrt
      have hrT : (Real.toNNReal (r : ℝ) : ℝ≥0) ≤ T := by
        apply NNReal.coe_le_coe.mp
        calc (Real.toNNReal (r : ℝ) : ℝ) = (r : ℝ) := Real.coe_toNNReal _ hr0
          _ ≤ (T : ℝ) := (le_of_lt hrt).trans (by exact_mod_cast t.2.2)
      let s : Set.Icc (0 : ℝ) (T : ℝ) :=
        ⟨(Real.toNNReal (r : ℝ) : ℝ), NNReal.coe_nonneg (Real.toNNReal (r : ℝ)),
          NNReal.coe_le_coe.mp hrT⟩
      have hst : (s : ℝ) < (t : ℝ) := by
        change (Real.toNNReal (r : ℝ) : ℝ) < (t : ℝ)
        rw [Real.coe_toNNReal _ hr0]
        exact hrt
      have hle := hpast s hst
      have hval : DLoc.eval (Real.toNNReal (r : ℝ)) F = g s := by
        have h := extendToDLoc_eval g (t := Real.toNNReal (r : ℝ)) hrT
        simpa [F, s] using h
      rw [ht_lim, hval]
      exact hle
  · rintro ⟨n, hτpos, hτT, hjumpF, hrat⟩
    let τ := coverTime T n g
    let F := BGW.Skorokhod.extendToDLoc T g
    let t : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(τ : ℝ), τ.2, by exact_mod_cast hτT⟩
    have hval : DLoc.eval τ F = g t := extendToDLoc_eval_Icc g t
    have hlim : Function.leftLim (fun s => DLoc.eval s F) τ = Function.leftLim g t :=
      extendToDLoc_leftLim_Icc g t hτpos
    refine ⟨t, hτpos, ?_, ?_⟩
    · rw [← hval, ← hlim]
      exact hjumpF
    · intro s hs
      have hst : (s : ℝ) < (τ : ℝ) := hs
      obtain ⟨q, hq, hq_tendsto⟩ := exists_rat_seq_right hst
      let u : ℕ → Set.Icc (0 : ℝ) (T : ℝ) := fun k =>
        ⟨(q k : ℝ), le_trans s.2.1 (hq k).1.le, by
          exact le_trans (hq k).2.le (by exact_mod_cast hτT)⟩
      have hrat_k (k : ℕ) : Function.leftLim (fun s => DLoc.eval s F) τ ≤ g (u k) := by
        have hq_nonneg : (0 : ℝ) ≤ (q k : ℝ) := le_trans s.2.1 (hq k).1.le
        have h := hrat (q k) hq_nonneg (hq k).2
        have heval : DLoc.eval (Real.toNNReal (q k : ℝ)) F = g (u k) := by
          have h1 : DLoc.eval ⟨(q k : ℝ), hq_nonneg⟩ F = g (u k) :=
            extendToDLoc_eval_Icc g (u k)
          rw [← h1]
          congr 1
          apply Subtype.ext
          exact Real.coe_toNNReal (q k : ℝ) hq_nonneg
        rwa [heval] at h
      have hu_within : Tendsto u atTop (𝓝[>] s) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · apply tendsto_subtype_rng.mpr
          simpa [u] using hq_tendsto
        · filter_upwards with k
          exact (hq k).1
      have hglim : Tendsto (fun k => g (u k)) atTop (𝓝 (g s)) :=
        (g.2.isRightContinuous s).tendsto.comp hu_within
      have hres : Function.leftLim (fun s => DLoc.eval s F) τ ≤ g s :=
        ge_of_tendsto' hglim hrat_k
      rwa [hlim] at hres

private lemma negJumpOn_iff (T : ℝ≥0) (g : D (T : ℝ) ℝ) :
    NegJumpOn T g ↔ ∃ n : ℕ, NegJumpCov T n g := by
  constructor
  · rintro ⟨t, hneg⟩
    have htpos : 0 < (t : ℝ) := by
      by_contra hle
      have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp hle) t.2.1
      have hbot : IsBot t := by intro u; change (t : ℝ) ≤ (u : ℝ); simp [ht0]; exact u.2.1
      rw [leftLim_eq_of_isBot hbot] at hneg
      exact lt_irrefl _ hneg
    let F := BGW.Skorokhod.extendToDLoc T g
    have hval : DLoc.eval ⟨(t : ℝ), t.2.1⟩ F = g t := extendToDLoc_eval_Icc g t
    have hlim : Function.leftLim (fun s => DLoc.eval s F) ⟨(t : ℝ), t.2.1⟩ =
        Function.leftLim g t := extendToDLoc_leftLim_Icc g t htpos
    have hne : DLoc.eval ⟨(t : ℝ), t.2.1⟩ F ≠
        Function.leftLim (fun s => DLoc.eval s F) ⟨(t : ℝ), t.2.1⟩ := by
      rw [hval, hlim]
      exact ne_of_lt hneg
    obtain ⟨n, hn⟩ := BGW.Skorokhod.localJumpTimeCover_spec.2 F
      ⟨(t : ℝ), t.2.1⟩ htpos hne
    refine ⟨n, ?_⟩
    have hτ : coverTime T n g = ⟨(t : ℝ), t.2.1⟩ := by
      change (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)).untopD 0 =
        ⟨(t : ℝ), t.2.1⟩
      have hn' : BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g) =
          WithTop.some (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := hn
      rw [hn']
      rfl
    simp only [NegJumpCov]
    rw [hτ]
    exact ⟨htpos, by exact_mod_cast t.2.2, by rwa [hval, hlim]⟩
  · rintro ⟨n, hτpos, hτT, hnegF⟩
    let τ := coverTime T n g
    let F := BGW.Skorokhod.extendToDLoc T g
    let t : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(τ : ℝ), τ.2, by exact_mod_cast hτT⟩
    have hval : DLoc.eval τ F = g t := extendToDLoc_eval_Icc g t
    have hlim : Function.leftLim (fun s => DLoc.eval s F) τ = Function.leftLim g t :=
      extendToDLoc_leftLim_Icc g t hτpos
    refine ⟨t, ?_⟩
    rw [← hval, ← hlim]
    exact hnegF

private lemma measurableSet_badJumpOn (T : ℝ≥0) :
    MeasurableSet {g : D (T : ℝ) ℝ | BadJumpOn T g} := by
  have hset : {g : D (T : ℝ) ℝ | BadJumpOn T g} =
      ⋃ n : ℕ, {g : D (T : ℝ) ℝ | BadJumpCov T n g} := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact badJumpOn_iff T g
  rw [hset]
  exact MeasurableSet.iUnion fun n => measurableSet_badJumpCov T n

private lemma measurableSet_negJumpOn (T : ℝ≥0) :
    MeasurableSet {g : D (T : ℝ) ℝ | NegJumpOn T g} := by
  have hset : {g : D (T : ℝ) ℝ | NegJumpOn T g} =
      ⋃ n : ℕ, {g : D (T : ℝ) ℝ | NegJumpCov T n g} := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact negJumpOn_iff T g
  rw [hset]
  exact MeasurableSet.iUnion fun n => measurableSet_negJumpCov T n

private lemma leftLim_DLoc_restrict (T : ℝ≥0) (f : DLoc)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    Function.leftLim (DLoc.restrict T f) t =
      Function.leftLim (fun s => DLoc.eval s f) ⟨(t : ℝ), t.2.1⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by intro u; change (t : ℝ) ≤ (u : ℝ); simp [ht0]; exact u.2.1
    have hbot' : IsBot (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := by
      intro u; change (t : ℝ) ≤ (u : ℝ); simp [ht0]; exact u.2
    have hL : Function.leftLim (DLoc.restrict T f) t = DLoc.restrict T f t :=
      leftLim_eq_of_isBot hbot
    have hR : Function.leftLim (fun s => DLoc.eval s f) ⟨(t : ℝ), t.2.1⟩ =
        DLoc.eval ⟨(t : ℝ), t.2.1⟩ f :=
      leftLim_eq_of_isBot hbot'
    have hV : DLoc.restrict T f t = DLoc.eval ⟨(t : ℝ), t.2.1⟩ f := rfl
    rw [hL, hR, hV]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have excNeBot : NeBot (𝓝[<] t) :=
      nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) (T : ℝ)) ⟨⟨0, le_rfl, T.2⟩, htpos⟩
    let inc : Set.Icc (0 : ℝ) (T : ℝ) → ℝ≥0 := fun u => ⟨(u : ℝ), u.2.1⟩
    have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
    have hmap : Tendsto inc (𝓝[<] t) (𝓝[<] inc t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (hinc.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact hu
    have h1 : Tendsto (DLoc.restrict T f) (𝓝[<] t)
        (𝓝 (Function.leftLim (DLoc.restrict T f) t)) :=
      (isCadlag (DLoc.restrict T f)).tendsto_nhdsLT_leftLim t
    have h2 : Tendsto (fun u => DLoc.eval (inc u) f) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s => DLoc.eval s f) (inc t))) :=
      f.2.tendsto_nhdsLT_leftLim (inc t) |>.comp hmap
    have hsame : (fun u : Set.Icc (0 : ℝ) (T : ℝ) => DLoc.restrict T f u) =
        fun u => DLoc.eval (inc u) f := rfl
    exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall (fun x => congrFun hsame x))) h2

private lemma not_badJumpOn_restrict_of_good {f : DLoc} {T : ℝ≥0}
    (hgood : ∀ r : ℝ≥0, 0 < pathJump f r →
      ∃ s < r, DLoc.eval s f < Function.leftLim (fun u => DLoc.eval u f) r) :
    ¬ BadJumpOn T (DLoc.restrict T f) := by
  rintro ⟨t, htpos, htjump, hpast⟩
  have hpath : 0 < pathJump f ⟨(t : ℝ), t.2.1⟩ := by
    have hval : (DLoc.restrict T f) t = DLoc.eval ⟨(t : ℝ), t.2.1⟩ f := rfl
    have hlim := leftLim_DLoc_restrict T f t
    rw [hval, hlim] at htjump
    exact htjump
  obtain ⟨s, hsr, hslow⟩ := hgood ⟨(t : ℝ), t.2.1⟩ hpath
  have hsT : s ≤ T := (le_of_lt hsr).trans (by exact_mod_cast t.2.2)
  let s' : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(s : ℝ), s.2, by exact_mod_cast hsT⟩
  have hs'_lt : (s' : ℝ) < (t : ℝ) := by exact_mod_cast hsr
  have hle := hpast s' hs'_lt
  have hval_s : (DLoc.restrict T f) s' = DLoc.eval s f := rfl
  have hlim' := leftLim_DLoc_restrict T f t
  rw [hval_s, hlim'] at hle
  exact not_lt_of_ge hle hslow

private lemma not_negJumpOn_restrict_of_noNeg {f : DLoc} {T : ℝ≥0}
    (hnoneg : ∀ r : ℝ≥0,
      Function.leftLim (fun u => DLoc.eval u f) r ≤ DLoc.eval r f) :
    ¬ NegJumpOn T (DLoc.restrict T f) := by
  rintro ⟨t, hneg⟩
  have htpos : 0 < (t : ℝ) := by
    by_contra hle
    have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp hle) t.2.1
    have hbot : IsBot t := by intro u; change (t : ℝ) ≤ (u : ℝ); simp [ht0]; exact u.2.1
    rw [leftLim_eq_of_isBot hbot] at hneg
    exact lt_irrefl _ hneg
  have hval : (DLoc.restrict T f) t = DLoc.eval ⟨(t : ℝ), t.2.1⟩ f := rfl
  have hlim := leftLim_DLoc_restrict T f t
  rw [hval, hlim] at hneg
  exact not_lt_of_ge (hnoneg ⟨(t : ℝ), t.2.1⟩) hneg

private lemma measure_preimage_null_of_map_le_smul {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ρ : Measure β} {M : ℝ≥0} {Y : α → β}
    (hY : Measurable Y) {B : Set β} (hB : MeasurableSet B)
    (hle : μ.map Y ≤ (M : ℝ≥0∞) • ρ) (hρ : ρ B = 0) :
    μ (Y ⁻¹' B) = 0 := by
  rw [← Measure.map_apply hY hB]
  have h1 : (μ.map Y) B ≤ (M : ℝ≥0∞) * ρ B := by
    simpa [Measure.smul_apply, smul_eq_mul] using Measure.le_iff'.1 hle B
  rw [hρ, mul_zero] at h1
  exact le_antisymm h1 bot_le

private lemma exists_map_compactShiftInc_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q) :
    ∃ M : ℝ≥0, ∀ (r : ℝ≥0) (hr : ((half + r : ℝ≥0) : ℝ) < 1),
      Q.map (fun f : D 1 ℝ => compactShiftInc half r (BGW.Skorokhod.restrict hr.le f)) ≤
        (M : ℝ≥0∞) • P.map (fun ω => DLoc.restrict r (X ω)) := by
  obtain ⟨M, hM⟩ := exists_map_shift_bridgeWeight_le hT hX hint hpos (s := half) half_pos
  refine ⟨M, fun r hr => ?_⟩
  have hTpos : 0 < half + r := lt_of_lt_of_le half_pos (le_add_of_nonneg_right r.2)
  have hprefix := hQ.prefix_law (half + r) hr hTpos
  calc
    Q.map (fun f : D 1 ℝ => compactShiftInc half r (BGW.Skorokhod.restrict hr.le f))
        = (Q.map (BGW.Skorokhod.restrict hr.le)).map (compactShiftInc half r) :=
          (Measure.map_map (measurable_compactShiftInc half r)
            (BGW.Skorokhod.measurable_restrict hr.le)).symm
    _ = (((P.withDensity (bridgeWeight X P (half + r))).map
            (fun ω => DLoc.restrict (half + r) (X ω))).map (compactShiftInc half r)) := by
          rw [hprefix]
          have hbw : bridgeWeight X P (half + r) = (fun ω : Ω => ENNReal.ofReal
              (transitionDensity X P (1 - (half + r)) (-DLoc.eval (half + r) (X ω)) /
                transitionDensity X P 1 0)) := rfl
          rw [hbw]
    _ = (P.withDensity (bridgeWeight X P (half + r))).map
            (fun ω => compactShiftInc half r (DLoc.restrict (half + r) (X ω))) :=
          Measure.map_map (measurable_compactShiftInc half r)
            ((DLoc.measurable_restrict (half + r)).comp hX.measurable)
    _ = (P.withDensity (bridgeWeight X P (half + r))).map
            (fun ω => DLoc.restrict r (DLoc.shift half (X ω))) := by
          apply Measure.map_congr
          filter_upwards with ω
          exact compactShiftInc_restrict_DLoc half r (X ω)
    _ ≤ (M : ℝ≥0∞) • P.map (fun ω => DLoc.restrict r (X ω)) := by
          have hr_real : (half : ℝ) + (r : ℝ) < 1 := by
            simpa [NNReal.coe_add] using hr
          exact hM r hr_real

private lemma ae_not_badJumpOn_prefix (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (_hint : HasIntegrableCharFun X P) (_hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q)
    (hsup : ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K)
    (a : ℝ≥0) (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) :
    ∀ᵐ f : D 1 ℝ ∂Q, ¬ BadJumpOn a (BGW.Skorokhod.restrict ha1.le f) := by
  classical
  rw [ae_iff]
  simp only [not_not]
  change Q ((BGW.Skorokhod.restrict ha1.le) ⁻¹' {g : D a ℝ | BadJumpOn a g}) = 0
  have hgoodX := ae_exists_lt_leftLim_of_jump hT hX hsup
  have hmeasB := measurableSet_badJumpOn a
  have hmeasR := BGW.Skorokhod.measurable_restrict ha1.le
  have hpre : P ((fun ω => DLoc.restrict a (X ω)) ⁻¹'
      {g : D a ℝ | BadJumpOn a g}) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hgoodX)
    intro ω hω
    exact fun hgood => not_badJumpOn_restrict_of_good hgood hω
  have hQmap := hQ.prefix_law a ha1 ha0
  have hcomp : (fun ω => DLoc.restrict a (X ω)) = DLoc.restrict a ∘ X := rfl
  rw [← Measure.map_apply hmeasR hmeasB, hQmap, hcomp,
    Measure.map_apply ((DLoc.measurable_restrict a).comp hX.measurable) hmeasB]
  exact withDensity_absolutelyContinuous P _ hpre

private lemma ae_not_negJumpOn_prefix (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (_hint : HasIntegrableCharFun X P) (_hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q)
    (a : ℝ≥0) (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) :
    ∀ᵐ f : D 1 ℝ ∂Q, ¬ NegJumpOn a (BGW.Skorokhod.restrict ha1.le f) := by
  classical
  rw [ae_iff]
  simp only [not_not]
  change Q ((BGW.Skorokhod.restrict ha1.le) ⁻¹' {g : D a ℝ | NegJumpOn a g}) = 0
  have hnegX := ae_leftLim_le hT hX
  have hmeasB := measurableSet_negJumpOn a
  have hmeasR := BGW.Skorokhod.measurable_restrict ha1.le
  have hpre : P ((fun ω => DLoc.restrict a (X ω)) ⁻¹'
      {g : D a ℝ | NegJumpOn a g}) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hnegX)
    intro ω hω
    exact fun hnonneg => not_negJumpOn_restrict_of_noNeg hnonneg hω
  have hQmap := hQ.prefix_law a ha1 ha0
  have hcomp : (fun ω => DLoc.restrict a (X ω)) = DLoc.restrict a ∘ X := rfl
  rw [← Measure.map_apply hmeasR hmeasB, hQmap, hcomp,
    Measure.map_apply ((DLoc.measurable_restrict a).comp hX.measurable) hmeasB]
  exact withDensity_absolutelyContinuous P _ hpre

private lemma ae_not_badJumpOn_shift (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q)
    (hsup : ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K)
    (r : ℝ≥0) (hr : ((half + r : ℝ≥0) : ℝ) < 1) :
    ∀ᵐ f : D 1 ℝ ∂Q,
      ¬ BadJumpOn r (compactShiftInc half r (BGW.Skorokhod.restrict hr.le f)) := by
  classical
  rw [ae_iff]
  simp only [not_not]
  change Q ((fun f : D 1 ℝ =>
      compactShiftInc half r (BGW.Skorokhod.restrict hr.le f)) ⁻¹' {g : D r ℝ | BadJumpOn r g}) = 0
  obtain ⟨M, hM⟩ := exists_map_compactShiftInc_le hT hX hint hpos hQ
  have hY : Measurable (fun f : D 1 ℝ =>
      compactShiftInc half r (BGW.Skorokhod.restrict hr.le f)) :=
    (measurable_compactShiftInc half r).comp (BGW.Skorokhod.measurable_restrict hr.le)
  have hpre : (P.map (fun ω => DLoc.restrict r (X ω)))
      {g : D r ℝ | BadJumpOn r g} = 0 := by
    have hcomp : (fun ω => DLoc.restrict r (X ω)) = DLoc.restrict r ∘ X := rfl
    rw [hcomp, Measure.map_apply ((DLoc.measurable_restrict r).comp hX.measurable)
      (measurableSet_badJumpOn r)]
    apply measure_mono_null _ (ae_iff.mp (ae_exists_lt_leftLim_of_jump hT hX hsup))
    intro ω hω
    exact fun hgood => not_badJumpOn_restrict_of_good hgood hω
  exact measure_preimage_null_of_map_le_smul hY (measurableSet_badJumpOn r) (hM r hr) hpre

private lemma ae_not_negJumpOn_shift (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q)
    (r : ℝ≥0) (hr : ((half + r : ℝ≥0) : ℝ) < 1) :
    ∀ᵐ f : D 1 ℝ ∂Q,
      ¬ NegJumpOn r (compactShiftInc half r (BGW.Skorokhod.restrict hr.le f)) := by
  classical
  rw [ae_iff]
  simp only [not_not]
  change Q ((fun f : D 1 ℝ =>
      compactShiftInc half r (BGW.Skorokhod.restrict hr.le f)) ⁻¹' {g : D r ℝ | NegJumpOn r g}) = 0
  obtain ⟨M, hM⟩ := exists_map_compactShiftInc_le hT hX hint hpos hQ
  have hY : Measurable (fun f : D 1 ℝ =>
      compactShiftInc half r (BGW.Skorokhod.restrict hr.le f)) :=
    (measurable_compactShiftInc half r).comp (BGW.Skorokhod.measurable_restrict hr.le)
  have hpre : (P.map (fun ω => DLoc.restrict r (X ω)))
      {g : D r ℝ | NegJumpOn r g} = 0 := by
    have hcomp : (fun ω => DLoc.restrict r (X ω)) = DLoc.restrict r ∘ X := rfl
    rw [hcomp, Measure.map_apply ((DLoc.measurable_restrict r).comp hX.measurable)
      (measurableSet_negJumpOn r)]
    apply measure_mono_null _ (ae_iff.mp (ae_leftLim_le hT hX))
    intro ω hω
    exact fun hnonneg => not_negJumpOn_restrict_of_noNeg hnonneg hω
  exact measure_preimage_null_of_map_le_smul hY (measurableSet_negJumpOn r) (hM r hr) hpre

private lemma vervaatD_apply (f : D 1 ℝ) (t : unitInterval) :
    vervaatD f t =
      if (vervaatTime f : ℝ) + (t : ℝ) ≤ 1 then
        f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ))) - ⨅ s, f s
      else
        f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1)) +
          f 1 - (⨅ s, f s) - f 0 := rfl

private lemma tendsto_comp_of_cont_strict (f : D 1 ℝ) {t : unitInterval} (ht : 0 < (t : ℝ))
    {φ : unitInterval → unitInterval} (hφc : Continuous φ)
    (hφlt : ∀ s : unitInterval, (s : ℝ) < (t : ℝ) → φ s < φ t) :
    Tendsto (fun s => f (φ s)) (𝓝[<] t) (𝓝 (Function.leftLim f (φ t))) := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := unitInterval) ⟨⟨0, le_rfl, zero_le_one⟩, ht⟩
  have hφmap : Tendsto φ (𝓝[<] t) (𝓝[<] φ t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hφc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with s hs
        change (s : ℝ) < (t : ℝ) at hs
        exact hφlt s hs⟩
  exact ((isCadlag f).tendsto_nhdsLT_leftLim (φ t)).comp hφmap

private lemma leftLim_vervaatD_lt (f : D 1 ℝ) {t : unitInterval} (ht : 0 < (t : ℝ))
    (hlt : (vervaatTime f : ℝ) + (t : ℝ) < 1) :
    Function.leftLim (vervaatD f) t =
      Function.leftLim f
        ⟨(vervaatTime f : ℝ) + (t : ℝ),
          by linarith [(vervaatTime f).2.1, ht.le], by linarith⟩ - ⨅ s, f s := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := unitInterval) ⟨⟨0, le_rfl, zero_le_one⟩, ht⟩
  let φ : unitInterval → unitInterval := fun s =>
    Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (s : ℝ))
  have hφc : Continuous φ := continuous_projIcc.comp (continuous_const.add continuous_subtype_val)
  have hφt : φ t = ⟨(vervaatTime f : ℝ) + (t : ℝ),
      by linarith [(vervaatTime f).2.1, ht.le], by linarith⟩ := by
    simp only [φ]
    exact projIcc_of_mem zero_le_one
      (show (vervaatTime f : ℝ) + (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
        ⟨by linarith [(vervaatTime f).2.1, ht.le], by linarith⟩)
  have hφlt : ∀ s : unitInterval, (s : ℝ) < (t : ℝ) → φ s < φ t := by
    intro s hs
    have hs_le1 : (vervaatTime f : ℝ) + (s : ℝ) ≤ 1 := by linarith [hlt, hs]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, s.2.1], hs_le1⟩
    have ht_mem : (vervaatTime f : ℝ) + (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, ht.le], by linarith⟩
    apply Subtype.coe_lt_coe.mp
    have hsval : (φ s : ℝ) = (vervaatTime f : ℝ) + (s : ℝ) := by
      simpa [φ] using congrArg Subtype.val (projIcc_of_mem zero_le_one hs_mem)
    have htval : (φ t : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) := by
      simpa [φ] using congrArg Subtype.val hφt
    rw [hsval, htval]
    linarith
  have hcomp := tendsto_comp_of_cont_strict f ht hφc hφlt
  have hbranch : (fun s => f (φ s) - (⨅ s, f s)) =ᶠ[𝓝[<] t] (vervaatD f) := by
    rw [Filter.EventuallyEq]
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (s : ℝ) < (t : ℝ) at hs
    have hs_le1 : (vervaatTime f : ℝ) + (s : ℝ) ≤ 1 := by linarith [hlt, hs]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, s.2.1], hs_le1⟩
    simp only [φ]
    rw [vervaatD_apply, ite_eq_left hs_le1, projIcc_of_mem zero_le_one hs_mem]
  have hbranch_lim : Tendsto (fun s => f (φ s) - (⨅ s, f s)) (𝓝[<] t)
      (𝓝 (Function.leftLim f (φ t) - (⨅ s, f s))) := hcomp.sub_const (⨅ s, f s)
  have hverv : Tendsto (vervaatD f) (𝓝[<] t) (𝓝 (Function.leftLim f (φ t) - (⨅ s, f s))) :=
    hbranch_lim.congr' hbranch
  have hres := leftLim_eq_of_tendsto hverv
  simpa [hφt] using hres

private lemma leftLim_vervaatD_eq_one (f : D 1 ℝ) {t : unitInterval} (ht : 0 < (t : ℝ))
    (heq : (vervaatTime f : ℝ) + (t : ℝ) = 1) :
    Function.leftLim (vervaatD f) t = Function.leftLim f 1 - ⨅ s, f s := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := unitInterval) ⟨⟨0, le_rfl, zero_le_one⟩, ht⟩
  let φ : unitInterval → unitInterval := fun s =>
    Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (s : ℝ))
  have hφc : Continuous φ := continuous_projIcc.comp (continuous_const.add continuous_subtype_val)
  have hφt : φ t = ⟨1, zero_le_one, le_rfl⟩ := by
    simp only [φ]
    rw [show (vervaatTime f : ℝ) + (t : ℝ) = 1 from heq]
    exact projIcc_of_right_le zero_le_one le_rfl
  have hφlt : ∀ s : unitInterval, (s : ℝ) < (t : ℝ) → φ s < φ t := by
    intro s hs
    have hs_lt1 : (vervaatTime f : ℝ) + (s : ℝ) < 1 := by linarith [heq, hs]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, s.2.1], hs_lt1.le⟩
    apply Subtype.coe_lt_coe.mp
    have hsval : (φ s : ℝ) = (vervaatTime f : ℝ) + (s : ℝ) := by
      simpa [φ] using congrArg Subtype.val (projIcc_of_mem zero_le_one hs_mem)
    have htval : (φ t : ℝ) = 1 := by
      simpa [φ] using congrArg Subtype.val hφt
    rw [hsval, htval]
    exact hs_lt1
  have hcomp := tendsto_comp_of_cont_strict f ht hφc hφlt
  have hbranch : (fun s => f (φ s) - (⨅ s, f s)) =ᶠ[𝓝[<] t] (vervaatD f) := by
    rw [Filter.EventuallyEq]
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (s : ℝ) < (t : ℝ) at hs
    have hs_lt1 : (vervaatTime f : ℝ) + (s : ℝ) < 1 := by linarith [heq, hs]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, s.2.1], hs_lt1.le⟩
    simp only [φ]
    rw [vervaatD_apply, ite_eq_left hs_lt1.le, projIcc_of_mem zero_le_one hs_mem]
  have hbranch_lim : Tendsto (fun s => f (φ s) - (⨅ s, f s)) (𝓝[<] t)
      (𝓝 (Function.leftLim f (φ t) - (⨅ s, f s))) := hcomp.sub_const (⨅ s, f s)
  have hverv : Tendsto (vervaatD f) (𝓝[<] t) (𝓝 (Function.leftLim f (φ t) - (⨅ s, f s))) :=
    hbranch_lim.congr' hbranch
  have hres := leftLim_eq_of_tendsto hverv
  have h1 : (⟨1, zero_le_one, le_rfl⟩ : unitInterval) = 1 := Subtype.ext rfl
  simpa [hφt, h1] using hres

private lemma leftLim_vervaatD_gt_one (f : D 1 ℝ) {t : unitInterval} (ht : 0 < (t : ℝ))
    (hgt : 1 < (vervaatTime f : ℝ) + (t : ℝ)) :
    Function.leftLim (vervaatD f) t =
      Function.leftLim f
        ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
          by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
        + f 1 - (⨅ s, f s) - f 0 := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := unitInterval) ⟨⟨0, le_rfl, zero_le_one⟩, ht⟩
  let φ : unitInterval → unitInterval := fun s =>
    Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (s : ℝ) - 1)
  have hφc : Continuous φ := continuous_projIcc.comp
    ((continuous_const.add continuous_subtype_val).sub continuous_const)
  have hmem_t : (vervaatTime f : ℝ) + (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
  have hφt : φ t = ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
      by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩ := by
    simp only [φ]
    exact projIcc_of_mem zero_le_one hmem_t
  have hφlt : ∀ s : unitInterval, (s : ℝ) < (t : ℝ) → φ s < φ t := by
    intro s hs
    have h1 : (vervaatTime f : ℝ) + (s : ℝ) - 1 < (vervaatTime f : ℝ) + (t : ℝ) - 1 := by
      linarith [hs]
    have hpos_t : 0 < (vervaatTime f : ℝ) + (t : ℝ) - 1 := by linarith
    have htval : (φ t : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) - 1 := by
      simpa [φ] using congrArg Subtype.val hφt
    apply Subtype.coe_lt_coe.mp
    by_cases hs0 : (vervaatTime f : ℝ) + (s : ℝ) - 1 ≤ 0
    · have hleft : φ s = ⟨0, le_rfl, zero_le_one⟩ := by
        simp only [φ]
        exact projIcc_of_le_left zero_le_one hs0
      rw [hleft, htval]
      simpa using hpos_t
    · have hs0' : 0 < (vervaatTime f : ℝ) + (s : ℝ) - 1 := lt_of_not_ge hs0
      have hs_le1 : (vervaatTime f : ℝ) + (s : ℝ) - 1 ≤ 1 := by
        linarith [(vervaatTime f).2.2, s.2.2]
      have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0'.le, hs_le1⟩
      have hsval : (φ s : ℝ) = (vervaatTime f : ℝ) + (s : ℝ) - 1 := by
        simpa [φ] using congrArg Subtype.val (projIcc_of_mem zero_le_one hs_mem)
      rw [hsval, htval]
      exact h1
  have hcomp := tendsto_comp_of_cont_strict f ht hφc hφlt
  have hnear : ∀ᶠ s : unitInterval in 𝓝[<] t, 1 < (vervaatTime f : ℝ) + (s : ℝ) := by
    have hcont : Tendsto (fun s : unitInterval => (vervaatTime f : ℝ) + (s : ℝ)) (𝓝 t)
        (𝓝 ((vervaatTime f : ℝ) + (t : ℝ))) :=
      (continuous_const.add continuous_subtype_val).tendsto t
    exact nhdsWithin_le_nhds (hcont.eventually (eventually_gt_nhds hgt))
  have hbranch : (fun s => f (φ s) + f 1 - (⨅ s, f s) - f 0) =ᶠ[𝓝[<] t] (vervaatD f) := by
    rw [Filter.EventuallyEq]
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hsgt
    change (s : ℝ) < (t : ℝ) at hs
    have hs_pos : 0 < (vervaatTime f : ℝ) + (s : ℝ) - 1 := by linarith
    have hs_le1 : (vervaatTime f : ℝ) + (s : ℝ) - 1 ≤ 1 := by
      linarith [(vervaatTime f).2.2, s.2.2]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, hs_le1⟩
    simp only [φ]
    rw [vervaatD_apply, ite_eq_right (not_le.mpr hsgt), projIcc_of_mem zero_le_one hs_mem]
  have hbranch_lim : Tendsto (fun s => f (φ s) + f 1 - (⨅ s, f s) - f 0) (𝓝[<] t)
      (𝓝 (Function.leftLim f (φ t) + f 1 - (⨅ s, f s) - f 0)) :=
    ((hcomp.add_const (f 1)).sub_const (⨅ s, f s)).sub_const (f 0)
  have hverv : Tendsto (vervaatD f) (𝓝[<] t)
      (𝓝 (Function.leftLim f (φ t) + f 1 - (⨅ s, f s) - f 0)) :=
    hbranch_lim.congr' hbranch
  have hres := leftLim_eq_of_tendsto hverv
  simpa [hφt] using hres

private lemma leftLim_vervaatD_le (f : D 1 ℝ)
    (hnoneg : ∀ t : unitInterval, Function.leftLim f t ≤ f t) :
    ∀ t : unitInterval, Function.leftLim (vervaatD f) t ≤ vervaatD f t := by
  intro t
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    rw [leftLim_eq_of_isBot hbot]
  have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  have hm_le : ∀ u : unitInterval, (⨅ s, f s) ≤ f u := fun u =>
    ciInf_le (isBounded_range f).bddBelow u
  rcases lt_trichotomy ((vervaatTime f : ℝ) + (t : ℝ)) 1 with hlt | heq | hgt
  · rw [leftLim_vervaatD_lt f htpos hlt]
    let u : unitInterval := ⟨(vervaatTime f : ℝ) + (t : ℝ),
      by linarith [(vervaatTime f).2.1, htpos.le], by linarith⟩
    have hgon : vervaatD f t = f u - (⨅ s, f s) := by
      rw [vervaatD_apply]
      rw [ite_eq_left hlt.le]
      have hmem : (vervaatTime f : ℝ) + (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [(vervaatTime f).2.1, htpos.le], hlt.le⟩
      rw [projIcc_of_mem zero_le_one hmem]
    rw [hgon]
    exact sub_le_sub_right (hnoneg u) (⨅ s, f s)
  · rw [leftLim_vervaatD_eq_one f htpos heq]
    have hgon : vervaatD f t = f 1 - (⨅ s, f s) := by
      rw [vervaatD_apply]
      rw [ite_eq_left heq.le, heq]
      rw [projIcc_of_right_le zero_le_one le_rfl]
      simp [Set.Icc.mk_one]
    rw [hgon]
    exact sub_le_sub_right (hnoneg ⟨1, zero_le_one, le_rfl⟩) (⨅ s, f s)
  · rw [leftLim_vervaatD_gt_one f htpos hgt]
    let u : unitInterval := ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
      by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
    have hgon : vervaatD f t = f u + f 1 - (⨅ s, f s) - f 0 := by
      rw [vervaatD_apply]
      rw [ite_eq_right (not_le.mpr hgt)]
      have hmem : (vervaatTime f : ℝ) + (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
      rw [projIcc_of_mem zero_le_one hmem]
    rw [hgon]
    change Function.leftLim f u + f 1 - (⨅ s, f s) - f 0 ≤
      f u + f 1 - (⨅ s, f s) - f 0
    have hle := hnoneg u
    linarith

private theorem isLoopExcursion_vervaatD {f : D 1 ℝ}
    (h0 : f 0 = 0) (h1 : f 1 = 0) (hleft1 : Function.leftLim f 1 = 0)
    (hnoneg : ∀ t : unitInterval, Function.leftLim f t ≤ f t)
    (hnojump : ∀ r : unitInterval, 0 < (r : ℝ) → (r : ℝ) < 1 →
      0 < f r - Function.leftLim f r → Function.leftLim f r ≠ ⨅ s, f s) :
    IsLoopExcursion (vervaatD f) := by
  have hm_le : ∀ u : unitInterval, (⨅ s, f s) ≤ f u := fun u =>
    ciInf_le (isBounded_range f).bddBelow u
  have hfv : f (vervaatTime f) = (⨅ s, f s) := by
    have hmin := min_leftLim_vervaatTime f
    have hle : Function.leftLim f (vervaatTime f) ≤ f (vervaatTime f) := hnoneg (vervaatTime f)
    have hleft_eq : Function.leftLim f (vervaatTime f) = (⨅ s, f s) := by
      rw [min_eq_left hle] at hmin
      exact hmin
    by_cases hv0 : (vervaatTime f : ℝ) = 0
    · have hbot : IsBot (vervaatTime f) := by
        intro u; change (vervaatTime f : ℝ) ≤ (u : ℝ); rw [hv0]; exact u.2.1
      have hl : Function.leftLim f (vervaatTime f) = f (vervaatTime f) :=
        leftLim_eq_of_isBot hbot
      rw [← hl, hleft_eq]
    · by_cases hv1 : (vervaatTime f : ℝ) = 1
      · have htop : (vervaatTime f) = 1 := by
          apply Subtype.ext
          simpa using hv1
        have hm0 : (⨅ s, f s) = 0 := by
          have h := hleft_eq
          rw [htop] at h
          rw [hleft1] at h
          exact h.symm
        rw [htop]
        exact h1.trans hm0.symm
      · have hvpos : 0 < (vervaatTime f : ℝ) := lt_of_le_of_ne (vervaatTime f).2.1 (Ne.symm hv0)
        have hvlt : (vervaatTime f : ℝ) < 1 := lt_of_le_of_ne (vervaatTime f).2.2 hv1
        by_contra hne
        have hgt : (⨅ s, f s) < f (vervaatTime f) := lt_of_le_of_ne (hm_le (vervaatTime f)) (Ne.symm hne)
        have hjump : 0 < f (vervaatTime f) - Function.leftLim f (vervaatTime f) := by rw [hleft_eq]; linarith
        exact hnojump (vervaatTime f) hvpos hvlt hjump hleft_eq
  have hg0 : vervaatD f 0 = 0 := by
    rw [vervaatD_apply]
    simp only [Set.Icc.coe_zero, add_zero]
    have hle : (vervaatTime f : ℝ) ≤ 1 := by linarith [(vervaatTime f).2.2]
    rw [ite_eq_left hle]
    have hmem : (vervaatTime f : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(vervaatTime f).2.1, (vervaatTime f).2.2⟩
    rw [projIcc_of_mem zero_le_one hmem]
    rw [hfv, sub_self]
  have hg1 : vervaatD f 1 = 0 := by
    by_cases hv0 : (vervaatTime f : ℝ) = 0
    · have hleft0 : Function.leftLim f (vervaatTime f) = f (vervaatTime f) := by
        have hbot : IsBot (vervaatTime f) := by
          intro u; change (vervaatTime f : ℝ) ≤ (u : ℝ); simp [hv0]; exact u.2.1
        exact leftLim_eq_of_isBot hbot
      have hzeroV : (vervaatTime f) = 0 := by
        apply Subtype.ext
        simpa using hv0
      have hm0 : (⨅ s, f s) = 0 := by
        have hmin := min_leftLim_vervaatTime f
        rw [hleft0, hzeroV, h0] at hmin
        simpa using hmin.symm
      have hle : (vervaatTime f : ℝ) + 1 ≤ 1 := by linarith [hv0]
      rw [vervaatD_apply]
      simp only [Set.Icc.coe_one]
      rw [ite_eq_left hle]
      rw [projIcc_of_right_le zero_le_one (by linarith [hv0])]
      simp [Set.Icc.mk_one, h1, hm0]
    · have hvpos : 0 < (vervaatTime f : ℝ) := lt_of_le_of_ne (vervaatTime f).2.1 (Ne.symm hv0)
      have hgt : 1 < (vervaatTime f : ℝ) + 1 := by linarith
      rw [vervaatD_apply]
      simp only [Set.Icc.coe_one]
      rw [ite_eq_right (not_le.mpr hgt)]
      have hre : (vervaatTime f : ℝ) + 1 - 1 = (vervaatTime f : ℝ) := by ring
      rw [hre, projIcc_of_mem zero_le_one ⟨(vervaatTime f).2.1, (vervaatTime f).2.2⟩]
      rw [hfv, h1, h0]
      ring
  have hgnonneg : ∀ t : unitInterval, 0 ≤ vervaatD f t := by
    intro t
    by_cases hle : (vervaatTime f : ℝ) + (t : ℝ) ≤ 1
    · rw [vervaatD_apply]
      rw [ite_eq_left hle]
      have hm := hm_le (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ)))
      linarith
    · have hgt : 1 < (vervaatTime f : ℝ) + (t : ℝ) := lt_of_not_ge hle
      rw [vervaatD_apply]
      rw [ite_eq_right (not_le.mpr hgt)]
      have hm := hm_le (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1))
      rw [h1, h0]
      linarith
  exact ⟨hg0, hg1, hgnonneg, leftLim_vervaatD_le f hnoneg⟩

/-- Almost surely, the Vervaat transform of the bridge is a nonnegative path without negative jump
that vanishes at `0` and `1`. -/
theorem IsBridgeLaw.ae_isLoopExcursion (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (hsup : ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, IsLoopExcursion (vervaatD f) := by
  classical
  have half_pos' : (0 : ℝ) < (half : ℝ) := by
    rw [half_coe]
    norm_num
  have hsum_lt : ∀ n : ℕ, ((half + halfCoverR n : ℝ≥0) : ℝ) < 1 := by
    intro n
    rw [NNReal.coe_add, half_coe]
    have h := halfCoverR_lt_half n
    linarith
  have hQ_all : ∀ᵐ f : D 1 ℝ ∂Q,
      f 0 = 0 ∧ f 1 = 0 ∧ Function.leftLim f 1 = 0 ∧
      ¬ BadJumpOn half (BGW.Skorokhod.restrict half_lt_one.le f) ∧
      ¬ NegJumpOn half (BGW.Skorokhod.restrict half_lt_one.le f) ∧
      (∀ n : ℕ, ¬ BadJumpOn (halfCoverR n)
        (compactShiftInc half (halfCoverR n) (BGW.Skorokhod.restrict (hsum_lt n).le f))) ∧
      (∀ n : ℕ, ¬ NegJumpOn (halfCoverR n)
        (compactShiftInc half (halfCoverR n) (BGW.Skorokhod.restrict (hsum_lt n).le f))) := by
    have hB1 := ae_not_badJumpOn_prefix hT hX hint hpos hQ hsup half half_pos half_lt_one
    have hN1 := ae_not_negJumpOn_prefix hT hX hint hpos hQ half half_pos half_lt_one
    have hBR : ∀ᵐ f : D 1 ℝ ∂Q, ∀ n : ℕ, ¬ BadJumpOn (halfCoverR n)
        (compactShiftInc half (halfCoverR n) (BGW.Skorokhod.restrict (hsum_lt n).le f)) :=
      ae_all_iff.mpr fun n =>
        ae_not_badJumpOn_shift hT hX hint hpos hQ hsup (halfCoverR n) (hsum_lt n)
    have hNR : ∀ᵐ f : D 1 ℝ ∂Q, ∀ n : ℕ, ¬ NegJumpOn (halfCoverR n)
        (compactShiftInc half (halfCoverR n) (BGW.Skorokhod.restrict (hsum_lt n).le f)) :=
      ae_all_iff.mpr fun n =>
        ae_not_negJumpOn_shift hT hX hint hpos hQ (halfCoverR n) (hsum_lt n)
    filter_upwards [IsBridgeLaw.ae_zero hX hQ, hQ.terminal,
      IsBridgeLaw.ae_leftLim_one hT hX hint hpos hQ, hB1, hN1, hBR, hNR]
      with f hf0 hf1 hfl1 hb1 hn1 hbR hnR
    exact ⟨hf0, hf1, hfl1, hb1, hn1, hbR, hnR⟩
  filter_upwards [hQ_all] with f hf
  obtain ⟨hf0, hf1, hfl1, hb1, hn1, hbR, hnR⟩ := hf
  have hnoneg : ∀ t : unitInterval, Function.leftLim f t ≤ f t := by
    intro t
    by_cases ht0 : (t : ℝ) = 0
    · have hbot : IsBot t := by
        intro u
        change (t : ℝ) ≤ (u : ℝ)
        rw [ht0]
        exact u.2.1
      rw [leftLim_eq_of_isBot hbot]
    by_cases ht1 : (t : ℝ) = 1
    · have htop : t = (1 : unitInterval) := Subtype.ext (by simpa using ht1)
      rw [htop, hfl1, hf1]
    have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
    by_contra hcon
    have hlt : f t < Function.leftLim f t := lt_of_not_ge hcon
    by_cases hleHalf : (t : ℝ) ≤ (half : ℝ)
    · let t' : Set.Icc (0 : ℝ) (half : ℝ) := ⟨(t : ℝ), t.2.1, hleHalf⟩
      have ht'pos : 0 < (t' : ℝ) := htpos
      have hval : BGW.Skorokhod.restrict half_lt_one.le f t' = f t := rfl
      have hlim : Function.leftLim (BGW.Skorokhod.restrict half_lt_one.le f) t' =
          Function.leftLim f t := by
        have h := leftLim_restrict_compact half_lt_one.le f ht'pos
        have heq : (⟨(t' : ℝ), t'.2.1, by linarith [t'.2.2, half_lt_one.le]⟩ :
            unitInterval) = t := Subtype.ext rfl
        simpa [heq] using h
      exact hn1 ⟨t', by rw [hval, hlim]; exact hlt⟩
    · have htgt : (half : ℝ) < (t : ℝ) := lt_of_not_ge hleHalf
      let uR : ℝ := (t : ℝ) - (half : ℝ)
      have hu0 : 0 ≤ uR := by linarith [htgt.le]
      have hu_lt_half : uR < (1 : ℝ) / 2 := by
        change (t : ℝ) - (half : ℝ) < (1 : ℝ) / 2
        rw [half_coe]
        linarith [htlt]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, uR < (halfCoverR n : ℝ) := by
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (tendsto_halfCoverR.eventually (eventually_gt_nhds hu_lt_half))
        exact ⟨N, hN N le_rfl⟩
      let t' : Set.Icc (0 : ℝ) (halfCoverR n : ℝ) := ⟨uR, hu0, hn.le⟩
      have ht'pos : 0 < (t' : ℝ) := by
        change 0 < uR
        linarith [htgt]
      have ht'eq : (t : ℝ) = (half : ℝ) + (t' : ℝ) := by
        have h1 : (t' : ℝ) = (t : ℝ) - (half : ℝ) := rfl
        rw [h1]
        ring
      have hval := compactShiftInc_restrict_eval f (hsum_lt n).le t ht'eq
      have hlim := compactShiftInc_restrict_leftLim f (hsum_lt n).le ht'pos t ht'eq
      exact hnR n ⟨t', by rw [hval, hlim]; linarith [hlt]⟩
  have hnojump : ∀ r : unitInterval, 0 < (r : ℝ) → (r : ℝ) < 1 →
      0 < f r - Function.leftLim f r → Function.leftLim f r ≠ ⨅ s, f s := by
    intro r hrpos hrlt hjump hleft_eq
    by_cases hleHalf : (r : ℝ) ≤ (half : ℝ)
    · let r' : Set.Icc (0 : ℝ) (half : ℝ) := ⟨(r : ℝ), r.2.1, hleHalf⟩
      have hr'pos : 0 < (r' : ℝ) := hrpos
      have hval : BGW.Skorokhod.restrict half_lt_one.le f r' = f r := rfl
      have hlim : Function.leftLim (BGW.Skorokhod.restrict half_lt_one.le f) r' =
          Function.leftLim f r := by
        have h := leftLim_restrict_compact half_lt_one.le f hr'pos
        have heq : (⟨(r' : ℝ), r'.2.1, by linarith [r'.2.2, half_lt_one.le]⟩ :
            unitInterval) = r := Subtype.ext rfl
        simpa [heq] using h
      refine hb1 ⟨r', hr'pos, ?_, ?_⟩
      · rw [hval, hlim]
        exact hjump
      · intro s hs
        let sU : unitInterval := ⟨(s : ℝ), s.2.1, by linarith [s.2.2, half_lt_one.le]⟩
        have hval_s : BGW.Skorokhod.restrict half_lt_one.le f s = f sU := rfl
        rw [hval_s, hlim, hleft_eq]
        exact ciInf_le (isBounded_range f).bddBelow sU
    · have hrgt : (half : ℝ) < (r : ℝ) := lt_of_not_ge hleHalf
      let uR : ℝ := (r : ℝ) - (half : ℝ)
      have hu0 : 0 ≤ uR := by linarith [hrgt.le]
      have hu_lt_half : uR < (1 : ℝ) / 2 := by
        change (r : ℝ) - (half : ℝ) < (1 : ℝ) / 2
        rw [half_coe]
        linarith [hrlt]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, uR < (halfCoverR n : ℝ) := by
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (tendsto_halfCoverR.eventually (eventually_gt_nhds hu_lt_half))
        exact ⟨N, hN N le_rfl⟩
      let t' : Set.Icc (0 : ℝ) (halfCoverR n : ℝ) := ⟨uR, hu0, hn.le⟩
      have ht'pos : 0 < (t' : ℝ) := by
        change 0 < uR
        linarith [hrgt]
      have ht'eq : (r : ℝ) = (half : ℝ) + (t' : ℝ) := by
        have h1 : (t' : ℝ) = (r : ℝ) - (half : ℝ) := rfl
        rw [h1]
        ring
      have hval := compactShiftInc_restrict_eval f (hsum_lt n).le r ht'eq
      have hlim := compactShiftInc_restrict_leftLim f (hsum_lt n).le ht'pos r ht'eq
      refine hbR n ⟨t', ht'pos, ?_, ?_⟩
      · rw [hval, hlim, hleft_eq]
        rw [hleft_eq] at hjump
        linarith [hjump]
      · intro s hs
        let idx : unitInterval := ⟨(half : ℝ) + (s : ℝ), by linarith [half_pos'.le, s.2.1], by
          have hsum := hsum_lt n
          rw [NNReal.coe_add] at hsum
          have hsle : (s : ℝ) ≤ (halfCoverR n : ℝ) := s.2.2
          linarith⟩
        have hval_s : compactShiftInc half (halfCoverR n)
            (BGW.Skorokhod.restrict (hsum_lt n).le f) s =
            f idx - f ⟨(half : ℝ), NNReal.coe_nonneg half,
              le_trans (by rw [NNReal.coe_add]; exact le_add_of_nonneg_right (NNReal.coe_nonneg (halfCoverR n)))
                (hsum_lt n).le⟩ :=
          compactShiftInc_restrict_eval f (hsum_lt n).le idx rfl
        rw [hlim, hleft_eq, hval_s]
        have hm := ciInf_le (isBounded_range f).bddBelow idx
        linarith
  exact isLoopExcursion_vervaatD hf0 hf1 hfl1 hnoneg hnojump


end LevyMaps
