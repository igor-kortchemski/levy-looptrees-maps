module

public import LevyMaps.Proofs.Levy.BridgePrefix
public import LevyMaps.Proofs.Levy.Reversal
public import BGW.ContinuumTrees.ExcursionCarrier
public import Mathlib.MeasureTheory.Measure.Prod

/-! # The bridge seen from a typical time -/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open Filter Topology
open scoped NNReal ENNReal unitInterval Topology ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- The canonical process under the law of a Lévy process is a Lévy process. -/
theorem IsLevyProcess.id_map (hX : IsLevyProcess T X P) :
    IsLevyProcess T (id : DLoc → DLoc) (P.map X) := by
  refine ⟨measurable_id, ?_, ?_, ?_, ?_⟩
  · change ∀ᵐ g ∂P.map X, DLoc.eval 0 g = 0
    have hmeas : MeasurableSet {g : DLoc | DLoc.eval 0 g = 0} :=
      measurableSet_eq_fun (DLoc.measurable_eval 0) measurable_const
    rw [ae_map_iff hX.measurable.aemeasurable hmeas]
    exact hX.start
  · change ProbabilityTheory.HasIndepIncrements (fun (t : ℝ≥0) (g : DLoc) => DLoc.eval t g)
      (P.map X)
    intro n t ht
    let F : Fin n → DLoc → ℝ := fun i g =>
      DLoc.eval (t i.succ) g - DLoc.eval (t i.castSucc) g
    have hFmeas : ∀ i, Measurable (F i) := fun i =>
      (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
    have hP := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (μ := P)
      (f := fun (i : Fin n) ω => F i (X ω))
      (fun i => ((hFmeas i).comp hX.measurable).aemeasurable)).mp (hX.indep n t ht)
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun i => (hFmeas i).aemeasurable)]
    have hleft : (P.map X).map (fun g i => F i g) =
        P.map (fun ω i => F i (X ω)) := by
      rw [Measure.map_map (measurable_pi_iff.mpr hFmeas) hX.measurable]
      rfl
    have hpileft : Measure.pi (fun i => (P.map X).map (F i)) =
        Measure.pi (fun i => P.map (fun ω => F i (X ω))) := by
      congr 1
      funext i
      rw [Measure.map_map (hFmeas i) hX.measurable]
      rfl
    rw [hleft, hpileft]
    exact hP
  · intro s t
    have hF : Measurable (fun g : DLoc => DLoc.eval (s + t) g - DLoc.eval s g) :=
      (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
    have hG : Measurable (fun g : DLoc => DLoc.eval t g) := DLoc.measurable_eval t
    refine ⟨hF.aemeasurable, hG.aemeasurable, ?_⟩
    change Measure.map (fun g : DLoc => DLoc.eval (s + t) g - DLoc.eval s g) (P.map X) =
      Measure.map (fun g : DLoc => DLoc.eval t g) (P.map X)
    rw [Measure.map_map hF hX.measurable, Measure.map_map hG hX.measurable]
    simpa [Function.comp_def] using (hX.stationary s t).map_eq
  · intro l hl
    change Integrable (fun (g : DLoc) => Real.exp (-l * DLoc.eval 1 g)) (P.map X) ∧
      ∫ (g : DLoc), Real.exp (-l * DLoc.eval 1 g) ∂(P.map X) = Real.exp (T.psi l)
    have hf : Measurable (fun g : DLoc => Real.exp (-l * DLoc.eval 1 g)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (DLoc.measurable_eval 1))
    obtain ⟨hint0, hIntEq⟩ := hX.laplace l hl
    constructor
    · exact (integrable_map_measure hf.aestronglyMeasurable hX.measurable.aemeasurable).mpr
        (by simpa [Function.comp_def] using hint0)
    · rw [integral_map hX.measurable.aemeasurable hf.aestronglyMeasurable]
      simpa [Function.comp_def] using hIntEq


private lemma measurable_of_eval_D {α : Type*} [MeasurableSpace α] {T : ℝ} (hT : 0 ≤ T)
    {F : α → D T ℝ} (h : ∀ t : Set.Icc (0 : ℝ) T, Measurable fun x => (F x) t) :
    Measurable F := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap F (inferInstance : MeasurableSpace (D T ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := T) (E := ℝ) (S := Set.univ)
    dense_univ hT (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact (h t).comap_le

private lemma leftLim_restrict_D {T a : ℝ} (haT : a ≤ T) (f : D T ℝ)
    (t : Set.Icc (0 : ℝ) a) (q : Set.Icc (0 : ℝ) T) (hqt : (q : ℝ) = (t : ℝ)) :
    Function.leftLim (BGW.Skorokhod.restrict (E := ℝ) haT f) t =
      Function.leftLim f q := by
  by_cases ht0 : (t : ℝ) = 0
  · have hq0 : (q : ℝ) = 0 := hqt.trans ht0
    have hbot_t : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    have hbot_q : IsBot q := by
      intro u
      change (q : ℝ) ≤ (u : ℝ)
      rw [hq0]
      exact u.2.1
    rw [leftLim_eq_of_isBot hbot_t, leftLim_eq_of_isBot hbot_q]
    change f ⟨(t : ℝ), t.2.1, t.2.2.trans haT⟩ = f q
    have htq : (⟨(t : ℝ), t.2.1, t.2.2.trans haT⟩ : Set.Icc (0 : ℝ) T) = q :=
      Subtype.ext hqt.symm
    rw [htq]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    let z : Set.Icc (0 : ℝ) a := ⟨0, le_rfl, le_trans (le_of_lt htpos) t.2.2⟩
    have hzt : z < t := by
      apply Subtype.coe_lt_coe.mpr
      change (0 : ℝ) < (t : ℝ)
      exact htpos
    let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨z, hzt⟩
    apply leftLim_eq_of_tendsto
    have hflim : Tendsto f (𝓝[<] q) (𝓝 (Function.leftLim f q)) :=
      (isCadlag f).tendsto_nhdsLT_leftLim q
    let inc : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) T := fun u =>
      ⟨(u : ℝ), u.2.1, u.2.2.trans haT⟩
    have hinc_cont : Continuous inc :=
      Continuous.subtype_mk continuous_subtype_val fun u => ⟨u.2.1, u.2.2.trans haT⟩
    have hinc_t : inc t = q := Subtype.ext hqt.symm
    have hmem : ∀ᶠ u in 𝓝[<] t, inc u < q := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      apply Subtype.coe_lt_coe.mpr
      change (u : ℝ) < (q : ℝ)
      rw [hqt]
      exact hu
    have hbase : Tendsto inc (𝓝[<] t) (𝓝 (inc t)) :=
      hinc_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hinc_t] at hbase
    have hinc_tend : Tendsto inc (𝓝[<] t) (𝓝[<] q) :=
      tendsto_nhdsWithin_iff.mpr ⟨hbase, hmem⟩
    exact hflim.comp hinc_tend

private lemma measurable_leftLim_eval₂_D1 :
    Measurable (fun p : D 1 ℝ × I => Function.leftLim p.1 p.2) := by
  let s : ℕ → D 1 ℝ × I → I := fun n p =>
    ⟨max 0 ((p.2 : ℝ) - (n + 1 : ℝ)⁻¹), by
      constructor
      · exact le_max_left _ _
      · refine max_le zero_le_one ?_
        have hnonneg : 0 ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
        linarith [p.2.2.2, hnonneg]⟩
  have hs_meas (n : ℕ) : Measurable (s n) := by
    apply Measurable.subtype_mk
    have hv : Measurable (fun p : D 1 ℝ × I => (p.2 : ℝ)) :=
      measurable_subtype_coe.comp measurable_snd
    exact measurable_const.max (hv.sub_const ((n + 1 : ℝ)⁻¹))
  have htendsto : ∀ p : D 1 ℝ × I,
      Tendsto (fun n => p.1 (s n p)) atTop (𝓝 (Function.leftLim p.1 p.2)) := by
    intro p
    by_cases hp0 : (p.2 : ℝ) = 0
    · have hbot : IsBot p.2 := by
        intro u
        change (p.2 : ℝ) ≤ (u : ℝ)
        rw [hp0]
        exact u.2.1
      have hval0 : ∀ n, s n p = 0 := by
        intro n
        apply Subtype.ext
        change max 0 ((p.2 : ℝ) - (n + 1 : ℝ)⁻¹) = 0
        rw [hp0]
        have hnonneg : 0 ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
        rw [zero_sub, max_eq_left (neg_nonpos.mpr hnonneg)]
      have hleft : Function.leftLim p.1 p.2 = p.1 p.2 := leftLim_eq_of_isBot hbot
      have hzero : (0 : I) = p.2 := Subtype.ext hp0.symm
      rw [hleft, ← hzero]
      simp [hval0]
    · have hp_pos : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2.1 (Ne.symm hp0)
      have hc : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
        have hn : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
          simpa using tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
        exact tendsto_inv_atTop_zero.comp hn
      have hsub : Tendsto (fun n : ℕ => (p.2 : ℝ) - (n + 1 : ℝ)⁻¹) atTop (𝓝 (p.2 : ℝ)) := by
        have hconst : Tendsto (fun _ : ℕ => (p.2 : ℝ)) atTop (𝓝 (p.2 : ℝ)) := tendsto_const_nhds
        simpa using hconst.sub hc
      have hval : Tendsto (fun n : ℕ => max 0 ((p.2 : ℝ) - (n + 1 : ℝ)⁻¹)) atTop
          (𝓝 (p.2 : ℝ)) := by
        have hcont : Continuous (fun x : ℝ => max 0 x) :=
          continuous_const.max continuous_id
        simpa [Function.comp_def, max_eq_right p.2.2.1] using (hcont.tendsto (p.2 : ℝ)).comp hsub
      have hs_tendsto : Tendsto (fun n => s n p) atTop (𝓝 p.2) :=
        tendsto_subtype_rng.mpr hval
      have hs_lt : ∀ᶠ n : ℕ in atTop, s n p < p.2 := by
        have hlt : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ)⁻¹ < (p.2 : ℝ) :=
          hc.eventually (Iio_mem_nhds hp_pos)
        filter_upwards [hlt] with n hn
        apply Subtype.coe_lt_coe.mpr
        change max 0 ((p.2 : ℝ) - (n + 1 : ℝ)⁻¹) < (p.2 : ℝ)
        have hpos : 0 < (p.2 : ℝ) - (n + 1 : ℝ)⁻¹ := sub_pos.mpr hn
        rw [max_eq_right hpos.le]
        have hinv : 0 < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
        linarith
      have hlim := (p.1.2.tendsto_nhdsLT_leftLim p.2).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hs_tendsto, hs_lt⟩)
      exact hlim
  have hmeas_seq (n : ℕ) : Measurable (fun p : D 1 ℝ × I => p.1 (s n p)) := by
    have hpair : Measurable (fun p : D 1 ℝ × I => (p.1, s n p)) :=
      measurable_fst.prodMk (hs_meas n)
    exact (BGW.Skorokhod.measurable_eval₂ (T := (1 : ℝ)) (E := ℝ)).comp hpair
  exact measurable_of_tendsto_metrizable hmeas_seq (tendsto_pi_nhds.mpr htendsto)

private noncomputable def backMap (K : ℝ≥0) (v : I) (hvK : (K : ℝ) ≤ (v : ℝ))
    (hv1 : (v : ℝ) ≤ 1) (f : D 1 ℝ) : D (K : ℝ) ℝ :=
  BGW.Skorokhod.restrict (E := ℝ) hvK
    (reverseIncrements (T := (v : ℝ)) v.2.1
      (BGW.Skorokhod.restrict (E := ℝ) hv1 f))

private lemma backMap_apply (K : ℝ≥0) (v : I) (hvK : (K : ℝ) ≤ (v : ℝ))
    (hv1 : (v : ℝ) ≤ 1) (f : D 1 ℝ) (r : Set.Icc (0 : ℝ) K) :
    backMap K v hvK hv1 f r =
      f v - Function.leftLim f
        ⟨(v : ℝ) - (r : ℝ), by linarith [r.2.1, r.2.2, hvK],
          by linarith [r.2.1, v.2.2]⟩ := by
  let u : Set.Icc (0 : ℝ) (v : ℝ) := ⟨(r : ℝ), r.2.1, le_trans r.2.2 hvK⟩
  have hu : u = ⟨(r : ℝ), r.2.1, le_trans r.2.2 hvK⟩ := rfl
  have h1 : backMap K v hvK hv1 f r =
      (BGW.Skorokhod.restrict (E := ℝ) hv1 f) ⟨(v : ℝ), v.2.1, le_rfl⟩ -
        Function.leftLim (BGW.Skorokhod.restrict (E := ℝ) hv1 f)
          ⟨(v : ℝ) - (r : ℝ), by linarith [r.2.1, r.2.2, hvK],
            by linarith [r.2.1, v.2.2]⟩ := by
    simp [backMap, BGW.Skorokhod.restrict, BGW.Skorokhod.reverseIncrements_apply]
  rw [h1]
  have htop : (BGW.Skorokhod.restrict (E := ℝ) hv1 f) ⟨(v : ℝ), v.2.1, le_rfl⟩ = f v := rfl
  rw [htop]
  congr 1
  let t : Set.Icc (0 : ℝ) (v : ℝ) :=
    ⟨(v : ℝ) - (r : ℝ), by linarith [r.2.1, r.2.2, hvK],
      by linarith [r.2.1, v.2.2]⟩
  let q : Set.Icc (0 : ℝ) 1 :=
    ⟨(v : ℝ) - (r : ℝ), by linarith [r.2.1, r.2.2, hvK],
      by linarith [r.2.1, v.2.2]⟩
  have hqt : (q : ℝ) = (t : ℝ) := rfl
  exact leftLim_restrict_D (T := (1 : ℝ)) (a := (v : ℝ)) hv1 f t q hqt

private lemma measurable_backMap (K : ℝ≥0) (v : I) (hvK : (K : ℝ) ≤ (v : ℝ))
    (hv1 : (v : ℝ) ≤ 1) : Measurable (backMap K v hvK hv1) := by
  apply measurable_of_eval_D (T := (K : ℝ)) K.2
  intro r
  have hq : ∀ f : D 1 ℝ,
      backMap K v hvK hv1 f r =
        f v - Function.leftLim f
          ⟨(v : ℝ) - (r : ℝ), by linarith [r.2.1, r.2.2, hvK],
            by linarith [r.2.1, v.2.2]⟩ :=
    fun f => backMap_apply K v hvK hv1 f r
  simp only [hq]
  exact (measurable_eval v).sub (measurable_leftLim_eval _)

private noncomputable def fwdFromW (K : ℝ≥0) (v : I) (w : ℝ≥0)
    (hv0 : 0 ≤ (v : ℝ)) (hvw : (v : ℝ) ≤ (w : ℝ))
    (hKw : (K : ℝ) ≤ (w : ℝ) - (v : ℝ)) (g : D (w : ℝ) ℝ) : D (K : ℝ) ℝ :=
  BGW.Skorokhod.restrict (E := ℝ) hKw
    (BGW.Skorokhod.shiftIncrement (T := (w : ℝ)) (s := (v : ℝ)) hv0 hvw g)

private lemma measurable_fwdFromW (K : ℝ≥0) (v : I) (w : ℝ≥0)
    (hv0 : 0 ≤ (v : ℝ)) (hvw : (v : ℝ) ≤ (w : ℝ))
    (hKw : (K : ℝ) ≤ (w : ℝ) - (v : ℝ)) : Measurable (fwdFromW K v w hv0 hvw hKw) := by
  exact (BGW.Skorokhod.measurable_restrict
      (T := (w : ℝ) - (v : ℝ)) (a := (K : ℝ)) hKw).comp
    (BGW.Skorokhod.measurable_shiftIncrement (T := (w : ℝ)) (s := (v : ℝ)) hv0 hvw)

private noncomputable def fwdMap (K : ℝ≥0) (v : I) (w : ℝ≥0)
    (hv0 : 0 ≤ (v : ℝ)) (hvw : (v : ℝ) ≤ (w : ℝ))
    (hKw : (K : ℝ) ≤ (w : ℝ) - (v : ℝ)) (hw1 : (w : ℝ) ≤ 1) (f : D 1 ℝ) : D (K : ℝ) ℝ :=
  fwdFromW K v w hv0 hvw hKw (BGW.Skorokhod.restrict (E := ℝ) hw1 f)

private lemma fwdFromW_apply (K : ℝ≥0) (v : I) (w : ℝ≥0)
    (hv0 : 0 ≤ (v : ℝ)) (hvw : (v : ℝ) ≤ (w : ℝ))
    (hKw : (K : ℝ) ≤ (w : ℝ) - (v : ℝ)) (g : D (w : ℝ) ℝ) (r : Set.Icc (0 : ℝ) K) :
    fwdFromW K v w hv0 hvw hKw g r =
      g ⟨(v : ℝ) + (r : ℝ), by linarith [r.2.1, hv0],
          by linarith [r.2.2, hvw, hKw]⟩ -
        g ⟨(v : ℝ), hv0, hvw⟩ := by
  simp [fwdFromW, BGW.Skorokhod.restrict, BGW.Skorokhod.shiftIncrement]

private lemma fwdMap_apply (K : ℝ≥0) (v : I) (w : ℝ≥0)
    (hv0 : 0 ≤ (v : ℝ)) (hvw : (v : ℝ) ≤ (w : ℝ))
    (hKw : (K : ℝ) ≤ (w : ℝ) - (v : ℝ)) (hw1 : (w : ℝ) ≤ 1) (f : D 1 ℝ)
    (r : Set.Icc (0 : ℝ) K) :
    fwdMap K v w hv0 hvw hKw hw1 f r =
      f ⟨(v : ℝ) + (r : ℝ), by linarith [r.2.1, v.2.1],
          by linarith [r.2.2, hKw, hvw, hw1]⟩ - f v := by
  rw [fwdMap, fwdFromW_apply]
  simp [BGW.Skorokhod.restrict]

private lemma measurable_fwdMap (K : ℝ≥0) (v : I) (w : ℝ≥0)
    (hv0 : 0 ≤ (v : ℝ)) (hvw : (v : ℝ) ≤ (w : ℝ))
    (hKw : (K : ℝ) ≤ (w : ℝ) - (v : ℝ)) (hw1 : (w : ℝ) ≤ 1) :
    Measurable (fwdMap K v w hv0 hvw hKw hw1) :=
  (measurable_fwdFromW K v w hv0 hvw hKw).comp
    (BGW.Skorokhod.measurable_restrict hw1)


private noncomputable def fwdMapAt (K : ℝ≥0) (v : I)
    (hvK1 : (v : ℝ) + (K : ℝ) < 1) (f : D 1 ℝ) : D (K : ℝ) ℝ :=
  fwdMap K v (NNReal.mk ((v : ℝ) + (K : ℝ)) (add_nonneg v.2.1 K.2))
    v.2.1
    (le_add_of_nonneg_right (NNReal.coe_nonneg K))
    (by change (K : ℝ) ≤ (v : ℝ) + (K : ℝ) - (v : ℝ); linarith)
    (by change (v : ℝ) + (K : ℝ) ≤ 1; linarith [hvK1])
    f

private lemma fwdMapAt_apply (K : ℝ≥0) (v : I) (hvK1 : (v : ℝ) + (K : ℝ) < 1)
    (f : D 1 ℝ) (r : Set.Icc (0 : ℝ) K) :
    fwdMapAt K v hvK1 f r =
      f ⟨(v : ℝ) + (r : ℝ), add_nonneg v.2.1 r.2.1,
          by linarith [r.2.2, hvK1]⟩ - f v := by
  rw [fwdMapAt, fwdMap_apply K v (NNReal.mk ((v : ℝ) + (K : ℝ)) (add_nonneg v.2.1 K.2))
    v.2.1 (le_add_of_nonneg_right (NNReal.coe_nonneg K))
    (by change (K : ℝ) ≤ (v : ℝ) + (K : ℝ) - (v : ℝ); linarith)
    (by change (v : ℝ) + (K : ℝ) ≤ 1; linarith [hvK1]) f r]

private lemma measurable_fwdMapAt (K : ℝ≥0) (v : I)
    (hvK1 : (v : ℝ) + (K : ℝ) < 1) : Measurable (fwdMapAt K v hvK1) := by
  exact measurable_fwdMap K v (NNReal.mk ((v : ℝ) + (K : ℝ)) (add_nonneg v.2.1 K.2))
    v.2.1
    (le_add_of_nonneg_right (NNReal.coe_nonneg K))
    (by change (K : ℝ) ≤ (v : ℝ) + (K : ℝ) - (v : ℝ); linarith)
    (by change (v : ℝ) + (K : ℝ) ≤ 1; linarith [hvK1])

private def localDomain (K : ℝ≥0) : Set (D 1 ℝ × I) :=
  {p | (K : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) + (K : ℝ) < 1}

private lemma measurableSet_localDomain (K : ℝ≥0) : MeasurableSet (localDomain K) := by
  unfold localDomain
  have hv : Measurable (fun p : D 1 ℝ × I => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  exact (measurableSet_lt measurable_const hv).inter
    (measurableSet_lt (hv.add_const (K : ℝ)) measurable_const)

private noncomputable def backOn (K : ℝ≥0) (p : localDomain K) : D (K : ℝ) ℝ :=
  backMap K p.1.2 (le_of_lt p.2.1) p.1.2.2.2 p.1.1

private noncomputable def fwdOn (K : ℝ≥0) (p : localDomain K) : D (K : ℝ) ℝ :=
  fwdMapAt K p.1.2 p.2.2 p.1.1

private lemma measurable_backOn (K : ℝ≥0) : Measurable (backOn K) := by
  apply measurable_of_eval_D (T := (K : ℝ)) K.2
  intro r
  have hformula : ∀ p : localDomain K,
      (backOn K p) r =
        p.1.1 p.1.2 - Function.leftLim p.1.1
          ⟨(p.1.2 : ℝ) - (r : ℝ),
            by linarith [r.2.1, r.2.2, p.2.1],
            by linarith [r.2.1, p.1.2.2.2]⟩ := by
    intro p
    exact backMap_apply K p.1.2 (le_of_lt p.2.1) p.1.2.2.2 p.1.1 r
  simp only [hformula]
  have hv_eval : Measurable (fun p : localDomain K => p.1.1 p.1.2) := by
    have hproj : Measurable (fun p : localDomain K => (p.1.1, p.1.2)) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    exact (BGW.Skorokhod.measurable_eval₂ (T := (1 : ℝ)) (E := ℝ)).comp hproj
  let qfun : localDomain K → I := fun p =>
    ⟨(p.1.2 : ℝ) - (r : ℝ),
      by linarith [r.2.1, r.2.2, p.2.1],
      by linarith [r.2.1, p.1.2.2.2]⟩
  have hq_meas : Measurable qfun := by
    have hv : Measurable (fun p : localDomain K => (p.1.2 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_snd.comp measurable_subtype_coe)
    exact Measurable.subtype_mk (hv.sub_const (r : ℝ))
  have hl_meas : Measurable (fun p : localDomain K => Function.leftLim p.1.1 (qfun p)) :=
    measurable_leftLim_eval₂_D1.comp
      ((measurable_fst.comp measurable_subtype_coe).prodMk hq_meas)
  exact hv_eval.sub hl_meas

private lemma measurable_fwdOn (K : ℝ≥0) : Measurable (fwdOn K) := by
  apply measurable_of_eval_D (T := (K : ℝ)) K.2
  intro r
  have hformula : ∀ p : localDomain K,
      (fwdOn K p) r =
        p.1.1 ⟨(p.1.2 : ℝ) + (r : ℝ),
            by linarith [r.2.1, p.1.2.2.1],
            by linarith [r.2.2, p.2.2]⟩ - p.1.1 p.1.2 := by
    intro p
    exact fwdMapAt_apply K p.1.2 p.2.2 p.1.1 r
  simp only [hformula]
  let qfun : localDomain K → I := fun p =>
    ⟨(p.1.2 : ℝ) + (r : ℝ),
      by linarith [r.2.1, p.1.2.2.1],
      by linarith [r.2.2, p.2.2]⟩
  have hq_meas : Measurable qfun := by
    have hv : Measurable (fun p : localDomain K => (p.1.2 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_snd.comp measurable_subtype_coe)
    exact Measurable.subtype_mk (hv.add_const (r : ℝ))
  have hfirst : Measurable (fun p : localDomain K => p.1.1 (qfun p)) := by
    have hpair : Measurable (fun p : localDomain K => (p.1.1, qfun p)) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk hq_meas
    exact (BGW.Skorokhod.measurable_eval₂ (T := (1 : ℝ)) (E := ℝ)).comp hpair
  have hsecond : Measurable (fun p : localDomain K => p.1.1 p.1.2) := by
    have hproj : Measurable (fun p : localDomain K => (p.1.1, p.1.2)) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        (measurable_snd.comp measurable_subtype_coe)
    exact (BGW.Skorokhod.measurable_eval₂ (T := (1 : ℝ)) (E := ℝ)).comp hproj
  exact hfirst.sub hsecond


private lemma exists_good_null_set (_hX : IsLevyProcess T X P)
    {A : Set DLoc} (hA : ∀ᵐ g ∂P.map X, g ∈ A) (K : ℝ≥0) :
    ∃ N : Set (D (K : ℝ) ℝ), MeasurableSet N ∧
      ((P.map X).map (DLoc.restrict K)) N = 0 ∧
      ∀ h ∉ N, ∃ Y ∈ A, DLoc.restrict K Y = h := by
  classical
  obtain ⟨B, hAB, hBmeas, hBzero⟩ :=
    exists_measurable_superset_of_null (s := {g : DLoc | g ∉ A}) (ae_iff.mp hA)
  let A' : Set DLoc := Bᶜ
  have hA'_meas : MeasurableSet A' := hBmeas.compl
  have hA'_sub : A' ⊆ A := by
    intro g hg
    by_contra hgA
    exact hg (hAB hgA)
  have hA'_full : (P.map X) A' = 1 := by
    rw [show A' = Bᶜ from rfl, prob_compl_eq_one_iff hBmeas]
    exact hBzero
  let _ : Nonempty DLoc := ⟨DLoc.zero⟩
  let κ : Kernel (D (K : ℝ) ℝ) DLoc := condDistrib id (DLoc.restrict K) (P.map X)
  have hcomp : ((P.map X).map (DLoc.restrict K)) ⊗ₘ κ =
      (P.map X).map (fun g => (DLoc.restrict K g, g)) :=
    compProd_map_condDistrib (DLoc.measurable_restrict K).aemeasurable
      measurable_id.aemeasurable
  have hA'_int : ∫⁻ h, κ h A' ∂((P.map X).map (DLoc.restrict K)) = 1 := by
    have hprod : (((P.map X).map (DLoc.restrict K)) ⊗ₘ κ) (Set.univ ×ˢ A') = 1 := by
      rw [hcomp]
      have hmap : Measurable (fun g : DLoc => (DLoc.restrict K g, g)) :=
        (DLoc.measurable_restrict K).prodMk measurable_id
      rw [Measure.map_apply hmap (MeasurableSet.univ.prod hA'_meas)]
      have hpre : (fun g : DLoc => (DLoc.restrict K g, g)) ⁻¹'
          (Set.univ ×ˢ A') = A' := by
        ext g
        simp
      rw [hpre, hA'_full]
    rw [Measure.compProd_apply_prod MeasurableSet.univ hA'_meas] at hprod
    simpa using hprod
  have h_ae_A' : ∀ᵐ h ∂((P.map X).map (DLoc.restrict K)), κ h A' = 1 := by
    have hle : (fun h => κ h A') ≤ᵐ[((P.map X).map (DLoc.restrict K))]
        fun _ => (1 : ℝ≥0∞) :=
      Filter.Eventually.of_forall fun h => by
        simpa using prob_le_one (μ := κ h) (s := A')
    have hne : ∫⁻ h, κ h A' ∂((P.map X).map (DLoc.restrict K)) ≠ ∞ := by
      rw [hA'_int]
      exact ENNReal.one_ne_top
    have hmeas : AEMeasurable (fun h => κ h A')
        ((P.map X).map (DLoc.restrict K)) :=
      (Kernel.measurable_coe κ hA'_meas).aemeasurable
    exact (lintegral_eq_iff_ae_eq_of_ae_le
      (f := fun h => κ h A') (g := fun _ => (1 : ℝ≥0∞)) hne
      measurable_const.aemeasurable hle).mp (by rw [hA'_int]; simp)
  let G : Set (D (K : ℝ) ℝ × DLoc) := {p | DLoc.restrict K p.2 = p.1}
  have hG_meas : MeasurableSet G := by
    have hmap : Measurable (fun p : D (K : ℝ) ℝ × DLoc => (p.1, DLoc.restrict K p.2)) :=
      measurable_fst.prodMk ((DLoc.measurable_restrict K).comp measurable_snd)
    have hset : G = (fun p : D (K : ℝ) ℝ × DLoc => (p.1, DLoc.restrict K p.2)) ⁻¹'
        Set.diagonal (D (K : ℝ) ℝ) := by
      ext p
      simp [G, eq_comm]
    rw [hset]
    exact hmap (isClosed_diagonal.measurableSet)
  have hG_prod : (((P.map X).map (DLoc.restrict K)) ⊗ₘ κ) G = 1 := by
    rw [hcomp]
    have hmap : Measurable (fun g : DLoc => (DLoc.restrict K g, g)) :=
      (DLoc.measurable_restrict K).prodMk measurable_id
    rw [Measure.map_apply hmap hG_meas]
    have hpre : (fun g : DLoc => (DLoc.restrict K g, g)) ⁻¹' G = Set.univ := by
      ext g
      simp [G]
    rw [hpre, measure_univ]
  have h_ae_G : ∀ᵐ h ∂((P.map X).map (DLoc.restrict K)),
      κ h (Prod.mk h ⁻¹' G) = 1 := by
    have hint_G : ∫⁻ h, κ h (Prod.mk h ⁻¹' G)
        ∂((P.map X).map (DLoc.restrict K)) = 1 := by
      rw [← Measure.compProd_apply hG_meas]
      exact hG_prod
    have hle : (fun h => κ h (Prod.mk h ⁻¹' G)) ≤ᵐ[((P.map X).map (DLoc.restrict K))]
        fun _ => (1 : ℝ≥0∞) :=
      Filter.Eventually.of_forall fun h => by
        simpa using prob_le_one (μ := κ h) (s := Prod.mk h ⁻¹' G)
    have hne : ∫⁻ h, κ h (Prod.mk h ⁻¹' G)
        ∂((P.map X).map (DLoc.restrict K)) ≠ ∞ := by
      rw [hint_G]
      exact ENNReal.one_ne_top
    have hmeas : AEMeasurable (fun h => κ h (Prod.mk h ⁻¹' G))
        ((P.map X).map (DLoc.restrict K)) :=
      (Kernel.measurable_kernel_prodMk_left (κ := κ) hG_meas).aemeasurable
    exact (lintegral_eq_iff_ae_eq_of_ae_le
      (f := fun h => κ h (Prod.mk h ⁻¹' G)) (g := fun _ => (1 : ℝ≥0∞)) hne
      measurable_const.aemeasurable hle).mp (by rw [hint_G]; simp)
  have h_ae_good : ∀ᵐ h ∂((P.map X).map (DLoc.restrict K)),
      κ h A' = 1 ∧ κ h (Prod.mk h ⁻¹' G) = 1 := h_ae_A'.and h_ae_G
  have hbad_null : ((P.map X).map (DLoc.restrict K))
      {h | ¬ (κ h A' = 1 ∧ κ h (Prod.mk h ⁻¹' G) = 1)} = 0 := ae_iff.mp h_ae_good
  obtain ⟨N, hBN, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hbad_null
  refine ⟨N, hNmeas, hNzero, ?_⟩
  intro h hhN
  have hgood : κ h A' = 1 ∧ κ h (Prod.mk h ⁻¹' G) = 1 := by
    by_contra hnot
    exact hhN (hBN hnot)
  obtain ⟨h1, h2⟩ := hgood
  have hB_meas : MeasurableSet (Prod.mk h ⁻¹' G) := measurable_prodMk_left hG_meas
  have hinter : κ h (A' ∩ Prod.mk h ⁻¹' G) ≠ 0 := by
    intro hzero
    have hun := measure_union_add_inter (μ := κ h) A' hB_meas
    rw [h1, h2] at hun
    have hle_union : κ h (A' ∪ Prod.mk h ⁻¹' G) ≤ 1 := by
      calc
        κ h (A' ∪ Prod.mk h ⁻¹' G) ≤ κ h Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have htwo : (2 : ℝ≥0∞) ≤ 1 := by
      calc
        (2 : ℝ≥0∞) = κ h (A' ∪ Prod.mk h ⁻¹' G) := by
          rw [hzero, add_zero] at hun
          calc
            (2 : ℝ≥0∞) = 1 + 1 := by norm_num
            _ = κ h (A' ∪ Prod.mk h ⁻¹' G) := hun.symm
        _ ≤ 1 := hle_union
    norm_num at htwo
  obtain ⟨Y, hYA', hYB⟩ := nonempty_of_measure_ne_zero hinter
  refine ⟨Y, hA'_sub hYA', ?_⟩
  simpa [G] using hYB

private lemma backMap_map_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q) {K : ℝ≥0} (hK : 0 < K) {v : I}
    (hvK : (K : ℝ) < (v : ℝ)) (hvK1 : (v : ℝ) + (K : ℝ) < 1) :
    ∃ M : ℝ≥0, Q.map (backMap K v (le_of_lt hvK) v.2.2) ≤
      (M : ℝ≥0∞) • ((P.map X).map (DLoc.restrict K)) := by
  let vv : ℝ≥0 := NNReal.mk (v : ℝ) v.2.1
  have hvlt1 : (vv : ℝ) < 1 := by
    have hKpos : (0 : ℝ) < (K : ℝ) := hK
    change (v : ℝ) < 1
    linarith
  have hvpos : 0 < vv := by
    have hKpos : (0 : ℝ) < (K : ℝ) := hK
    change (0 : ℝ) < (v : ℝ)
    linarith
  obtain ⟨M, hM⟩ := exists_bridgePrefixLaw_le hX hint hpos (s := vv) hvlt1
  refine ⟨M, ?_⟩
  have hle : bridgePrefixLaw X P vv ≤
      (M : ℝ≥0∞) • P.map (fun ω => DLoc.restrict vv (X ω)) :=
    hM vv hvpos le_rfl
  have hQv : Q.map (BGW.Skorokhod.restrict (T := (1 : ℝ)) (a := (v : ℝ)) v.2.2) =
      bridgePrefixLaw X P vv := by
    have h := hQ.prefix_law vv hvlt1 hvpos
    dsimp [bridgePrefixLaw, bridgeWeight]
    exact h
  let Tmap : D (v : ℝ) ℝ → D (K : ℝ) ℝ := fun g =>
    BGW.Skorokhod.restrict (T := (v : ℝ)) (a := (K : ℝ)) (le_of_lt hvK)
      (reverseIncrements (T := (v : ℝ)) v.2.1 g)
  have hTmap_meas : Measurable Tmap :=
    (BGW.Skorokhod.measurable_restrict (T := (v : ℝ)) (a := (K : ℝ)) (le_of_lt hvK)).comp
      (measurable_reverseIncrements (T := (v : ℝ)) v.2.1)
  have hres_meas : Measurable (BGW.Skorokhod.restrict (T := (1 : ℝ)) (a := (v : ℝ)) v.2.2) :=
    BGW.Skorokhod.measurable_restrict (T := (1 : ℝ)) (a := (v : ℝ)) v.2.2
  have hback_eq : backMap K v (le_of_lt hvK) v.2.2 =
      Tmap ∘ BGW.Skorokhod.restrict (T := (1 : ℝ)) (a := (v : ℝ)) v.2.2 := rfl
  have h1 : Q.map (backMap K v (le_of_lt hvK) v.2.2) =
      (bridgePrefixLaw X P vv).map Tmap := by
    have hm : Q.map (backMap K v (le_of_lt hvK) v.2.2) =
        (Q.map (BGW.Skorokhod.restrict (T := (1 : ℝ)) (a := (v : ℝ)) v.2.2)).map Tmap :=
      (Measure.map_map hTmap_meas hres_meas).symm
    rw [hm]
    exact congrArg (fun μ => μ.map Tmap) hQv
  have h4 : (P.map (fun ω => DLoc.restrict vv (X ω))).map Tmap =
      (P.map X).map (DLoc.restrict K) := by
    have hrevlaw : P.map (fun ω => reverseIncrements (T := (v : ℝ)) v.2.1
        (DLoc.restrict vv (X ω))) = P.map (fun ω => DLoc.restrict vv (X ω)) :=
      hX.map_reverseIncrements hT (s := vv) hvpos
    have hf_meas : Measurable (fun ω => DLoc.restrict vv (X ω)) :=
      (DLoc.measurable_restrict vv).comp hX.measurable
    have hrevf_meas : Measurable (fun ω => reverseIncrements (T := (v : ℝ)) v.2.1
        (DLoc.restrict vv (X ω))) :=
      (measurable_reverseIncrements (T := (v : ℝ)) v.2.1).comp hf_meas
    let R : D (v : ℝ) ℝ → D (K : ℝ) ℝ := fun g =>
      BGW.Skorokhod.restrict (T := (v : ℝ)) (a := (K : ℝ)) (le_of_lt hvK) g
    have hR_meas : Measurable R :=
      BGW.Skorokhod.measurable_restrict (T := (v : ℝ)) (a := (K : ℝ)) (le_of_lt hvK)
    have hstep1 : (P.map (fun ω => DLoc.restrict vv (X ω))).map Tmap =
        (P.map (fun ω => reverseIncrements (T := (v : ℝ)) v.2.1
          (DLoc.restrict vv (X ω)))).map R := by
      calc
        (P.map (fun ω => DLoc.restrict vv (X ω))).map Tmap =
            P.map (Tmap ∘ (fun ω => DLoc.restrict vv (X ω))) :=
          Measure.map_map hTmap_meas hf_meas
        _ = P.map (R ∘ (fun ω => reverseIncrements (T := (v : ℝ)) v.2.1
              (DLoc.restrict vv (X ω)))) := by
            congr 1
        _ = (P.map (fun ω => reverseIncrements (T := (v : ℝ)) v.2.1
              (DLoc.restrict vv (X ω)))).map R :=
          (Measure.map_map hR_meas hrevf_meas).symm
    have hKvv : K ≤ vv := by
      rw [← NNReal.coe_le_coe]
      exact le_of_lt hvK
    have hstep2 : (P.map (fun ω => reverseIncrements (T := (v : ℝ)) v.2.1
          (DLoc.restrict vv (X ω)))).map R =
        P.map (fun ω => DLoc.restrict K (X ω)) := by
      calc
        _ = (P.map (fun ω => DLoc.restrict vv (X ω))).map R :=
          congrArg (fun μ => μ.map R) hrevlaw
        _ = P.map (R ∘ (fun ω => DLoc.restrict vv (X ω))) :=
          Measure.map_map hR_meas hf_meas
        _ = P.map (fun ω => DLoc.restrict K (X ω)) := by
            congr 1
    calc
      (P.map (fun ω => DLoc.restrict vv (X ω))).map Tmap =
          (P.map (fun ω => reverseIncrements (T := (v : ℝ)) v.2.1
            (DLoc.restrict vv (X ω)))).map R := hstep1
      _ = P.map (fun ω => DLoc.restrict K (X ω)) := hstep2
      _ = (P.map X).map (DLoc.restrict K) :=
          (Measure.map_map (DLoc.measurable_restrict K) hX.measurable).symm
  calc
    Q.map (backMap K v (le_of_lt hvK) v.2.2) = (bridgePrefixLaw X P vv).map Tmap := h1
    _ ≤ ((M : ℝ≥0∞) • P.map (fun ω => DLoc.restrict vv (X ω))).map Tmap :=
        Measure.map_mono hle hTmap_meas
    _ = (M : ℝ≥0∞) • (P.map (fun ω => DLoc.restrict vv (X ω))).map Tmap :=
        Measure.map_smul (M : ℝ≥0∞) hTmap_meas.aemeasurable
    _ = (M : ℝ≥0∞) • ((P.map X).map (DLoc.restrict K)) := by rw [h4]

private lemma fwdMap_map_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q) {K : ℝ≥0} (hK : 0 < K) {v : I}
    (hvK : (K : ℝ) < (v : ℝ)) (hvK1 : (v : ℝ) + (K : ℝ) < 1) :
    ∃ M : ℝ≥0, Q.map (fwdMapAt K v hvK1) ≤
      (M : ℝ≥0∞) • ((P.map X).map (DLoc.restrict K)) := by
  let vv : ℝ≥0 := NNReal.mk (v : ℝ) v.2.1
  let w : ℝ≥0 := NNReal.mk ((v : ℝ) + (K : ℝ)) (add_nonneg v.2.1 K.2)
  have hw_eq : w = vv + K := by
    apply NNReal.coe_injective
    simp [w, vv]
  have hw1 : (w : ℝ) < 1 := by
    change (v : ℝ) + (K : ℝ) < 1
    exact hvK1
  have hwpos : 0 < w := by
    change (0 : ℝ) < (v : ℝ) + (K : ℝ)
    have hKpos : (0 : ℝ) < (K : ℝ) := hK
    linarith
  have hvpos : 0 < vv := by
    change (0 : ℝ) < (v : ℝ)
    have hKpos : (0 : ℝ) < (K : ℝ) := hK
    linarith
  obtain ⟨M, hM⟩ := exists_map_shift_bridgeWeight_le hT hX hint hpos (s := vv) hvpos
  refine ⟨M, ?_⟩
  have hQw : Q.map (BGW.Skorokhod.restrict (T := (1 : ℝ)) (a := (w : ℝ)) (le_of_lt hw1)) =
      bridgePrefixLaw X P w := by
    have h := hQ.prefix_law w hw1 hwpos
    dsimp [bridgePrefixLaw, bridgeWeight]
    exact h
  have hvw : (v : ℝ) ≤ (w : ℝ) := by
    change (v : ℝ) ≤ (v : ℝ) + (K : ℝ)
    exact le_add_of_nonneg_right (NNReal.coe_nonneg K)
  have hKw : (K : ℝ) ≤ (w : ℝ) - (v : ℝ) := by
    change (K : ℝ) ≤ (v : ℝ) + (K : ℝ) - (v : ℝ)
    linarith
  let F : D (w : ℝ) ℝ → D (K : ℝ) ℝ := fwdFromW K v w v.2.1 hvw hKw
  have hF_meas : Measurable F := measurable_fwdFromW K v w v.2.1 hvw hKw
  have hresw_meas : Measurable (BGW.Skorokhod.restrict (T := (1 : ℝ)) (a := (w : ℝ))
      (le_of_lt hw1)) :=
    BGW.Skorokhod.measurable_restrict (T := (1 : ℝ)) (a := (w : ℝ)) (le_of_lt hw1)
  have hfwd_eq : fwdMapAt K v hvK1 = F ∘
      BGW.Skorokhod.restrict (T := (1 : ℝ)) (a := (w : ℝ)) (le_of_lt hw1) := rfl
  have h1 : Q.map (fwdMapAt K v hvK1) = (bridgePrefixLaw X P w).map F := by
    rw [hfwd_eq, ← Measure.map_map hF_meas hresw_meas, hQw]
  have hcomp_point : ∀ ω,
      F (DLoc.restrict w (X ω)) = DLoc.restrict K (DLoc.shift vv (X ω)) := by
    intro ω
    apply BGW.Skorokhod.ext
    intro r
    change (fwdFromW K v w v.2.1 hvw hKw (DLoc.restrict w (X ω))) r = _
    rw [fwdFromW_apply]
    change (DLoc.restrict w (X ω)) ⟨(v : ℝ) + (r : ℝ), _⟩ -
        (DLoc.restrict w (X ω)) ⟨(v : ℝ), _⟩ =
      (DLoc.shift vv (X ω)).1 ⟨(r : ℝ), r.2.1⟩
    apply congrArg₂ (· - ·)
    · change (X ω).1 ⟨(v : ℝ) + (r : ℝ), _⟩ = (X ω).1 (vv + ⟨(r : ℝ), r.2.1⟩)
      congr 1
    · change (X ω).1 ⟨(v : ℝ), _⟩ = (X ω).1 vv
      congr 1
  have h2 : (bridgePrefixLaw X P w).map F =
      (P.withDensity (bridgeWeight X P w)).map
        (fun ω => DLoc.restrict K (DLoc.shift vv (X ω))) := by
    change ((P.withDensity (bridgeWeight X P w)).map
      (fun ω => DLoc.restrict w (X ω))).map F = _
    have hreswX_meas : Measurable (fun ω => DLoc.restrict w (X ω)) :=
      (DLoc.measurable_restrict w).comp hX.measurable
    rw [Measure.map_map hF_meas hreswX_meas]
    apply Measure.map_congr
    exact Filter.Eventually.of_forall hcomp_point
  have hleK : (P.withDensity (bridgeWeight X P w)).map
      (fun ω => DLoc.restrict K (DLoc.shift vv (X ω))) ≤
      (M : ℝ≥0∞) • ((P.map X).map (DLoc.restrict K)) := by
    have hw1' : vv + K < 1 := by
      rw [← hw_eq]
      exact hw1
    have h := hM K hw1'
    have hMeq : P.map (fun ω => DLoc.restrict K (X ω)) =
        (P.map X).map (DLoc.restrict K) := by
      rw [Measure.map_map (DLoc.measurable_restrict K) hX.measurable]
      rfl
    rw [hMeq] at h
    rw [hw_eq]
    exact h
  calc
    Q.map (fwdMapAt K v hvK1) = (bridgePrefixLaw X P w).map F := h1
    _ = (P.withDensity (bridgeWeight X P w)).map
          (fun ω => DLoc.restrict K (DLoc.shift vv (X ω))) := h2
    _ ≤ (M : ℝ≥0∞) • ((P.map X).map (DLoc.restrict K)) := hleK

/-- If almost every path of the Lévy process lies in `A`, then for almost every path of the bridge
and almost every time `v`, the increments of the bridge before and after `v`, up to distance `K`,
are those of paths of `A`. The set `A` need not be measurable. -/
theorem IsBridgeLaw.ae_ae_exists_local (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q) {A : Set DLoc} (hA : ∀ᵐ g ∂P.map X, g ∈ A) {K : ℝ≥0} (hK : 0 < K) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ᵐ v : I, (K : ℝ) < v → (v : ℝ) + K < 1 →
      (∃ Y ∈ A, ∀ r ≤ K, ∀ q : I, (q : ℝ) = v - r →
        DLoc.eval r Y = f v - Function.leftLim f q) ∧
      ∃ Y ∈ A, ∀ r ≤ K, ∀ q : I, (q : ℝ) = v + r → DLoc.eval r Y = f q - f v := by
  classical
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let μK : Measure (D (K : ℝ) ℝ) := (P.map X).map (DLoc.restrict K)
  obtain ⟨N, hNmeas, hNzero, hNgood⟩ := exists_good_null_set hX hA K
  have hNzero' : μK N = 0 := by simpa [μK] using hNzero
  let BadOn : Set (localDomain K) := {q | backOn K q ∈ N ∨ fwdOn K q ∈ N}
  have hBadOn_meas : MeasurableSet BadOn :=
    ((measurable_backOn K) hNmeas).union ((measurable_fwdOn K) hNmeas)
  let Bad : Set (D 1 ℝ × I) := (Subtype.val : localDomain K → D 1 ℝ × I) '' BadOn
  have hBad_meas : MeasurableSet Bad :=
    ((MeasurableEmbedding.subtype_coe (measurableSet_localDomain K)).measurableSet_image).mpr
      hBadOn_meas
  have hsection : ∀ v : I, Q ((fun f : D 1 ℝ => (f, v)) ⁻¹' Bad) = 0 := by
    intro v
    by_cases hvS : (K : ℝ) < (v : ℝ) ∧ (v : ℝ) + (K : ℝ) < 1
    · obtain ⟨Mb, hMb⟩ := backMap_map_le hT hX hint hpos hQ hK hvS.1 hvS.2
      obtain ⟨Mf, hMf⟩ := fwdMap_map_le hT hX hint hpos hQ hK hvS.1 hvS.2
      have hbackzero : Q (backMap K v (le_of_lt hvS.1) v.2.2 ⁻¹' N) = 0 := by
        have hbmeas : Measurable (backMap K v (le_of_lt hvS.1) v.2.2) :=
          measurable_backMap K v (le_of_lt hvS.1) v.2.2
        have hleN : (Q.map (backMap K v (le_of_lt hvS.1) v.2.2)) N ≤
            ((Mb : ℝ≥0∞) • μK) N := hMb N
        have hrhs : ((Mb : ℝ≥0∞) • μK) N = 0 := by
          rw [Measure.smul_apply, hNzero']
          simp
        have hzero : (Q.map (backMap K v (le_of_lt hvS.1) v.2.2)) N = 0 :=
          le_antisymm (hleN.trans hrhs.le) zero_le
        rwa [Measure.map_apply hbmeas hNmeas] at hzero
      have hfwdzero : Q (fwdMapAt K v hvS.2 ⁻¹' N) = 0 := by
        have hfmeas : Measurable (fwdMapAt K v hvS.2) := measurable_fwdMapAt K v hvS.2
        have hleN : (Q.map (fwdMapAt K v hvS.2)) N ≤ ((Mf : ℝ≥0∞) • μK) N := hMf N
        have hrhs : ((Mf : ℝ≥0∞) • μK) N = 0 := by
          rw [Measure.smul_apply, hNzero']
          simp
        have hzero : (Q.map (fwdMapAt K v hvS.2)) N = 0 :=
          le_antisymm (hleN.trans hrhs.le) zero_le
        rwa [Measure.map_apply hfmeas hNmeas] at hzero
      have hsub : (fun f : D 1 ℝ => (f, v)) ⁻¹' Bad =
          (backMap K v (le_of_lt hvS.1) v.2.2 ⁻¹' N) ∪ (fwdMapAt K v hvS.2 ⁻¹' N) := by
        ext f
        simp only [Set.mem_preimage, Set.mem_union, Bad, BadOn, Set.mem_image,
          Set.mem_ofPred_eq, backOn, fwdOn]
        constructor
        · rintro ⟨q, hq, hqval⟩
          have hq_eq : q = ⟨(f, v), hvS⟩ := Subtype.ext hqval
          rw [hq_eq] at hq
          exact hq
        · intro hf
          exact ⟨⟨(f, v), hvS⟩, hf, rfl⟩
      rw [hsub]
      exact measure_union_null hbackzero hfwdzero
    · have hsub : (fun f : D 1 ℝ => (f, v)) ⁻¹' Bad = ∅ := by
        ext f
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, Bad, Set.mem_image]
        intro hf
        rcases hf with ⟨q, _hq, hqval⟩
        have hfloc : (f, v) ∈ localDomain K := by
          rw [← hqval]
          exact q.2
        exact hvS (by simpa [localDomain] using hfloc)
      rw [hsub, measure_empty]
  have hBad_prod : (Q.prod volume) Bad = 0 := by
    have hswap_meas : MeasurableSet (Prod.swap ⁻¹' Bad) := measurable_swap hBad_meas
    have hswap_zero : (volume.prod Q) (Prod.swap ⁻¹' Bad) = 0 := by
      apply Measure.measure_prod_null_of_ae_null hswap_meas
      refine Filter.Eventually.of_forall fun v => ?_
      have hset : Prod.mk v ⁻¹' (Prod.swap ⁻¹' Bad) =
          (fun f : D 1 ℝ => (f, v)) ⁻¹' Bad := by
        ext f
        simp [Prod.swap]
      change Q (Prod.mk v ⁻¹' (Prod.swap ⁻¹' Bad)) = 0
      rw [hset]
      exact hsection v
    calc
      (Q.prod volume) Bad = (Measure.map Prod.swap (Q.prod volume)) (Prod.swap ⁻¹' Bad) :=
        (Measure.map_apply measurable_swap hswap_meas).symm
      _ = (volume.prod Q) (Prod.swap ⁻¹' Bad) := by rw [Measure.prod_swap]
      _ = 0 := hswap_zero
  have hBad_ae : ∀ᵐ z ∂Q.prod volume, z ∉ Bad := by
    rw [ae_iff]
    simpa using hBad_prod
  have h_ae_ae : ∀ᵐ f ∂Q, ∀ᵐ v : I, (f, v) ∉ Bad :=
    Measure.ae_ae_of_ae_prod hBad_ae
  filter_upwards [h_ae_ae] with f hf
  filter_upwards [hf] with v hv
  intro hKv hvK1
  let hvS : (K : ℝ) < (v : ℝ) ∧ (v : ℝ) + (K : ℝ) < 1 := ⟨hKv, hvK1⟩
  let p : localDomain K := ⟨(f, v), hvS⟩
  have hnotBadOn : p ∉ BadOn := by
    intro hbo
    exact hv (show (f, v) ∈ Bad from ⟨p, hbo, rfl⟩)
  have hnot_or : ¬ (backOn K p ∈ N ∨ fwdOn K p ∈ N) := by
    simpa [BadOn] using hnotBadOn
  have hbnot : backOn K p ∉ N := fun h => hnot_or (Or.inl h)
  have hfnot : fwdOn K p ∉ N := fun h => hnot_or (Or.inr h)
  obtain ⟨Yb, hYbA, hYb_eq⟩ := hNgood _ hbnot
  obtain ⟨Yf, hYfA, hYf_eq⟩ := hNgood _ hfnot
  refine ⟨⟨Yb, hYbA, ?_⟩, ⟨Yf, hYfA, ?_⟩⟩
  · intro r hr q hq
    have hrR : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hr
    let rK : Set.Icc (0 : ℝ) (K : ℝ) := ⟨(r : ℝ), r.2, hrR⟩
    let q0 : I := ⟨(v : ℝ) - (r : ℝ),
      sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt hrR hKv)),
      (sub_le_self (v : ℝ) r.2).trans (Set.mem_Icc.mp v.2).2⟩
    have hq0 : q = q0 := Subtype.ext hq
    calc
      DLoc.eval r Yb = (DLoc.restrict K Yb) rK := rfl
      _ = (backOn K p) rK := by rw [hYb_eq]
      _ = (backMap K v (le_of_lt hKv) v.2.2 f) rK := rfl
      _ = f v - Function.leftLim f q0 :=
          backMap_apply K v (le_of_lt hKv) v.2.2 f rK
      _ = f v - Function.leftLim f q := by
          congr 1
          exact (congrArg (Function.leftLim f) hq0).symm
  · intro r hr q hq
    have hrR : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hr
    let rK : Set.Icc (0 : ℝ) (K : ℝ) := ⟨(r : ℝ), r.2, hrR⟩
    let q0 : I := ⟨(v : ℝ) + (r : ℝ),
      add_nonneg (Set.mem_Icc.mp v.2).1 r.2,
      by linarith [hrR, hvK1]⟩
    have hq0 : q = q0 := Subtype.ext hq
    calc
      DLoc.eval r Yf = (DLoc.restrict K Yf) rK := rfl
      _ = (fwdOn K p) rK := by rw [hYf_eq]
      _ = (fwdMapAt K v hvK1 f) rK := rfl
      _ = f q0 - f v := fwdMapAt_apply K v hvK1 f rK
      _ = f q - f v := by
          congr 1
          exact (congrArg f hq0).symm

end LevyMaps
