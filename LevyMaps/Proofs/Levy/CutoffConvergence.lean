module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Separation.GDelta
public import BGW.Probability.WeakConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Convergence in law through functionals with a cutoff
-/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Q : Measure E} [IsProbabilityMeasure Q] {J : Type*} [Fintype J]

private lemma exists_pos_notMem_tendsto_zero {S : Set ℝ} (hS : S.Countable) :
    ∃ e : ℕ → ℝ, (∀ k, 0 < e k) ∧ (∀ k, e k ∉ S) ∧ Tendsto e atTop (𝓝 0) := by
  have hDense : Dense Sᶜ := Set.Countable.dense_compl ℝ hS
  have hnonempty : ∀ k : ℕ, ∃ x : ℝ, 0 < x ∧ x < 1 / ((k : ℝ) + 1) ∧ x ∉ S := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨x, hxS, hxIoo⟩ :=
      hDense.exists_mem_open (s := Sᶜ) isOpen_Ioo (Set.nonempty_Ioo.mpr hpos)
    exact ⟨x, hxIoo.1, hxIoo.2, hxS⟩
  choose e he using hnonempty
  refine ⟨e, fun k => (he k).1, fun k => (he k).2.2, ?_⟩
  have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact squeeze_zero (fun k => (he k).1.le) (fun k => (he k).2.1.le) h1

omit [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [IsProbabilityMeasure Q] in
private lemma aemeasurable_cutoff_limit {G : ℝ → E → J → ℝ} {G₀ : E → J → ℝ} {S : Set ℝ}
    (hS : S.Countable)
    (hGc : ∀ ε > 0, ε ∉ S → ∀ᵐ f ∂Q, ContinuousAt (G ε) f)
    (hG : ∀ᵐ f ∂Q, Tendsto (fun ε => G ε f) (𝓝[>] 0) (𝓝 (G₀ f))) :
    AEMeasurable G₀ Q := by
  obtain ⟨e, hepos, hnotMem, hetend⟩ := exists_pos_notMem_tendsto_zero hS
  have hGmeas : ∀ k, AEMeasurable (G (e k)) Q := fun k =>
    BGW.Probability.aemeasurable_of_ae_continuousAt (hGc (e k) (hepos k) (hnotMem k))
  have hlim : ∀ᵐ f ∂Q, Tendsto (fun k => G (e k) f) atTop (𝓝 (G₀ f)) := by
    filter_upwards [hG] with f hf
    have he_nhds : Tendsto e atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within e hetend
        (Eventually.of_forall fun k => show e k ∈ Set.Ioi (0 : ℝ) from hepos k)
    simpa [Function.comp_def] using hf.comp he_nhds
  exact aemeasurable_of_tendsto_metrizable_ae' hGmeas hlim

/-- Suppose that `F n` converges in law to `Q`, that the vectors `C n` are close in probability to
`G ε (F n)` for `ε` small and `n` large, that for all `ε > 0` outside a countable set `G ε` is continuous
`Q`-almost everywhere, and that `G ε` tends to `G₀` as `ε` tends to `0`, `Q`-almost everywhere. Then
`(F n, C n)` converges in law to `(f, G₀ f)`, where `f` has law `Q`. -/
theorem tendstoInDistribution_of_cutoff {F : ∀ n, Ω n → E} {C : ∀ n, Ω n → J → ℝ} {G : ℝ → E → J → ℝ}
    {G₀ : E → J → ℝ} {S : Set ℝ} (hS : S.Countable)
    (hF : TendstoInDistribution F atTop (fun f => f) μ Q) (hC : ∀ n, AEMeasurable (C n) (μ n))
    (hGm : ∀ ε > 0, ∀ n, AEMeasurable (G ε) ((μ n).map (F n)))
    (hGc : ∀ ε > 0, ε ∉ S → ∀ᵐ f ∂Q, ContinuousAt (G ε) f)
    (hG : ∀ᵐ f ∂Q, Tendsto (fun ε => G ε f) (𝓝[>] 0) (𝓝 (G₀ f)))
    (hclose : ∀ j : J, ∀ l > 0, ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ n in atTop,
      μ n {ω | l < |C n ω j - G ε (F n ω) j|} ≤ ENNReal.ofReal η) :
    TendstoInDistribution (fun n ω => (F n ω, C n ω)) atTop (fun f => (f, G₀ f)) μ Q := by
  classical
  have cutoffSecondCountableTopologyE : SecondCountableTopology E := inferInstance
  let cutoffMetricSpaceE : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  have hG₀_meas : AEMeasurable G₀ Q :=
    aemeasurable_cutoff_limit hS hGc hG
  let P : ∀ n, Ω n → E × (J → ℝ) := fun n ω => (F n ω, C n ω)
  let P' : E → E × (J → ℝ) := fun f => (f, G₀ f)
  have hP_meas : ∀ n, AEMeasurable (P n) (μ n) := fun n =>
    (hF.forall_aemeasurable n).prodMk (hC n)
  have hP'_meas : AEMeasurable P' Q :=
    aemeasurable_id.prodMk hG₀_meas
  refine ⟨hP_meas, hP'_meas, ?_⟩
  apply (tendsto_iff_forall_lipschitz_integral_tendsto).mpr
  intro H hH_bounded hH_lip
  obtain ⟨M0, hM0⟩ := hH_bounded
  obtain ⟨L, hL⟩ := hH_lip
  let B : ℝ := max M0 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hB_dist : ∀ x y, dist (H x) (H y) ≤ B :=
    fun x y => (hM0 x y).trans (le_max_left _ _)
  have hH_cont : Continuous H := hL.continuous
  have hQ_nonempty : Nonempty E := nonempty_of_isProbabilityMeasure Q
  let f0 : E := Classical.choice hQ_nonempty
  let z0 : E × (J → ℝ) := (f0, G₀ f0)
  let Cabs : ℝ := |H z0| + B
  have hH_abs_bound : ∀ z : E × (J → ℝ), ‖H z‖ ≤ Cabs := by
    intro z
    have hdist : |H z - H z0| ≤ B := by
      simpa [Real.dist_eq] using hB_dist z z0
    calc
      ‖H z‖ = |H z| := Real.norm_eq_abs _
      _ = |(H z - H z0) + H z0| := by congr 1; ring
      _ ≤ |H z - H z0| + |H z0| := abs_add_le _ _
      _ ≤ B + |H z0| := by linarith
      _ = Cabs := by dsimp [Cabs]; ring
  have happrox : ∀ (ε : ℝ), 0 < ε → ∀ n (lam : ℝ), 0 < lam →
      |(∫ ω, H (F n ω, C n ω) ∂μ n) - (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n)|
        ≤ (L : ℝ) * lam + B * ∑ j : J, (μ n).real {ω | lam < |C n ω j - G ε (F n ω) j|} := by
    intro ε hε n lam hlam
    let A : J → Set (Ω n) := fun j => {ω | lam < |C n ω j - G ε (F n ω) j|}
    let Aall : Set (Ω n) := ⋃ j, A j
    have hA_null : ∀ j, NullMeasurableSet (A j) (μ n) := by
      intro j
      have hmC : AEMeasurable (fun ω => C n ω j) (μ n) :=
        (measurable_pi_apply j).comp_aemeasurable (hC n)
      have hmG : AEMeasurable (fun ω => G ε (F n ω) j) (μ n) :=
        (measurable_pi_apply j).comp_aemeasurable
          ((hGm ε hε n).comp_aemeasurable (hF.forall_aemeasurable n))
      have hmabs : AEMeasurable (fun ω => |C n ω j - G ε (F n ω) j|) (μ n) :=
        continuous_abs.measurable.comp_aemeasurable (hmC.sub hmG)
      exact hmabs.nullMeasurableSet_preimage (measurableSet_Ioi (a := lam))
    have hAall_null : NullMeasurableSet Aall (μ n) :=
      NullMeasurableSet.iUnion hA_null
    have hPε_meas : AEMeasurable (fun ω => (F n ω, G ε (F n ω))) (μ n) :=
      (hF.forall_aemeasurable n).prodMk
        ((hGm ε hε n).comp_aemeasurable (hF.forall_aemeasurable n))
    have hIntC : Integrable (fun ω => H (F n ω, C n ω)) (μ n) := by
      refine Integrable.of_bound ?_ Cabs ?_
      · exact (hH_cont.measurable.comp_aemeasurable (hP_meas n)).aestronglyMeasurable
      · exact Eventually.of_forall fun ω => hH_abs_bound (F n ω, C n ω)
    have hIntG : Integrable (fun ω => H (F n ω, G ε (F n ω))) (μ n) := by
      refine Integrable.of_bound ?_ Cabs ?_
      · exact (hH_cont.measurable.comp_aemeasurable hPε_meas).aestronglyMeasurable
      · exact Eventually.of_forall fun ω => hH_abs_bound (F n ω, G ε (F n ω))
    have hpt : ∀ ω, ‖H (F n ω, C n ω) - H (F n ω, G ε (F n ω))‖
        ≤ (L : ℝ) * lam + Aall.indicator (fun _ => B) ω := by
      intro ω
      by_cases hω : ω ∈ Aall
      · rw [Set.indicator_of_mem hω]
        have hb : ‖H (F n ω, C n ω) - H (F n ω, G ε (F n ω))‖ ≤ B := by
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact hB_dist _ _
        have hLnonneg : 0 ≤ (L : ℝ) * lam := mul_nonneg L.coe_nonneg hlam.le
        calc
          ‖H (F n ω, C n ω) - H (F n ω, G ε (F n ω))‖ ≤ B := hb
          _ ≤ (L : ℝ) * lam + B := by linarith
      · rw [Set.indicator_of_notMem hω, add_zero]
        have hcoord : ∀ j : J, |C n ω j - G ε (F n ω) j| ≤ lam := by
          intro j
          by_contra hnot
          exact hω (Set.mem_iUnion.mpr ⟨j, lt_of_not_ge hnot⟩)
        have hdistC : dist (C n ω) (G ε (F n ω)) ≤ lam := by
          rw [dist_pi_le_iff hlam.le]
          intro j
          simpa [Real.dist_eq] using hcoord j
        have hprod : dist (F n ω, C n ω) (F n ω, G ε (F n ω)) ≤ lam := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact hdistC
        have hdistH : dist (H (F n ω, C n ω)) (H (F n ω, G ε (F n ω))) ≤ (L : ℝ) * lam :=
          (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hprod L.coe_nonneg)
        rwa [Real.norm_eq_abs, ← Real.dist_eq]
    have hI : Integrable (fun ω => (L : ℝ) * lam + Aall.indicator (fun _ => B) ω) (μ n) :=
      (integrable_const _).add ((integrable_const B).indicator₀ hAall_null)
    have hBoundInt :
        |(∫ ω, H (F n ω, C n ω) ∂μ n) - (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n)|
          ≤ (L : ℝ) * lam + B * (μ n).real Aall := by
      calc
        |(∫ ω, H (F n ω, C n ω) ∂μ n) - (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n)|
            = ‖∫ ω, (H (F n ω, C n ω) - H (F n ω, G ε (F n ω))) ∂μ n‖ := by
          rw [integral_sub hIntC hIntG, Real.norm_eq_abs]
        _ ≤ ∫ ω, ‖H (F n ω, C n ω) - H (F n ω, G ε (F n ω))‖ ∂μ n :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ((L : ℝ) * lam + Aall.indicator (fun _ => B) ω) ∂μ n :=
          integral_mono (hIntC.sub hIntG).norm hI hpt
        _ = (L : ℝ) * lam + B * (μ n).real Aall := by
          rw [integral_add (integrable_const _) ((integrable_const B).indicator₀ hAall_null),
            integral_indicator₀ hAall_null, setIntegral_const]
          simp [smul_eq_mul, mul_comm]
    have hA_measure : μ n Aall ≤ ∑ j : J, μ n (A j) := by
      simpa [Aall] using measure_iUnion_fintype_le (μ n) A
    have hsum_lt_top : (∑ j : J, μ n (A j)) < ⊤ := by
      rw [ENNReal.sum_lt_top]
      intro j _
      exact measure_lt_top (μ n) (A j)
    have hA_real : (μ n).real Aall ≤ ∑ j : J, (μ n).real (A j) := by
      have hto := ENNReal.toReal_mono hsum_lt_top.ne hA_measure
      rw [ENNReal.toReal_sum (s := Finset.univ) (fun j _ => measure_ne_top (μ n) (A j))] at hto
      simpa [Measure.real] using hto
    simpa [A] using (calc
      |(∫ ω, H (F n ω, C n ω) ∂μ n) - (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n)|
          ≤ (L : ℝ) * lam + B * (μ n).real Aall := hBoundInt
      _ ≤ (L : ℝ) * lam + B * ∑ j : J, (μ n).real (A j) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hA_real hB_nonneg))
  have hmap_tendsto : ∀ (ε : ℝ), 0 < ε → ε ∉ S →
      Tendsto (fun n => ∫ ω, H (F n ω, G ε (F n ω)) ∂μ n) atTop
        (𝓝 (∫ f, H (f, G ε f) ∂Q)) := by
    intro ε hε hεS
    let h : E → E × (J → ℝ) := fun f => (f, G ε f)
    have hmeas : ∀ n, AEMeasurable h ((μ n).map (F n)) := fun n =>
      aemeasurable_id.prodMk (hGm ε hε n)
    have hcont : ∀ᵐ f ∂Q, ContinuousAt h f := by
      filter_upwards [hGc ε hε hεS] with f hf
      exact continuousAt_id.prodMk hf
    have hF_tendsto :
        Tendsto (fun n => ((μ n).map (F n)).toProbabilityMeasure) atTop
          (𝓝 Q.toProbabilityMeasure) := by
      simpa only [Measure.map_id', Measure.toProbabilityMeasure] using hF.tendsto
    have hwt := BGW.Probability.tendsto_map_of_ae_continuousAt
      (P := fun n => ((μ n).map (F n)).toProbabilityMeasure)
      (Q := Q.toProbabilityMeasure)
      hF_tendsto hmeas hcont
    have hraw := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hwt)
      H ⟨B, hB_dist⟩ ⟨L, hL⟩
    have hP_int : ∀ n,
        ∫ z, H z ∂(((μ n).map (F n)).toProbabilityMeasure.map h)
          = ∫ ω, H (F n ω, G ε (F n ω)) ∂μ n := by
      intro n
      change ∫ z, H z ∂(((μ n).map (F n)).map h) = _
      have hmap : ((μ n).map (F n)).map h = (μ n).map (fun ω => (F n ω, G ε (F n ω))) := by
        have hmm := AEMeasurable.map_map_of_aemeasurable (μ := μ n) (f := F n) (g := h)
          (hmeas n) (hF.forall_aemeasurable n)
        simpa [h, Function.comp_def] using hmm
      rw [hmap]
      exact integral_map ((hmeas n).comp_aemeasurable (hF.forall_aemeasurable n))
        hH_cont.aestronglyMeasurable
    have hQ_int :
        ∫ z, H z ∂(Q.toProbabilityMeasure.map h) = ∫ f, H (f, G ε f) ∂Q := by
      change ∫ z, H z ∂(Q.map h) = _
      have hAEMeas : AEMeasurable h Q :=
        BGW.Probability.aemeasurable_of_ae_continuousAt hcont
      exact integral_map hAEMeas hH_cont.aestronglyMeasurable
    have h_eq_fun :
        (fun n => ∫ z, H z ∂(((μ n).map (F n)).toProbabilityMeasure.map h))
          = fun n => ∫ ω, H (F n ω, G ε (F n ω)) ∂μ n := funext hP_int
    rw [h_eq_fun, hQ_int] at hraw
    exact hraw
  obtain ⟨e, hepos, hnotMem, hetend⟩ := exists_pos_notMem_tendsto_zero hS
  have he_nhds : Tendsto e atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within e hetend
      (Eventually.of_forall fun k => show e k ∈ Set.Ioi (0 : ℝ) from hepos k)
  have hQ_lim : Tendsto (fun k => ∫ f, H (f, G (e k) f) ∂Q) atTop
      (𝓝 (∫ f, H (f, G₀ f) ∂Q)) := by
    have hk_meas : ∀ k, AEStronglyMeasurable (fun f => H (f, G (e k) f)) Q := by
      intro k
      have hGk : AEMeasurable (G (e k)) Q :=
        BGW.Probability.aemeasurable_of_ae_continuousAt (hGc (e k) (hepos k) (hnotMem k))
      have hpt : AEMeasurable (fun f => (f, G (e k) f)) Q :=
        aemeasurable_id.prodMk hGk
      exact (hH_cont.measurable.comp_aemeasurable hpt).aestronglyMeasurable
    have h_bound : ∀ k, ∀ᵐ f ∂Q, ‖H (f, G (e k) f)‖ ≤ Cabs :=
      fun k => Eventually.of_forall fun f => hH_abs_bound (f, G (e k) f)
    have h_lim : ∀ᵐ f ∂Q, Tendsto (fun k => H (f, G (e k) f)) atTop (𝓝 (H (f, G₀ f))) := by
      filter_upwards [hG] with f hf
      have hGk : Tendsto (fun k => G (e k) f) atTop (𝓝 (G₀ f)) := by
        simpa [Function.comp_def] using hf.comp he_nhds
      have hpair : Tendsto (fun k => (f, G (e k) f)) atTop (𝓝 (f, G₀ f)) :=
        (tendsto_const_nhds (x := f)).prodMk_nhds hGk
      simpa [Function.comp_def] using (hH_cont.tendsto (f, G₀ f)).comp hpair
    exact tendsto_integral_of_dominated_convergence (fun _ : E => Cabs)
      hk_meas (integrable_const Cabs) h_bound h_lim
  have h_int_eq_fun :
      (fun n => ∫ z, H z ∂((μ n).map (fun ω => (F n ω, C n ω))))
        = fun n => ∫ ω, H (F n ω, C n ω) ∂μ n := by
    funext n
    exact integral_map (hP_meas n) hH_cont.aestronglyMeasurable
  have h_int_eq_Q :
      (∫ z, H z ∂(Q.map (fun f => (f, G₀ f)))) = ∫ f, H (f, G₀ f) ∂Q :=
    integral_map hP'_meas hH_cont.aestronglyMeasurable
  simp only [ProbabilityMeasure.coe_mk]
  rw [h_int_eq_fun, h_int_eq_Q]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let lam : ℝ := δ / (8 * ((L : ℝ) + 1))
  let η : ℝ := δ / (8 * ((Fintype.card J : ℝ) + 1) * (B + 1))
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hLpart : (L : ℝ) * lam ≤ δ / 8 := by
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by linarith [L.coe_nonneg]
    have heq : (L : ℝ) * lam = ((L : ℝ) / ((L : ℝ) + 1)) * (δ / 8) := by
      dsimp [lam]
      field_simp [hL1.ne', (by norm_num : (8 : ℝ) ≠ 0)]
    rw [heq]
    have hfac : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hL1]
      linarith [L.coe_nonneg]
    calc
      ((L : ℝ) / ((L : ℝ) + 1)) * (δ / 8) ≤ 1 * (δ / 8) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = δ / 8 := one_mul _
  have hBpart : B * ((Fintype.card J : ℝ) * η) ≤ δ / 8 := by
    have hcard : (0 : ℝ) ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
    have hB1 : (0 : ℝ) < B + 1 := by linarith [hB_nonneg]
    have hC1 : (0 : ℝ) < (Fintype.card J : ℝ) + 1 := by linarith
    have heq : B * ((Fintype.card J : ℝ) * η)
        = (B / (B + 1)) * ((Fintype.card J : ℝ) / ((Fintype.card J : ℝ) + 1)) * (δ / 8) := by
      dsimp [η]
      field_simp [hB1.ne', hC1.ne', (by norm_num : (8 : ℝ) ≠ 0)]
    rw [heq]
    have hBfac : B / (B + 1) ≤ 1 := by
      rw [div_le_one hB1]
      linarith [hB_nonneg]
    have hCfac : (Fintype.card J : ℝ) / ((Fintype.card J : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hC1]
      linarith
    have hprod : (B / (B + 1)) * ((Fintype.card J : ℝ) / ((Fintype.card J : ℝ) + 1)) ≤ 1 := by
      calc
        (B / (B + 1)) * ((Fintype.card J : ℝ) / ((Fintype.card J : ℝ) + 1)) ≤ 1 * 1 := by
          gcongr
        _ = 1 := by norm_num
    calc
      (B / (B + 1)) * ((Fintype.card J : ℝ) / ((Fintype.card J : ℝ) + 1)) * (δ / 8)
          ≤ 1 * (δ / 8) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = δ / 8 := one_mul _
  let ε₀ : J → ℝ := fun j => (hclose j lam hlam η hη).choose
  have hε₀_pos : ∀ j, 0 < ε₀ j := fun j => (hclose j lam hlam η hη).choose_spec.1
  have hε₀_spec : ∀ j, ∀ ε, 0 < ε → ε < ε₀ j → ∀ᶠ n in atTop,
      μ n {ω | lam < |C n ω j - G ε (F n ω) j|} ≤ ENNReal.ofReal η :=
    fun j => (hclose j lam hlam η hη).choose_spec.2
  have hev_eps : ∀ᶠ k in atTop, ∀ j : J, e k < ε₀ j := by
    rw [Filter.eventually_all]
    intro j
    exact hetend.eventually (Iio_mem_nhds (hε₀_pos j))
  have hQ_event : ∀ᶠ k in atTop,
      dist (∫ f, H (f, G (e k) f) ∂Q) (∫ f, H (f, G₀ f) ∂Q) < δ / 4 :=
    hQ_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ / 4))
  obtain ⟨k, hk_eps, hk_Q⟩ := (hev_eps.and hQ_event).exists
  let ε : ℝ := e k
  have hε_pos : 0 < ε := hepos k
  have hε_notMem : ε ∉ S := hnotMem k
  have hε_lt : ∀ j : J, ε < ε₀ j := hk_eps
  have h2_ev : ∀ᶠ n in atTop,
      dist (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n) (∫ f, H (f, G ε f) ∂Q) < δ / 4 :=
    (hmap_tendsto ε hε_pos hε_notMem).eventually
      (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ / 4))
  have h3_ev : ∀ᶠ n in atTop, ∀ j : J,
      μ n {ω | lam < |C n ω j - G ε (F n ω) j|} ≤ ENNReal.ofReal η := by
    rw [Filter.eventually_all]
    intro j
    exact hε₀_spec j ε hε_pos (hε_lt j)
  filter_upwards [h2_ev, h3_ev] with n h2n h3n
  let A : J → Set (Ω n) := fun j => {ω | lam < |C n ω j - G ε (F n ω) j|}
  have hA_real_each : ∀ j : J, (μ n).real (A j) ≤ η := by
    intro j
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h3n j)
    simpa [Measure.real, ENNReal.toReal_ofReal hη.le, A] using hto
  have hsum_real : ∑ j : J, (μ n).real (A j) ≤ (Fintype.card J : ℝ) * η := by
    calc
      ∑ j : J, (μ n).real (A j) ≤ ∑ _j : J, η :=
        Finset.sum_le_sum fun j _ => hA_real_each j
      _ = (Fintype.card J : ℝ) * η := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hsum_bound : B * ∑ j : J, (μ n).real (A j) ≤ δ / 8 := by
    calc
      B * ∑ j : J, (μ n).real (A j) ≤ B * ((Fintype.card J : ℝ) * η) :=
        mul_le_mul_of_nonneg_left hsum_real hB_nonneg
      _ ≤ δ / 8 := hBpart
  have happrox_n' :
      |(∫ ω, H (F n ω, C n ω) ∂μ n) - (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n)| ≤ δ / 4 := by
    have hn := happrox ε hε_pos n lam hlam
    have hn' : |(∫ ω, H (F n ω, C n ω) ∂μ n) - (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n)|
        ≤ (L : ℝ) * lam + B * ∑ j : J, (μ n).real (A j) := by
      simpa [A] using hn
    calc
      |(∫ ω, H (F n ω, C n ω) ∂μ n) - (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n)|
          ≤ (L : ℝ) * lam + B * ∑ j : J, (μ n).real (A j) := hn'
      _ ≤ δ / 8 + δ / 8 := add_le_add hLpart hsum_bound
      _ = δ / 4 := by ring
  have hd1 :
      dist (∫ ω, H (F n ω, C n ω) ∂μ n) (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n) ≤ δ / 4 := by
    rw [Real.dist_eq]
    exact happrox_n'
  have hd2 :
      dist (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n) (∫ f, H (f, G ε f) ∂Q) < δ / 4 := h2n
  have hd3 :
      dist (∫ f, H (f, G ε f) ∂Q) (∫ f, H (f, G₀ f) ∂Q) < δ / 4 := by
    simpa [ε] using hk_Q
  have hd12 :
      dist (∫ ω, H (F n ω, C n ω) ∂μ n) (∫ f, H (f, G ε f) ∂Q) < δ / 2 := by
    calc
      dist (∫ ω, H (F n ω, C n ω) ∂μ n) (∫ f, H (f, G ε f) ∂Q)
          ≤ dist (∫ ω, H (F n ω, C n ω) ∂μ n) (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n)
            + dist (∫ ω, H (F n ω, G ε (F n ω)) ∂μ n) (∫ f, H (f, G ε f) ∂Q) :=
            dist_triangle _ _ _
      _ < δ / 4 + δ / 4 := add_lt_add_of_le_of_lt hd1 hd2
      _ = δ / 2 := by ring
  calc
    dist (∫ ω, H (F n ω, C n ω) ∂μ n) (∫ f, H (f, G₀ f) ∂Q)
        ≤ dist (∫ ω, H (F n ω, C n ω) ∂μ n) (∫ f, H (f, G ε f) ∂Q)
          + dist (∫ f, H (f, G ε f) ∂Q) (∫ f, H (f, G₀ f) ∂Q) :=
          dist_triangle _ _ _
    _ < δ / 2 + δ / 4 := add_lt_add hd12 hd3
    _ = 3 * δ / 4 := by ring
    _ < δ := by linarith

end LevyMaps
